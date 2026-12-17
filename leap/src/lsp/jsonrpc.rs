//! JSON-RPC 2.0 `Content-Length` framed transport for LSP stdio streams.
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use std::io::{self, BufRead, Write};

/// Standard LSP and Lean-specific JSON-RPC error codes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(i32)]
#[allow(dead_code)]
pub enum ErrorCode {
    ParseError = -32700,
    InvalidRequest = -32600,
    MethodNotFound = -32601,
    InvalidParams = -32602,
    InternalError = -32603,
    ServerNotInitialized = -32002,
    RequestCancelled = -32800,
    ContentModified = -32801,
    RpcNeedsReconnect = -32900,
    WorkerExited = -32901,
    WorkerCrashed = -32902,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(untagged)]
pub enum RequestId {
    Int(i64),
    Str(String),
    Null,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Message {
    Request {
        id: RequestId,
        method: String,
        params: Value,
    },
    Notification {
        method: String,
        params: Value,
    },
    Response {
        id: RequestId,
        result: Value,
    },
    ResponseError {
        id: RequestId,
        code: i32,
        message: String,
        data: Option<Value>,
    },
}

impl Message {
    pub fn from_value(v: Value) -> Result<Self, String> {
        let Some(obj) = v.as_object() else {
            return Err("JSON-RPC message must be a JSON object".into());
        };
        let has_id = obj.contains_key("id");
        let method = obj.get("method").and_then(Value::as_str).map(str::to_owned);
        if let Some(method) = method {
            let params = obj.get("params").cloned().unwrap_or(Value::Null);
            if has_id {
                let id: RequestId = serde_json::from_value(obj["id"].clone())
                    .map_err(|e| format!("invalid request id: {e}"))?;
                Ok(Message::Request { id, method, params })
            } else {
                Ok(Message::Notification { method, params })
            }
        } else if has_id {
            let id: RequestId = serde_json::from_value(obj["id"].clone())
                .map_err(|e| format!("invalid response id: {e}"))?;
            if let Some(err) = obj.get("error").and_then(Value::as_object) {
                let code = err.get("code").and_then(Value::as_i64).unwrap_or(ErrorCode::InternalError as i64) as i32;
                let message = err.get("message").and_then(Value::as_str).unwrap_or("").to_owned();
                let data = err.get("data").cloned();
                Ok(Message::ResponseError { id, code, message, data })
            } else {
                let result = obj.get("result").cloned().unwrap_or(Value::Null);
                Ok(Message::Response { id, result })
            }
        } else {
            Err("JSON-RPC message has neither method nor id".into())
        }
    }

    pub fn to_value(&self) -> Value {
        match self {
            Message::Request { id, method, params } => {
                if params.is_null() {
                    json!({ "jsonrpc": "2.0", "id": id, "method": method })
                } else {
                    json!({ "jsonrpc": "2.0", "id": id, "method": method, "params": params })
                }
            }
            Message::Notification { method, params } => {
                if params.is_null() {
                    json!({ "jsonrpc": "2.0", "method": method })
                } else {
                    json!({ "jsonrpc": "2.0", "method": method, "params": params })
                }
            }
            Message::Response { id, result } => {
                json!({ "jsonrpc": "2.0", "id": id, "result": result })
            }
            Message::ResponseError { id, code, message, data } => {
                let mut err = json!({ "code": code, "message": message });
                if let Some(data) = data {
                    err["data"] = data.clone();
                }
                json!({ "jsonrpc": "2.0", "id": id, "error": err })
            }
        }
    }

    pub fn response(id: RequestId, result: Value) -> Self {
        Message::Response { id, result }
    }

    pub fn error(id: RequestId, code: ErrorCode, message: impl Into<String>) -> Self {
        Message::ResponseError { id, code: code as i32, message: message.into(), data: None }
    }

    pub fn notification(method: impl Into<String>, params: Value) -> Self {
        Message::Notification { method: method.into(), params }
    }

    pub fn request(id: RequestId, method: impl Into<String>, params: Value) -> Self {
        Message::Request { id, method: method.into(), params }
    }
}

/// Read one Content-Length framed JSON-RPC message; returns `Ok(None)` on clean EOF.
pub fn read_message<R: BufRead>(reader: &mut R) -> io::Result<Option<Message>> {
    let mut content_length: Option<usize> = None;
    let mut header = String::new();
    let mut saw_any = false;
    loop {
        header.clear();
        let n = reader.read_line(&mut header)?;
        if n == 0 {
            if !saw_any {
                return Ok(None);
            }
            return Err(io::Error::new(io::ErrorKind::UnexpectedEof, "EOF inside LSP header"));
        }
        saw_any = true;
        let trimmed = header.trim_end_matches(['\r', '\n']);
        if trimmed.is_empty() {
            break;
        }
        if let Some((name, val)) = trimmed.split_once(':')
            && name.trim().eq_ignore_ascii_case("content-length")
        {
            content_length = Some(
                val.trim()
                    .parse::<usize>()
                    .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, format!("invalid Content-Length: {e}")))?,
            );
        }
    }
    let len = content_length.ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "missing Content-Length header"))?;
    let mut body = vec![0u8; len];
    reader.read_exact(&mut body)?;
    let value: Value = serde_json::from_slice(&body)
        .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, format!("invalid JSON-RPC payload: {e}")))?;
    let msg = Message::from_value(value)
        .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))?;
    Ok(Some(msg))
}

/// Write one Content-Length framed JSON-RPC message and flush.
pub fn write_message<W: Write>(writer: &mut W, msg: &Message) -> io::Result<()> {
    let body = serde_json::to_vec(&msg.to_value())
        .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))?;
    write!(writer, "Content-Length: {}\r\n\r\n", body.len())?;
    writer.write_all(&body)?;
    writer.flush()
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::Cursor;

    #[test]
    fn roundtrip_request_response_notification_unicode() {
        let msgs = vec![
            Message::request(RequestId::Int(1), "initialize", json!({ "text": "∀ α → ℕ 😀" })),
            Message::notification("initialized", json!({})),
            Message::response(RequestId::Str("abc".into()), json!({ "ok": true })),
            Message::error(RequestId::Int(2), ErrorCode::MethodNotFound, "not found"),
        ];
        let mut wire = Vec::new();
        for m in &msgs {
            write_message(&mut wire, m).unwrap();
        }
        let mut cursor = Cursor::new(wire);
        for expected in &msgs {
            let got = read_message(&mut cursor).unwrap().unwrap();
            assert_eq!(&got, expected);
        }
        assert!(read_message(&mut cursor).unwrap().is_none());
    }
}
