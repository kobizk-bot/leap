#!/usr/bin/env python3
"""Refuse a kernel whose opaque in-house declarations are not exactly the reviewed ones.

Usage: check-opaque-sources.py MAIN.llbc

MAIN.llbc is the image Aeneas translates (translate.sh's main Charon run). Its in-house opaque declarations, the
`leap_kernel::` functions whose body is `Opaque` and types whose kind is `Opaque`, are the items the translation takes
from a row or a model instead of their code. They must be exactly the `PINNED` and the `UNUSED` ones, each as often as
listed (`{impl}` stands for an impl or a monomorphised instance in a path). An in-house function whose body is neither
code nor `Opaque`, or type of a kind outside `Opaque`, `Struct`, `Enum` and `Alias`, is an error. A pinned declaration's source is read at the span Charon records for the
compiled item, from the file contents in the image, so dead or duplicated text elsewhere in the file plays no part. The
span lies in a file of the kernel crate, comes from a macro expansion only where `PINNED` says so, and reads as exactly
the reviewed lexemes: string and char literals byte for byte, identifiers and numbers whole, each run of adjacent
punctuation whole, whitespace and `//` comments dropped (w3-opaque-inventory). The `UNUSED` declarations are the ones no
statement root reaches (`unused-opaque.tsv`), which `Host/Unreached.lean` checks; their code is not read.
"""
import json
import pathlib
import re
import sys

PINNED = [
    ('fun', 'leap_kernel::flat::bad', False,
     'pub ( crate ) fn bad ( message : & str ) -> io :: Error { io :: Error :: new ( io :: ErrorKind :: InvalidData , message ) }'),
    ('fun', 'leap_kernel::flat::fingerprint', False,
     'fn fingerprint () -> u64 { u64 :: from_str_radix ( env !( "KERNEL_BASE_ABI" ), 16 ). expect ( "kernel ABI fingerprint" ) }'),
    ('fun', 'leap_kernel::parse::catch_worker', False,
     'fn catch_worker < S , O , R , F : FnOnce ( S , & mut O ) -> R >( state : S , out : & mut O , f : F ) -> std :: result :: Result < R , ()> { std :: panic :: catch_unwind ( std :: panic :: AssertUnwindSafe ( move || f ( state , out ))). map_err (| _ | ()) }'),
    ('fun', 'leap_kernel::flat::mapped::{impl}::read', False,
     'pub ( crate ) fn read (& self ) -> &[ u8 ] { (* self . 0 ). as_ref () }'),
    ('fun', 'leap_kernel::flat::mapped::aligned', False,
     'pub ( crate ) fn aligned ( bytes : &[ u8 ]) -> bool { bytes . as_ptr () as usize % 8 == 0 }'),
    ('fun', 'leap_kernel::limits::NEVER', False,
     'static NEVER : AtomicBool = AtomicBool :: new ( false );'),
    ('fun', 'leap_kernel::limits::DECLARING', True,
     'thread_local ! { static DECLARING : Cell < Limits > = { let _ = configure ( Rules {}); let config = * CONFIG . get (). expect ( "kernel rules are not configured" ); Cell :: new ( Limits { config , .. Limits :: none () }) }; }'),
    ('fun', 'leap_kernel::limits::{impl}::clone', False,
     'Clone'),
    ('fun', 'leap_kernel::limits::{impl}::never', False,
     'pub ( crate ) const fn never () -> Self { CancelToken (& NEVER ) }'),
    ('fun', 'leap_kernel::limits::{impl}::poll', False,
     'pub ( crate ) fn poll (& mut self ) -> bool { self . 0 . load ( Ordering :: Relaxed ) }'),
    ('fun', 'leap_kernel::limits::{impl}::declaring', False,
     'pub ( crate ) fn declaring () -> Self { DECLARING . get () }'),
    ('fun', 'leap_kernel::snapshot::thaw::refused', False,
     'pub ( crate ) fn refused ( message : & str ) -> io :: Error { io :: Error :: other ( message ) }'),
    ('fun', 'leap_kernel::flat::mapped::{impl}::clone', False,
     'Clone'),
    ('fun', 'leap_kernel::flat::mapped::{impl}::new', False,
     'pub ( crate ) fn new ( backing : super :: Backing ) -> Self { Self ( backing ) }'),
    ('fun', 'leap_kernel::parse::artifact::io::section_hash', False,
     'pub ( super ) fn section_hash ( bytes : &[ u8 ]) -> Digest { * blake3 :: hash ( bytes ). as_bytes () }'),
    ('fun', 'leap_kernel::flat::mapped::Mapped::{impl}::{impl}', False,
     'pub ( crate ) struct Mapped ( super :: Backing );'),
    ('type', 'leap_kernel::limits::CancelToken', False,
     "pub ( crate ) struct CancelToken (& 'static AtomicBool );"),
    ('type', 'leap_kernel::flat::mapped::Mapped', False,
     'pub ( crate ) struct Mapped ( super :: Backing );'),
]

# The unused ones: kind and path, from the table gen-host-graph.py checks them unreached by.
UNUSED = [tuple(line.split("\t")[:2]) for line in (pathlib.Path(__file__).resolve().parent / "unused-opaque.tsv")
          .read_text().splitlines() if line and not line.startswith("#")]


RAW = re.compile(r'(?:b|c)?r(#*)"')
PLAIN = re.compile(r'(?:b|c)?"')


def word_char(c):
    return c.isalnum() or c == "_"


def lexemes(source, name):
    """`source` as Rust lexemes: string and char literals verbatim, identifiers and numbers whole, each run of adjacent
    punctuation whole, lifetimes whole; whitespace and `//` comments outside literals dropped. A block comment is
    refused."""
    out, i, n = [], 0, len(source)
    while i < n:
        c = source[i]
        after_word = i > 0 and word_char(source[i - 1])
        if source.startswith("//", i):
            j = source.find("\n", i)
            i = n if j < 0 else j
        elif source.startswith("/*", i):
            raise SystemExit(f"{name} has a block comment")
        elif c.isspace():
            i += 1
        elif not after_word and (m := RAW.match(source, i)):
            end = source.index('"' + m.group(1), m.end()) + 1 + len(m.group(1))
            out.append(source[i:end])
            i = end
        elif (not after_word or c == '"') and (m := PLAIN.match(source, i)):
            j = m.end()
            while source[j] != '"':
                j += 2 if source[j] == "\\" else 1
            out.append(source[i:j + 1])
            i = j + 1
        elif c == "'" or (c == "b" and not after_word and source.startswith("b'", i)):
            start = i
            i += 1 if c == "'" else 2
            if source[i] == "\\":
                # An escape: the backslash, the escaped character, then up to the closing quote (`'\u{..}'`).
                j = i + 2
                while source[j] != "'":
                    j += 1
                out.append(source[start:j + 1])
                i = j + 1
            elif i + 1 < n and source[i + 1] == "'":
                out.append(source[start:i + 2])
                i += 2
            else:
                j = i
                while j < n and word_char(source[j]):
                    j += 1
                out.append(source[start:j])
                i = j
        elif word_char(c):
            j = i
            while j < n and word_char(source[j]):
                j += 1
            out.append(source[i:j])
            i = j
        else:
            j = i
            while (j < n and not source[j].isspace() and not word_char(source[j]) and source[j] not in "'\""
                   and not source.startswith("//", j) and not source.startswith("/*", j)):
                j += 1
            out.append(source[i:j])
            i = j
    return out


def path(meta):
    return "::".join(e["Ident"][0] if "Ident" in e else "{impl}" for e in meta["name"])


def span_text(files, decl, name):
    """Whether a compiled declaration's span comes from a macro expansion, and the source text at it, from the file
    contents in the image; the span lies in a file of the kernel crate."""
    span = decl["item_meta"]["span"]
    if set(span) != {"Untagged"}:
        raise SystemExit(f"{name}: a span of an unknown form: {json.dumps(span)[:200]}")
    data = span["Untagged"]["data"]
    file = files.get(data["file_id"])
    if not file or file.get("crate_name") != "leap_kernel" or set(file["name"]) != {"Local"}:
        raise SystemExit(f"{name}: its span is not in a file of the kernel crate")
    lines = file["contents"].split("\n")
    begin, end = data["beg"], data["end"]
    if begin["line"] == end["line"]:
        text = lines[begin["line"] - 1][begin["col"]:end["col"]]
    else:
        text = "\n".join([lines[begin["line"] - 1][begin["col"]:]] + lines[begin["line"]:end["line"] - 1]
                         + [lines[end["line"] - 1][:end["col"]]])
    return span["Untagged"].get("generated_from_span") is not None, text


def compiled(llbc):
    """The in-house opaque declarations of the image: kind, path, whether the span comes from a macro expansion, and
    the source text at the span."""
    translated = json.load(open(llbc))["translated"]
    files = {f["id"]: f for f in translated["files"]}
    out = []
    def fun_form(decl):
        body = decl.get("body")
        return "Opaque" if body == "Opaque" else next(iter(body)) if isinstance(body, dict) and len(body) == 1 else None

    def type_form(decl):
        kind = decl.get("kind")
        return kind if isinstance(kind, str) else next(iter(kind)) if isinstance(kind, dict) and len(kind) == 1 else None

    for kind, decls, form, known in (("fun", translated["fun_decls"], fun_form, {"Opaque", "Structured"}),
                                     ("type", translated["type_decls"], type_form, {"Opaque", "Struct", "Enum", "Alias"})):
        for decl in decls:
            if not decl or not path(decl["item_meta"]).startswith("leap_kernel::"):
                continue
            name = path(decl["item_meta"])
            if form(decl) not in known:
                raise SystemExit(f"the in-house {kind} {name} is of an unknown form: {form(decl)}")
            if form(decl) != "Opaque":
                continue
            out.append((kind, name, *span_text(files, decl, name)))
    return out


def main(llbc):
    pinned = list(PINNED)
    unused = list(UNUSED)
    for kind, name, expanded, text in compiled(llbc):
        if (kind, name) in unused:
            unused.remove((kind, name))
            continue
        code = " ".join(lexemes(text, name))
        match = next((p for p in pinned if p[:2] == (kind, name) and p[2] == expanded and p[3] == code), None)
        if match is None:
            raise SystemExit(f"the opaque {kind} {name} is not a reviewed one:\n  {code}"
                             + ("\n  (from a macro expansion)" if expanded else ""))
        pinned.remove(match)
    missing = [f"{kind} {name}" for kind, name, _, _ in pinned] + [f"{kind} {name}" for kind, name in unused]
    if missing:
        raise SystemExit(f"reviewed opaque declarations the image does not have: {missing}")
    print(f"check-opaque-sources: the image's opaque in-house declarations are the {len(PINNED)} reviewed ones, at "
          f"their compiled spans, and the {len(UNUSED)} unused ones")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit("usage: check-opaque-sources.py MAIN.llbc")
    main(sys.argv[1])
