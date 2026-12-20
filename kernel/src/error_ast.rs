//! Verdict error classes and their nonzero exit statuses.

#[derive(Debug)]
pub enum Error<E> {
    /// The input or declaration is invalid (exit 1).
    Invalid(E),
    /// The checker declined without a verdict due to a resource limit or unsupported feature (exit 2).
    Unsupported(E),
    /// The run could not complete, so there is no verdict on the input: an OS thread-creation
    /// or input I/O failure, a caught worker panic, or an impossible batch coverage mismatch (exit 3).
    Internal(E),
}

impl<E> Error<E> {
    pub fn exit_code(&self) -> i32 {
        match self {
            Self::Invalid(_) => 1i32,
            Self::Unsupported(_) => 2i32,
            Self::Internal(_) => 3i32,
        }
    }
}
