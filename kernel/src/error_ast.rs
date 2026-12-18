//! Verdict error classes and their nonzero exit statuses.

#[derive(Debug)]
pub enum Error<E> {
    Invalid(E),
    Unsupported(E),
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
