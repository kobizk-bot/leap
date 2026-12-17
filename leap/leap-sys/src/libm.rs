//! The C library's floating-point functions that Lean's runtime calls for `Float` and `Float32` (`lean.h`): the system's
//! libm, so that leap computes each value bit for bit as stock does. Each takes and gives plain values, so a call has
//! no precondition.

unsafe extern "C" {
    pub safe fn sin(x: f64) -> f64;
    pub safe fn cos(x: f64) -> f64;
    pub safe fn tan(x: f64) -> f64;
    pub safe fn asin(x: f64) -> f64;
    pub safe fn acos(x: f64) -> f64;
    pub safe fn atan(x: f64) -> f64;
    pub safe fn atan2(y: f64, x: f64) -> f64;
    pub safe fn sinh(x: f64) -> f64;
    pub safe fn cosh(x: f64) -> f64;
    pub safe fn tanh(x: f64) -> f64;
    pub safe fn asinh(x: f64) -> f64;
    pub safe fn acosh(x: f64) -> f64;
    pub safe fn atanh(x: f64) -> f64;
    pub safe fn exp2(x: f64) -> f64;
    pub safe fn cbrt(x: f64) -> f64;
    pub safe fn fma(x: f64, y: f64, z: f64) -> f64;
    pub safe fn frexp(x: f64, e: &mut i32) -> f64;
    pub safe fn scalbn(x: f64, n: i32) -> f64;
    pub safe fn sinf(x: f32) -> f32;
    pub safe fn cosf(x: f32) -> f32;
    pub safe fn tanf(x: f32) -> f32;
    pub safe fn asinf(x: f32) -> f32;
    pub safe fn acosf(x: f32) -> f32;
    pub safe fn atanf(x: f32) -> f32;
    pub safe fn atan2f(y: f32, x: f32) -> f32;
    pub safe fn sinhf(x: f32) -> f32;
    pub safe fn coshf(x: f32) -> f32;
    pub safe fn tanhf(x: f32) -> f32;
    pub safe fn asinhf(x: f32) -> f32;
    pub safe fn acoshf(x: f32) -> f32;
    pub safe fn atanhf(x: f32) -> f32;
    pub safe fn expf(x: f32) -> f32;
    pub safe fn exp2f(x: f32) -> f32;
    pub safe fn logf(x: f32) -> f32;
    pub safe fn log2f(x: f32) -> f32;
    pub safe fn log10f(x: f32) -> f32;
    pub safe fn powf(x: f32, y: f32) -> f32;
    pub safe fn sqrtf(x: f32) -> f32;
    pub safe fn cbrtf(x: f32) -> f32;
    pub safe fn fmaf(x: f32, y: f32, z: f32) -> f32;
    pub safe fn ceilf(x: f32) -> f32;
    pub safe fn floorf(x: f32) -> f32;
    pub safe fn roundf(x: f32) -> f32;
    pub safe fn fabsf(x: f32) -> f32;
    pub safe fn frexpf(x: f32, e: &mut i32) -> f32;
    pub safe fn scalbnf(x: f32, n: i32) -> f32;
}
