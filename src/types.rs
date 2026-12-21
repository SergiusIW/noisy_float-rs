// Copyright 2016-2021 Matthew D. Michelotti
//
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//
//   http://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.

//! Standard definitions of `NoisyFloat`.
//!
//! Definitions in this module all use `debug_assert!`
//! to check for valid values, so there is no overhead
//! when running in an optimized build.

use crate::{
    checkers::{FiniteChecker, NumChecker},
    NoisyFloat,
};
use core::marker::PhantomData;

/// A floating point number behaving like `f32` that does not allow NaN.
///
/// The "N" in the name stands for "Number", since all values of this type
/// are "numbers", i.e. they are not "not-a-number".
pub type N32 = NoisyFloat<f32, NumChecker>;

/// A floating point number behaving like `f64` that does not allow NaN.
///
/// The "N" in the name stands for "Number", since all values of this type
/// are "numbers", i.e. they are not "not-a-number".
pub type N64 = NoisyFloat<f64, NumChecker>;

/// A floating point number behaving like `f32` that does not allow NaN or +/- Infinity.
///
/// The "R" in the name stands for "Real", since in Mathematics, the Real
/// numbers do not include NaN or +/- Infinity.
pub type R32 = NoisyFloat<f32, FiniteChecker>;

/// A floating point number behaving like `f64` that does not allow NaN or +/- Infinity.
///
/// The "R" in the name stands for "Real", since in Mathematics, the Real
/// numbers do not include NaN or +/- Infinity.
pub type R64 = NoisyFloat<f64, FiniteChecker>;

/// Shorthand for `N32::new(value)`.
#[inline]
pub const fn n32(value: f32) -> N32 {
    debug_assert!(!value.is_nan());
    N32::unchecked_new(value)
}

/// Shorthand for `N64::new(value)`.
#[inline]
pub const fn n64(value: f64) -> N64 {
    debug_assert!(!value.is_nan());
    N64::unchecked_new(value)
}

/// Shorthand for `R32::new(value)`.
#[inline]
pub const fn r32(value: f32) -> R32 {
    debug_assert!(value.is_finite());
    R32::unchecked_new(value)
}

/// Shorthand for `R64::new(value)`.
#[inline]
pub const fn r64(value: f64) -> R64 {
    debug_assert!(value.is_finite());
    R64::unchecked_new(value)
}

macro_rules! const_fns {
    ($type:ty, $raw:ty) => {
        impl $type {
            /// A const constructor that does not check whether `value` is valid.
            ///
            /// WARNING: This constructor does not panic even in debug mode.
            /// As always, it is the user's responsibility to ensure `value` is valid.
            /// Until Rust supports panics in const functions, this constructor
            /// is necessary to create a NoisyFloat in a const setting.
            pub const fn unchecked_new(value: $raw) -> Self {
                Self {
                    value,
                    checker: PhantomData,
                }
            }

            /// A const function that returns the underlying float value.
            pub const fn const_raw(self) -> $raw {
                self.value
            }
        }
    };
}

const_fns!(N32, f32);
const_fns!(N64, f64);
const_fns!(R32, f32);
const_fns!(R64, f64);

macro_rules! lossless_from {
    ($type:ty, $raw:ty, $($src:ty),+) => {
        $(
            impl From<$src> for $type {
                #[inline]
                fn from(value: $src) -> Self {
                    Self::unchecked_new(<$raw>::from(value))
                }
            }
        )+

        impl From<bool> for $type {
            #[inline]
            fn from(value: bool) -> Self {
                Self::unchecked_new(<$raw>::from(u8::from(value)))
            }
        }
    };
}

// The same lossless conversions that the standard library provides for
// `f32` and `f64`. Every source value is finite, so the results are valid
// for both `NumChecker` and `FiniteChecker`.
lossless_from!(N32, f32, i8, u8, i16, u16);
lossless_from!(R32, f32, i8, u8, i16, u16);
lossless_from!(N64, f64, i8, u8, i16, u16, i32, u32);
lossless_from!(R64, f64, i8, u8, i16, u16, i32, u32);

impl From<N32> for N64 {
    #[inline]
    fn from(value: N32) -> Self {
        Self::unchecked_new(f64::from(value.const_raw()))
    }
}

impl From<R32> for R64 {
    #[inline]
    fn from(value: R32) -> Self {
        Self::unchecked_new(f64::from(value.const_raw()))
    }
}
