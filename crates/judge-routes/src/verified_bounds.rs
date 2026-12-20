//! Bounds used in both declared operations and collected execution plans.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
#[path = "declarations.rs"]
pub mod timeout_bounds;
#[cfg(not(verus_keep_ghost))]
pub mod timeout_bounds {
    pub use crate::declarations::{
        Bounds, Plan, decimal_timeout, dispatch_capacity, exact_decimal, valid_relative_path,
    };
}

#[cfg(verus_keep_ghost)]
#[path = "evidence.rs"]
pub mod observed_timeouts;
#[cfg(not(verus_keep_ghost))]
pub use crate::evidence as observed_timeouts;

#[cfg(verus_keep_ghost)]
#[path = "commands.rs"]
mod commands;
#[cfg(verus_keep_ghost)]
#[path = "impact.rs"]
mod impact;
#[cfg(verus_keep_ghost)]
pub use self::{
    commands::valid_stream_lengths,
    impact::{forward_output_edge, use_exit_status},
};
#[cfg(not(verus_keep_ghost))]
pub use crate::{
    commands::valid_stream_lengths,
    impact::{forward_output_edge, use_exit_status},
};

verus! {

pub open spec fn execution_bounds_valid(seconds: u64, bytes: usize) -> bool {
    seconds > 0 && 1 <= bytes <= 67_108_864
}

pub fn valid_execution_bounds(seconds: u64, bytes: usize) -> (valid: bool)
    ensures valid == execution_bounds_valid(seconds, bytes),
{
    seconds > 0 && bytes >= 1 && bytes <= 67_108_864
}

}
