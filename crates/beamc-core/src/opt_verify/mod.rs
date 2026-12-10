//! Route B translation validation of optimizer pass invocations (spec r3). The validator
//! lands with M1b; until then this module carries the hint types (`hints`) and their
//! after-the-fact derivation from a pass's input and output (`derive`). The passes themselves
//! are unchanged and record nothing.

pub mod derive;
pub mod hints;
