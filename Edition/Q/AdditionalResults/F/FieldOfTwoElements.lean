/- Reading edition
Introduces a short abbreviation for the field ZMod 2 so that later files can write
bit-valued functions and counts over the two-element field compactly.
-/

module
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section
namespace W
open Finset
abbrev F := ZMod 2

variable {μ : ℕ}

end W
