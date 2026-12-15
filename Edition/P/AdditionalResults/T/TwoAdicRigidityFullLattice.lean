/- Reading edition
Defines the auxiliary property that a subgroup of an additive group is finitely generated
and contains a nonzero integer multiple of every element, so it is a full lattice.
-/

import P.AdditionalResults.L.LargeLibraryUmbrellaBundle
import P.AdditionalResults.C.ComplexMatrixRealizability
import P.AdditionalResults.P.PeriodMapDoubleCommutant
import Mathlib

open Module
namespace diagonalEqualizer.TwoAdicRigidity

structure IsFullLattice3 {V : Type} [AddCommGroup V] (L : AddSubgroup V) : Prop where
  fg : L.FG
  full : ∀ a, ∃ m : ℕ, m ≠ 0 ∧ m • a ∈ L

end diagonalEqualizer.TwoAdicRigidity
