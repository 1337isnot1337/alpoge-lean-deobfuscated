/- Reading edition
Uses infinitude of the algebraic closure of a prime field to find an element distinct from
zero and one.
-/

module

public import P.PrimeCoordinates.T.TowerCombinationSystemRecovery
public import P.PrimeCoordinates.D.DenseCorePushforwardTransportPart2

@[expose] public section

noncomputable section

namespace AuxiliaryTheory.PrimeCoordinates

variable {p : ℕ} [Fact p.Prime] [NeZero p]

theorem exists_ne_zero_and_ne_one (p : ℕ) [Fact p.Prime] :
    ∃ α : AlgebraicClosure (ZMod p), α ≠ 0 ∧ α ≠ 1 := by
  classical exact (Infinite.exists_notMem_finset {0, 1}).imp fun _ _ => by simp_all
end AuxiliaryTheory.PrimeCoordinates
