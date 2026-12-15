/- Reading edition
Uses infinitude of the algebraic closure of a prime field to find an element distinct from
both zero and one.
-/

module

public import P.PrimeCoordinates.T.TowerCombinationsFromSeparatedParameters
public import P.PrimeCoordinates.D.DenseCoresOfEquivariantModels

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
variable {p : ℕ} [Fact p.Prime] [NeZero p]

theorem exists_ne_zero_and_ne_one (p : ℕ) [Fact p.Prime] : ∃ α : AlgebraicClosure (ZMod p), α ≠ 0 ∧ α ≠ 1 := by
  classical
  obtain ⟨α, hα⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (AlgebraicClosure (ZMod p)))
  exact ⟨α, by simpa using hα⟩

end AuxiliaryTheory.PrimeCoordinates
