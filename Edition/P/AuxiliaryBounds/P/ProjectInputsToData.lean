/- Reading edition
Packages arithmetic, degree and auxiliary hypotheses into an input structure and shows
that these inputs suffice to construct the main project data structure.
-/

module
public import P.AuxiliaryBounds.P.PrimeWeightingsAndDigitCones

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

structure FieldTheoryInputs2 : Prop where
  arith : ∃ A : ArithmeticModel, FiltrationPreservesJoins A
  degree : ∀ A : ArithmeticModel, Nonempty (DegreeTheory A)
  additionLawsExistIff : ∀ (A : ArithmeticModel) (d : DegreeTheory A), d.DegreeEstimates 2000
  uniform_zilber_pink_of_reduction : StandardWindowConventions

theorem nonempty_of_inputs (h : FieldTheoryInputs2) : Nonempty Setup2 := by
  classical
  obtain ⟨A, hA⟩ := h.arith
  obtain ⟨d⟩ := h.degree A
  have hK : ∀ P : Nat.Primes, ∃ α : algClosureZMod P, α ≠ 0 ∧ α ≠ 1 := fun P => by
    obtain ⟨α, hα⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (algClosureZMod P))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hα
    exact ⟨α, hα⟩
  let core : ∀ P : Nat.Primes, Core (A.res P) := fun P => (nonempty_core_of_exists_ne_zero_one (hK P) (A.res P)).some
  let digits : ∀ P : Nat.Primes, WeightedSupportData (p := (P : ℕ)) (core P).W' := fun P =>
    (exists_pow_two_decay_bound (W := (core P).W')).some
  exact ⟨⟨A, d, h.additionLawsExistIff A d, hA, h.uniform_zilber_pink_of_reduction, core, digits, fun P hP => (AuxiliaryTheory.CoordinateModels.nonempty_of_seven_le (digits P) hP).some⟩⟩

end ZeroEstimates
