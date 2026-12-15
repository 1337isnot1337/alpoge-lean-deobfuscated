/- Reading edition
Packages arithmetic, degree, parameter and base change hypotheses and uses them to
construct limit data with arbitrarily large parameter over Galois number fields.
-/

module
public import P.AuxiliaryBounds.P.ProjectInputsToData
public import P.AuxiliaryBounds.A.AuxiliaryStructureExistence
public import P.AuxiliaryBounds.B.BoxEstimatesAssembly
public import P.AuxiliaryBounds.G.GaloisTwistedRationalApproximantFamilies

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NumberField
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field

structure MainHypotheses : Prop where
  arith : ∃ A : ArithmeticModel, FiltrationPreservesJoins A ∧ FrobeniusInvariantReductionDim A
  degree : ∀ A : ArithmeticModel, Nonempty (DegreeTheory A)
  additionLawsExistIff : ∀ (A : ArithmeticModel) (d : DegreeTheory A), d.DegreeEstimates 2000
  uniform_zilber_pink_of_reduction : StandardWindowConventions
  baseChange : scalarExtensionExists

def HasUnboundedLimitData (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∀ c₀ : ℝ, ∃ w : Setup2 L, c₀ ≤ w.supportedSet

theorem unbounded_limit_data_of_hypotheses (h : MainHypotheses) (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : HasUnboundedLimitData L := by
  classical
  intro c₀
  obtain ⟨A, hA, hF⟩ := h.arith
  obtain ⟨d⟩ := h.degree A
  obtain ⟨H, -, -⟩ := exists_localExpansionData L A d (h.additionLawsExistIff A d) hA hF h.baseChange
  obtain ⟨supportedSet, m0, hle, hThresholdSpec⟩ := H.exists_boxEstimates_large c₀
  have hK : ∀ P : Nat.Primes, ∃ α : algClosureZMod P, α ≠ 0 ∧ α ≠ 1 := fun P => by
    obtain ⟨α, hα⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (algClosureZMod P))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hα
    exact ⟨α, hα⟩
  let core : ∀ P : Nat.Primes, Core (H.A.res P) := fun P => (nonempty_core_of_exists_ne_zero_one (hK P) (H.A.res P)).some
  let digits : ∀ P : Nat.Primes, WeightedSupportData (p := (P : ℕ)) (core P).W' := fun P =>
    (exists_pow_two_decay_bound (W := (core P).W')).some
  have hE : ∀ P : Nat.Primes, P ∉ (∅ : Set Nat.Primes) := fun P hP => hP
  refine ⟨
    { toLocalExpansionData := H
      supportedSet := supportedSet
      m0 := m0
      reduction8 := hThresholdSpec
      uniform_zilber_pink_of_reduction := h.uniform_zilber_pink_of_reduction
      core := core
      digits := digits
      sys := fun P hP => (AuxiliaryTheory.CoordinateModels.nonempty_of_seven_le (digits P) hP).some
      SubFamily := ∅
      hPrimeCondition4 := fun P hP => absurd hP (hE P)
      ι := fun P hP => absurd hP (hE P)
      reduction_exists := fun P hP => absurd hP (hE P)
      atBadPrimes := fun P hP => absurd hP (hE P)
      mapApply := fun P hP => absurd hP (hE P) }, hle⟩

end ZeroEstimates.Field.Quantitative2
