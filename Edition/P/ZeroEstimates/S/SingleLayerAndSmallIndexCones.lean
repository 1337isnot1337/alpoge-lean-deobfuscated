/- Reading edition
Identifies a single-layer cone with weighted support after digit compression and reduces
cone sums over one or two indices to explicit expressions.
-/

module
public import P.ZeroEstimates.R.ResidueApproximationDefinitions
public import P.ZeroEstimates.S.SingleCoordinateLayeredDigitSumProperties
public import P.Auxiliary.F.FiniteBoxSumsAndGramPairings
public import P.PrimeCoordinates.B.BoxSumAndControlledApproxCalculus

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

theorem isDecreasingProfile_singleLayer {γ : ℝ → ℝ≥0} (hGammaMeasurable2 : Measurable γ) (hGammaBounded : ∃ B : ℝ≥0, ∀ μ, γ μ ≤ B) :
    IsDecreasingProfile 1 (singleLayerProfile γ) := by
  obtain ⟨B, hB⟩ := hGammaBounded
  refine ⟨fun m => ?_, ⟨B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · by_cases h : m = 0
    · simp [singleLayerProfile, h, hGammaMeasurable2]
    · simp only [singleLayerProfile, h, if_false]
      exact measurable_const
  · by_cases h : m = 0
    · simp [singleLayerProfile, h, hB μ]
    · simp [singleLayerProfile, h]
  · by_cases h : m = 0
    · simp [singleLayerProfile, h]
    · simp [singleLayerProfile, h]
  · have : m ≠ 0 := by omega
    simp [singleLayerProfile, this]

theorem Setup2.cone_singleLayer_eq_weightedSupport (w : Setup2) {P : Nat.Primes} (hP : 7 ≤ (P : ℕ)) {γ : ℝ → ℝ≥0}
    (hGammaMeasurable2 : Measurable γ) (hGammaBounded : ∃ B : ℝ≥0, ∀ μ, γ μ ≤ B) {E : SampleDomain → ZMod ((P : ℕ) ^ 1)} (hE : Uniform2 E) :
    w.cone2 P 1 (singleLayerProfile γ) E = w.digitPartition P γ (slotCompression (P : ℕ) 0 ∘ E) := by
  unfold Setup2.cone2 Setup2.digitPartition
  rw [dif_pos hP, Cone.layered_digit_sum_first_layer (w.sys P hP) (isDecreasingProfile_singleLayer hGammaMeasurable2 hGammaBounded) (by simp [singleLayerProfile]) le_rfl hE]
  simp [singleLayerProfile]

theorem Setup2.multiSum_unit (w : Setup2) (P : Nat.Primes) (n : ℕ) (a : Unit → ℕ → ℝ → ℝ≥0)
    (E : Unit → SampleDomain → ZMod ((P : ℕ) ^ n)) : w.coneSum2 P n a E = w.cone2 P n (a ()) (E ()) := by
  unfold Setup2.coneSum2
  rw [Finset.univ_unique]
  exact finsetBoxSum_singleton _ _

theorem Setup2.multiSum_sum_unit_unit (w : Setup2) (P : Nat.Primes) (n : ℕ) (a : Unit ⊕ Unit → ℕ → ℝ → ℝ≥0)
    (E : Unit ⊕ Unit → SampleDomain → ZMod ((P : ℕ) ^ n)) :
    w.coneSum2 P n a E = w.cone2 P n (a (.inl ())) (E (.inl ())) ⊞₂ w.cone2 P n (a (.inr ())) (E (.inr ())) := by
  unfold Setup2.coneSum2
  have hu : (Finset.univ : Finset (Unit ⊕ Unit)) = {Sum.inl (), Sum.inr ()} := by decide
  rw [hu]
  exact DigitPartitions.finsetBoxSum_pair (by simp) _

end ZeroEstimates
