/- Reading edition
Bounds logarithmic inner products and block Gram sums of cut profiles, then bounds norms
of layered digit sums and their pair combinations polynomially in M, also showing these
sums are fixed.
-/

module
public import P.AuxiliaryBounds.L.LayeredDigitSumGeometry
public import P.ZeroEstimates.L.LogMeasureTotalMass

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace ZeroEstimates.Cone

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W} (system : Scheme2 D)

theorem logInner_cut_self_le {B : ℝ} (hB : 0 ≤ B) {f : ℝ → ℝ≥0} (hf : ∀ μ, (f μ : ℝ) ≤ B) :
    weightInner p (ZeroEstimates.cut2 p f) (ZeroEstimates.cut2 p f) ≤ B ^ 2 * Real.log p := by
  haveI := ZeroEstimates.WeightSum.isFiniteMeasure_logMeasure (p := p)
  have hle : ∀ μ, ((ZeroEstimates.cut2 p f μ : ℝ≥0) : ℝ) ≤ B := fun μ =>
    (NNReal.coe_le_coe.2 (Set.indicator_le_self _ f μ)).trans (hf μ)
  unfold weightInner
  calc ∫ μ, ((ZeroEstimates.cut2 p f μ : ℝ) * (ZeroEstimates.cut2 p f μ : ℝ)) ∂logMeasure p ≤ ∫ _μ, B ^ 2 ∂logMeasure p := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => by positivity)
          (integrable_const _) (Filter.Eventually.of_forall fun μ => ?_)
        rw [sq]
        exact mul_le_mul (hle μ) (hle μ) (NNReal.coe_nonneg _) hB
    _ = B ^ 2 * Real.log p := by
        rw [integral_const, smul_eq_mul, ZeroEstimates.WeightSum.logMeasure_real_univ, mul_comm]

theorem blockGram_self_le {n : ℕ} {B : ℝ} (hB : 0 ≤ B) {a : ℕ → ℝ → ℝ≥0} (ha : ∀ i μ, (a i μ : ℝ) ≤ B) :
    blockMinGram p n a a ≤ n * (B ^ 2 * Real.log p) := by
  unfold blockMinGram
  calc ∑ i ∈ Finset.range n, weightInner p (ZeroEstimates.cut2 p (a i)) (ZeroEstimates.cut2 p (a i))
      ≤ ∑ _i ∈ Finset.range n, B ^ 2 * Real.log p :=
        Finset.sum_le_sum fun i _ => logInner_cut_self_le hB (ha i)
    _ = n * (B ^ 2 * Real.log p) := by simp

theorem layeredSum_normSq_le {n : ℕ} {M : ℝ} (hM : 0 ≤ M) {a : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a)
    (ha4 : ∀ i μ, (a i μ : ℝ) ≤ 4 * M) {L : SampleDomain → ZMod (p ^ n)} (hL : Uniform2 L) :
    norm2 (layeredDigitSum system n a L) ^ 2 ≤ 16 * M ^ 2 * (n * Real.log p) := by
  rw [← inner_self, gram_layered_digit_sum system ha ha hL]
  calc blockMinGram p n a a ≤ n * ((4 * M) ^ 2 * Real.log p) := blockGram_self_le (by linarith) ha4
    _ = 16 * M ^ 2 * (n * Real.log p) := by ring

theorem fixed_layeredSum {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) {L : SampleDomain → ZMod (p ^ n)} (hL : Uniform2 L) :
    Invariant2 L (layeredDigitSum system n a L) := by
  refine Invariant2.mono (layered_digit_sum_truncate system ha le_rfl hL).1 ?_
  intro ω ω' hω
  simp only [Function.comp_apply, hω]

theorem norm_layeredSum_pair_le (hw : StandardWindowConventions) {n : ℕ} {M : ℝ} (hM : 1 ≤ M) (hn : (n : ℝ) ≤ M) (hnp : n * Real.log p ≤ M)
    {a c : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (hc : IsDecreasingProfile n c) (ha4 : ∀ i μ, (a i μ : ℝ) ≤ 4 * M)
    (hCBound12 : ∀ i μ, (c i μ : ℝ) ≤ 4 * M) {L L' : SampleDomain → ZMod (p ^ n)} (hL : Uniform2 (pair2 L L')) :
    norm2 (layeredDigitSum system n a L ⊞₂ layeredDigitSum system n c L') ≤ 6 * M ^ 2 := by
  obtain ⟨hL₁, hL₂, hI⟩ := nondegenerate_pair_iff.1 hL
  have hMNonneg : 0 ≤ M := by linarith
  have h0 : pairing2 (layeredDigitSum system n a L) (layeredDigitSum system n c L') = 0 :=
    gram_eq_zero_of_indep hI ((equivariant_polar_layered_digit_sum system ha).outputNode L hL₁) (fixed_layeredSum system ha hL₁) (fixed_layeredSum system hc hL₂)
  have hx := layeredSum_normSq_le system hMNonneg ha ha4 hL₁
  have hy := layeredSum_normSq_le system hMNonneg hc hCBound12 hL₂
  have hb : 16 * M ^ 2 * (n * Real.log p) ≤ 16 * M ^ 2 * M := by gcongr
  have h3 : M ^ 3 ≤ M ^ 4 := pow_le_pow_right₀ hM (by norm_num)
  have h2 : norm2 (layeredDigitSum system n a L ⊞₂ layeredDigitSum system n c L') ^ 2 ≤ (6 * M ^ 2) ^ 2 := by
    rw [normOf_box_sq, h0]
    nlinarith
  exact (pow_le_pow_iff_left₀ (normOf_nonneg _) (by positivity) two_ne_zero).1 h2

end ZeroEstimates
