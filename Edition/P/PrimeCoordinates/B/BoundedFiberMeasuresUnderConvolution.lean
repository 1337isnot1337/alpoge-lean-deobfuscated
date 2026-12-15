/- Reading edition
Defines measures with bounded mass on intervals of fixed length, shows convolution with
probability measures preserves the bound, and proves iterated symmetric convolutions halve
the bound at each geometric scale.
-/

module
public import P.PrimeCoordinates.S.SymmetricBernoulliAndCenteredIndicators

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal Measure
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.BinaryValuation

def HasBoundedFibers (ν : Measure ℝ) (g : ℝ) (m : ℝ≥0∞) : Prop := ∀ a, ν (Ico a (a + g)) ≤ m

theorem HasBoundedFibers.mono {ν : Measure ℝ} {g g' : ℝ} {m : ℝ≥0∞} (h : HasBoundedFibers ν g m) (le : g' ≤ g) : HasBoundedFibers ν g' m :=
  fun a => (measure_mono (Ico_subset_Ico_right (by linarith : a + g' ≤ a + g))).trans (h a)

theorem conv_Ico_eq_lintegral (μ ν : Measure ℝ) [SFinite ν] (a g : ℝ) :
    (μ ∗ ν) (Ico a (a + g)) = ∫⁻ x, ν (Ico (a - x) (a - x + g)) ∂μ := by
  rw [Measure.conv, Measure.map_apply measurable_add measurableSet_Ico,
    Measure.prod_apply (measurable_add measurableSet_Ico)]
  refine lintegral_congr fun x => congrArg ν ?_
  ext y
  simp only [mem_preimage, mem_Ico]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem HasBoundedFibers.conv_probability_left {ν : Measure ℝ} [SFinite ν] {g : ℝ} {m : ℝ≥0∞} (h : HasBoundedFibers ν g m) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] : HasBoundedFibers (μ ∗ ν) g m := fun a => by
  rw [conv_Ico_eq_lintegral]
  exact (lintegral_mono fun x => h _).trans (by simp)

theorem HasBoundedFibers.conv_symmetricLaw_half {ν : Measure ℝ} [SFinite ν] {c : ℝ} (hc : 0 ≤ c) {m : ℝ≥0∞} (h : HasBoundedFibers ν (2 * c) m) :
    HasBoundedFibers (ν ∗ symmetricTwoPointMeasure (c * (1 / 2))) c (m / 2) := fun a => by
  rw [Measure.conv_comm, conv_Ico_eq_lintegral, symmetricTwoPointMeasure, lintegral_smul_measure, lintegral_add_measure,
    lintegral_dirac, lintegral_dirac]
  have e1 : a - -(c * (1 / 2)) = a - c * (1 / 2) + c := by ring
  have e2 : a - c * (1 / 2) + c + c = a - c * (1 / 2) + 2 * c := by ring
  have hb := h (a - c * (1 / 2))
  rw [← e2, ← Ico_union_Ico_eq_Ico (show a - c * (1 / 2) ≤ a - c * (1 / 2) + c by linarith)
      (show a - c * (1 / 2) + c ≤ a - c * (1 / 2) + c + c by linarith),
    measure_union Ico_disjoint_Ico_same measurableSet_Ico] at hb
  rw [e1]
  refine le_trans (le_of_eq ?_) (ENNReal.div_le_div_right hb 2)
  simp only [smul_eq_mul, one_div, ENNReal.div_eq_inv_mul]

def iteratedSymmetricLaw (c : ℕ → ℝ) : ℕ → Measure ℝ
  | 0 => Measure.dirac 0
  | n + 1 => iteratedSymmetricLaw c n ∗ symmetricTwoPointMeasure (c n * (1 / 2))

instance instIsProbabilityMeasureIteratedConvolution (c : ℕ → ℝ) : ∀ n, IsProbabilityMeasure (iteratedSymmetricLaw c n)
  | 0 => by rw [iteratedSymmetricLaw]; infer_instance
  | n + 1 => by have := instIsProbabilityMeasureIteratedConvolution c n; rw [iteratedSymmetricLaw]; infer_instance

variable {c : ℕ → ℝ} (pos : ∀ n, 0 ≤ c n) (hTwiceSuccLe : ∀ n, 2 * c (n + 1) ≤ c n)
include pos hTwiceSuccLe

theorem iteratedLaw_interval_bound (n : ℕ) : HasBoundedFibers (iteratedSymmetricLaw c n) (2 * c n) (2⁻¹ ^ n) := by
  induction n with
  | zero => intro a; rw [pow_zero]; exact prob_le_one
  | succ n ih =>
    rw [pow_succ, ← div_eq_mul_inv]
    exact (ih.conv_symmetricLaw_half (pos n)).mono (hTwiceSuccLe n)

theorem iteratedLaw_interval_bound_of_le {n m : ℕ} (h : n ≤ m) : HasBoundedFibers (iteratedSymmetricLaw c m) (2 * c n) (2⁻¹ ^ n) := by
  induction m, h using Nat.le_induction with
  | base => exact iteratedLaw_interval_bound pos hTwiceSuccLe n
  | succ m _ ih =>
    show HasBoundedFibers (iteratedSymmetricLaw c m ∗ symmetricTwoPointMeasure (c m * (1 / 2))) _ _
    rw [Measure.conv_comm]
    exact ih.conv_probability_left _
end AuxiliaryTheory.PrimeCoordinates.BinaryValuation
