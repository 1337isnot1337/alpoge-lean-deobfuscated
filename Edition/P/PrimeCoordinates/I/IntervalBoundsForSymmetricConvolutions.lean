/- Reading edition
For nonnegative scales with 2c(n+1) ≤ c(n), the m-fold symmetric convolution gives mass
at most 2⁻ⁿ to every [a, a + 2c(n)) for n ≤ m. Each halving step uses disjoint intervals.
-/

module

public import P.PrimeCoordinates.C.CenteredIndicatorsAndSymmetricLaws

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal Measure
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.ProjectiveTripleExtensions

def HasBoundedIntervalMass (ν : Measure ℝ) (g : ℝ) (m : ℝ≥0∞) : Prop := ∀ a, ν (Ico a (a + g)) ≤ m

theorem HasBoundedIntervalMass.mono {ν : Measure ℝ} {g g' : ℝ} {m : ℝ≥0∞} (h : HasBoundedIntervalMass ν g m) (le : g' ≤ g) : HasBoundedIntervalMass ν g' m :=
  fun a => (measure_mono (Ico_subset_Ico_right (by linarith))).trans (h a)

theorem conv_Ico_eq_lintegral (μ ν : Measure ℝ) [SFinite ν] (a g : ℝ) :
    (μ ∗ ν) (Ico a (a + g)) = ∫⁻ x, ν (Ico (a - x) (a - x + g)) ∂μ := by
  rw [Measure.conv, Measure.map_apply measurable_add measurableSet_Ico,
    Measure.prod_apply (measurable_add measurableSet_Ico)]
  refine lintegral_congr fun x => congrArg ν (Set.ext fun y => ?_)
  simp only [mem_preimage, mem_Ico]
  constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith

theorem HasBoundedIntervalMass.conv_probability_left {ν : Measure ℝ} [SFinite ν] {g : ℝ} {m : ℝ≥0∞} (h : HasBoundedIntervalMass ν g m) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] : HasBoundedIntervalMass (μ ∗ ν) g m := fun a => by
  rw [conv_Ico_eq_lintegral]
  simpa using lintegral_mono (μ := μ) fun x => h (a - x)

theorem HasBoundedIntervalMass.conv_symmetricLaw_half {ν : Measure ℝ} [SFinite ν] {c : ℝ} (hc : 0 ≤ c) {m : ℝ≥0∞} (h : HasBoundedIntervalMass ν (2 * c) m) :
    HasBoundedIntervalMass (ν ∗ symmetricTwoPointMeasure (c * (1 / 2))) c (m / 2) := fun a => by
  have split : ν (Ico (a - c * (1 / 2)) (a - c * (1 / 2) + c)) + ν (Ico (a + c * (1 / 2)) (a + c * (1 / 2) + c)) =
      ν (Ico (a - c * (1 / 2)) (a - c * (1 / 2) + 2 * c)) := by
    rw [show a + c * (1 / 2) = a - c * (1 / 2) + c by ring, ← measure_union Ico_disjoint_Ico_same measurableSet_Ico,
      Ico_union_Ico_eq_Ico (by linarith) (by linarith), add_assoc, two_mul]
  rw [Measure.conv_comm, conv_Ico_eq_lintegral, symmetricTwoPointMeasure, lintegral_smul_measure, lintegral_add_measure, lintegral_dirac,
    lintegral_dirac, sub_neg_eq_add, split, one_div, smul_eq_mul, ← ENNReal.div_eq_inv_mul]
  exact ENNReal.div_le_div_right (h _) 2

def iteratedSymmetricLaw (c : ℕ → ℝ) : ℕ → Measure ℝ
  | 0 => Measure.dirac 0
  | n + 1 => iteratedSymmetricLaw c n ∗ symmetricTwoPointMeasure (c n * (1 / 2))

instance instProbabilityIteratedSymmetricLaw (c : ℕ → ℝ) : ∀ n, IsProbabilityMeasure (iteratedSymmetricLaw c n)
  | 0 => inferInstanceAs (IsProbabilityMeasure (Measure.dirac 0))
  | n + 1 => have := instProbabilityIteratedSymmetricLaw c n; inferInstanceAs (IsProbabilityMeasure (iteratedSymmetricLaw c n ∗ _))

variable {c : ℕ → ℝ} (pos : ∀ n, 0 ≤ c n) (hTwiceSuccLe : ∀ n, 2 * c (n + 1) ≤ c n)
include pos hTwiceSuccLe

theorem iteratedLaw_interval_bound (n : ℕ) : HasBoundedIntervalMass (iteratedSymmetricLaw c n) (2 * c n) (2⁻¹ ^ n) := by
  induction n with
  | zero => exact fun _ => by simpa using prob_le_one
  | succ n ih => exact pow_succ (2⁻¹ : ℝ≥0∞) n ▸ (ih.conv_symmetricLaw_half (pos n)).mono (hTwiceSuccLe n)

theorem iteratedLaw_interval_bound_of_le {n m : ℕ} (h : n ≤ m) : HasBoundedIntervalMass (iteratedSymmetricLaw c m) (2 * c n) (2⁻¹ ^ n) := by
  induction m, h using Nat.le_induction with
  | base => exact iteratedLaw_interval_bound pos hTwiceSuccLe n
  | succ m _ ih => rw [iteratedSymmetricLaw, Measure.conv_comm]; exact ih.conv_probability_left _
end AuxiliaryTheory.PrimeCoordinates.ProjectiveTripleExtensions
