import RationalAbc.LocalEstimate.TwoPointNoise
import Mathlib.MeasureTheory.Group.Convolution

/-!
# Upper bounds on interval masses after symmetric shifts

Convolving with point masses at ±c/2 of equal weight turns the mass
of any half-open interval of width c into half the mass of one of
width 2c. Assume cₙ ≥ 0 and 2cₙ₊₁ ≤ cₙ at every stage. After n
steps every half-open interval of width 2cₙ has mass at most 2⁻ⁿ.
Further independent shifts preserve each bound by averaging.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open MeasureTheory Set
open scoped NNReal ENNReal Measure
noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.AtomRemoval

-- Project 11 · P.M96492 · lines 12–28
def IntervalBound (ν : Measure ℝ) (g : ℝ) (m : ℝ≥0∞) : Prop := ∀ a, ν (Ico a (a + g)) ≤ m

theorem IntervalBound.mono {ν : Measure ℝ} {g g' : ℝ} {m : ℝ≥0∞} (h : IntervalBound ν g m) (le : g' ≤ g) : IntervalBound ν g' m :=
  fun a => (measure_mono (Ico_subset_Ico_right (by linarith))).trans (h a)

theorem conv_Ico (μ ν : Measure ℝ) [SFinite ν] (a g : ℝ) :
    (μ ∗ ν) (Ico a (a + g)) = ∫⁻ x, ν (Ico (a - x) (a - x + g)) ∂μ := by
  rw [Measure.conv, Measure.map_apply measurable_add measurableSet_Ico,
    Measure.prod_apply (measurable_add measurableSet_Ico)]
  refine lintegral_congr fun x => congrArg ν (Set.ext fun y => ?_)
  simp only [mem_preimage, mem_Ico]
  constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith

theorem IntervalBound.conv_left {ν : Measure ℝ} [SFinite ν] {g : ℝ} {m : ℝ≥0∞} (h : IntervalBound ν g m) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] : IntervalBound (μ ∗ ν) g m := fun a => by
  rw [conv_Ico]
  simpa using lintegral_mono (μ := μ) fun x => h (a - x)

-- Project 11 · P.M96492 · lines 30–38
theorem IntervalBound.halve {ν : Measure ℝ} [SFinite ν] {c : ℝ} (hc : 0 ≤ c) {m : ℝ≥0∞} (h : IntervalBound ν (2 * c) m) :
    IntervalBound (ν ∗ twoPoint (c * (1 / 2))) c (m / 2) := fun a => by
  have split : ν (Ico (a - c * (1 / 2)) (a - c * (1 / 2) + c)) + ν (Ico (a + c * (1 / 2)) (a + c * (1 / 2) + c)) =
      ν (Ico (a - c * (1 / 2)) (a - c * (1 / 2) + 2 * c)) := by
    rw [show a + c * (1 / 2) = a - c * (1 / 2) + c by ring, ← measure_union Ico_disjoint_Ico_same measurableSet_Ico,
      Ico_union_Ico_eq_Ico (by linarith) (by linarith), add_assoc, two_mul]
  rw [Measure.conv_comm, conv_Ico, twoPoint, lintegral_smul_measure, lintegral_add_measure, lintegral_dirac,
    lintegral_dirac, sub_neg_eq_add, split, one_div, smul_eq_mul, ← ENNReal.div_eq_inv_mul]
  exact ENNReal.div_le_div_right (h _) 2

-- Project 11 · P.M96492 · lines 40–59
def noise (c : ℕ → ℝ) : ℕ → Measure ℝ
  | 0 => Measure.dirac 0
  | n + 1 => noise c n ∗ twoPoint (c n * (1 / 2))

instance noise_probability (c : ℕ → ℝ) : ∀ n, IsProbabilityMeasure (noise c n)
  | 0 => inferInstanceAs (IsProbabilityMeasure (Measure.dirac 0))
  | n + 1 => have := noise_probability c n; inferInstanceAs (IsProbabilityMeasure (noise c n ∗ _))

variable {c : ℕ → ℝ} (pos : ∀ n, 0 ≤ c n) (decay : ∀ n, 2 * c (n + 1) ≤ c n)
include pos decay

theorem noise_bound (n : ℕ) : IntervalBound (noise c n) (2 * c n) (2⁻¹ ^ n) := by
  induction n with
  | zero => exact fun _ => by simpa using prob_le_one
  | succ n ih => exact pow_succ (2⁻¹ : ℝ≥0∞) n ▸ (ih.halve (pos n)).mono (decay n)

theorem noise_bound_of_le {n m : ℕ} (h : n ≤ m) : IntervalBound (noise c m) (2 * c n) (2⁻¹ ^ n) := by
  induction m, h using Nat.le_induction with
  | base => exact noise_bound pos decay n
  | succ m _ ih => rw [noise, Measure.conv_comm]; exact ih.conv_left _

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.AtomRemoval
