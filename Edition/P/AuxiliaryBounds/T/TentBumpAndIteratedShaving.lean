/- Reading edition
Studies a tent-shaped bump near one and an iterated shaving step max(f − μ⁺/k, f/2),
proving nonnegativity, support, size, Lipschitz and measurability bounds, and that the
iterated bump is a radial mollifier.
-/

module
public import P.AuxiliaryBounds.I.IteratedShavingExponentBounds
public import P.ZeroEstimates.L.LogarithmicWindowMollifier

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates

def tentBumpNN (η : ℝ) : ℝ → ℝ≥0 := fun x => (tentBump η x).toNNReal

namespace TentBump

theorem tentBump_nonneg {η : ℝ} (hη : 0 < η) (x : ℝ) : 0 ≤ tentBump η x := by
  unfold tentBump
  exact div_nonneg (le_max_left _ _) hη.le

theorem tentBump_le_half {η : ℝ} (hη : 0 < η) (x : ℝ) : tentBump η x ≤ 1 / 2 := by
  unfold tentBump
  rw [div_le_iff₀ hη]
  have h1 : min (1 + η / 2 - x) (2 * x - 2 + η / 2) ≤ η / 2 := by
    rcases le_total x 1 with h | h
    · exact (min_le_right _ _).trans (by linarith)
    · exact (min_le_left _ _).trans (by linarith)
  have h2 : max 0 (min (1 + η / 2 - x) (2 * x - 2 + η / 2)) ≤ η / 2 := max_le (by linarith) h1
  linarith

theorem tentBump_pos_mem_Ioo {η x : ℝ} (hη : 0 < η) (h : 0 < tentBump η x) :
    x ∈ Set.Ioo (1 - η / 4) (1 + η / 2) := by
  unfold tentBump at h
  have hm : 0 < min (1 + η / 2 - x) (2 * x - 2 + η / 2) := by
    by_contra hc
    push_neg at hc
    rw [max_eq_left hc, zero_div] at h
    exact lt_irrefl _ h
  have ha := lt_of_lt_of_le hm (min_le_left _ _)
  have hb := lt_of_lt_of_le hm (min_le_right _ _)
  constructor <;> linarith

theorem quarter_le_tentBump {η x : ℝ} (hη : 0 < η) (hx : x ∈ Set.Icc (1 - η / 8) (1 + η / 8)) :
    1 / 4 ≤ tentBump η x := by
  obtain ⟨h1, h2⟩ := hx
  unfold tentBump
  rw [le_div_iff₀ hη]
  have h3 : η / 4 ≤ min (1 + η / 2 - x) (2 * x - 2 + η / 2) := le_min (by linarith) (by linarith)
  have h4 := h3.trans (le_max_right 0 _)
  linarith

theorem tentBump_lipschitz {η : ℝ} (hη : 0 < η) (x y : ℝ) : |tentBump η x - tentBump η y| ≤ 2 / η * |x - y| := by
  unfold tentBump
  rw [← sub_div, abs_div, abs_of_pos hη, div_le_iff₀ hη]
  have h1 := abs_max_sub_max_le_max (0 : ℝ) (min (1 + η / 2 - x) (2 * x - 2 + η / 2)) 0
    (min (1 + η / 2 - y) (2 * y - 2 + η / 2))
  have h2 := abs_min_sub_min_le_max (1 + η / 2 - x) (2 * x - 2 + η / 2) (1 + η / 2 - y) (2 * y - 2 + η / 2)
  have e1 : |1 + η / 2 - x - (1 + η / 2 - y)| = |x - y| := by
    rw [show 1 + η / 2 - x - (1 + η / 2 - y) = -(x - y) by ring, abs_neg]
  have e2 : |2 * x - 2 + η / 2 - (2 * y - 2 + η / 2)| = 2 * |x - y| := by
    rw [show 2 * x - 2 + η / 2 - (2 * y - 2 + η / 2) = 2 * (x - y) by ring, abs_mul, abs_two]
  rw [sub_self, abs_zero] at h1
  rw [e1, e2] at h2
  have h3 : max |x - y| (2 * |x - y|) = 2 * |x - y| := max_eq_right (by linarith [abs_nonneg (x - y)])
  rw [h3] at h2
  have h4 : max 0 |min (1 + η / 2 - x) (2 * x - 2 + η / 2) - min (1 + η / 2 - y) (2 * y - 2 + η / 2)| ≤
      2 * |x - y| := max_le (by positivity) h2
  have h5 : 2 / η * |x - y| * η = 2 * |x - y| := by field_simp
  linarith [h1.trans h4]

theorem shaveStep_coe (k : ℕ) (f : ℝ → ℝ≥0) (μ : ℝ) :
    (reduceProfile k f μ : ℝ) = max ((f μ : ℝ) - max μ 0 / k) ((f μ : ℝ) / 2) := by
  unfold reduceProfile
  simp only [NNReal.coe_max, NNReal.coe_sub_def, NNReal.coe_div, Real.coe_toNNReal', NNReal.coe_natCast,
    NNReal.coe_ofNat]
  have h0 : (0 : ℝ) ≤ (f μ : ℝ) / 2 := by positivity
  rcases le_total ((f μ : ℝ) - max μ 0 / k) 0 with h | h
  · rw [max_eq_right h, max_eq_right h0, max_eq_right (h.trans h0)]
  · rw [max_eq_left h]

theorem shaveStep_le2 (k : ℕ) (f : ℝ → ℝ≥0) (μ : ℝ) : (reduceProfile k f μ : ℝ) ≤ f μ := by
  rw [shaveStep_coe]
  have h1 : 0 ≤ max μ 0 / k := div_nonneg (le_max_right _ _) (Nat.cast_nonneg _)
  have h2 : (0 : ℝ) ≤ f μ := NNReal.coe_nonneg _
  exact max_le (by linarith) (by linarith)

theorem sub_le_shaveStep (k : ℕ) (f : ℝ → ℝ≥0) (μ : ℝ) : (f μ : ℝ) - max μ 0 / k ≤ reduceProfile k f μ := by
  rw [shaveStep_coe]
  exact le_max_left _ _

theorem shaveStep_lipschitz (k : ℕ) {f : ℝ → ℝ≥0} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x y, |(f x : ℝ) - f y| ≤ C * |x - y|) (x y : ℝ) :
    |(reduceProfile k f x : ℝ) - reduceProfile k f y| ≤ (C + 1 / k) * |x - y| := by
  rw [shaveStep_coe, shaveStep_coe]
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
  · have hk : |max x 0 / k - max y 0 / k| ≤ 1 / k * |x - y| := by
      rw [← sub_div, abs_div, Nat.abs_cast, one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right (abs_max_sub_max_le_abs x y 0) (Nat.cast_nonneg k)
    calc |(f x : ℝ) - max x 0 / k - ((f y : ℝ) - max y 0 / k)|
        = |((f x : ℝ) - f y) - (max x 0 / k - max y 0 / k)| := by congr 1; ring
      _ ≤ |(f x : ℝ) - f y| + |max x 0 / k - max y 0 / k| := abs_sub _ _
      _ ≤ C * |x - y| + 1 / k * |x - y| := add_le_add (hf x y) hk
      _ = (C + 1 / k) * |x - y| := by ring
  · rw [← sub_div, abs_div, abs_two]
    have h1 := hf x y
    have h2 : (0 : ℝ) ≤ 1 / k := div_nonneg zero_le_one (Nat.cast_nonneg k)
    have h3 := abs_nonneg (x - y)
    nlinarith

theorem measurable_shaveStep (k : ℕ) {f : ℝ → ℝ≥0} (hf : Measurable f) : Measurable (reduceProfile k f) := by
  unfold reduceProfile
  fun_prop

theorem measurable_iterate_shaveStep (k n : ℕ) {f : ℝ → ℝ≥0} (hf : Measurable f) :
    Measurable ((reduceProfile k)^[n] f) := by
  induction n with
  | zero => simpa using hf
  | succ n ih => rw [Function.iterate_succ_apply']; exact measurable_shaveStep k ih

theorem iterate_shaveStep_le (k n : ℕ) (f : ℝ → ℝ≥0) (μ : ℝ) : ((reduceProfile k)^[n] f μ : ℝ) ≤ f μ := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply']; exact (shaveStep_le2 k _ μ).trans ih

theorem sub_mul_le_iterate_shaveStep (k n : ℕ) (f : ℝ → ℝ≥0) (μ : ℝ) :
    (f μ : ℝ) - n * (max μ 0 / k) ≤ (reduceProfile k)^[n] f μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have h1 := sub_le_shaveStep k ((reduceProfile k)^[n] f) μ
    have h2 : (((n + 1 : ℕ) : ℝ)) * (max μ 0 / k) = n * (max μ 0 / k) + max μ 0 / k := by push_cast; ring
    rw [h2]
    linarith

theorem iterate_shaveStep_lipschitz (k n : ℕ) {f : ℝ → ℝ≥0} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x y, |(f x : ℝ) - f y| ≤ C * |x - y|) :
    ∀ x y : ℝ, |((reduceProfile k)^[n] f x : ℝ) - (reduceProfile k)^[n] f y| ≤ (C + n * (1 / k)) * |x - y| := by
  induction n with
  | zero => intro x y; simpa using hf x y
  | succ n ih =>
    intro x y
    rw [Function.iterate_succ_apply']
    have hC' : 0 ≤ C + n * (1 / k) := by positivity
    have h1 := shaveStep_lipschitz k hC' ih x y
    have h2 : C + ((n + 1 : ℕ) : ℝ) * (1 / k) = C + n * (1 / k) + 1 / k := by push_cast; ring
    rw [h2]
    exact h1

theorem tentBumpNN_coe {η : ℝ} (hη : 0 < η) (x : ℝ) : (tentBumpNN η x : ℝ) = tentBump η x :=
  Real.coe_toNNReal _ (tentBump_nonneg hη x)

end TentBump

open TentBump

theorem measurable_tentBumpNN (η : ℝ) : Measurable (tentBumpNN η) := by
  have h : Continuous fun x : ℝ => tentBump η x := by
    unfold tentBump
    fun_prop
  exact h.measurable.real_toNNReal


theorem tentBumpNN_le_one {η : ℝ} (hη : 0 < η) (x : ℝ) : tentBumpNN η x ≤ 1 := by
  have h : (tentBumpNN η x : ℝ) ≤ 1 := by rw [tentBumpNN_coe hη]; linarith [tentBump_le_half hη x]
  exact_mod_cast h

theorem tentBumpNN_le_self {η : ℝ} (hη : 0 < η) (eta_le_one_div_fifty : η ≤ 1 / 5) (x : ℝ) (hx : 0 ≤ x) :
    (tentBumpNN η x : ℝ) ≤ x := by
  rw [tentBumpNN_coe hη]
  rcases le_or_gt (1 / 2) x with h | h
  · exact (tentBump_le_half hη x).trans h
  · have h0 : tentBump η x = 0 := by
      unfold tentBump
      have h1 : min (1 + η / 2 - x) (2 * x - 2 + η / 2) ≤ 0 := (min_le_right _ _).trans (by linarith)
      rw [max_eq_left h1, zero_div]
    rw [h0]
    exact hx

theorem tentBumpNN_support_subset {η l : ℝ} (hη : 0 < η) (eta_le_one_div_fifty : η ≤ 1 / 5) (hl : 2 ≤ l) (x : ℝ)
    (hx : tentBumpNN η x ≠ 0) : x ∈ Set.Icc (1 / l) 2 := by
  have hpos : 0 < tentBump η x := by
    by_contra hle
    push_neg at hle
    exact hx (Real.toNNReal_eq_zero.mpr hle)
  obtain ⟨h1, h2⟩ := tentBump_pos_mem_Ioo hη hpos
  have hx1 : 1 / 2 ≤ x := by linarith
  constructor
  · rw [div_le_iff₀ (by linarith)]
    calc (1 : ℝ) = 1 / 2 * 2 := by norm_num
      _ ≤ x * l := mul_le_mul hx1 hl (by norm_num) (by linarith)
  · linarith

theorem measurable_iteratedBump (η L : ℝ) : Measurable (iteratedShave L (tentBumpNN η)) :=
  measurable_iterate_shaveStep _ _ (measurable_tentBumpNN η)

theorem iteratedBump_isRadialMollifier {η L : ℝ} (hη : 0 < η) (eta_le_one_div_fifty : η ≤ 1 / 5) (hL : 1 ≤ L) :
    IsLocalizedCutoff η fun x => (iteratedShave L (tentBumpNN η) x : ℝ) := by
  have hlen : 0 < iterationCount L := by
    unfold iterationCount
    exact Nat.ceil_pos.mpr (by linarith)
  have hProdEq : (iterationCount L : ℝ) * (1 / (shaveRate L : ℝ)) = 1 / 20 := by
    unfold shaveRate
    have h : (iterationCount L : ℝ) ≠ 0 := by exact_mod_cast hlen.ne'
    push_cast
    field_simp
  have hle : ∀ x, (iteratedShave L (tentBumpNN η) x : ℝ) ≤ tentBump η x := fun x => by
    have h := iterate_shaveStep_le (shaveRate L) (iterationCount L) (tentBumpNN η) x
    rw [tentBumpNN_coe hη] at h
    exact h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    apply tentBump_pos_mem_Ioo hη
    rcases (tentBump_nonneg hη x).lt_or_eq with h | h
    · exact h
    · exfalso
      apply hx
      exact le_antisymm ((hle x).trans h.symm.le) (NNReal.coe_nonneg _)
  · intro x
    exact NNReal.coe_nonneg _
  · intro x
    exact (hle x).trans (tentBump_le_half hη x)
  · intro x y
    have h := iterate_shaveStep_lipschitz (shaveRate L) (iterationCount L) (f := tentBumpNN η) (C := 2 / η)
      (by positivity) (fun x y => by rw [tentBumpNN_coe hη, tentBumpNN_coe hη]; exact tentBump_lipschitz hη x y) x y
    rw [hProdEq] at h
    show |(iteratedShave L (tentBumpNN η) x : ℝ) - iteratedShave L (tentBumpNN η) y| ≤ (2 / η + 1) * |x - y|
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
  · intro x hx
    have h := sub_mul_le_iterate_shaveStep (shaveRate L) (iterationCount L) (tentBumpNN η) x
    rw [tentBumpNN_coe hη] at h
    have hq := quarter_le_tentBump hη hx
    obtain ⟨hx1, hx2⟩ := hx
    have hm : max x 0 = x := max_eq_left (by linarith)
    have he : (iterationCount L : ℝ) * (max x 0 / shaveRate L) = x / 20 := by
      rw [hm, show (iterationCount L : ℝ) * (x / shaveRate L) = x * ((iterationCount L : ℝ) * (1 / shaveRate L)) by ring,
        hProdEq]
      ring
    rw [he] at h
    show 1 / 8 ≤ (iteratedShave L (tentBumpNN η) x : ℝ)
    have h' : tentBump η x - x / 20 ≤ (iteratedShave L (tentBumpNN η) x : ℝ) := h
    linarith

end ZeroEstimates
