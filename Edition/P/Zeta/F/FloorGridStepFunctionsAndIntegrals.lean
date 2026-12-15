/- Reading edition
Establishes shift, jump-localization, measurability, and interval-integral bounds for
functions constant on uniform floor cells, including cell-indicator measure estimates and
boundary index characterizations for the interval [L, 2L].
-/

module

public import P.Zeta.C.ChebotarevStylePrimeSums
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section

noncomputable section

open scoped BigOperators

namespace ZetaTheory.CellStep


theorem floor_int_mul_div_self {η' : ℝ} (hη : 0 < η') (k : ℤ) : ⌊(k : ℝ) * η' / η'⌋ = k := by
  rw [mul_div_cancel_right₀ _ hη.ne', Int.floor_intCast]

theorem floor_mul_floor_div_self {η' : ℝ} (hη : 0 < η') (u : ℝ) : ⌊η' * ⌊u / η'⌋ / η'⌋ = ⌊u / η'⌋ := by
  rw [mul_div_cancel_left₀ _ hη.ne', Int.floor_intCast]

theorem floor_div_mul_bounds {η' : ℝ} (hη : 0 < η') (u : ℝ) :
    (⌊u / η'⌋ : ℝ) * η' ≤ u ∧ u < ((⌊u / η'⌋ : ℝ) + 1) * η' := by
  constructor
  · have h := mul_le_mul_of_nonneg_right (Int.floor_le (u / η')) hη.le
    rwa [div_mul_cancel₀ u hη.ne'] at h
  · have h := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (u / η')) hη
    rwa [div_mul_cancel₀ u hη.ne'] at h

theorem cell_const_eq_left_or_right {η' : ℝ} (hη : 0 < η') {f : ℝ → ℝ} (hst : IsStepConstant η' f) {a u : ℝ}
    (h1 : a ≤ u) (h2 : u < a + η') : f u = f a ∨ f u = f (a + η') := by
  have he : ⌊(a + η') / η'⌋ = ⌊a / η'⌋ + 1 := by
    rw [add_div, div_self hη.ne', Int.floor_add_one]
  have lo : ⌊a / η'⌋ ≤ ⌊u / η'⌋ := Int.floor_mono (div_le_div_of_nonneg_right h1 hη.le)
  have hi : ⌊u / η'⌋ ≤ ⌊(a + η') / η'⌋ := Int.floor_mono (div_le_div_of_nonneg_right h2.le hη.le)
  rw [he] at hi
  rw [hst u, hst a, hst (a + η'), he]
  rcases (by omega : ⌊u / η'⌋ = ⌊a / η'⌋ ∨ ⌊u / η'⌋ = ⌊a / η'⌋ + 1) with h | h
  · left; rw [h]
  · right; rw [h]

theorem floor_mul_sub_div_eq_add {η' : ℝ} (hη : 0 < η') (L : ℝ) (k : ℤ) :
    ⌊((k : ℝ) * η' - L) / η'⌋ = k + ⌊-L / η'⌋ := by
  rw [sub_div, mul_div_cancel_right₀ _ hη.ne', sub_eq_add_neg, ← neg_div, Int.floor_intCast_add]

theorem cell_const_mul_sub_eq {η' : ℝ} (hη : 0 < η') {f : ℝ → ℝ} (hst : IsStepConstant η' f) (L : ℝ) (k : ℤ) :
    f ((k : ℝ) * η' - L) = f (((k + ⌊-L / η'⌋ : ℤ) : ℝ) * η') := by
  rw [hst ((k : ℝ) * η' - L), floor_mul_sub_div_eq_add hη L k, mul_comm]

theorem cell_const_succ_mul_sub_eq {η' : ℝ} (hη : 0 < η') {f : ℝ → ℝ} (hst : IsStepConstant η' f) (L : ℝ) (k : ℤ) :
    f (((k : ℝ) + 1) * η' - L) = f ((((k + ⌊-L / η'⌋ : ℤ) : ℝ) + 1) * η') := by
  have h := cell_const_mul_sub_eq hη hst L (k + 1)
  push_cast at h ⊢
  rw [h]
  congr 1
  ring

theorem cell_const_jump_of_shifted_jump {η' : ℝ} (hη : 0 < η') {f : ℝ → ℝ} (hst : IsStepConstant η' f) (L : ℝ) (k : ℤ)
    (h : f ((k : ℝ) * η' - L) ≠ f (((k : ℝ) + 1) * η' - L)) :
    f (((k + ⌊-L / η'⌋ : ℤ) : ℝ) * η') ≠ f ((((k + ⌊-L / η'⌋ : ℤ) : ℝ) + 1) * η') := by
  rwa [← cell_const_mul_sub_eq hη hst L k, ← cell_const_succ_mul_sub_eq hη hst L k]

theorem measurable_of_cell_const {η' : ℝ} {f : ℝ → ℝ} (hf : IsStepConstant η' f) : Measurable f := by
  have h : f = (fun k : ℤ => f (η' * k)) ∘ (fun u => ⌊u / η'⌋) := funext hf
  rw [h]
  exact (measurable_of_countable _).comp (Int.measurable_floor.comp (measurable_id.div_const η'))

theorem intervalIntegrable_of_abs_le {f : ℝ → ℝ} (hf : Measurable f) (M : ℝ) (hM : ∀ u, |f u| ≤ M) (a b : ℝ) :
    IntervalIntegrable f MeasureTheory.volume a b := by
  refine (intervalIntegrable_const (c := M)).mono_fun hf.aestronglyMeasurable
    (MeasureTheory.ae_of_all _ fun u => ?_)
  simp only [Real.norm_eq_abs]
  exact (hM u).trans (le_abs_self M)

theorem integral_floor_eq_indicator_le {η' : ℝ} (hη : 0 < η') {a b : ℝ} (hab : a ≤ b) (k : ℤ) :
    ∫ u in a..b, (if ⌊u / η'⌋ = k then (1 : ℝ) else 0) ≤ η' := by
  have he : (fun u : ℝ => if ⌊u / η'⌋ = k then (1 : ℝ) else 0) =
      (Set.Ico ((k : ℝ) * η') (((k : ℝ) + 1) * η')).indicator 1 := by
    funext u
    simp only [Set.indicator, Set.mem_Ico, Pi.one_apply]
    congr 1
    rw [Int.floor_eq_iff, le_div_iff₀ hη, div_lt_iff₀ hη]
  rw [he, intervalIntegral.integral_of_le hab, MeasureTheory.setIntegral_indicator measurableSet_Ico]
  simp only [Pi.one_apply, MeasureTheory.setIntegral_const, smul_eq_mul, mul_one]
  calc MeasureTheory.volume.real (Set.Ioc a b ∩ Set.Ico ((k : ℝ) * η') (((k : ℝ) + 1) * η'))
      ≤ MeasureTheory.volume.real (Set.Ico ((k : ℝ) * η') (((k : ℝ) + 1) * η')) :=
        MeasureTheory.measureReal_mono Set.inter_subset_right
          (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
    _ = η' := by rw [Real.volume_real_Ico_of_le (by nlinarith)]; ring

open Classical in
theorem jump_index_mem_filter_Ico {G : Type*} {η' l : ℝ} {F : G → ℝ → ℝ} (hη : 0 < η')
    (hFs : ∀ τ u, u < 0 ∨ l ≤ u → F τ u = 0) (τ : G) {j : ℤ}
    (hj : F τ (j * η') ≠ F τ ((j + 1) * η')) :
    j ∈ (Finset.Ico (-1 : ℤ) (⌈l / η'⌉ + 1)).filter
      (fun k : ℤ => F τ (k * η') ≠ F τ ((k + 1) * η')) := by
  rw [Finset.mem_filter, Finset.mem_Ico]
  refine ⟨⟨?_, ?_⟩, hj⟩
  · by_contra hc
    have hc' : (j : ℝ) + 1 ≤ -1 := by exact_mod_cast (by omega : j + 1 ≤ -1)
    have h1 : (j : ℝ) * η' < 0 := by nlinarith
    have h2 : ((j : ℝ) + 1) * η' < 0 := by nlinarith
    exact hj (by rw [hFs τ _ (Or.inl h1), hFs τ _ (Or.inl h2)])
  · by_contra hc
    have hc' : (⌈l / η'⌉ : ℝ) + 1 ≤ j := by exact_mod_cast (by omega : ⌈l / η'⌉ + 1 ≤ j)
    have hl' : l / η' ≤ (j : ℝ) := by linarith [Int.le_ceil (l / η')]
    have h1 : l ≤ (j : ℝ) * η' := (div_le_iff₀ hη).1 hl'
    have h2 : l ≤ ((j : ℝ) + 1) * η' := by nlinarith
    exact hj (by rw [hFs τ _ (Or.inr h1), hFs τ _ (Or.inr h2)])

theorem integral_shift_eq_integral_zero {η' l L M : ℝ} {f : ℝ → ℝ} (hst : IsStepConstant η' f) (hM : ∀ u, |f u| ≤ M)
    (hz : ∀ u, l ≤ u → f u = 0) (hLLe : l ≤ L) :
    ∫ u in L..2 * L, f (u - L) = ∫ u in (0 : ℝ)..l, f u := by
  have hFIntervalIntegrable : ∀ a b, IntervalIntegrable f MeasureTheory.volume a b :=
    intervalIntegrable_of_abs_le (measurable_of_cell_const hst) M hM
  have h0 : ∫ u in l..L, f u = 0 := by
    have : Set.EqOn f (fun _ => (0 : ℝ)) (Set.uIcc l L) := by
      intro u hu
      rw [Set.uIcc_of_le hLLe] at hu
      exact hz u hu.1
    rw [intervalIntegral.integral_congr this]
    simp
  rw [intervalIntegral.integral_comp_sub_right f L, sub_self, show 2 * L - L = L by ring,
    ← intervalIntegral.integral_add_adjacent_intervals (hFIntervalIntegrable 0 l) (hFIntervalIntegrable l L), h0, add_zero]

theorem integral_floor_mem_indicator_le {η' a b : ℝ} (hη : 0 < η') (hab : a ≤ b) (B : Finset ℤ) :
    ∫ u in a..b, (if ⌊u / η'⌋ ∈ B then (1 : ℝ) else 0) ≤ η' * B.card := by
  have hCellIntervalIntegrable : ∀ k : ℤ, IntervalIntegrable (fun u => if ⌊u / η'⌋ = k then (1 : ℝ) else 0)
      MeasureTheory.volume a b := fun k =>
    intervalIntegrable_of_abs_le (measurable_of_cell_const (η' := η') (f := fun u => if ⌊u / η'⌋ = k then (1 : ℝ) else 0)
      (fun u => by simp only [floor_mul_floor_div_self hη])) 1 (fun u => by split_ifs <;> norm_num) _ _
  have hIndicatorEq : ∀ u : ℝ, (if ⌊u / η'⌋ ∈ B then (1 : ℝ) else 0) =
      ∑ k ∈ B, (if ⌊u / η'⌋ = k then (1 : ℝ) else 0) := fun u => by
    rw [Finset.sum_ite_eq]
  rw [intervalIntegral.integral_congr (fun u _ => hIndicatorEq u),
    intervalIntegral.integral_finsetSum (fun k _ => hCellIntervalIntegrable k)]
  calc ∑ k ∈ B, ∫ u in a..b, (if ⌊u / η'⌋ = k then (1 : ℝ) else 0) ≤ ∑ _k ∈ B, η' :=
        Finset.sum_le_sum (fun k _ => integral_floor_eq_indicator_le hη hab k)
    _ = η' * B.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem card_insert_insert_image_sub_le (x y s : ℤ) (points4 : Finset ℤ) :
    (insert x (insert y (points4.image (· - s)))).card ≤ points4.card + 2 := by
  have := Finset.card_insert_le x (insert y (points4.image (· - s)))
  have := Finset.card_insert_le y (points4.image (· - s))
  have := Finset.card_image_le (s := points4) (f := (· - s))
  omega

theorem cell_subset_Icc_of_floor_bounds {η' L : ℝ} (hη : 0 < η') {k : ℤ} (lo : ⌊L / η'⌋ + 1 ≤ k)
    (hi : k + 1 ≤ ⌊2 * L / η'⌋) : L ≤ (k : ℝ) * η' ∧ ((k : ℝ) + 1) * η' ≤ 2 * L := by
  constructor
  · have h' : (⌊L / η'⌋ : ℝ) + 1 ≤ k := by exact_mod_cast lo
    have : L / η' ≤ k := by linarith [Int.lt_floor_add_one (L / η')]
    exact (div_le_iff₀ hη).1 this
  · have h' : (k : ℝ) + 1 ≤ ⌊2 * L / η'⌋ := by exact_mod_cast hi
    exact (le_div_iff₀ hη).1 (by linarith [Int.floor_le (2 * L / η')])

theorem floor_two_mul_div_eq_succ {η' L : ℝ} (hη : 0 < η') {k : ℤ}
    (h1 : L ≤ (k : ℝ) * η' ∧ ((k : ℝ) + 1) * η' ≤ 2 * L)
    (h2 : ¬(L ≤ ((k : ℝ) + 1) * η' ∧ ((k : ℝ) + 1 + 1) * η' ≤ 2 * L)) : ⌊2 * L / η'⌋ = k + 1 := by
  rw [Int.floor_eq_iff]
  push_cast
  constructor
  · rw [le_div_iff₀ hη]; exact h1.2
  · rw [div_lt_iff₀ hη]
    by_contra hc
    push_neg at hc
    exact h2 ⟨by linarith [h1.1], hc⟩

theorem ceil_div_eq_succ_of_cell_enter {η' L : ℝ} (hη : 0 < η') {k : ℤ}
    (h1 : ¬(L ≤ (k : ℝ) * η' ∧ ((k : ℝ) + 1) * η' ≤ 2 * L))
    (h2 : L ≤ ((k : ℝ) + 1) * η' ∧ ((k : ℝ) + 1 + 1) * η' ≤ 2 * L) : ⌈L / η'⌉ = k + 1 := by
  rw [Int.ceil_eq_iff]
  push_cast
  constructor
  · rw [lt_div_iff₀ hη]
    by_contra hc
    push_neg at hc
    exact h1 ⟨by linarith, by linarith [h2.2]⟩
  · rw [div_le_iff₀ hη]; exact h2.1

end ZetaTheory.CellStep
