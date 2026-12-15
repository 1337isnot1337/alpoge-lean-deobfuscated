/- Reading edition
Transfers uniform point-height bounds controlled by a growth function into plane-curve
height bounds with a jumped growth bound and deduces the general higher-genus plane-curve
height theorem for arbitrary positive epsilon.
-/

import P.GeometricBounds.P.PlaneCurveHeightReductionInputs
import P.GeometricBounds.T.TwoStepMordellUniformBounds

open NumberField Height Module ArithmeticCore.V.Vojta

namespace ArithmeticCore.MilnorWood2.PlaneCurveHeights
open Genus2

theorem planeCurveHeightBound_mono {δ r r' : ℕ} {ε ε' B B' : ℝ} (h : PlaneCurveHeightBound δ r ε B) (hr : r' ≤ r) (hε : ε ≤ ε')
    (hB : B ≤ B') : PlaneCurveHeightBound δ r' ε' B' := by
  intro F _ _ hF G x hG hs hx
  refine (h F (hF.trans hr) G x hG hs hx).trans ?_
  have p := logHeight_nonneg fun m : G.support => G.coeff m
  have d : 0 ≤ Real.log |(NumberField.discr F : ℝ)| := by
    rw [Real.log_abs]
    exact Real.log_intCast_nonneg _
  gcongr

theorem plane_height_jump_of_point_height (importedPlaneHeightTheorem : PlaneHeightOfPointHeight) {H : ℕ → ℕ} (hH : Good H)
    (h : ∀ s g, 0 < g → g ≤ s → PointHeightAt2 g s (1 / (s + 1)) (H s)) {s δ : ℕ} (three : 3 ≤ δ) (hδ : δ ≤ s) :
    PlaneCurveHeightBound δ s (1 / (s + 1)) (jump2 H s) := by
  obtain ⟨t, ht⟩ : ∃ t, t = 3 * s ^ 2 * (s + 1) := ⟨_, rfl⟩
  have pos : 0 < genus2 δ := Nat.choose_pos (by omega)
  have sq : genus2 δ ≤ s ^ 2 := (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) 2)
  have st : 3 * s ≤ t := by nlinarith [pow_pos (show 0 < s by omega) 2]
  have gt : genus2 δ ≤ t := by nlinarith
  have t1 : (1 : ℝ) ≤ t + 1 := by simp
  refine planeCurveHeightBound_mono (importedPlaneHeightTheorem δ t _ _ three (by positivity) ((div_le_one (by positivity)).2 t1) (h t _ pos gt))
    (by omega) ?_ ?_
  · have a : (3 : ℝ) ≤ δ := by exact_mod_cast three
    have b : (δ : ℝ) ≤ s := by exact_mod_cast hδ
    have c : ((δ : ℝ) - 1) ^ 2 ≤ (s : ℝ) ^ 2 := by nlinarith
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), ht]
    push_cast
    nlinarith
  · have hTLeIter : t ≤ H^[1] s := by
      refine le_trans ?_ (hH.mul_le_next_iterate2 (i := 0) (x := s + 2) (y := 5) le_rfl (by simp; omega))
      calc t = 3 * s ^ 2 * (s + 1) := ht
        _ ≤ (s + 2) ^ 2 * (s + 2) ^ 2 * (s + 2) := by gcongr <;> nlinarith
        _ = (s + 2) ^ 5 := by ring
    have up : ∀ {x i : ℕ}, x ≤ H^[i] t → x ≤ H^[i + 1] s := fun {x i} hx => hx.trans (hH.iterate_mono_step i hTLeIter)
    have a : small (genus2 δ) ≤ H^[7] s := up (bound_le_iterate_six hH gt).2
    have b : (3 * δ) ^ 7 ≤ H^[7] s := hH.up (hH.twice_pow_le (i := 1) (by omega) (by omega)) (by norm_num)
    have c := hH.val_add_le (hH.val_add_le b b) (hH.val_add_le a a)
    have d := hH.val_add_le (hH.up (hH.growth_le_step hTLeIter) (by norm_num : 1 + 1 ≤ 10)) (hH.val_prod_le_add (hH.up hTLeIter (by norm_num)) c)
    have e := (hH.up d (by norm_num : 10 + 1 ≤ 99 ^ 1)).trans (hH.iterate_le_of_le_ninety_nine (by norm_num) s)
    rw [← two_mul, ← two_mul] at e
    rw [max_eq_left (by positivity)]
    exact_mod_cast e

theorem higher_genus_plane_height_of_uniform {H : ℕ → ℕ} (h : ∀ s δ, 3 ≤ δ → δ ≤ s → PlaneCurveHeightBound δ s (1 / (s + 1)) (H s)) :
    HigherGenusPlanePointHeight := by
  intro δ r three ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨_, planeCurveHeightBound_mono (h (δ + r + n) δ three (by omega)) (by omega) (le_trans ?_ hn.le) le_rfl⟩
  gcongr
  omega

end ArithmeticCore.MilnorWood2.PlaneCurveHeights
