/- Reading edition
Studies coordinates on log space indexed by infinite places, proving they are additive,
odd, continuous, sum to zero with multiplicities, shift by unit logarithms, and stay
bounded on the fundamental domain.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.H.HeckeThetaAndTraceDualDefinitions
import P.Analytic.H.HeckeThetaLogCoordinates

namespace Deduction2

namespace HeckeAnalysis

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private theorem logPlaceCoord_of_ne (y : logSpace K) {v : InfinitePlace K} (h : v ≠ w₀) :
    logPlaceCoord y v = 2 * y ⟨v, h⟩ / v.mult := by
  unfold logPlaceCoord
  rw [dif_neg h]

open scoped Classical in
private theorem logPlaceCoord_base (y : logSpace K) :
    logPlaceCoord y w₀ = -(2 / (w₀ : InfinitePlace K).mult) * ∑ w, y w := by
  unfold logPlaceCoord
  exact dif_pos rfl

theorem sum_mult_logPlaceCoord_eq_zero (y : logSpace K) : ∑ v : InfinitePlace K, (v.mult : ℝ) * logPlaceCoord y v = 0 := by
  classical
  rw [Fintype.sum_eq_add_sum_subtype_ne _ w₀, logPlaceCoord_base]
  have hw : ∀ w : {w : InfinitePlace K // w ≠ w₀}, (w.1.mult : ℝ) * logPlaceCoord y w.1 = 2 * y w := by
    intro w
    rw [logPlaceCoord_of_ne y w.2]
    have hm : (w.1.mult : ℝ) ≠ 0 := mult_coe_ne_zero
    field_simp
  rw [Finset.sum_congr rfl (fun w _ => hw w), ← Finset.mul_sum]
  have h0 : ((w₀ : InfinitePlace K).mult : ℝ) ≠ 0 := mult_coe_ne_zero
  field_simp
  ring

theorem logPlaceCoord_add (y y' : logSpace K) (v : InfinitePlace K) :
    logPlaceCoord (y + y') v = logPlaceCoord y v + logPlaceCoord y' v := by
  by_cases h : v = w₀
  · subst h
    simp only [logPlaceCoord_base, Pi.add_apply, Finset.sum_add_distrib]
    ring
  · simp only [logPlaceCoord_of_ne _ h, Pi.add_apply]
    ring

theorem logPlaceCoord_neg (y : logSpace K) (v : InfinitePlace K) : logPlaceCoord (-y) v = -logPlaceCoord y v := by
  by_cases h : v = w₀
  · subst h
    simp only [logPlaceCoord_base, Pi.neg_apply, Finset.sum_neg_distrib]
    ring
  · simp only [logPlaceCoord_of_ne _ h, Pi.neg_apply]
    ring

theorem logPlaceCoord_add_unit (y : logSpace K) (ε : (𝓞 K)ˣ) (v : InfinitePlace K) :
    logPlaceCoord (y + logEmbedding K (Additive.ofMul ε)) v = logPlaceCoord y v + 2 * Real.log (v (ε : K)) := by
  by_cases h : v = w₀
  · subst h
    have hs := sum_logEmbedding_component ε
    have h0 : ((w₀ : InfinitePlace K).mult : ℝ) ≠ 0 := mult_coe_ne_zero
    simp only [logPlaceCoord_base, Pi.add_apply, Finset.sum_add_distrib]
    rw [hs]
    field_simp
    ring
  · have hm : (v.mult : ℝ) ≠ 0 := mult_coe_ne_zero
    simp only [logPlaceCoord_of_ne _ h, Pi.add_apply, logEmbedding_component]
    field_simp

open scoped Classical in
theorem continuous_logPlaceCoord (v : InfinitePlace K) : Continuous fun y : logSpace K ↦ logPlaceCoord y v := by
  by_cases h : v = w₀
  · subst h
    have he : (fun y : logSpace K ↦ logPlaceCoord y w₀) =
        fun y ↦ -(2 / ((w₀ : InfinitePlace K).mult : ℝ)) * ∑ w, y w := funext fun y ↦ logPlaceCoord_base y
    rw [he]
    exact continuous_const.mul (continuous_finsetSum _ fun w _ ↦ continuous_apply w)
  · have he : (fun y : logSpace K ↦ logPlaceCoord y v) = fun y ↦ 2 * y ⟨v, h⟩ / (v.mult : ℝ) :=
      funext fun y ↦ logPlaceCoord_of_ne y h
    rw [he]
    exact (continuous_const.mul (continuous_apply _)).div_const _

theorem logPlaceCoord_bounded_on_domain : ∃ R : ℝ, ∀ y ∈ unitLatticeFundamentalDomain K, ∀ v, |logPlaceCoord y v| ≤ R := by
  classical
  obtain ⟨r, hr⟩ := isBounded_iff_forall_norm_le.1
    (ZSpan.fundamentalDomain_isBounded ((basisUnitLattice K).ofZLatticeBasis ℝ (unitLattice K)))
  refine ⟨2 * (Fintype.card {w : InfinitePlace K // w ≠ w₀} + 1) * |r|, fun y hy v ↦ ?_⟩
  have hy' : ‖y‖ ≤ r := hr y hy
  have hc : ∀ w, |y w| ≤ |r| := fun w ↦
    (Real.norm_eq_abs (y w) ▸ norm_le_pi_norm y w).trans (hy'.trans (le_abs_self r))
  have hr0 : 0 ≤ |r| := abs_nonneg r
  have hcard : (0 : ℝ) ≤ Fintype.card {w : InfinitePlace K // w ≠ w₀} := Nat.cast_nonneg _
  by_cases h : v = w₀
  · subst h
    have hm : (1 : ℝ) ≤ (w₀ : InfinitePlace K).mult := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr mult_ne_zero
    have hpos : (0 : ℝ) < 2 / (w₀ : InfinitePlace K).mult := by positivity
    have h2 : 2 / ((w₀ : InfinitePlace K).mult : ℝ) ≤ 2 := div_le_self (by norm_num) hm
    have hS : |∑ w, y w| ≤ Fintype.card {w : InfinitePlace K // w ≠ w₀} * |r| := by
      calc |∑ w, y w| ≤ ∑ w, |y w| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _w : {w : InfinitePlace K // w ≠ w₀}, |r| := Finset.sum_le_sum fun w _ ↦ hc w
        _ = Fintype.card {w : InfinitePlace K // w ≠ w₀} * |r| := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [logPlaceCoord_base, abs_mul, abs_neg, abs_of_pos hpos]
    have hS0 : 0 ≤ |∑ w, y w| := abs_nonneg _
    nlinarith
  · have hm : (1 : ℝ) ≤ v.mult := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr mult_ne_zero
    rw [logPlaceCoord_of_ne y h, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (by linarith : (0 : ℝ) < v.mult)]
    have h1 : 2 * |y ⟨v, h⟩| / v.mult ≤ 2 * |y ⟨v, h⟩| :=
      div_le_self (by positivity) hm
    have h3 := hc ⟨v, h⟩
    nlinarith

end HeckeAnalysis

end Deduction2
