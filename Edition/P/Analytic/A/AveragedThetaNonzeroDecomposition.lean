/- Reading edition
Rewrites the averaged theta series over a fractional ideal, minus its zero-vector
contribution, as a sum over nonzero elements of integrals over the unit lattice
fundamental domain.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.H.HeckeThetaAndTraceDualDefinitions
import P.Analytic.H.HeckeThetaLogCoordinates
import P.Analytic.H.HeckeThetaTermDefinitions
import P.Analytic.U.UnitInvariantThetaSeries
import P.Analytic.T.ThetaTermDecayEstimates
import P.Analytic.L.LogarithmicPlaceCoordinates

namespace Deduction2

namespace HeckeAnalysis

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private lemma countable_numberField2 : Countable K :=
  (Module.finBasis ℚ K).equivFun.injective.countable

omit [NumberField K] in
open scoped Classical in
private lemma tsum_ite_zero_eq_tsum_nonzero {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    (T : Set K) (f : K → α) :
    ∑' a : T, (if (a : K) = 0 then 0 else f a) = ∑' b : {b : K // b ∈ T ∧ b ≠ 0}, f b := by
  rw [← (Equiv.subtypeSubtypeEquivSubtypeInter (fun x : K ↦ x ∈ T) (fun x : K ↦ x ≠ 0)).tsum_eq
    (fun b ↦ f b)]
  have h1 : ∀ a : T, (if (a : K) = 0 then 0 else f a) =
      ({a : T | (a : K) ≠ 0}).indicator (fun a : T ↦ f a) a := by
    intro a
    by_cases h : (a : K) = 0 <;> simp [Set.indicator_apply, h]
  simp_rw [h1]
  exact (tsum_subtype _ _).symm

omit [NumberField K] in
open scoped Classical in
private lemma tsum_eq_zero_term_add_nonzero {α : Type*} [AddCommMonoid α] [TopologicalSpace α] [T2Space α]
    [ContinuousAdd α] (T : Set K) (h0 : (0 : K) ∈ T) (f : K → α)
    (hs : Summable (Function.update (fun a : T ↦ f a) ⟨0, h0⟩ 0)) :
    ∑' a : T, f a = f 0 + ∑' b : {b : K // b ∈ T ∧ b ≠ 0}, f b := by
  refine (Summable.tsum_eq_add_tsum_ite' (⟨0, h0⟩ : T) hs).trans ?_
  refine congrArg (f 0 + ·) ((tsum_congr fun a ↦ ?_).trans (tsum_ite_zero_eq_tsum_nonzero T f))
  rcases a with ⟨a, ha⟩
  by_cases h : a = 0
  · subst h
    simp
  · simp [h]

open scoped Classical in
private lemma fundamentalDomain_volume_lt_top : volume (unitLatticeFundamentalDomain K) < ⊤ := by
  exact Bornology.IsBounded.measure_lt_top (ZSpan.fundamentalDomain_isBounded _)

open scoped Classical in
private lemma zero_term_theta_integrand (w : K → ℂ) (A : Finset {v : InfinitePlace K // v.IsReal})
    (y : logSpace K) (Y : InfinitePlace K → ℝ) :
    w 0 * (realPlaceExpFactor A y * gaussianTerm2 A (0 : K) Y) = if A = ∅ then w 0 else 0 := by
  by_cases hA : A = ∅
  · subst hA
    simp [realPlaceExpFactor, gaussianTerm2]
  · obtain ⟨v, hVMemA⟩ := Finset.nonempty_iff_ne_empty.mpr hA
    simp only [gaussianTerm2, hA, ite_false]
    rw [Finset.prod_eq_zero hVMemA (by simp)]
    simp

private lemma continuous_theta_integrand (w : K → ℂ) (A : Finset {v : InfinitePlace K // v.IsReal})
    (t : ℝ) (a : K) :
    Continuous fun y : logSpace K ↦
      w a * (realPlaceExpFactor A y * gaussianTerm2 A a (fun v ↦ t * expLogPlaceCoord y v)) := by
  have hc : ∀ v, Continuous fun y : logSpace K ↦ logPlaceCoord y v := continuous_logPlaceCoord
  unfold realPlaceExpFactor gaussianTerm2 expLogPlaceCoord
  fun_prop

open scoped Classical in
theorem averagedTheta_sub_baseMargin_eq_tsum (S : FractionalIdeal (𝓞 K)⁰ K) (hS : S ≠ 0) (w : K → ℂ)
    (B : ℝ) (hw : ∀ a, ‖w a‖ ≤ B) (A : Finset {v : InfinitePlace K // v.IsReal}) (t : ℝ)
    (ht : 0 < t)
    (hfin : ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫⁻ y in unitLatticeFundamentalDomain K,
      ‖w b * (realPlaceExpFactor A y * gaussianTerm2 A (b : K) (fun v ↦ t * expLogPlaceCoord y v))‖ₑ ≠ ⊤) :
    averagedThetaSeries (S : Set K) w A t - thetaConstantTerm K w A =
      ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫ y in unitLatticeFundamentalDomain K,
        w b * (realPlaceExpFactor A y * gaussianTerm2 A (b : K) (fun v ↦ t * expLogPlaceCoord y v)) := by
  have := countable_numberField2 (K := K)
  set F : K → logSpace K → ℂ := fun a y ↦
    w a * (realPlaceExpFactor A y * gaussianTerm2 A a (fun v ↦ t * expLogPlaceCoord y v)) with hF
  set μ := volume.restrict (unitLatticeFundamentalDomain K) with hμ
  have hZeroMemS : (0 : K) ∈ (S : Set K) := S.zero_mem
  have hint : averagedThetaSeries (S : Set K) w A t = ∫ y in unitLatticeFundamentalDomain K, ∑' a : (S : Set K), F a y := by
    unfold averagedThetaSeries
    congr 1
    funext y
    rw [thetaSeries_eq_tsum_thetaTerm, ← tsum_mul_left]
    congr 1
    funext a
    simp only [hF, realPlaceExpFactor]
    ring
  have hz : ∀ y, F 0 y = if A = ∅ then w 0 else 0 := fun y ↦ zero_term_theta_integrand w A y _
  have hZeroLIntegralNeTop : ∫⁻ y in unitLatticeFundamentalDomain K, ‖F 0 y‖ₑ ≠ ⊤ := by
    simp only [hz]
    rw [lintegral_const]
    exact ENNReal.mul_ne_top enorm_ne_top (by
      rw [Measure.restrict_apply_univ]; exact (fundamentalDomain_volume_lt_top (K := K)).ne)
  have hSumLIntegralNeTop : ∑' a : (S : Set K), ∫⁻ y in unitLatticeFundamentalDomain K, ‖F a y‖ₑ ≠ ⊤ := by
    rw [tsum_eq_zero_term_add_nonzero (S : Set K) hZeroMemS (fun a ↦ ∫⁻ y in unitLatticeFundamentalDomain K, ‖F a y‖ₑ)
      ENNReal.summable]
    exact ENNReal.add_ne_top.mpr ⟨hZeroLIntegralNeTop, hfin⟩
  rw [hint, integral_tsum (f := fun (a : (S : Set K)) (y : logSpace K) ↦ F a y)
    (fun a ↦ (continuous_theta_integrand w A t a).aestronglyMeasurable) hSumLIntegralNeTop]
  have hsum : Summable fun a : (S : Set K) ↦ ∫ y in unitLatticeFundamentalDomain K, F a y := by
    refine Summable.of_norm_bounded (ENNReal.summable_toReal hSumLIntegralNeTop) (fun a ↦ ?_)
    rw [← toReal_enorm]
    exact ENNReal.toReal_mono (ne_top_of_le_ne_top hSumLIntegralNeTop (ENNReal.le_tsum (f := fun a : (S : Set K) ↦ ∫⁻ y in unitLatticeFundamentalDomain K, ‖F a y‖ₑ) a))
      (enorm_integral_le_lintegral_enorm _)
  have hI0 : ∫ y in unitLatticeFundamentalDomain K, F 0 y = thetaConstantTerm K w A := by
    simp only [hz, integral_const, measureReal_restrict_apply_univ, thetaConstantTerm]
    by_cases hA : A = ∅ <;> simp [hA, Measure.real, mul_comm]
  rw [tsum_eq_zero_term_add_nonzero (S : Set K) hZeroMemS (fun a ↦ ∫ y in unitLatticeFundamentalDomain K, F a y) (hsum.update _ 0), hI0]
  rw [add_sub_cancel_left]
  rfl

end HeckeAnalysis

end Deduction2
