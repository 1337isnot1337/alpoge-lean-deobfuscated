/- Reading edition
Establishes the number field product formula and finite support of logarithmic
contributions at finite places for use in a differential estimate.
-/

import P.GeometricBounds.C.CurveArithmeticStatementsAndAssembly

noncomputable section

namespace ArithmeticCore.MilnorWood2.Algebra3

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open ArithmeticCore.MilnorWood2.Field ArithmeticCore.MilnorWood2.Genus2

namespace differential_bound_of_product_formula

theorem extend_self {F : Type} [Field F] (A : Subalgebra F F⸨X⸩) : extend2 A F = A := by
  have h : (fun y : F⸨X⸩ => y.map (algebraMap F F)) = id := by
    funext y
    ext n
    rfl
  simp only [extend2, h, Set.image_id]
  exact Algebra.adjoin_eq A

theorem sum_log_abs_eq_zero {F : Type} [Field F] [NumberField F] {x : F} (hx : x ≠ 0) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v x) +
      ∑ᶠ v : FinitePlace F, Real.log (v x) = 0 := by
  have h := NumberField.prod_abs_eq_one hx
  have h1 := left_ne_zero_of_mul_eq_one h
  have h2 := right_ne_zero_of_mul_eq_one h
  have hl := congrArg Real.log h
  rw [Real.log_mul h1 h2, Real.log_one,
    Real.log_prod (fun w _ => pow_ne_zero _ (InfinitePlace.pos_iff.mpr hx).ne'),
    Real.log_finprod (fun w => FinitePlace.pos_iff.mpr hx)] at hl
  simpa only [Real.log_pow] using hl

theorem finite_places_ne_one2 {F : Type} [Field F] [NumberField F] {x : F} (hx : x ≠ 0) :
    {v : FinitePlace F | v x ≠ 1}.Finite :=
  FinitePlace.hasFiniteMulSupport hx

theorem finite_support_log_finitePlace3 {F : Type} [Field F] [NumberField F] {x : F} (hx : x ≠ 0) :
    (Function.support fun v : FinitePlace F => Real.log (v x)).Finite := by
  refine (finite_places_ne_one2 hx).subset fun v hWitness => ?_
  intro h1
  have h2 := Function.mem_support.mp hWitness
  simp only [h1, Real.log_one] at h2
  exact h2 rfl

theorem finite_support_logPos_finitePlace {F : Type} [Field F] [NumberField F] (c : F) :
    (Function.support fun v : FinitePlace F => log⁺ (v c)).Finite := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  refine (finite_places_ne_one2 hc).subset fun v hWitness => ?_
  intro h1
  have h2 := Function.mem_support.mp hWitness
  simp only [h1, Real.posLog_one] at h2
  exact h2 rfl

end differential_bound_of_product_formula

theorem differential_bound_of_product_formula : HeightInequalityReduction := by
  intro _ F _ _ A η θ θ' b c R h hb hR hη hθ hThetaRel h0 hTheta hint hle
  classical
  rw [differential_bound_of_product_formula.extend_self] at hle
  have hR' : (R : F) ≠ 0 := Nat.cast_ne_zero.mpr hR
  have hRb : (R : F) / b ≠ 0 := div_ne_zero hR' hb
  let thetaChoice : FinitePlace F → F⸨X⸩ := fun v => if 1 ≤ v c then θ' else θ
  have hcoeff : ∀ v, (thetaChoice v).coeff 0 = if 1 ≤ v c then (R : F) * c / b else (R : F) / b := by
    intro v
    by_cases hWitness : 1 ≤ v c
    · simp only [thetaChoice, ite_eq_left hWitness, hTheta]
    · simp only [thetaChoice, ite_eq_right hWitness, h0]
  have weightCondition_of_special : ∀ v : FinitePlace F, 1 ≤ v c → c ≠ 0 := by
    intro v hWitness hc
    rw [hc, map_zero] at hWitness
    linarith
  have hLogVal : ∀ v : FinitePlace F, Real.log (v ((thetaChoice v).coeff 0)) =
      Real.log (v ((R : F) / b)) + log⁺ (v c) := by
    intro v
    rw [hcoeff v]
    by_cases hWitness : 1 ≤ v c
    · have hc := weightCondition_of_special v hWitness
      rw [ite_eq_left hWitness, mul_div_right_comm, map_mul,
        Real.log_mul (FinitePlace.pos_iff.mpr hRb).ne' (FinitePlace.pos_iff.mpr hc).ne',
        Real.posLog_eq_log (by rw [abs_of_nonneg (by positivity)]; exact hWitness)]
    · rw [ite_eq_right hWitness, (Real.posLog_eq_zero_iff _).mpr
        (by rw [abs_of_nonneg (by positivity)]; exact (not_le.mp hWitness).le), add_zero]
  have key := hle η thetaChoice hη ?_ ?_
  rotate_left
  · intro v
    by_cases hWitness : 1 ≤ v c
    · refine ⟨by simpa only [thetaChoice, ite_eq_left hWitness] using hThetaRel, ?_,
        by simpa only [thetaChoice, ite_eq_left hWitness] using (hint v).2⟩
      rw [hcoeff v, ite_eq_left hWitness]
      exact div_ne_zero (mul_ne_zero hR' (weightCondition_of_special v hWitness)) hb
    · refine ⟨by simpa only [thetaChoice, ite_eq_right hWitness] using hθ, ?_,
        by simpa only [thetaChoice, ite_eq_right hWitness] using (hint v).1 (not_le.mp hWitness)⟩
      rw [hcoeff v, ite_eq_right hWitness]
      exact hRb
  · rcases eq_or_ne c 0 with hc | hc
    · refine (differential_bound_of_product_formula.finite_places_ne_one2 hRb).subset fun v hWitness => ?_
      have hv' : ¬ 1 ≤ v c := by rw [hc, map_zero]; norm_num
      intro h1
      apply hWitness
      rw [hcoeff v, ite_eq_right hv']
      exact h1
    · refine ((differential_bound_of_product_formula.finite_places_ne_one2 hRb).union (differential_bound_of_product_formula.finite_places_ne_one2 hc)).subset
        fun v hWitness => ?_
      by_contra hn
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hn
      apply hWitness
      rw [hcoeff v, ite_eq_left hn.2.ge, mul_div_right_comm, map_mul, hn.1, hn.2, one_mul]
  have hfin : ∑ᶠ v : FinitePlace F, Real.log (v ((thetaChoice v).coeff 0)) =
      ∑ᶠ v : FinitePlace F, Real.log (v ((R : F) / b)) + ∑ᶠ v : FinitePlace F, log⁺ (v c) := by
    rw [finsum_congr hLogVal, finsum_add_distrib (differential_bound_of_product_formula.finite_support_log_finitePlace3 hRb)
      (differential_bound_of_product_formula.finite_support_logPos_finitePlace c)]
  have hinf : ∑ v : InfinitePlace F,
      (v.mult : ℝ) * (Real.log (v ((η v).coeff 0 * b)) - log⁺ (v c)) =
      ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v ((η v).coeff 0)) +
        ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v b) -
          ∑ v : InfinitePlace F, (v.mult : ℝ) * log⁺ (v c) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [map_mul, Real.log_mul (InfinitePlace.pos_iff.mpr (hη v).2.1).ne'
      (InfinitePlace.pos_iff.mpr hb).ne']
    ring
  have hInfiniteSum3 : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v ((R : F) / b)) =
      finrank ℚ F * Real.log R - ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v b) := by
    have hWitness : ∀ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v ((R : F) / b)) =
        (v.mult : ℝ) * Real.log R - (v.mult : ℝ) * Real.log (v b) := by
      intro v
      rw [map_div₀, InfinitePlace.map_natCast,
        Real.log_div (Nat.cast_ne_zero.mpr hR) (InfinitePlace.pos_iff.mpr hb).ne']
      ring
    rw [Finset.sum_congr rfl fun v _ => hWitness v, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  have hLogSum7 := differential_bound_of_product_formula.sum_log_abs_eq_zero hRb
  rw [NumberField.logHeight₁_eq c, hinf]
  linarith [key, hfin, hInfiniteSum3, hLogSum7]

end ArithmeticCore.MilnorWood2.Algebra3
