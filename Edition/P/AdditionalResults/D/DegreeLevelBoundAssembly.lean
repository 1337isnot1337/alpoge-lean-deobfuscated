/- Reading edition
Translates bivariate polynomials into multivariate ones, proves Galois conjugates of CM
values are CM, and combines specialization and uniform bounds to bound levels polynomially
in degree.
-/

import Mathlib
import P.AdditionalResults.M.ModularZilberPinkReductionInterfaces

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.C

noncomputable section

namespace Reduction17

open Polynomial IntermediateField

def bivariateToMvPolynomial {r : ℕ} (Ψ : Polynomial (Polynomial AlgNumbers)) : MvPolynomial (Fin r ⊕ Fin 2) AlgNumbers :=
  Polynomial.eval₂ (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X (Sum.inr 0)))
    (MvPolynomial.X (Sum.inr 1)) Ψ

theorem aeval_bivariate_eq_eval_eval {r : ℕ} (v : Fin r ⊕ Fin 2 → ℂ) (Ψ : Polynomial (Polynomial AlgNumbers)) :
    MvPolynomial.aeval v (bivariateToMvPolynomial Ψ) = evalEval (v (Sum.inr 0)) (v (Sum.inr 1)) (mapBivariate AlgNumbers Ψ) := by
  have key : ((MvPolynomial.aeval v).toRingHom.comp
      (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X (Sum.inr 0)))
        (MvPolynomial.X (Sum.inr 1)))) =
      (Polynomial.evalEvalRingHom (v (Sum.inr 0)) (v (Sum.inr 1))).comp (mapBivariate AlgNumbers) := by
    apply Polynomial.ringHom_ext
    · intro q
      have h2 : (((MvPolynomial.aeval v).toRingHom.comp
          (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X (Sum.inr 0)))
            (MvPolynomial.X (Sum.inr 1)))).comp Polynomial.C) =
          (((Polynomial.evalEvalRingHom (v (Sum.inr 0)) (v (Sum.inr 1))).comp (mapBivariate AlgNumbers)).comp
            Polynomial.C) := by
        apply Polynomial.ringHom_ext
        · intro c
          simp [mapBivariate]
        · simp [mapBivariate]
      exact RingHom.congr_fun h2 q
    · simp [mapBivariate]
  have := RingHom.congr_fun key Ψ
  simpa [bivariateToMvPolynomial, Polynomial.coe_evalEvalRingHom] using this

theorem cm_of_conjugate_of_cm (hGNeZero2 : hG7) (hConjInv2 : ModularUnlikelyIntersections.G.HeckeRelationGaloisEquivariant) (hIndexJ : ModularUnlikelyIntersections.J.CMIffSelfIsogeny) (c' x : ℂ) (hc' : IsCM2 c')
    (hint : IsIntegral ℚ c') (hx : aeval x (minpoly ℚ c') = 0) : IsCM2 x := by
  have : FiniteDimensional ℚ ℚ⟮c'⟯ := adjoin.finiteDimensional hint
  have : Algebra.IsAlgebraic ℚ ℚ⟮c'⟯ := Algebra.IsAlgebraic.of_finite ℚ ℚ⟮c'⟯
  have hxMemMinpolyRoots : x ∈ (minpoly ℚ c').aroots ℂ := Polynomial.mem_aroots.2 ⟨minpoly.ne_zero hint, hx⟩
  let ι' : ℚ⟮c'⟯ →ₐ[ℚ] ℂ := (algHomAdjoinIntegralEquiv ℚ hint).symm ⟨x, hxMemMinpolyRoots⟩
  obtain ⟨σ, hσ⟩ := hGNeZero2.1 ℚ ℚ⟮c'⟯ (ℚ⟮c'⟯).val ι'
  have hSigmaCEqX : σ c' = x := by
    have h1 : σ ((ℚ⟮c'⟯).val (AdjoinSimple.gen ℚ c')) = ι' (AdjoinSimple.gen ℚ c') := by
      exact DFunLike.congr_fun hσ (AdjoinSimple.gen ℚ c')
    have h2 : ι' (AdjoinSimple.gen ℚ c') = x :=
      algHomAdjoinIntegralEquiv_symm_apply_gen ℚ hint ⟨x, hxMemMinpolyRoots⟩
    rw [h2] at h1
    simpa using h1
  obtain ⟨N, hN, hm⟩ := (hIndexJ c').1 hc'
  have h2 := hConjInv2 (σ : ℂ →+* ℂ) N c' c' hm
  simp only [RingHom.coe_coe, hSigmaCEqX] at h2
  exact (hIndexJ x).2 ⟨N, hN, h2⟩

theorem mul_rpow_le_of_le {c κ f M : ℝ} (hc : 1 ≤ c) (hκ : 1 ≤ κ) (hf : 1 ≤ f) (hfM : f ≤ M) :
    c * f ^ κ ≤ c * M ^ κ :=
  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) hfM (by linarith)) (by linarith)

theorem sq_rpow_eq_rpow_two_mul (m : ℕ) (κ : ℝ) : ((m : ℝ) ^ 2) ^ κ = (m : ℝ) ^ (2 * κ) := by
  rw [Real.rpow_mul (Nat.cast_nonneg m), Real.rpow_two]

theorem isIntegral_of_mem_algebraicClosure (z : ℂ) (hz : z ∈ algebraicClosure ℚ ℂ) : IsIntegral ℚ z :=
  (mem_algebraicClosure_iff.1 hz).isIntegral

end Reduction17

open Polynomial IntermediateField in
theorem level_bound_step_holds : LevelBoundStep := by
  intro hBLe hCLe hCPowBound hGNeZero2 hConjInv2 hJInput hIntegral hDescentAux B
  obtain ⟨κ, hκ, hKappaEstimate⟩ := hIntegral B
  refine ⟨κ, hκ, fun A hA1 hU => ?_⟩
  obtain ⟨c, hc, hF⟩ := hKappaEstimate A hA1 hU
  refine ⟨c, hc, fun r t ht m => ⟨?_, ?_⟩⟩
  · intro x y N hxa hya hdx hdy hXYCondition hNArg
    classical
    have hfin := hBLe A B hA1 hU m
    let b : Polynomial ℚ := ∏ c' ∈ hfin.toFinset, minpoly ℚ c'
    have hbx : aeval x b ≠ 0 := by
      simp only [b, map_prod]
      rw [Finset.prod_ne_zero_iff]
      intro c' hc' h0
      rw [Set.Finite.mem_toFinset] at hc'
      exact hXYCondition (Reduction17.cm_of_conjugate_of_cm hGNeZero2 hConjInv2 hJInput c' x hc'.1 (Reduction17.isIntegral_of_mem_algebraicClosure c' hc'.2.1) h0)
    have hN : 1 ≤ N := by
      rcases Nat.eq_zero_or_pos N with h0 | h0
      · subst h0
        exact absurd hNArg (not_isModularRelated_zero _ _)
      · exact h0
    obtain ⟨q, Ψ, hΨ⟩ := hCLe N hN
    have hxy := (hΨ x y).1 hNArg
    obtain ⟨a, x', y', hXCoord, hYCoord, hACond, hP⟩ := hCPowBound r t ht m x y hxa hya hdx hdy b hbx
    have hPairCondition : IsModularRelated N (x' : ℂ) (y' : ℂ) := by
      refine (hΨ (x' : ℂ) (y' : ℂ)).2 fun j => ?_
      have h1 := hP (Reduction17.bivariateToMvPolynomial (Ψ j)) (by
        rw [Reduction17.aeval_bivariate_eq_eval_eval]
        simpa using hxy j)
      rw [Reduction17.aeval_bivariate_eq_eval_eval] at h1
      simpa using h1
    have hXNotSpecial : ¬ IsCM2 (x' : ℂ) := by
      intro map6
      apply hXCoord
      simp only [b, map_prod]
      refine Finset.prod_eq_zero (i := (x' : ℂ)) ?_ (minpoly.aeval ℚ (x' : ℂ))
      rw [Set.Finite.mem_toFinset]
      exact ⟨map6, x'.2, hYCoord⟩
    have hix := Reduction17.isIntegral_of_mem_algebraicClosure (x' : ℂ) x'.2
    have hYIntegral := Reduction17.isIntegral_of_mem_algebraicClosure (y' : ℂ) y'.2
    have : FiniteDimensional ℚ ℚ⟮(x' : ℂ)⟯ := adjoin.finiteDimensional hix
    have : FiniteDimensional ℚ ℚ⟮(y' : ℂ)⟯ := adjoin.finiteDimensional hYIntegral
    have hfd : FiniteDimensional ℚ ↥(ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) := inferInstance
    have hbound := (hF (ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) hfd).1 (x' : ℂ) (y' : ℂ) N
      ((le_sup_left : ℚ⟮(x' : ℂ)⟯ ≤ _) (mem_adjoin_simple_self ℚ (x' : ℂ)))
      ((le_sup_right : ℚ⟮(y' : ℂ)⟯ ≤ _) (mem_adjoin_simple_self ℚ (y' : ℂ))) hXNotSpecial hPairCondition
    have hfr : Module.finrank ℚ ↥(ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) ≤ m * m := by
      refine (finrank_sup_le _ _).trans ?_
      rw [adjoin.finrank hix, adjoin.finrank hYIntegral]
      exact Nat.mul_le_mul hYCoord hACond
    have hpos : 0 < Module.finrank ℚ ↥(ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) := Module.finrank_pos
    refine hbound.trans ?_
    rw [← Reduction17.sq_rpow_eq_rpow_two_mul]
    refine Reduction17.mul_rpow_le_of_le hc hκ (by exact_mod_cast hpos) ?_
    have : ((Module.finrank ℚ ↥(ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) : ℕ) : ℝ) ≤ ((m * m : ℕ) : ℝ) :=
      by exact_mod_cast hfr
    simpa [sq] using this
  · intro x hxa hdx map6
    obtain ⟨hTheta, hDescentInput, hm0⟩ := (hJInput x).1 map6
    have hXAlg : x ∈ algebraicClosure ℚ ℂ := hDescentAux hTheta hDescentInput x hm0
    have hXBound := degree_descends_of_specialization hCPowBound r t ht m x hXAlg hdx
    have hix := Reduction17.isIntegral_of_mem_algebraicClosure x hXAlg
    have hfd : FiniteDimensional ℚ ℚ⟮x⟯ := adjoin.finiteDimensional hix
    obtain ⟨N, hN2, hNCondition, hmN⟩ := (hF ℚ⟮x⟯ hfd).2 x (mem_adjoin_simple_self ℚ x) map6
    refine ⟨N, hN2, hNCondition.trans ?_, hmN⟩
    rw [adjoin.finrank hix]
    have hMinpolyDegreePos : 1 ≤ (minpoly ℚ x).natDegree := minpoly.natDegree_pos hix
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hMinpolyDegreePos.trans hXBound
    refine (Reduction17.mul_rpow_le_of_le (M := (m : ℝ)) hc hκ (by exact_mod_cast hMinpolyDegreePos)
      (by exact_mod_cast hXBound)).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)) (by linarith)

end

end ModularUnlikelyIntersections.C
