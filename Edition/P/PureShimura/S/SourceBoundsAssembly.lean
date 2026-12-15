/- Reading edition
Combines exponential decay from grid zeros, Dedekind integral generators, binary field
arithmetic, and the reduction norm bound to prove the source three bounds statement.
-/

import P.PureShimura.C.CurveThetaAlgebraicity
import P.Siegel.P.PolynomialExponentDomination
import P.AdditionalResults.T.ThetaArithmeticAndTracePairingBounds

set_option autoImplicit false
noncomputable section
namespace PureShimura2.H.E
open Matrix Complex MvPolynomial PureShimura2.Datum2 Filter Topology
open Siegel2.FrobeniusProjectiveFiltration (integralHull integralClosureSubring baseKernel val intPolyEval diagonalEqualizer HasPermutationExpansion ImportedModel SeparatedByPoints IsSaturated2)
open Siegel2.uniformHeightOrSubspace (IsHeightBounded3 complexify2 upperRay netParams shiftedRenamedPoly isAlgebraicAlongCurve hasExpAsymptotic IsAdaptedPoint IsSpanQuotient upper_companion bracket2 reindex_finSuccEquiv_apply)
open Siegel2.AnalyticUniformization (upperHalf)
open Siegel2.F (embed2)
open PureShimura2.FunctionalTranscendence (ActionDatum ParameterFiberPair StepFiber IsEquivariantSheetCover actFiber act5 SubFamily Point3)
open Siegel2.uniformHeightOrSubspace.R (exists_exponent_dominating_bounds filtrationScore_le_genericInner eval_specialization_eq_zero)

theorem admissible_of_index (p1 : Siegel2.FrobeniusProjectiveFiltration.hMulBound6) (h3 : Siegel2.FrobeniusProjectiveFiltration.MinpolyLiftBound) (f2 : ThetaMatrixArithmetic.BinaryField) (zero_add_shift_eq_mixed_add_zero : growthProp) : sourceThreeBounds := by
  rintro D C ζ hZeta m n ⟨ce, hCe⟩
  obtain ⟨c, hC⟩ := zero_add_shift_eq_mixed_add_zero D C
  obtain ⟨e, he⟩ := exists_exponent_dominating_bounds m ce (|c| * (C.r 3 + 1))
  refine ⟨e, fun L _ _ _ I T ξ S X Z ev N Y J g R 𝒮 Γ hGrowthLift hX hY hApprox W hW p hp ⟨q, a, q0, hQBound, ha⟩ => ?_⟩
  obtain ⟨⟨hz, hr⟩, φ, f1, hPhiSpec⟩ := hApprox.periodPoints2 p hp
  obtain ⟨hτ, h0, hr⟩ := hr false
  beta_reduce at hτ h0 hr
  generalize R.pt false p.2.1 = x at *
  have hT : ∀ i, val φ (T i) = (a (finSuccEquiv n i) : ℂ) / q := fun i => by
    rw [← (ha _).2, f1, reindex_finSuccEquiv_apply]
  have hValXi : ∀ i, val φ (N * ξ i) = N * p.2.2 i := fun i => by
    rw [Siegel2.FrobeniusProjectiveFiltration.val_mul52 φ (natCast_mem _ N) (hApprox.bas.2 i), Siegel2.FrobeniusProjectiveFiltration.val_natCast2, hPhiSpec]
  have hi : ∀ i, IsIntegral ℤ ((q : ℂ) ^ X * (N * p.2.2 i)) ∧ (minpoly ℚ ((q : ℂ) ^ X * (N * p.2.2 i))).natDegree ≤ X :=
    fun i => by
      obtain ⟨P, a1, a2, a3, hPSpec⟩ := h3 _ L T hGrowthLift.basis _ (hGrowthLift.hs i).1
      have hPhiBound := eval_specialization_eq_zero φ (hGrowthLift.hs i).mem_adjoin (P := P) (by
        rw [← Polynomial.eval_map, a3, Polynomial.eval_map_algebraMap, minpoly.aeval])
      simp only [hT, hValXi] at hPhiBound
      have := Siegel2.GaloisActionOnDomainPoints.scaled_root_isIntegral_degree_le a1 q0 (fun k => a2 ▸ (p1 _ _ _ _ (hPSpec _ _ (one_le_pow₀ one_le_two) (hGrowthLift.hs i) k)).1) _ hPhiBound
      exact ⟨this.1, this.2.trans (a2 ▸ filtrationScore_le_genericInner hGrowthLift i)⟩
  obtain ⟨k, hKSub, hKFix, hKMem⟩ := Siegel2.GaloisActionOnDomainPoints.exists_finite_field_containing _ (fun i => ⟨(hi i).1.tower_top, (hi i).2⟩) Finset.univ
  have s0 : (q : ℂ) ^ X * N ≠ 0 := mul_ne_zero (pow_ne_zero _ (by exact_mod_cast q0.ne')) (by exact_mod_cast hGrowthLift.pos.ne')
  have hPMem : ∀ i, p.2.2 i ∈ k := fun i => by
    have := mul_mem (inv_mem (mul_mem (pow_mem (natCast_mem k q) X) (natCast_mem k N))) (hKMem i (Finset.mem_univ i))
    rwa [← mul_assoc (_ ^ X), inv_mul_cancel_left₀ s0] at this
  have hCk : C.Support2 k x := ⟨hτ, hKSub, IntermediateField.adjoin_simple_le_iff.2 (hz ▸ hPMem _) hZeta.2, fun c c₁ => by
    have := div_mem (hPMem (I.u false c)) (hPMem (I.u false c₁))
    rwa [hr c, hr c₁, embed2, embed2, div_div_div_cancel_right₀ h0] at this⟩
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast q0
  have ho : C.HasIntegralHeightBound k x (X + 2 * (X * W)) := by
    refine ⟨by positivity, (q : ℂ) ^ X * N / C.θ 3 x I.c₀, div_ne_zero s0 h0, fun c => ?_⟩
    rw [div_mul_eq_mul_div, mul_div_assoc, ← embed2, ← hr c, mul_assoc]
    refine ⟨hKMem _ (Finset.mem_univ _), (hi _).1, fun σ => ?_⟩
    have hValCompSigma : ∀ x ∈ integralClosureSubring T, val ((σ : ℂ →+* ℂ).comp φ) x = σ (val φ x) := fun x hx => by
      rw [Siegel2.FrobeniusProjectiveFiltration.val_of_cleared_denominator _ hx, Siegel2.FrobeniusProjectiveFiltration.val_of_cleared_denominator _ hx]; rfl
    have hEstimate := (hGrowthLift.hs (I.u false c)).2 ((σ : ℂ →+* ℂ).comp φ) _ (Real.one_le_exp hW) fun i => by
      rw [hValCompSigma _ (Siegel2.FrobeniusProjectiveFiltration.var_mem_rational_hull T i), hT, map_div₀, map_intCast, map_natCast, norm_div, norm_intCast, norm_natCast]
      exact (div_le_self (abs_nonneg _) hq).trans (ha _).1
    rw [hValCompSigma _ (hGrowthLift.hs _).mem_adjoin, hValXi] at hEstimate
    have hTwoPowExp : (2 : ℝ) ^ X ≤ Real.exp X := by
      rw [← mul_one (X : ℝ), Real.exp_nat_mul]
      exact pow_le_pow_left₀ two_pos.le (by linarith [Real.add_one_le_exp 1]) X
    rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow, norm_natCast, two_mul, ← add_assoc, Real.exp_add,
      Real.exp_add, Real.exp_nat_mul, mul_comm]
    exact mul_le_mul (hEstimate.trans (by gcongr)) (by gcongr) (by positivity) (by positivity)
  obtain ⟨n1, hNOne⟩ := he X Y _ W hX hY hW (by simpa using hKFix)
  refine ⟨(hCe _ k _ hCk ho).imp fun _ => And.imp_right (·.trans n1), ?_⟩
  obtain ⟨hO, s, s0, hs⟩ := ho
  generalize X + 2 * (X * W) = η at *
  obtain ⟨T₀, t1, t2⟩ := (standardProductBasis C).model.ratIndicator x hτ
  have x0 : (0 : ℝ) ≤ (Module.finrank ℚ k + 1) * η := by positivity
  refine (hC x hτ (C.r 3 * ((Module.finrank ℚ k + 1) * η)) (by positivity) (le_trans ?_ ((Finset.prod_le_prod₀
    (f := fun _ => Real.exp (-((Module.finrank ℚ k + 1) * η))) (fun _ _ => by positivity) fun i b => ?_).trans
      (theta_product_ratio_le_sum t1 x s0)))).imp fun γ => And.imp_right fun b => b.trans (le_trans ?_ (hNOne.trans
        (by linarith [Real.add_one_le_exp ((Y + W) ^ e)])))
  · rw [Finset.prod_const, ← Real.exp_nat_mul, mul_neg]
    gcongr
    exact card_finset_fin_le T₀
  · rw [add_one_mul, neg_add', Real.exp_sub]
    exact div_le_div₀ (norm_nonneg _) (f2 k _ η (hs i).1 (mul_ne_zero s0 (Finset.prod_ne_zero_iff.1 t2 i b)) hO (hs i).2.1
      (hs i).2.2) (norm_pos_iff.2 (smul_ne_zero s0 ((standardProductBasis C).model.ne x hτ)))
      ((pi_norm_le_iff_of_nonneg (Real.exp_pos η).le).2 fun i => (hs i).2.2 (.refl ℂ))
  rw [mul_assoc]
  exact mul_le_mul (le_abs_self c) (by linarith [(C.r 3).cast_nonneg (α := ℝ)]) (by positivity) (abs_nonneg c)

end PureShimura2.H.E
