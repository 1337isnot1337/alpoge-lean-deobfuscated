/- Reading edition
Bounds scaled theta products by the theta ratio sum, shows coordinates and theta values
along analytic curves are algebraic along the curve, and passes cusp limits through
admissible functions.
-/

import P.PureShimura.C.ChartAnalyticity
import P.Siegel.T.ThetaCharacteristicsAndCuspLimits

set_option autoImplicit false
noncomputable section
namespace PureShimura2.H.E
open Matrix Complex MvPolynomial PureShimura2.Datum2 Filter Topology
open Siegel2.FrobeniusProjectiveFiltration (integralHull integralClosureSubring baseKernel val intPolyEval diagonalEqualizer HasPermutationExpansion ImportedModel SeparatedByPoints IsSaturated2)
open Siegel2.uniformHeightOrSubspace (IsHeightBounded3 complexify2 upperRay netParams shiftedRenamedPoly isAlgebraicAlongCurve hasExpAsymptotic IsAdaptedPoint IsSpanQuotient upper_companion bracket2 reindex_finSuccEquiv_apply)
open Siegel2.AnalyticUniformization (upperHalf)
open Siegel2.F (embed2)
open PureShimura2.FunctionalTranscendence (ActionDatum ParameterFiberPair StepFiber IsEquivariantSheetCover actFiber act5 SubFamily Point3)
open Siegel2.uniformHeightOrSubspace.R (iff_analytic_mem_closure ringHom_mem_integralClosure exists_limit_along_imag_axis tendsto_zero_of_pos_growth tendsto_mul_I eventually_mem_upperHalfPlane_comap_im)
variable {D : Datum2} {C : D.ThetaFamilyData} {m n m₀ l Y Y' : ℕ} {ζ : ℂ} {I : BoundedIndexData C m} {g : ActionDatum} {R : pairConsistencyIndicator D g}

theorem theta_product_ratio_le_sum {κ : Type} [Fintype κ] {θ : Vec2 D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)} {T : Finset κ} (h : T ∈ 𝒯)
    (y : Vec2 D.n ℝ) {s : ℂ} (s0 : s ≠ 0) : ∏ c ∈ T, ‖s * θ y c‖ / ‖s • θ y‖ ≤ thetaMonomialSum D θ 𝒯 y := by
  simp only [norm_mul, norm_smul, mul_div_mul_left _ _ (norm_ne_zero_iff.2 s0)]
  exact Finset.single_le_sum (f := fun T => ∏ c ∈ T, ‖θ y c‖ / ‖θ y‖) (fun _ _ => by positivity) h

variable {L : Type} [Field L] [CharZero L] {T : Fin (n + 1) → L} {ξ : Fin m → L} {J : MvPolynomial (Fin (n + 1)) ℤ}
  {S : Set (baseMultiplicity g n m)} {Γ : Subgroup (SubFamily g)} (hX : HasLocalProductExpansion.HolomorphicFunctionAxioms) (h : RestrictsWithDiagonal I ζ T ξ Y J R S Γ) {r : ℝ} {y : Fin n → ℂ}
  {β : ℂ → StepFiber g (Fin m)} (B : IsUpperRayLift S r y β)
include h B

theorem coordinate_algebraic_along_curve (i : Fin m) : isAlgebraicAlongCurve r y fun u => (β u).2 i := iff_analytic_mem_closure.2
  ⟨fun u hu => analyticAt_pi_iff.1 (analyticAt_snd.comp (B.1 u hu)) i, fun u hu => by
    obtain ⟨-, φ, a, b⟩ := h.periodPoints2 _ (B.2 u hu)
    rw [show upperRay r y u = _ from a, show (β u).2 i = _ from b i]
    exact Siegel2.FrobeniusProjectiveFiltration.mem_rational_hull_iff.2 fun O k k' => Siegel2.FrobeniusProjectiveFiltration.mem_rational_hull_iff.1 (ringHom_mem_integralClosure φ (h.bas.2 i)) O
      (fun c => by simpa only [reindex_finSuccEquiv_apply] using k (finSuccEquiv n c)) k'⟩
include hX
theorem theta_value_algebraic_along_curve (Λ : BoxOutputIndex C ζ m₀ l Y') (j : Bool) (a : Λ.A) : isAlgebraicAlongCurve r y fun u => Λ.U I.c₀ (R.pt j (β u).1) a := by
  obtain ⟨q, hBoundedPreds, hQSpec⟩ := Λ.small I.c₀
  have k := fun u hu => (h.periodPoints2 _ (B.2 u hu)).1.2 j
  exact iff_analytic_mem_closure.2 ⟨fun u hu => AnalyticAt.comp (g := fun v => Λ.U I.c₀ (R.pt j v) a) (analytic_theta_coordinate_chart hX R (point_mem_domain_of_mem h (B.2 u hu)) Λ
    (k u hu).2.1 a) (analyticAt_fst.comp (B.1 u hu)), fun u hu => Siegel2.FrobeniusProjectiveFiltration.mem_ic_of_monic_root (hBoundedPreds.1.map (intPolyEval _)) (fun c => by
      rw [Polynomial.coeff_map]
      exact Siegel2.FrobeniusProjectiveFiltration.aeval_mem _ (fun c => (k u hu).2.2 c ▸ (iff_analytic_mem_closure.1 (coordinate_algebraic_along_curve h B _)).2 u hu) _)
    ((Polynomial.eval_map _ _).trans (hQSpec _ (k u hu).1 (k u hu).2.1 a))⟩
theorem tendsto_function_of_tagged_limit {j : Bool} {b : Vec2 D.n ℝ} (hb : HasTaggedMatrixLimit D (fun u => R.pt j (β u).1) b) {f : Vec2 D.n ℝ → ℂ} (hf : f ∈ D.polynomialGrowthFunctions) :
    Tendsto (fun t : ℝ => f (R.pt j (β (t * Complex.I)).1)) atTop (𝓝 (f b)) :=
  (((hX D).2.1 f hf.1).1 b hb.1).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hb.2, (tendsto_mul_I.eventually eventually_mem_upperHalfPlane_comap_im).mono fun _ u =>
    ((h.periodPoints2 _ (B.2 _ u)).1.2 j).1⟩)
omit h B

theorem ultralimitFiltration (zero_add_shift_eq_mixed_add_zero : growthProp) (pu : Siegel2.uniformHeightOrSubspace.AlgebraicFunctionHasExpOrder) : TaggedLimitProperty := by
  refine fun D C ζ _ m n _ => ⟨0, fun L _ _ _ I T ξ X Y J g R 𝒮 Γ r y k β hBetaAux M ⟨⟨T₀, hT, A, _, hTA, h1⟩, h2, h3⟩ h P i =>
    ⟨coordinate_algebraic_along_curve h (P.monoElt i) _, fun ⟨s, hs, hz⟩ => ?_⟩⟩
  choose a ha using fun j => exists_limit_along_imag_axis pu (coordinate_algebraic_along_curve h (P.monoElt i) j)
  have z0 : a I.z = 0 := tendsto_nhds_unique (ha _) (tendsto_zero_of_pos_growth hz hs)
  have pt := (tendsto_mul_I.eventually eventually_mem_upperHalfPlane_comap_im).mono fun x u => h.periodPoints2 _ ((P.monoElt i).2 _ u)
  have hEvalFactor : ∀ f f' : MvPolynomial (Fin m) ℤ, aeval ξ f = aeval ξ f' → aeval a f = aeval a f' := fun f f' e =>
    have c : ∀ f : MvPolynomial (Fin m) ℤ, Continuous fun x : Fin m → ℂ => aeval x f := fun f =>
      (continuous_eval (map (algebraMap ℤ ℂ) f)).congr fun _ => eval_map _ _ _
    tendsto_nhds_unique_of_eventuallyEq (((c f).tendsto a).comp (tendsto_pi_nhds.2 ha))
      (((c f').tendsto a).comp (tendsto_pi_nhds.2 ha)) (pt.mono fun x ⟨_, φ, _, b⟩ => by
        have := congrArg (val φ) e
        rwa [Siegel2.FrobeniusProjectiveFiltration.val_aeval6 φ h.bas.2, Siegel2.FrobeniusProjectiveFiltration.val_aeval6 φ h.bas.2, ← funext b] at this)
  have r1 : ∀ j b, HasTaggedMatrixLimit D (fun u => R.pt j (β i u).1) b → C.θ 3 b I.c₀ ≠ 0 ∧ embed2 (C.θ 3) I.c₀ b = a ∘ I.u j := fun j b hb => by
    have e : ∀ c, C.θ 3 b c = a (I.u j c) * C.θ 3 b I.c₀ := fun c => tendsto_nhds_unique_of_eventuallyEq
      (tendsto_function_of_tagged_limit hX h (P.monoElt i) hb ((standardProductBasis C).holomorphic c)) ((ha _).mul (tendsto_function_of_tagged_limit hX h (P.monoElt i) hb ((standardProductBasis C).holomorphic _)))
      (pt.mono fun t u => (div_eq_iff (u.1.2 j).2.1).1 ((u.1.2 j).2.2 c).symm)
    have z : C.θ 3 b I.c₀ ≠ 0 := fun z => (standardProductBasis C).model.ne b hb.1 (funext fun c => (e c).trans (z ▸ mul_zero _))
    exact ⟨z, funext fun c => (div_eq_iff z).2 (e c)⟩
  refine ⟨fun t => ?_, fun t e => ?_⟩
  · obtain ⟨c, hc⟩ := zero_add_shift_eq_mixed_add_zero D C
    have : ∀ j, ∃ b, HasTaggedMatrixLimit D (fun u => R.pt j (β i u).1) b := fun j => P.lim i j (P.nonvanishing_short_word i j (by
      have e := hEvalFactor (.X (I.χ j) * ∏ c ∈ T₀, .X (I.u j c)) 1 (by simpa [hTA t] using h1 j)
      have n0 : ∀ c ∈ T₀, 0 < ‖a (I.u j c)‖ ∧ 0 < ‖a ∘ I.u j‖ := fun c b =>
        have := norm_pos_iff.2 (Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul_eq_one (show a (I.χ j) *
          ∏ c ∈ T₀, a (I.u j c) = 1 by simpa using e)) c b)
        ⟨this, this.trans_le (norm_le_pi_norm (a ∘ I.u j) c)⟩
      have p := Finset.prod_pos fun c b => div_pos (n0 c b).1 (n0 c b).2
      refine ⟨_, ((pt.and ((tendsto_finset_prod T₀ fun c b => (ha (I.u j c)).norm.div (tendsto_pi_nhds.2 fun c =>
        ha (I.u j c)).norm (n0 c b).2.ne').eventually_const_le (half_lt_self p))).mono fun x ⟨u, w⟩ => hc _ (u.1.2 j).1 _
          (abs_nonneg (Real.log _)) ((Real.exp_le_exp.2 (neg_abs_le _)).trans ((Real.exp_log (half_pos p)).trans_le
            (w.trans (le_of_eq_of_le ?_ (theta_product_ratio_le_sum hT _ (inv_ne_zero (u.1.2 j).2.1))))))).frequently⟩
      have e := fun c => ((u.1.2 j).2.2 c).trans (div_eq_inv_mul _ _)
      exact Finset.prod_congr rfl fun c _ => congrArg₂ (‖·‖ / ‖·‖) (e c) (funext e)))
    choose b hb using this
    obtain ⟨κ, e⟩ := exists_congruence_of_eq_projection (hb false).1 (hb true).1 (r1 _ _ (hb _)).1 (r1 _ _ (hb _)).1 ((r1 _ _ (hb _)).2.trans
      (.trans (funext fun c => by simpa [z0, sub_eq_zero] using (hEvalFactor (.X (I.u false c) - .X (I.u true c))
        (.X I.z * .X (I.ρ c)) (by simpa using (h2 t).2 c))) (r1 _ _ (hb _)).2.symm))
    exact ⟨κ, _, (r1 _ _ (hb _)).1, hb false, e ▸ hb true⟩
  obtain ⟨b, hb⟩ := P.lim i false e
  obtain ⟨T₁, a1, a2⟩ := (standardProductBasis C).model.ratIndicator b hb.1
  obtain ⟨c, a3, hFactorZero⟩ := Finset.prod_eq_zero_iff.1 (show ∏ c ∈ T₁, a (I.u false c) = 0 by
    simpa only [map_prod, map_mul, aeval_X, z0, zero_mul] using hEvalFactor (∏ c ∈ T₁, .X (I.u false c)) (.X I.z * .X (I.μ T₁))
      (by simpa using h3 t T₁ a1))
  exact div_ne_zero (Finset.prod_ne_zero_iff.1 a2 c a3) (r1 _ _ hb).1 ((congrFun (r1 _ _ hb).2 c).trans hFactorZero)

end PureShimura2.H.E
