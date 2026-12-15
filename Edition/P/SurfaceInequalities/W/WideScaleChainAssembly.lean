/- Reading edition
Combines the scale, lifting, package, and pairing steps into implications yielding a
single placement bound and a global bound from local drops.
-/

import P.SurfaceInequalities.W.WideScaleStepStatements

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly.IsAdmissible9

open Module ValuedFunctionFields IntermediateField ExistsParameterWitness
open scoped NNReal Classical Matrix

set_option linter.unusedVariables false

theorem zero_of_forall (o : AuxiliaryHypotheses) (h1 : ScaleConstraintsExist) (h2 : PowerAndSignedTwistDegreeBounds) (h4 : LocalGeneratorsExist) (h5 : PackageAdmissible) (exposedVanishing : PackageLocalWeights)
    (dropBound : PackageDropBound) (packageCount : PackageCountBound) (shiftCorrespondence : GrowthFunctionChangeOfBasis) : GrowthFunctionExistenceOfLocalData := by
  intro L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P ω N G k y hP hN hG hk hy
  obtain ⟨m, w, io, hm, hA⟩ := o.adapted L Ω F t hB hg E.X b S M hP.model P hP ρ η hE.span hE.ind
  have hFrameHyp := o.placeData5 L Ω F t hB hg ρ r E η ξ hE m hm
  obtain ⟨f, lam, hF⟩ := o.frames L Ω F t hB hg ρ r _ _ ξ hFrameHyp b S M P w io hP hA
  obtain ⟨c, hc⟩ := o.generators4 L Ω F t hB hg ρ r _ _ ξ hFrameHyp b S M P w io hP hA f lam hF
  obtain ⟨la, hl⟩ := h1 L Ω F t hB hg ρ r _ _ ξ hFrameHyp b S M P w io hP hA ω N k hk
  obtain ⟨g1, g2⟩ := h2 L Ω F t hB hg E.X b S M hP.model P hP N G k hN hG hk.other4 fun β => (hk.one β).2
  obtain ⟨d, d', hd⟩ := h4 L Ω F t hB hg ρ r _ _ ξ hFrameHyp b S M P w io hP hA f lam _ _ k ω la (t - algebraMap L Ω c) hF g1
    ⟨g1.coneGenerators, fun β => (hk.one β).1, g2⟩ hl
  have a : ∀ {p}, ForAllLocalPackages p → p L Ω F t ρ r (E.changeBasis m) ξ b.1 S M P ω (N * N) N d d' :=
    fun h => h L Ω F t hB hg ρ r _ _ ξ hFrameHyp b S M P w io hP hA f lam _ N _ k ω la c d d' hF g1 hc hN hk hl hd
  obtain ⟨μ, 𝒱, hμ⟩ := a packageCount
  exact ⟨_, _, shiftCorrespondence L Ω F t hB hg ρ r E η ξ hE m hm _ N b d d' y
    ⟨⟨(a h5).1, (a h5).2, (a exposedVanishing).1, (a exposedVanishing).2⟩, _, μ, 𝒱, a dropBound y hy, hμ⟩⟩

theorem global_bound_of_local_drop_of_inputs (o : AuxiliaryHypotheses) (it : IntersectionPairingExistence) (h3 : GrowthApproximationInFirstMoment) (h4 : UniformGrowthWitnessExistence) (packageCount : PointedCurveExistence) (basisInvariance : LogarithmicDataOfExtension) (hR : DivisorConeGeneration)
    (shiftCorrespondence : WideScaleLogarithmicReduction) (h12 : NefPairingStatement) (h13 : SelfIntersectionBoundOfNonnegFlagDegrees) : GlobalBoundOfLocalDrop := by
  intro L Ω F _ _ _ _ _ _ t hB hg C r ξ d₀ a hd hL ha hk φ hφ hc
  obtain ⟨ρ, E, η, hX, hE, hκ⟩ := o.finiteness8 L Ω F t hB hg C r ξ d₀ a hd hL ha hk
  obtain ⟨K, _, _, _, _, hK, hn, A, A', hA, hA'⟩ : ∃ (K : Type) (_ : Field K) (_ : Algebra Ω K) (_ : Algebra F K)
      (_ : IsScalarTower Ω F K), FunctionFieldBase Ω (algebraMap F K E.X.x) ∧ 0 < finrank Ω⟮E.X.x⟯ F ∧
      ∃ A A', DerivationPair L t (algebraMap F K E.X.x) A A' ∧
        ∀ f, A (algebraMap F K f) = algebraMap F K (E.a f) ∧ A' (algebraMap F K f) = algebraMap F K (E.X.D f) :=
    ⟨AlgebraicClosure F, _, _, _, inferInstance, o.closure L Ω F t hB hg ρ r E η ξ hE⟩
  have := hK.closed
  obtain ⟨B, hI⟩ := it L Ω K t _ hB hK
  have hGenusProp := o.k.hMoment3 hB
  have hχ : (0 : ℝ) < 2 * genus2 Ω F - 2 := by
    have : (2 : ℝ) ≤ genus2 Ω F := by exact_mod_cast hg
    linarith
  set χ : ℝ := 2 * genus2 Ω F - 2 with hChiDeriv
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨y, n, N, hN, hy, hnSpec, hex⟩ := h3 L Ω F t hB hg ρ r E η ξ hE φ (ε / 2) hφ (hX ▸ hc) (by positivity)
  obtain ⟨d, d', hG⟩ := h4 L Ω F t hB hg ρ r E η ξ hE y n N hN hy hex
  obtain ⟨b₀⟩ := o.k.nonempty_scaled_point hB
  have hadm := (hG b₀).1.adm
  obtain ⟨ν, hν, hball⟩ := o.genSpec L Ω t hB F ρ d hadm.base.1 hadm.base.2
  have hNuSpec := o.logSummable L Ω t hB ρ ν hν E.κ fun b => by
    obtain ⟨c, hc⟩ := (hG b).1.hPreserved3
    exact ⟨c, fun v hWitness => hc v ((hball b v).1 hWitness)⟩
  obtain ⟨-, hls, hl⟩ := o.matrixNormDrop L Ω t hB ρ ν hν r E.Ξ
  obtain ⟨n', π, κ', ν', hν', hle, hκ', hPi, hst, hChiIneq⟩ :=
    o.flags L Ω t hB ρ ν hν r E.Ξ E.κ (ε / 2 / χ) hκ hNuSpec (by positivity)
  have s1 : IsAdmissiblePlaceFunction ((N ^ 2 / 3 : ℝ) • y) := hGenusProp.map₂ (fun u _ => (N ^ 2 / 3 : ℝ) * u) y y (by simp) hy hy
  have s2 : IsAdmissiblePlaceFunction ((-χ * N ^ 2 / 3) • matrixNormDrop ν E.Ξ) :=
    hGenusProp.map₂ (fun u _ => (-χ * N ^ 2 / 3) * u) _ _ (by simp) hls hls
  have hz := hGenusProp.map₂ (fun u v => u + v) _ _ (by simp) s1 s2
  have hm := hGenusProp.linear2.add _ _ s1 s2
  rw [hGenusProp.linear2.smul _ _ hy, hGenusProp.linear2.smul _ _ hls] at hm
  obtain ⟨m1, hmCond, hmSpec⟩ := packageCount L Ω F t hB hg ρ r E η ξ hE (_ + _) n d hz hadm fun b => by
    obtain ⟨z, μ, 𝒱, ⟨m, m', p1, p2, hPairCond, hPairSpec⟩, hFiberSpec⟩ := (hG b).2
    refine ⟨_, μ, 𝒱, ?_, hFiberSpec⟩
    have := hl b m m' (fun v hWitness => p1 v ((hball b v).1 hWitness)) (fun j => ⟨(hball b _).2 (p2 j).1, (p2 j).2⟩) hPairCond
    have := mul_le_mul_of_nonneg_left this hχ.le
    have := mul_le_mul_of_nonneg_left (show z ≤ (y b - χ * matrixNormDrop ν E.Ξ b) / 3 by linarith) (sq_nonneg (N : ℝ))
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  obtain ⟨auxObj, P, G, G', Ψ, hS⟩ := basisInvariance L Ω F t hB hg ρ r E η ξ hE _ hK B hI A A' n N d d' hN hA' (fun b => (hG b).1)
    _ π κ' ν' hν' (fun b v hWitness => (hle b v).trans ((hball b v).2 hWitness)) hκ' hPi
  have hU := o.vert L Ω F t hB hg ρ r E η ξ hE _ hK B hI n d (_ + _) 0 hadm hz auxObj m1 hmCond hmSpec
  obtain ⟨r1, r2, hrSpec, -⟩ := hR K
  have hNPosRat : (0 : ℚ) < N := by exact_mod_cast hN
  have hN1 : (0 : ℚ) ≤ 1 - 1 / N := by
    rw [sub_nonneg, div_le_one hNPosRat]
    exact_mod_cast hN
  have q0 : ∀ q : ℚ, 0 ≤ q → IsPolarizedBound (q • eval2 K t) := fun q hq => hrSpec q _ hq (r1 _ _)
  have hShiftDivProp : IsPolarizedBound (c1_2 t K E + (E.k / 3 : ℚ) • eval2 K t) := by
    convert hrSpec (1 / 3) _ (by norm_num) (r1 _ (algebraMap F K ∘ fun q : E.l => q.1)) using 1
    rw [c1_2]
    module
  have hCombDivProp : IsPolarizedBound (hCompatR2 K d - (1 / N : ℚ) • generatorDefectDivisor t K E d + (c1_2 t K E + (E.k / 3 : ℚ) • eval2 K t)) := by
    convert r2 _ _ (hrSpec _ _ hN1 (r2 (hCompatR2 K d) _ (r1 _ _) hShiftDivProp)) (hrSpec (1 / N) _ (by positivity)
      (r2 _ _ (r1 _ (algebraMap F K ∘ fun i : d => i.1.g.2)) (q0 (E.k / 3) (by positivity)))) using 1
    rw [generatorDefectDivisor]
    module
  obtain ⟨H, H', D', e, hS', hsub⟩ := shiftCorrespondence L Ω _ t _ hB hK A A' hA _ κ' ν' P G G' Ψ N _ _ _ _ hS hShiftDivProp hCombDivProp
  have hBoundB := (h12 L Ω _ t _ hB hK B hI).1
  have hNPosReal : (0 : ℝ) < N := by exact_mod_cast hN
  have e1 := h13 L Ω _ t _ hB hK A A' hA n' κ' ν' P H _ _ _ hS' B
    ((1 / 3 * mean2 y + -χ / 3 * mean2 (matrixNormDrop ν E.Ξ)) / finrank Ω⟮E.X.x⟯ F) H' _ hI
    ⟨?_, hU.hFormTensor, hU.hFiberIsotropic, hU.fL, hU.riemannRochSpace2, by simp [hU.hFiberOrth], ?_, by simp [hU.hBaseOrth], ?_⟩
    (hBoundB _ (r2 _ _ hCombDivProp (q0 e (by positivity)))) hsub hst
  · obtain ⟨-, -, e2⟩ := o.horizontal L Ω F t hB hg ρ r E η ξ hE _ hK B hI
    have hBoundC := o.volume4 L Ω F t hB hg ρ r E η ξ hE _ hK B hI C hX.symm
    have hn' : (0 : ℝ) < finrank Ω⟮E.X.x⟯ F := by exact_mod_cast hn
    have hScaledIneq := mul_le_mul_of_nonneg_left e1 hn'.le
    rw [mul_add, mul_left_comm, e2, mul_left_comm, mul_div_cancel₀ _ hn'.ne'] at hScaledIneq
    have hChiScaledIneq := mul_le_mul_of_nonneg_right hChiIneq hχ.le
    rw [add_mul, div_mul_cancel₀ _ hχ.ne'] at hChiScaledIneq
    linarith
  · convert hBoundB _ (r2 _ _ (r2 (hCompatR2 K d) _ (r1 _ _) hShiftDivProp) (q0 e (by positivity))) using 1
    module
  · have := hU.hOrthD
    simp only [Nat.cast_zero, zero_smul, add_zero] at this
    simp [this, hU.hBaseOrth, hU.hFiberOrth]
  · have := hU.hSelfPairingGe
    rw [hm] at this
    have e : B ((1 / N : ℚ) • generatorDefectDivisor t K E d) ((1 / N : ℚ) • generatorDefectDivisor t K E d) = B (generatorDefectDivisor t K E d) (generatorDefectDivisor t K E d) / N ^ 2 := by
      simp only [map_smul, LinearMap.smul_apply, Rat.smul_def]
      push_cast
      ring
    rw [e, le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) this
    ring

theorem global_bound_of_auxiliary_estimates (exponent_choice_holds : TangentSolutionStep) (base_indicator_bound_holds : ScaleExistenceStep) (differential_powers_of_jacobian_holds : PowerAndSignedTwistBoundsOfInputs) (separated_by_points_proof : SeparatedByPointsStep)
    (lift_step_proof : liftStep5) (lift_step_holds2 : LocalGeneratorsStep) (prefix_scale_bound_holds : PencilMembershipStep) (scaled_drop_estimate_holds : PackageAdmissibleStep)
    (scale_constraint_step_holds : PackageWeightsStep) (package_drop_bound_proof : PackageDropStep) (weighted_divisor_step_holds : PackageCountStep) (shift_compatible_holds : ShiftCompatibleStep)
    (gap_change_proof : GapChangeCriterionOfInputs) (monotonicity_proof : monotoneSubadditiveReduction) (scaling_invariance_proof : InfiniteDepthScalingOfInputs) (plain_facts_proof : CofiniteExtensionDataOfInputs) (large_defect_reduction2 : BoundednessReduction)
    (growth_approximation_of_inputs : GrowthApproximationOfInputs) (growth_bound_of_local_witnesses : globalModelReduction) (pointed_curve_existence_of_inputs : PointedCurveExistenceOfInputs) (logarithmic_data_of_extension_inputs : LogarithmicDataOfExtensionInputs) (finite_sup_bounded_closure : DivisorConeGenerationStatement)
    (finite_span_combination : FiniteSpanCombinationStatement) (wide_scale_reduction_of_inputs : WideScaleReductionOfInputs) (nef_pairing_proof : NefPairingStep) (no_concentration_proof : SelfIntersectionBoundOfInputs) :
    AuxiliaryHypotheses → IntersectionPairingExistence → LeadingDivisorExistence → LeadingDivisorQuadraticBound → GlobalBoundOfLocalDrop := fun o it state hQuadBound =>
  global_bound_of_local_drop_of_inputs o it (growth_approximation_of_inputs o (exponent_choice_holds o) (zero_of_forall o (base_indicator_bound_holds o) (differential_powers_of_jacobian_holds o) (lift_step_holds2 o (separated_by_points_proof o) (lift_step_proof o))
    (scaled_drop_estimate_holds o) (scale_constraint_step_holds o (prefix_scale_bound_holds o)) (package_drop_bound_proof o) (weighted_divisor_step_holds o) (shift_compatible_holds o)) (gap_change_proof o))
    (growth_bound_of_local_witnesses o (gap_change_proof o) (monotonicity_proof o) (scaling_invariance_proof o) (plain_facts_proof o) (large_defect_reduction2 o)) (pointed_curve_existence_of_inputs o) (logarithmic_data_of_extension_inputs o) finite_sup_bounded_closure
    (wide_scale_reduction_of_inputs o finite_sup_bounded_closure finite_span_combination) (nef_pairing_proof o) (no_concentration_proof o state hQuadBound (nef_pairing_proof o))

end ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly.IsAdmissible9
