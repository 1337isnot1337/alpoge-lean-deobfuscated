/- Reading edition
Builds analytic frame expansions in theta coordinates from height and Wronskian
hypotheses, and constructs equivariant chart data whose frame transforms through the group
representation.
-/

import P.PureShimura.J.JacobianWronskianAndAutomorphy
import P.PureShimura.D.DischargedHypothesesAssembly
set_option autoImplicit false
noncomputable section
namespace MixedShimura3.A
open Matrix Complex Filter Topology Metric PureShimura2
open Siegel2.AnalyticUniformization (matrixAnalyticOn isAlgebraicOver EntrywiseMem)
open PureShimura2.FunctionalTranscendence hiding Uniform2 LocalChartModel
open PureShimura2.EntrywiseAnalyticAt (domainActionMatrix)
variable {D : Datum2} {c : ThetaCoordinateChange D} {M : ℕ} {a : D.level2 M → (Fin c.N → ℂ) → Fin c.N → ℂ}

theorem exists_analytic_frame_expansion (hFrame33 : EntrywiseAnalyticAt.existsEquivariantMatrixForm) (hFinMod : DefiningMatrixHeightBound) (bounded_wronskian_power_expansion : BoundedWronskianPowerExpansion) {ρ WeightControlled AdmissibleSubspaceSequence} (hWeightCtrl : IsCompatibleChartData c M a ρ WeightControlled AdmissibleSubspaceSequence)
    (h₁ : ∀ γ, ∀ v ∈ c.Ω, a γ v ∈ c.Ω ∧ AnalyticAt ℂ (a γ) v) {κ : Type} [Fintype κ] {θ : Vec2 D.n ℝ → κ → ℂ} {𝒯} (hM : 0 < M)
    (h3 : 3 ∣ M) (hB : D.Base M θ 𝒯) (c₀ : κ) (f : Fin c.N → κ) {v1} (hv1 : v1 ∈ c.Ω) :
    ∃ (G : (Fin c.N → ℂ) → SquareMatrix D.n ℂ) (h : (Fin c.N → ℂ) → ℂ), matrixAnalyticOn ℂ G {v ∈ c.Ω | θ (c.pt v) c₀ ≠ 0} ∧ AnalyticOnNhd ℂ h c.Ω ∧
      (∀ v ∈ c.Ω, (1 - D.bracket2 (c.pt v)) * G v * D.bracket2 D.y₀ = 0 ∧ ∀ γ, G (a γ v) = domainActionMatrix D γ.1 * G v) ∧
      (θ (c.pt v1) c₀ ≠ 0 → IsUnit (base_scale_input (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) v1).det → h v1 ≠ 0) ∧
      (∀ v ∈ c.Ω, h v ≠ 0 → IsUnit (base_scale_input (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) v).det ∧
        IsUnit (G v).det) ∧ ∀ k i l, ∃ Q Q' : MvPolynomial κ ℂ, ∀ v ∈ c.Ω, h v ≠ 0 →
        AnalyticAt ℂ (fun y => coordinateDerivativeMatrix (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) G k y i l) v ∧
        MvPolynomial.eval (Siegel2.F.embed2 θ c₀ (c.pt v)) Q' ≠ 0 ∧
        coordinateDerivativeMatrix (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) G k v i l =
          MvPolynomial.eval (Siegel2.F.embed2 θ c₀ (c.pt v)) Q * (MvPolynomial.eval (Siegel2.F.embed2 θ c₀ (c.pt v)) Q')⁻¹ := by
  obtain ⟨𝓗, hH, hLiftToFamily, -, hPeriodModelAux⟩ := hFinMod D c
  have hPointMem := fun v hWitness => (c.bij.1 v hWitness).1
  have hAnalytic2 : ∀ F ∈ 𝓗, AnalyticOnNhd ℂ F c.Ω := fun F h =>
    ((hPeriodModelAux _).1 ((hH F).1 h).1).congr c.op.1 fun v hWitness => congrArg F (c.bij.1 v hWitness).2
  have up : ∀ φ ∈ D.polynomialGrowthFunctions, (fun v => φ (c.pt v)) ∈ 𝓗 := fun φ h =>
    (hH _).2 (mem_polynomialGrowth_of_eqOn h fun y hy => congrArg φ (c.bij.2 y hy).2.1)
  have f1 : ∀ {w φ}, D.IsAutomorphicForm M w φ → IsAutomorphicOfWeight a 𝓗 w fun v => φ (c.pt v) := fun {_ φ} h => ⟨up _ h.1, fun γ v hWitness =>
    (congrArg φ (hWeightCtrl.point2 γ hWitness)).trans (h.2 _ γ.2 _ (hPointMem v hWitness))⟩
  obtain ⟨k₀, hWeightCondition, full⟩ := hB.full
  have f2 : ∀ {w F}, IsAutomorphicOfWeight a 𝓗 (k₀ * w) F → ∃ Q : MvPolynomial κ ℂ, ∀ v ∈ c.Ω, θ (c.pt v) c₀ ≠ 0 →
      F v = θ (c.pt v) c₀ ^ w * MvPolynomial.eval (Siegel2.F.embed2 θ c₀ (c.pt v)) Q := fun {w F} x => by
    obtain ⟨Q, hDerivClosed, hInvariant16⟩ := (full w fun y => F (c.cd y)).1 ⟨(hH F).1 x.1, fun γ hγ y hy => by
      have := x.2 ⟨γ, hγ⟩ _ (c.bij.2 y hy).1
      rwa [(hWeightCtrl.1 _ _).1, (c.bij.2 y hy).2.1] at this⟩
    refine ⟨Q, fun v hWitness n => ?_⟩
    rw [← MixedShimura2.AnalyticUniformization.toFiltration_smul2 hDerivClosed, ← congrArg F (c.bij.1 v hWitness).2, hInvariant16 _ (hPointMem v hWitness)]
    exact congrArg (MvPolynomial.eval · Q) (funext fun k => (mul_div_cancel₀ _ n).symm)
  have hThetaWeight : ∀ k, D.IsAutomorphicForm M k₀ fun y => θ y k := fun k => mul_one k₀ ▸ (full 1 _).2
    ⟨.X k, MvPolynomial.isHomogeneous_X ℂ k, fun y _ => (MvPolynomial.eval_X k).symm⟩
  have hThetaTransform : ∀ k γ, ∀ v ∈ c.Ω, θ (c.pt (a γ v)) k = D.idx5 (domainActionMatrix D γ.1) (c.pt v) ^ k₀ * θ (c.pt v) k := fun k => (f1 (hThetaWeight k)).2
  have hThetaRegularity := fun k => (f1 (hThetaWeight k)).1
  have hMatrixPointMapNeZero : ∀ γ : D.level2 M, ∀ v ∈ c.Ω, D.idx5 (domainActionMatrix D γ.1) (c.pt v) ≠ 0 := fun γ v hWitness z => hB.model.ne _ (hPointMem _ (h₁ γ v hWitness).1)
    (funext fun k => (hThetaTransform k γ v hWitness).trans (by rw [z, zero_pow hWeightCondition.ne', zero_mul]; rfl))
  obtain ⟨j, baseForm, g1, g2, hBaseFormAux⟩ := ((tendsto_id.const_mul_atTop' hWeightCondition).eventually (hFrame33 D M hM h3 _ (hPointMem _ hv1))).exists
  have hBaseFormTransform : ∀ γ, ∀ v ∈ c.Ω, baseForm (c.pt (a γ v)) = D.idx5 (domainActionMatrix D γ.1) (c.pt v) ^ (k₀ * j) • (domainActionMatrix D γ.1 * baseForm (c.pt v)) :=
    fun γ v hWitness => (congrArg baseForm (hWeightCtrl.point2 γ hWitness)).trans ((hBaseFormAux _ (hPointMem v hWitness)).2 _ γ.2)
  have mG : EntrywiseMem 𝓗 fun v => baseForm (c.pt v) := fun i l => up _ (g1 i l)
  obtain ⟨auxForm, hAuxForm, hAuxFormOnThetaNeZero⟩ : ∃ auxForm, IsAutomorphicOfWeight a 𝓗 ((c.N + 1) * k₀ + 1) auxForm ∧ ∀ v ∈ c.Ω, θ (c.pt v) c₀ ≠ 0 →
      auxForm v = θ (c.pt v) c₀ ^ (c.N + 1) * (base_scale_input (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) v).det :=
    ⟨_, f1 (bounded_wronskian_power_expansion D c M k₀ (fun i y => θ y (Fin.cons (α := fun _ => κ) c₀ f i)) fun i => hThetaWeight _), fun v hWitness n => by
      rw [(c.bij.1 v hWitness).2]
      exact det_jacobian_eq_pow_mul (hAnalytic2 _ (hThetaRegularity c₀) v hWitness) (fun k => hAnalytic2 _ (hThetaRegularity (f k)) v hWitness) n rfl fun _ => rfl⟩
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hWeightCondition.ne'
  obtain ⟨h, w, hWeightedForm, hFormAux⟩ : ∃ h w, IsAutomorphicOfWeight a 𝓗 ((k' + 1) * w) h ∧
      ∀ v, h v = (baseForm (c.pt v)).det ^ 2 * θ (c.pt v) c₀ * auxForm v ^ (k' + 1) :=
    ⟨_, j * (D.n * 2) + 1 + ((c.N + 1) * (k' + 1) + 1), _root_.cast (congrArg (IsAutomorphicOfWeight a 𝓗 · _) (by ring))
      (((IsAutomorphicOfWeight.det mG hBaseFormTransform).mul (f1 (hThetaWeight c₀))).mul (hAuxForm.pow (k' + 1))), fun _ => rfl⟩
  clear f1 hThetaWeight full hH hPeriodModelAux up hFrame33 hFinMod bounded_wronskian_power_expansion
  obtain ⟨𝓠, le, hDerivClosed, hInvariant16⟩ := rescaleUnit c.op.1 hAnalytic2 hLiftToFamily hWeightedForm.1
  obtain ⟨m1, hBaseFormSpec, hBaseFormBound⟩ := quotient_algebra_memberships (j := j) (G := fun v => baseForm (c.pt v)) (fun φ x => (hDerivClosed φ x).2.1) hInvariant16 (le (hThetaRegularity c₀))
    (fun k => le (hThetaRegularity (f k))) (fun i l => le (mG i l)) (le hAuxForm.1) hFormAux hAuxFormOnThetaNeZero
  have n1 : ∀ v, h v ≠ 0 → θ (c.pt v) c₀ ≠ 0 := fun v n => right_ne_zero_of_mul (left_ne_zero_of_mul (hFormAux v ▸ n))
  have hThetaPowAndDetNeZero : ∀ v ∈ c.Ω, h v ≠ 0 → (θ (c.pt v) c₀ ^ j ≠ 0 ∧ (baseForm (c.pt v)).det ≠ 0) ∧
      IsUnit (base_scale_input (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) v).det ∧
      IsUnit ((θ (c.pt v) c₀ ^ j)⁻¹ • baseForm (c.pt v)).det := fun v hWitness n => by
    have x := pow_ne_zero j (n1 v n)
    have y := n1 v n
    rw [hFormAux, hAuxFormOnThetaNeZero v hWitness y] at n
    have z := (pow_ne_zero_iff two_ne_zero).1 (left_ne_zero_of_mul (left_ne_zero_of_mul n))
    exact ⟨⟨x, z⟩, (right_ne_zero_of_mul ((pow_ne_zero_iff k'.succ_ne_zero).1 (right_ne_zero_of_mul n))).isUnit,
      ((det_smul _ _).trans_ne (mul_ne_zero (pow_ne_zero _ (inv_ne_zero x)) z)).isUnit⟩
  have hNormalizedFormTransform : ∀ γ, ∀ y ∈ c.Ω, (θ (c.pt (a γ y)) c₀ ^ j)⁻¹ • baseForm (c.pt (a γ y)) = domainActionMatrix D γ.1 * (θ (c.pt y) c₀ ^ j)⁻¹ • baseForm (c.pt y) :=
    fun γ y hy => by
      rw [hBaseFormTransform γ y hy, hThetaTransform c₀ γ y hy, mul_pow, ← pow_mul, mul_smul_comm, smul_smul, _root_.mul_inv_rev,
        inv_mul_cancel_right₀ (pow_ne_zero ((k' + 1) * j) (hMatrixPointMapNeZero γ y hy))]
  refine ⟨fun v => (θ (c.pt v) c₀ ^ j)⁻¹ • baseForm (c.pt v), h, fun i l v hWitness =>
    ((hAnalytic2 _ (pow_mem (hThetaRegularity c₀) j) v hWitness.1).inv (pow_ne_zero j hWitness.2)).mul (hAnalytic2 _ (mG i l) v hWitness.1), hAnalytic2 _ hWeightedForm.1,
    fun v hWitness => ⟨by rw [mul_smul_comm, smul_mul_assoc, (hBaseFormAux _ (hPointMem v hWitness)).1, smul_zero], (hNormalizedFormTransform · v hWitness)⟩, fun x y => ?_,
    fun v hWitness n => (hThetaPowAndDetNeZero v hWitness n).2, fun k i l => ?_⟩
  · rw [hFormAux, hAuxFormOnThetaNeZero v1 hv1 x]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ g2) x) (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ x) y.ne_zero))
  obtain ⟨a1, -, e, F, mF, hFSpec⟩ := hDerivClosed _ (hBaseFormBound k i l)
  obtain ⟨Q', p2⟩ := f2 (mul_assoc (k' + 1) w (e + 1) ▸ hWeightedForm.pow (e + 1))
  obtain ⟨Q, p1⟩ := f2 (mul_assoc (k' + 1) w (e + 1) ▸ hWeightedForm.mul_left_of_invariant_quotient mF hFSpec fun γ v hWitness n => by
    have n' : h (a γ v) ≠ 0 := (hWeightedForm.2 γ v hWitness).trans_ne (mul_ne_zero (pow_ne_zero _ (hMatrixPointMapNeZero γ v hWitness)) n)
    have k := fun u hu z => And.intro (hThetaPowAndDetNeZero u hu z).2.1 (And.intro (hThetaPowAndDetNeZero u hu z).2.2
      (And.intro (fun k => (hDerivClosed _ (m1 k)).1 u hu z) fun i l => (hDerivClosed _ (hBaseFormSpec i l)).1 u hu z))
    refine ⟨(h₁ γ v hWitness).1, n', congrFun (congrFun (relationCoeff_invariant_under_map (z := domainActionMatrix D γ.1) (h₁ γ v hWitness).2.differentiableAt
      (by rintro _ (rfl | rfl); exacts [k _ hWitness n, k _ (h₁ γ v hWitness).1 n'])
      (mem_of_superset (c.op.1.mem_nhds hWitness) fun y hy => ⟨hNormalizedFormTransform γ y hy, fun k => ?_⟩) _) i) l⟩
    beta_reduce
    rw [hThetaTransform _ γ y hy, hThetaTransform _ γ y hy, mul_div_mul_left _ _ (pow_ne_zero _ (hMatrixPointMapNeZero γ y hy))])
  refine ⟨Q, Q', fun v hWitness n => ?_⟩
  have nz := right_ne_zero_of_mul ((p2 v hWitness (n1 v n)).symm.trans_ne (pow_ne_zero (e + 1) n))
  refine ⟨a1 v hWitness n, nz, (eq_mul_inv_iff_mul_eq₀ nz).2 (mul_left_cancel₀ (pow_ne_zero (w * (e + 1)) (n1 v n)) ?_)⟩
  rw [← p1 v hWitness (n1 v n), mul_left_comm, ← p2 v hWitness (n1 v n), Pi.mul_apply, Pi.pow_apply, ← hFSpec v hWitness n, pow_succ, mul_assoc]

theorem exists_equivariant_chart (ch : N.BoundedFrobeniusPrime) (aut : N.domainAutomorphismProperties) (hFrame33 : EntrywiseAnalyticAt.existsEquivariantMatrixForm) (hFinMod : DefiningMatrixHeightBound) (bounded_wronskian_power_expansion : BoundedWronskianPowerExpansion) : ForAllGaloisExtensions fun D M g pt _ _ =>
    ∀ (κ : Type) [Fintype κ] (θ : Vec2 D.n ℝ → κ → ℂ) 𝒯 (U : FunctionalTranscendence.Uniform2 g (Option κ)) P c₀ (f : FunctionalTranscendence.archimedeanSum g → κ), 0 < M → 3 ∣ M → D.Base M θ 𝒯 →
    FunctionalTranscendence.IsDefiningPrime U P → (∀ v ∈ U.Ω, θ (pt v) c₀ ≠ 0 ∧ ∀ k, U.x v (some k) = Siegel2.F.embed2 θ c₀ (pt v) k) → ∀ v1 ∈ U.Ω,
      Function.Injective (fderiv ℂ (fun y p => U.x y (some (f p))) v1) → ∃ C : FunctionalTranscendence.LocalChartModel U v1, (C.f = fun p => some (f p)) ∧
        C.μ = 1 ∧ ∀ γ, ∀ v ∈ U.Ω, C.baseForm (FunctionalTranscendence.act5 γ v) = FunctionalTranscendence.repMatrix ℂ γ * C.baseForm v := by
  intro D c M a ρ WeightControlled AdmissibleSubspaceSequence h₁ h₂ hWeightCtrl κ _ θ 𝒯 U P c₀ f hM h3 hB hP hU v1 hv1 inj
  have sub : ∀ v ∈ U.Ω, v ∈ c.Ω := U.boundary_condition_of_approx 1 (one_mem _)
  obtain ⟨G, h, a1, a3, hScaledNLeKTwoPowT, hAMulNLeTagCapacity, hFirstIndexCardLeTwoPowT, hFirstCostLeSize⟩ := exists_analytic_frame_expansion hFrame33 hFinMod bounded_wronskian_power_expansion hWeightCtrl
    (fun γ v hWitness => ⟨((h₁ v hWitness).2 γ).1, ((h₁ v hWitness).2 γ).2.1⟩) hM h3 hB c₀ f (sub _ hv1)
  have hCoordFderiv : ∀ v ∈ U.Ω, ∀ k w, fderiv ℂ (fun y => U.x y (some (f k))) v w =
      (base_scale_input (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) v *ᵥ w) k := fun v hWitness k w =>
    (DFunLike.congr_fun (Filter.EventuallyEq.fderiv_eq (𝕜 := ℂ) (mem_of_superset (U.isOpen.mem_nhds hWitness)
      fun y hy => (hU y hy).2 (f k))) w).trans (fderiv_eq_jacobian_mulVec (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) v w k)
  have hFderivInjectiveIff : ∀ v ∈ U.Ω, Function.Injective (fderiv ℂ (fun y p => U.x y (some (f p))) v) ↔
      IsUnit (base_scale_input (fun k y => θ (c.pt y) (f k) / θ (c.pt y) c₀) v).det := fun v hWitness => by
    rw [fderiv_pi fun p => (analyticAt_pi_iff.1 (U.hAnalytic2 v hWitness) _).differentiableAt, ← isUnit_iff_isUnit_det,
      ← mulVec_injective_iff_isUnit]
    exact iff_of_eq (congrArg _ (funext fun w => funext fun k => hCoordFderiv v hWitness k w))
  have al : ∀ l, isAlgebraicOver {v ∈ U.Ω | h v ≠ 0} (fun v p => U.x v (some (f p))) fun v => U.x v l := fun l =>
    (exists_poly_eval_ne_zero imported_curve_input common_relation_divisibility paired_row_product2 binary_field_input2 integral_scaling_height _ _ U P (fun p => some (f p)) hP l).imp fun _ z => ⟨z.1, fun v hWitness => z.2 v hWitness.1⟩
  have eq : ∀ γ, ∀ v ∈ U.Ω, G (FunctionalTranscendence.act5 γ v) = FunctionalTranscendence.repMatrix ℂ γ * G v := fun γ v hWitness => by
    rw [act_of_mem γ (sub v hWitness)]
    exact ((hScaledNLeKTwoPowT v (sub v hWitness)).2 γ).trans (congrArg (fun z : SquareMatrix D.n ℤ => z.map (Int.cast : ℤ → ℂ) * G v) (hWeightCtrl.1 γ v).2.symm)
  refine ⟨⟨G, 1, fun p => some (f p), {v ∈ U.Ω | h v ≠ 0}, _, fun i l v hWitness => a1 i l v ⟨sub v hWitness, (hU v hWitness).1⟩,
    fun γ _ v hWitness => ⟨1, one_ne_zero, (eq γ v hWitness).trans (one_smul _ _).symm⟩,
    fun v hWitness => ?_, isOpen_iff_mem_nhds.2 fun v hWitness => Filter.Eventually.and (U.isOpen.mem_nhds hWitness.1)
      ((a3 v (sub v hWitness.1)).continuousAt.eventually_ne hWitness.2), ⟨hv1, hAMulNLeTagCapacity (hU _ hv1).1 ((hFderivInjectiveIff _ hv1).1 inj)⟩, fun _ hWitness => hWitness.1,
    fun v hWitness => (hFderivInjectiveIff v hWitness.1).2 (hFirstIndexCardLeTwoPowT v (sub v hWitness.1) hWitness.2).1, analyticOnNhd_const,
    fun v hWitness => ⟨one_ne_zero, (hFirstIndexCardLeTwoPowT v (sub v hWitness.1) hWitness.2).2.ne_zero⟩, fun k i l v hWitness => (hFirstCostLeSize k i l).elim fun _ x => x.elim fun _ y =>
      (y v (sub v hWitness.1) hWitness.2).1, fun v hWitness z => ?_, al, fun k i l => ?_⟩, rfl, rfl, eq⟩
  · have e := (hScaledNLeKTwoPowT v (sub v hWitness)).1
    have hWitness := sub v hWitness
    change (1 - D.bracket2 D.y₀) * AdmissibleSubspaceSequence.map (MvPolynomial.eval v) * G v * D.bracket2 D.y₀ = 0
    rw [mul_assoc, sub_mul, one_mul, sub_eq_zero] at e
    rw [(hWeightCtrl.2 v).2, ← c.co hWitness, mul_assoc, e, ← mul_assoc, projector_complement_vanishing ch aut (c.bij.1 v hWitness).1, zero_mul]
  · simp only [Pi.one_apply, _root_.inv_one, one_smul]
    exact (matrixDeriv_relation_decomposition (hFirstIndexCardLeTwoPowT v (sub v hWitness.1) hWitness.2).1 (hFirstIndexCardLeTwoPowT v (sub v hWitness.1) hWitness.2).2 z).trans
      (congrArg _ (Finset.sum_congr rfl fun k _ => congrArg (· • _) (hCoordFderiv v hWitness.1 k z).symm))
  · obtain ⟨Q, Q', p⟩ := hFirstCostLeSize k i l
    obtain ⟨r1, -, r2, hDerivativeAux, -⟩ := theta_translate_norm_bounds2 _ _ {v ∈ U.Ω | h v ≠ 0} fun v p => U.x v (some (f p))
    have ar : ∀ k, isAlgebraicOver {v ∈ U.Ω | h v ≠ 0} (fun v p => U.x v (some (f p))) fun v => Siegel2.F.embed2 θ c₀ (c.pt v) k := fun k =>
      (al (some k)).imp fun _ z => ⟨z.1, fun v hWitness => (congrArg _ ((hU v hWitness.1).2 k).symm).trans (z.2 v hWitness)⟩
    exact (r2 _ _ (r1 _ _ Q ar) (hDerivativeAux _ (r1 _ _ Q' ar) fun v hWitness => (p v (sub v hWitness.1) hWitness.2).2.1)).2.imp fun R z =>
      ⟨z.1, fun v hWitness => (congrArg _ (p v (sub v hWitness.1) hWitness.2).2.2).trans (z.2 v hWitness)⟩
end MixedShimura3.A
