/- Reading edition
Collects bounds for theta-type coordinate vectors, showing a coordinate dominating the
norm is nonzero, that dominance transfers between related vectors, and that dominated
points stay in a compact region.
-/

import P.PureShimura.C.CoreStatementsAndTheirImplications
import P.PureShimura.C.ComplexStructureProjectorAlgebra
import P.MixedShimura.R.RatioCoordinateInvarianceAndChartAssembly
import P.MixedShimura.E.ExponentialGrowthBoundsAndAlgebraicRelations
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FunctionalTranscendence
open Matrix Complex Filter Topology Metric Siegel2.AnalyticUniformization MixedShimura2.AnalyticUniformization
open Siegel2 (NonzeroScalarProportional HasTranscendenceDegreeAtMost)
open MixedShimura2.AnalyticUniformization.P (property_reindex algebraic_relation_reindex root_of_dvd_pow)

theorem exists_poly_eval_ne_zero (hUniformization2 : existsTranscendenceBasis) (hAnalyticInput3 : existsSeparableSystem) (f1 : pairedRowProduct) (f2 : BinaryField) (hCombined3 : IntegralScalingHeightBound) : SliceSubvarietyAndDimension := by
  intro G m _ U P f hDataZ j
  rcases U.Ω.eq_empty_or_nonempty with h0 | h0
  · exact ⟨1, one_ne_zero, by simp [h0]⟩
  obtain ⟨s, s1, s2⟩ := (hUniformization2 _ m (MvPolynomial.zeroLocus ℂ P) id).1 (hDataZ.2 ▸ h0.image _)
  let i : Fin s.card → m := fun a => (s.equivFin.symm a).1
  have t1 : isZariskiDenseOn (MvPolynomial.zeroLocus ℂ P) fun z => z ∘ i := property_reindex s1 s.equivFin.symm
  have t2 : ∀ j, isAlgebraicOver (MvPolynomial.zeroLocus ℂ P) (fun z => z ∘ i) fun z => z j := fun j =>
    algebraic_relation_reindex (s2 j) s.equivFin.symm
  choose R hRPos6 hR using t2
  obtain ⟨Q, hQ⟩ := hAnalyticInput3 _ (m ⊕ Empty) (Sum.elim R Empty.elim) (by rintro (j | j); exacts [hRPos6 j, j.elim])
  have hCoordinateEvalZero : ∀ z ∈ MvPolynomial.zeroLocus ℂ P, ∀ j, polyEvalAt (Q.P (.inl j)) (z ∘ i) (z j) = 0 := fun z hz j =>
    let ⟨_, _, k⟩ := hQ (.inl j)
    root_of_dvd_pow k (hR j z hz)
  obtain ⟨w0, σ, b1, hSigmaSpec⟩ := hCombined3 G m _ U Q _ i (by
    simp only [MvPolynomial.zeroLocus, Set.setOf_forall]
    exact isClosed_iInter fun p => isClosed_iInter fun _ =>
      isClosed_eq (MvPolynomial.continuous_eval p) continuous_const) hDataZ.2.subset hCoordinateEvalZero fun w hw => by
    obtain ⟨z, hOneLeZ2, hZSpec⟩ := f1 m _ _ i ⟨fun j => Q.P (.inl j), Q.h, Q.ne, fun j => Q.lc _, fun j => Q.sep _⟩
      t1 hCoordinateEvalZero w hw
    exact ⟨z, MvPolynomial.zeroLocus_anti_mono (MvPolynomial.le_vanishingIdeal_zeroLocus P) hOneLeZ2, hZSpec⟩
  have le : s.card ≤ Fintype.card (archimedeanSum G) := by
    have d1 : HasFDerivAt (Prod.fst ∘ σ) (fderiv ℂ (Prod.fst ∘ σ) w0) w0 :=
      (analyticAt_fst.comp b1).differentiableAt.hasFDerivAt
    have d2 := (AnalyticAt.pi fun a => analyticAt_pi_iff.1 (U.hAnalytic2 _ hSigmaSpec.self_of_nhds.1.2.1) (i a)
      ).differentiableAt.hasFDerivAt
    have d3 := (HasFDerivAt.comp (g := fun y a => U.x y (i a)) (f := Prod.fst ∘ σ) w0 d2 d1).unique
      ((hasFDerivAt_id w0).congr_of_eventuallyEq (hSigmaSpec.mono fun w hw => hw.2.2))
    have hFderivInj : Function.Injective (fderiv ℂ (Prod.fst ∘ σ) w0) := fun a b k => by
      have e1 := congrArg (fun L => L a) d3
      have e2 := congrArg (fun L => L b) d3
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at e1 e2
      rw [← e1, ← e2]
      exact congrArg _ k
    simpa using LinearMap.finrank_le_finrank_of_injective (f := (fderiv ℂ (Prod.fst ∘ σ) w0).toLinearMap) hFderivInj
  obtain ⟨k⟩ : Nonempty (Fin (s.card + 1) ↪ Option (archimedeanSum G)) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin, Fintype.card_option]; omega)
  obtain ⟨T, hTMem, hT⟩ := (f2 m _ P i hDataZ.1 t1 fun j => ⟨R j, hRPos6 j, hR j⟩).2
    fun a => MvPolynomial.X ((k a).elim j f)
  refine ⟨MvPolynomial.optionEquivLeft ℂ _ (MvPolynomial.rename k T), fun e => hTMem
    (MvPolynomial.rename_injective _ k.injective (((map_eq_zero_iff _ (AlgEquiv.injective _)).1 e).trans
      (map_zero _).symm)), fun v hWitness => ?_⟩
  have hOneLeZ2 := (MvPolynomial.mem_zeroLocus_iff.1 (hDataZ.2.superset ⟨v, hWitness, rfl⟩)) _ hT
  rw [polyEvalAt, ← MvPolynomial.optionEquivLeft_elim_eval, MvPolynomial.eval_rename, ← hOneLeZ2,
    MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_eq_eval]
  congr 2
  funext a
  rcases h : k a with _ | p <;> simp [h]

variable {D : Datum2} {c : ThetaCoordinateChange D} {M : ℕ}
theorem mem_polynomialGrowth_of_eqOn {f f' : Vec2 D.n ℝ → ℂ} (h : f ∈ D.polynomialGrowthFunctions) (e : ∀ y ∈ D.X, f' y = f y) : f' ∈ D.polynomialGrowthFunctions :=
  ⟨h.1.imp fun _ x => ⟨x.1, fun y hy => (e y hy).trans (x.2 y hy)⟩, h.2.imp fun _ x => x.imp fun _ z y hy => e y hy ▸ z y hy⟩
theorem IsCompatibleChartData.point2 {a ρ WeightControlled AdmissibleSubspaceSequence} (h : IsCompatibleChartData c M a ρ WeightControlled AdmissibleSubspaceSequence) (γ : D.level2 M) {v} (hWitness : v ∈ c.Ω) : c.pt (a γ v) = act2 γ.1 (c.pt v) := by
  rw [(h.1 γ v).1, (c.bij.2 _ (HasBoundedAnnihilatingPolynomial.arithmeticAction_mem_of_terms (HasBoundedAnnihilatingPolynomial.isAut_of_mem_congruence γ.2) (c.bij.1 v hWitness).1)).2.1]
theorem ThetaCoordinateChange.co (c : ThetaCoordinateChange D) {v} (hWitness : v ∈ c.Ω) : D.co D.y₀ (c.pt v) = c.B *ᵥ v := by
  rw [← (c.bij.2 _ (c.bij.1 v hWitness).1).2.2, (c.bij.1 v hWitness).2]
theorem isCompact_dominated_set {A κ : Type} [TopologicalSpace A] [T2Space A] [Fintype κ] {K : Set A} (hK : IsCompact K) {f : A → κ → ℂ}
    (hf : ContinuousOn f K) (𝒰 : Finset κ) (C : ℝ) : IsCompact {p ∈ K | ∀ k ∈ 𝒰, ‖f p‖ ≤ C * ‖f p k‖} :=
  hK.of_isClosed_subset (hf.preimage_isClosed_of_isClosed (t := {x : κ → ℂ | ∀ k ∈ 𝒰, ‖x‖ ≤ C * ‖x k‖}) hK.isClosed (by
    simp only [Set.setOf_forall]
    exact isClosed_biInter fun k _ => isClosed_le (by fun_prop) (by fun_prop))) fun _ h => h.1
theorem coord_ne_zero_of_norm_le_mul {κ : Type} [Fintype κ] {x : κ → ℂ} {C : ℝ} {k : κ} (h : ‖x‖ ≤ C * ‖x k‖) (n : x ≠ 0) : x k ≠ 0 := fun e =>
  n (norm_le_zero_iff.1 (by rwa [e, norm_zero, mul_zero] at h))
theorem norm_dominance_iff_of_rel {κ : Type} [Fintype κ] {x y : κ → ℂ} (p : NonzeroScalarProportional x y) {C : ℝ} {k : κ} : ‖y‖ ≤ C * ‖y k‖ ↔ ‖x‖ ≤ C * ‖x k‖ := by
  obtain ⟨s, hs, rfl⟩ := p
  rw [norm_smul, Pi.smul_apply, norm_smul, mul_left_comm, mul_le_mul_iff_right₀ (norm_pos_iff.2 hs)]
theorem exists_norm_bound_of_dominant (c : ThetaCoordinateChange D) (hM : 0 < M) {κ : Type} [Fintype κ] {θ : Vec2 D.n ℝ → κ → ℂ} {𝒯} {T 𝒰 : Finset κ} (hT : T ∈ 𝒯)
    (s : T ⊆ 𝒰) (C : ℝ) {a : D.NilpotentConeData} {Θ} (e : a.Ext M θ 𝒯 Θ) (n : ∀ p ∈ closedBall 0 1 ×ˢ (D.co D.y₀ '' a.K), Θ p ≠ 0) :
    ∃ R : ℝ, ∀ y ∈ a.set, (∀ k ∈ 𝒰, ‖θ y‖ ≤ C * ‖θ y k‖) → ‖y‖ ≤ R := by
  obtain ⟨e1, e2, η, hEtaSpec, hDualBound⟩ := e
  obtain ⟨B, hB⟩ := a.rowSchedule
  obtain ⟨b, hb⟩ := (isCompact_dominated_set ((isCompact_closedBall _ _).prod (a.hCompact2.1.image_of_continuousOn
    ((((continuous_const.matrix_mulVec continuous_id).comp_continuousOn c.hAnalytic2.2).congr
      fun y hy => (c.bij.2 y hy).2.2.symm).mono a.hCompact2.2))) e1.continuousOn 𝒰 C).exists_bound_of_continuousOn
    (f := fun p j => (p.1 j)⁻¹) (continuousOn_pi.2 fun j => ContinuousOn.inv₀ (by fun_prop) fun p hp z =>
      Finset.prod_ne_zero_iff.2 (fun k hk => coord_ne_zero_of_norm_le_mul (hp.2 k (s hk)) (n p hp.1)) (e2 p hp.1 T hT ⟨j, z⟩))
  refine ⟨B + ∑ j, M * b / 2 * ‖fun i => (a.N j i : ℝ)‖, fun y ⟨t, t0, x, hx, tr⟩ h => ?_⟩
  have M0 : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hNormExp : ∀ j, ‖Siegel2.ex (I * t j / (2 * M))‖ = Real.exp (-(Real.pi * (t j / M))) := fun j => by
    have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
    rw [← Complex.norm_exp_ofReal, Siegel2.ex]
    congr 2
    push_cast
    field_simp
    simp
  have p := (hDualBound x hx).self_of_nhdsWithin (a.hCompact2.2 hx) _ y (fun j => by simpa using (neg_neg_of_pos hEtaSpec).trans_le (t0 j)) tr
  have k := hb _ ⟨⟨mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => (hNormExp j).trans_le
    (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg Real.pi_pos.le (div_nonneg (t0 j) M0.le))))), x, hx, rfl⟩,
    fun k hk => (norm_dominance_iff_of_rel p).1 (h k hk)⟩
  refine (norm_le_add_norm_add y _).trans (add_le_add (hB t t0 x hx y tr) (norm_sum_le_of_le _ fun j _ => ?_))
  have hNormLe := (norm_le_pi_norm _ j).trans k
  rw [norm_inv, hNormExp, ← Real.exp_neg, neg_neg] at hNormLe
  have hAddOneLeExp := Real.add_one_le_exp (Real.pi * (t j / M))
  have hLeMulPi := le_mul_of_one_le_left (div_nonneg (t0 j) M0.le) (one_le_two.trans Real.two_le_pi)
  rw [norm_smul, Real.norm_of_nonneg (div_nonneg (t0 j) zero_le_two)]
  refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ((div_le_iff₀' M0).1 (by linarith)) zero_le_two) (norm_nonneg _)

theorem chart2 {κ : Type} [Fintype κ] {θ : Vec2 D.n ℝ → κ → ℂ} {𝒯} (hB : D.Base M θ 𝒯)
    (hA : ∀ k, AnalyticOnNhd ℂ (fun v => θ (c.pt v) k) c.Ω) {c₀ : κ} {v} (hWitness : v ∈ c.Ω) (h0 : θ (c.pt v) c₀ ≠ 0) :
    ∃ f : Fin c.N → κ, Function.Injective (fderiv ℂ (fun y p => Siegel2.F.embed2 θ c₀ (c.pt y) (f p)) v) := by
  classical
  obtain ⟨hab2, -, -, inj, -⟩ := c.op
  have hR : ∀ k, DifferentiableAt ℂ (fun y => Siegel2.F.embed2 θ c₀ (c.pt y) k) v := fun k =>
    ((hA k v hWitness).div (hA c₀ v hWitness) h0).differentiableAt
  obtain ⟨f, hf⟩ := exists_subfamily_separating
    (fun k => (fderiv ℂ (fun y => Siegel2.F.embed2 θ c₀ (c.pt y) k) v : (Fin c.N → ℂ) →ₗ[ℂ] ℂ)) fun z hz => by
      obtain ⟨ε, ε0, hε⟩ := Metric.eventually_nhds_iff_ball.1 ((show ContinuousAt (fun t : ℂ => v + t • z) 0 by
        fun_prop).eventually (hab2.mem_nhds (by simpa using hWitness)))
      have m : ∀ t ∈ ball (0 : ℂ) 1, v + t • (ε : ℂ) • z ∈ c.Ω := fun t ht => by
        rw [smul_smul]
        refine hε _ (mem_ball_zero_iff.2 ?_)
        rw [norm_mul, Complex.norm_of_nonneg ε0.le]
        exact mul_lt_of_lt_one_left ε0 (mem_ball_zero_iff.1 ht)
      replace hz : ∀ k, fderiv ℂ (fun y => Siegel2.F.embed2 θ c₀ (c.pt y) k) v ((ε : ℂ) • z) = 0 := fun k => by
        rw [map_smul]; exact smul_eq_zero_of_right _ (hz k)
      refine (smul_eq_zero.1 (?_ : (ε : ℂ) • z = 0)).resolve_left (ofReal_ne_zero.2 ε0.ne')
      generalize (ε : ℂ) • z = w at m hz
      by_contra w0
      have d : ∀ s, HasDerivAt (fun t : ℂ => v + t • w) w s := fun s => by
        simpa using ((hasDerivAt_id s).smul_const w).const_add v
      have hDerivLine : ∀ i s, HasDerivAt (fun t : ℂ => (c.B *ᵥ (v + t • w)) i) ((c.B *ᵥ w) i) s := fun i s => by
        simpa [mulVec_add, mulVec_smul] using ((hasDerivAt_id s).mul_const ((c.B *ᵥ w) i)).const_add ((c.B *ᵥ v) i)
      refine w0 (inj (funext fun i => ((hDerivLine i 0).congr_of_eventuallyEq (mem_of_superset (ball_mem_nhds 0 one_pos)
        fun t ht => congrFun (c.co (m t ht)) i)).deriv.symm.trans ((hB.theta_tangent_eq_zero_of_proportional (fun t => c.pt (v + t • w)) ⟨fun i t ht =>
          (hDerivLine i t).differentiableAt.differentiableWithinAt.congr (fun s hs => congrFun (c.co (m s hs)) i)
            (congrFun (c.co (m t ht)) i), fun t ht => (c.bij.1 _ (m t ht)).1, 1 / 2, by norm_num, fun e => w0 ?_⟩
          (fderiv ℂ (fun y => θ (c.pt y) c₀) v w / θ (c.pt v) c₀) (fun k => ?_) i).trans (by simp))))
      · have := congrArg c.cd e
        rw [(c.bij.1 _ (m _ (by norm_num))).2, (c.bij.1 _ (m _ (by norm_num))).2] at this
        simpa using this
      · have h3 : (fun y => θ (c.pt y) k) =ᶠ[𝓝 v] (fun y => Siegel2.F.embed2 θ c₀ (c.pt y) k) * fun y => θ (c.pt y) c₀ :=
          ((hA c₀ v hWitness).continuousAt.eventually_ne h0).mono fun y hy => (div_mul_cancel₀ _ hy).symm
        refine ((hA k v hWitness).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 (d 0) (by simp)).deriv.trans ?_
        rw [h3.fderiv_eq, fderiv_mul (hR k) (hA c₀ v hWitness).differentiableAt]
        simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, hz, zero_smul, add_zero]
        unfold Siegel2.F.embed2
        ring
  refine ⟨f, ?_⟩
  rw [fderiv_pi fun p => hR (f p)]
  exact (injective_iff_map_eq_zero _).2 fun z hz => hf z fun p => congrFun hz p

theorem span_le2 (hc : Lie.Comparison2) : UniformBoundsFromInputs := by
  intro hBase hWeight hPeriodModel D c M a ρ WeightControlled AdmissibleSubspaceSequence h₁ h₂ hSetImage κ _ θ 𝒯 hM hB T hT 𝒰 hSTrans c₀ hc₀
  classical
  obtain ⟨-, -, -, -, holomorphic⟩ := hPeriodModel D c
  obtain ⟨hab2, hOpSpec, -⟩ := c.op
  have hA : ∀ k, AnalyticOnNhd ℂ (fun v => θ (c.pt v) k) c.Ω := fun k => (holomorphic _).1 (hB.holomorphic k).1
  have chart2 := fun v => chart2 (v := v) (c₀ := c₀) hB hA
  have hπ : AnalyticOnNhd ℂ (fun v => ∏ k ∈ 𝒰, θ (c.pt v) k) c.Ω := fun v hWitness =>
    Finset.analyticAt_fun_prod _ fun k _ => hA k v hWitness
  have eΩ : c.Ω ∩ c.pt ⁻¹' nonvanishingLocus D.X θ 𝒰 = {v ∈ c.Ω | ∏ k ∈ 𝒰, θ (c.pt v) k ≠ 0} :=
    Set.ext fun v => and_congr_right fun hWitness => and_iff_right (c.bij.1 v hWitness).1
  have hThetaNeZero : ∀ v ∈ c.Ω ∩ c.pt ⁻¹' nonvanishingLocus D.X θ 𝒰, θ (c.pt v) c₀ ≠ 0 := fun v hWitness => Finset.prod_ne_zero_iff.1 hWitness.2.2 _ hc₀
  have pr : ∀ γ, ∀ v ∈ c.Ω, NonzeroScalarProportional (θ (c.pt v)) (θ (c.pt (a γ v))) := fun γ v hWitness =>
    (hB.sep _ (c.bij.1 v hWitness).1 _ (c.bij.1 _ ((h₁ v hWitness).2 γ).1).1).2 ⟨γ.1, γ.2, hSetImage.point2 γ hWitness⟩
  refine ⟨⟨⊤, c.Ω ∩ c.pt ⁻¹' nonvanishingLocus D.X θ 𝒰, fun v => ratioCoords2 θ c₀ 𝒰 (c.pt v), eΩ ▸ isOpen_iff_mem_nhds.2 fun v hWitness =>
      Filter.Eventually.and (hab2.mem_nhds hWitness.1) ((hπ v hWitness.1).continuousAt.eventually_ne hWitness.2), fun _ _ _ hWitness => hWitness.1,
    fun γ _ v hWitness => ?_, fun v hWitness => analyticAt_pi_iff.2 ?_,
    fun v hWitness => (chart2 v hWitness.1 (hThetaNeZero v hWitness)).elim fun f hf => ⟨fun p => some (f p), hf⟩, fun K hK => ?_⟩, rfl, rfl, rfl,
    fun v hWitness v' hv' h => ?_, eΩ ▸ hBase _ _ _ hab2 hOpSpec hπ, fun h0 => ?_, fun v hWitness => chart2 v hWitness.1 (hThetaNeZero v hWitness)⟩
  · rw [act_of_mem γ hWitness.1]
    obtain ⟨h3, h4⟩ := ratio_coords_invariant_of_relation c₀ 𝒰 (pr γ v hWitness.1)
    exact ⟨⟨((h₁ v hWitness.1).2 γ).1, (c.bij.1 _ ((h₁ v hWitness.1).2 γ).1).1, h3 hWitness.2.2⟩, h4⟩
  · rintro (_ | k)
    exacts [((hA c₀ v hWitness.1).pow _).div (hπ v hWitness.1) hWitness.2.2, (hA k v hWitness.1).div (hA c₀ v hWitness.1) (hThetaNeZero v hWitness)]
  · obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
    obtain ⟨𝒞, fin, hCSpec, low⟩ := hB.low
    choose! b hb using fun a ha => (low a ha).elim fun Θ x => exists_norm_bound_of_dominant c hM hT hSTrans ((2 + R) ^ (𝒰.card + 1)) x.1 x.2
    obtain ⟨b₀, b1⟩ := (fin.image b).bddAbove
    have sub : c.cd '' (closedBall 0 b₀ ∩ D.X) ⊆ c.Ω := by rintro _ ⟨y, hy, rfl⟩; exact (c.bij.2 y hy.2).1
    refine ⟨_, fun v hWitness => ⟨sub hWitness.1, (c.bij.1 v (sub hWitness.1)).1, Finset.prod_ne_zero_iff.2 fun k hk =>
      coord_ne_zero_of_norm_le_mul (hWitness.2 k hk) (hB.model.ne _ (c.bij.1 v (sub hWitness.1)).1)⟩, isCompact_dominated_set (f := fun v => θ (c.pt v))
      (((isCompact_closedBall 0 b₀).inter_right (hc _ _ _ D.mem).2.2.2.1).image_of_continuousOn
        (c.hAnalytic2.2.mono Set.inter_subset_right)) (continuousOn_pi.2 fun k => (hA k).continuousOn.mono sub) 𝒰
      ((2 + R) ^ (𝒰.card + 1)), fun v hWitness hx => ?_⟩
    obtain ⟨γ, hγ, q, hq, m⟩ := hCSpec _ hWitness.2.1
    have le : ∀ k ∈ 𝒰, ‖θ (c.pt (a ⟨γ, hγ⟩ v))‖ ≤ (2 + R) ^ (𝒰.card + 1) * ‖θ (c.pt (a ⟨γ, hγ⟩ v)) k‖ := fun k hk =>
      (norm_dominance_iff_of_rel (pr _ v hWitness.1)).2 (((theta_norm_le_ratio_bound hc₀ hWitness.2).2 k hk).trans (by gcongr; exact hR _ hx))
    refine ⟨⟨γ, hγ⟩, trivial, ?_⟩
    rw [act_of_mem _ hWitness.1]
    exact ⟨⟨_, ⟨mem_closedBall_zero_iff.2 ((hb q hq _ m (hSetImage.point2 ⟨γ, hγ⟩ hWitness.1 ▸ le)).trans (b1 ⟨q, hq, rfl⟩)),
      HasBoundedAnnihilatingPolynomial.arithmeticAction_mem_of_terms (HasBoundedAnnihilatingPolynomial.isAut_of_mem_congruence hγ) hWitness.2.1⟩, (hSetImage.1 ⟨γ, hγ⟩ v).1.symm⟩, le⟩
  · obtain ⟨γ, hγ, h1⟩ := (hB.sep _ hWitness.2.1 _ hv'.2.1).1 ⟨θ (c.pt v') c₀ / θ (c.pt v) c₀,
      div_ne_zero (hThetaNeZero _ hv') (hThetaNeZero _ hWitness), funext fun k => by
        have h3 : θ (c.pt v) k / _ = θ (c.pt v') k / _ := congrFun h (some k)
        rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, h3, div_mul_cancel₀ _ (hThetaNeZero _ hv')]⟩
    refine ⟨⟨γ, hγ⟩, trivial, ?_⟩
    rw [act_of_mem _ hWitness.1]
    exact ((hSetImage.1 ⟨γ, hγ⟩ v).1.trans ((congrArg c.cd h1).symm.trans (c.bij.1 v' hv'.1).2)).symm
  · obtain ⟨v0, hv0Mem : v0 ∈ c.Ω ∩ c.pt ⁻¹' nonvanishingLocus D.X θ 𝒰⟩ := h0
    obtain ⟨P, hP, hDataZ, hiff⟩ := (hWeight _ _ D.X θ 𝒰 _ hc₀).2 (fun x hx0 => hB.model.image x
      (Function.ne_iff.2 ⟨c₀, Finset.prod_ne_zero_iff.1 hx0 _ hc₀⟩) ⟨T, hT, Finset.prod_ne_zero_iff.2 fun k hk =>
        Finset.prod_ne_zero_iff.1 hx0 _ (hSTrans hk)⟩) D.X ⟨⟨∅, Set.empty_subset _, by simp⟩, ⟨_, hv0Mem.2.1⟩, by
        rintro _ _ ⟨𝒴, hYMem, rfl⟩ ⟨𝒵, hZMem, rfl⟩ hU
        refine or_iff_not_imp_left.2 fun hn y' hy' => ⟨hy', fun Φ' hPhi => ?_⟩
        obtain ⟨y, hy, hn⟩ := Set.not_subset.1 hn
        obtain ⟨Φ, hΦ, h0⟩ : ∃ Φ ∈ 𝒴, Φ y ≠ 0 := by
          by_contra h
          exact hn ⟨hy, fun Φ hΦ => by_contra fun h1 => h ⟨Φ, hΦ, h1⟩⟩
        have han : ∀ Ψ ∈ Siegel2.F.coordForm θ, AnalyticOnNhd ℂ (fun v => Ψ (c.pt v)) c.Ω := by
          rintro _ ⟨k, Q, -, -, rfl⟩ v hWitness
          exact AnalyticAt.aeval_mvPolynomial (fun k => hA k v hWitness) Q
        have := (han Φ' (hZMem hPhi)).eqOn_zero_of_preconnected_of_eventuallyEq_zero hOpSpec.isPreconnected (c.bij.2 y hy).1 (by
          filter_upwards [hab2.mem_nhds (c.bij.2 y hy).1, (han Φ (hYMem hΦ) _ (c.bij.2 y hy).1).continuousAt.eventually_ne
            (by rwa [(c.bij.2 y hy).2.1])] with v h1 h2
          exact ((hU (c.bij.1 v h1).1).resolve_left fun h3 => h2 (h3.2 Φ hΦ)).2 Φ' hPhi) (c.bij.2 y' hy').1
        rw [← (c.bij.2 y' hy').2.1]
        exact this⟩ ⟨_, hv0Mem.2.1, hv0Mem.2⟩
    refine ⟨P, hP, Set.Subset.antisymm (fun z hz => ?_) ?_⟩
    · obtain ⟨y, hy, rfl⟩ := hDataZ hz
      exact ⟨c.cd y, ⟨(c.bij.2 y hy.1).1, by rwa [Set.mem_preimage, (c.bij.2 y hy.1).2.1]⟩,
        congrArg (ratioCoords2 θ c₀ 𝒰) (c.bij.2 y hy.1).2.1⟩
    · rintro _ ⟨v, hWitness, rfl⟩
      exact (hiff _ hWitness.2).2 hWitness.2.1
end PureShimura2.FunctionalTranscendence
