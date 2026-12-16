/- Reading edition
Proves block triangularity of projections passes to inverse matrices and that homogeneous
evaluation factors through the projective chart, then assembles analytic placement data
for theta coordinates.
-/

import P.PureShimura.Z.ZilberPinkStructuralHypotheses
import P.PureShimura.J.JacobianWronskianAndAutomorphy

set_option autoImplicit false
noncomputable section
namespace PureShimura2.G
open Matrix Filter Topology PureShimura2.FunctionalTranscendence Siegel2.AnalyticUniformization MixedShimura2.AnalyticUniformization
open MvPolynomial (eval rename)
open PureShimura2.EntrywiseAnalyticAt (domainActionMatrix)

namespace InvariantPlacementProof
theorem inv_preserves_block_triangular {n : ℕ} {P A : SquareMatrix n ℂ} (hP : P * P = P) (u : IsUnit A.det) (h : (1 - P) * A * P = 0) :
    (1 - P) * A⁻¹ * P = 0 := by
  have st : ∀ B ∈ LinearMap.ker (LinearMap.mulLeftRight ℂ (1 - P, P)),
      LinearMap.mulLeft ℂ A B ∈ LinearMap.ker (LinearMap.mulLeftRight ℂ (1 - P, P)) := fun B (e : (1 - P) * B * P = 0) => by
    rw [mul_assoc, sub_mul, one_mul, sub_eq_zero] at e
    show (1 - P) * (A * B) * P = 0
    rw [← mul_assoc, mul_assoc _ B, e, ← mul_assoc, h, zero_mul]
  obtain ⟨B, e⟩ := LinearMap.surjective_of_injective (f := (LinearMap.mulLeft ℂ A).restrict st) (fun B B' e =>
    Subtype.ext (((isUnit_iff_isUnit_det A).2 u).mul_left_cancel (congrArg Subtype.val e)))
    ⟨1, show (1 - P) * 1 * P = 0 by rw [mul_one, sub_mul, one_mul, hP, sub_self]⟩
  rw [inv_eq_right_inv (show A * B.1 = 1 from congrArg Subtype.val e)]
  exact B.2

theorem projection_inverse_identities {D : Datum2} (ch : N.BoundedFrobeniusPrime) (aut : N.domainAutomorphismProperties) {y : Vec2 D.n ℝ} (hy : y ∈ D.X) {G : SquareMatrix D.n ℂ} (u : IsUnit G.det)
    (h : (1 - D.bracket2 y) * G * D.bracket2 D.y₀ = 0) :
    D.bracket2 D.y₀ * G⁻¹ * D.bracket2 y = G⁻¹ * D.bracket2 y ∧ D.bracket2 y * G⁻¹⁻¹ * D.bracket2 D.y₀ = G⁻¹⁻¹ * D.bracket2 D.y₀ := by
  have a := projector_complement_vanishing ch aut hy
  have b := ((aut D).1 _ (((aut D).2.2 _ HasBoundedAnnihilatingPolynomial.basePoint_mem).2.1 (-D.co D.y₀ y) (by
    rw [mulVec_neg, (((ch D).1 _ HasBoundedAnnihilatingPolynomial.basePoint_mem).2 y hy).1]))).1
  generalize D.e2 (-D.co D.y₀ y) = E at a b
  rw [sub_mul, sub_mul, one_mul, sub_eq_zero] at h
  refine ⟨?_, by rw [nonsing_inv_nonsing_inv _ u, ← h]⟩
  have c := inv_preserves_block_triangular (A := E * G) (HasBoundedAnnihilatingPolynomial.antiholoProj_idempotent D.mem) (det_mul E G ▸ b.mul u) (by
    rw [← mul_assoc, mul_assoc _ G, h, ← mul_assoc, ← mul_assoc, a, zero_mul, zero_mul])
  rw [mul_assoc, sub_mul, one_mul, sub_eq_zero] at a
  have d := congrArg (· * (E * D.bracket2 y)) c
  simp only [zero_mul] at d
  rw [mul_assoc, ← a, Matrix.mul_inv_rev, mul_assoc, mul_assoc, nonsing_inv_mul_cancel_left _ _ b, sub_mul, one_mul,
    sub_eq_zero, ← mul_assoc] at d
  exact d.symm

theorem eval_homogeneous_eq_pow_mul_chart {A κ : Type} [Fintype κ] {θ : A → κ → ℂ} {c₀ : κ} {y : A} (n : θ y c₀ ≠ 0) {Q : MvPolynomial κ ℂ} {w : ℕ}
    (q : Q.IsHomogeneous w) : eval (θ y) Q = θ y c₀ ^ w * eval (Siegel2.F.embed2 θ c₀ y) Q := by
  rw [← MixedShimura2.AnalyticUniformization.toFiltration_smul2 q]
  exact congrArg (eval · Q) (funext fun k => (mul_div_cancel₀ _ n).symm)

theorem exists_point_of_vanishing {A κ : Type} [Fintype κ] {X : Set A} {θ : A → κ → ℂ} {𝒯 : Finset (Finset κ)} (m : Siegel2.F.ImportedModel X θ 𝒯) {c₀ : κ}
    {T : Finset κ} (hT : T ∈ 𝒯) {h : MvPolynomial κ ℂ} {w : ℕ} (q : h.IsHomogeneous w)
    (h0 : ∀ x, eval x h ≠ 0 → x c₀ ≠ 0 ∧ ∏ i ∈ T, x i ≠ 0) (z : Option κ → ℂ)
    (hz : ∀ f, (∀ y ∈ X, eval (θ y) h ≠ 0 → eval (affineCoord2 θ c₀ h y) f = 0) → eval z f = 0) :
    ∃ y ∈ X, eval (θ y) h ≠ 0 ∧ affineCoord2 θ c₀ h y = z := by
  have r : ∀ y P, eval (affineCoord2 θ c₀ h y) (rename some P) = eval (Siegel2.F.embed2 θ c₀ y) P := fun y P => MvPolynomial.eval_rename _ _ _
  have a1 := hz (.X (some c₀) - 1) fun y _ n => by
    rw [map_sub, map_one, MvPolynomial.eval_X, sub_eq_zero]
    exact div_self (h0 _ n).1
  have a2 := hz (rename some h * .X none - 1) fun y _ n => by
    rw [map_sub, map_one, map_mul, MvPolynomial.eval_X, r, sub_eq_zero]
    exact mul_inv_cancel₀ (right_ne_zero_of_mul (eval_homogeneous_eq_pow_mul_chart (h0 _ n).1 q ▸ n))
  rw [map_sub, map_one, sub_eq_zero] at a1 a2
  rw [map_mul, MvPolynomial.eval_rename, MvPolynomial.eval_X] at a2
  rw [MvPolynomial.eval_X] at a1
  have a3 := left_ne_zero_of_mul_eq_one a2
  obtain ⟨y, hy, s, -, e⟩ := m.image (z ∘ some) (fun e => (h0 _ a3).1 (congrFun e c₀)) ⟨T, hT, (h0 _ a3).2⟩
    fun k P p v => (MvPolynomial.eval_rename _ _ _).symm.trans (hz _ fun y hy n => (r y P).trans
      ((mul_eq_zero.1 ((eval_homogeneous_eq_pow_mul_chart (h0 _ n).1 p).symm.trans (v y hy))).resolve_left (pow_ne_zero _ (h0 _ n).1)))
  have hEmbeddingEqZSome : Siegel2.F.embed2 θ c₀ y = z ∘ some := funext fun k => by
    rw [e, eq_inv_of_mul_eq_one_left ((congrFun e c₀).symm.trans a1)]
    exact div_eq_inv_mul _ _
  refine ⟨y, hy, right_ne_zero_of_mul (MixedShimura2.AnalyticUniformization.toFiltration_smul2 q s (θ y) ▸ e ▸ a3), funext ?_⟩
  rintro (_ | k)
  · exact (congrArg (fun x => (eval x h)⁻¹) hEmbeddingEqZSome).trans (eq_inv_of_mul_eq_one_right a2).symm
  · exact congrFun hEmbeddingEqZSome k
end InvariantPlacementProof

open InvariantPlacementProof in
theorem hgZero2 (ch : N.BoundedFrobeniusPrime) (aut : N.domainAutomorphismProperties) (hFrame33 : EntrywiseAnalyticAt.existsEquivariantMatrixForm) (hFinMod : DefiningMatrixHeightBound) (bounded_wronskian_power_expansion : BoundedWronskianPowerExpansion) : HasInvariantPlacementSize := by
  intro D M κ _ θ 𝒯 hM h3 hB c y₁ hy₁
  classical
  obtain ⟨𝓗, hH, hLiftToFamily, -, holomorphic⟩ := hFinMod D c
  have hPointMem := fun v hWitness => (c.bij.1 v hWitness).1
  obtain ⟨a, hActionDef⟩ : ∃ a : D.level2 M → (Fin c.N → ℂ) → Fin c.N → ℂ, ∀ γ, a γ = fun v => c.cd (act2 γ.1 (c.pt v)) :=
    ⟨_, fun _ => rfl⟩
  have pa : ∀ γ, ∀ v ∈ c.Ω, a γ v ∈ c.Ω ∧ c.pt (a γ v) = act2 γ.1 (c.pt v) ∧ DifferentiableAt ℂ (a γ) v := fun γ v hWitness => by
    have := c.bij.2 _ (HasBoundedAnnihilatingPolynomial.arithmeticAction_mem_of_terms (HasBoundedAnnihilatingPolynomial.isAut_of_mem_congruence γ.2) (hPointMem v hWitness))
    rw [hActionDef]
    exact ⟨this.1, this.2.1, (c.holomorphic _ (HasBoundedAnnihilatingPolynomial.isAut_of_mem_congruence γ.2) v hWitness).differentiableAt⟩
  have hFamilyAnalytic : ∀ F ∈ 𝓗, AnalyticOnNhd ℂ F c.Ω := fun F h =>
    ((holomorphic _).1 ((hH F).1 h).1).congr c.op.1 fun v hWitness => congrArg F (c.bij.1 v hWitness).2
  have up : ∀ φ ∈ D.polynomialGrowthFunctions, (fun v => φ (c.pt v)) ∈ 𝓗 := fun φ h =>
    (hH _).2 (mem_polynomialGrowth_of_eqOn h fun y hy => congrArg φ (c.bij.2 y hy).2.1)
  have hThetaMem : ∀ k, (fun v => θ (c.pt v) k) ∈ 𝓗 := fun k => up _ (hB.holomorphic k)
  obtain ⟨v1, hv1, rfl⟩ : ∃ v ∈ c.Ω, c.pt v = y₁ := ⟨_, (c.bij.2 _ hy₁).1, (c.bij.2 _ hy₁).2.1⟩
  obtain ⟨c₀, t0⟩ := Function.ne_iff.1 (hB.model.ne _ hy₁)
  obtain ⟨T, hT, t1⟩ := hB.model.ratIndicator _ hy₁
  obtain ⟨f, inj⟩ := chart2 hB (fun k => hFamilyAnalytic _ (hThetaMem k)) hv1 t0
  obtain ⟨k₀, hWeightPos, full⟩ := hB.full
  have f1 : ∀ {w φ}, D.IsAutomorphicForm M w φ → ∀ γ, ∀ v ∈ c.Ω, φ (c.pt (a γ v)) = D.idx5 (domainActionMatrix D γ.1) (c.pt v) ^ w * φ (c.pt v) :=
    fun h γ v hWitness => by rw [(pa γ v hWitness).2.1]; exact h.2 _ γ.2 _ (hPointMem v hWitness)
  have f2 : ∀ w, ∀ F ∈ 𝓗, (∀ γ, ∀ v ∈ c.Ω, F (a γ v) = (D.idx5 (domainActionMatrix D γ.1) (c.pt v) ^ k₀) ^ w * F v) →
      ∃ Q : MvPolynomial κ ℂ, Q.IsHomogeneous w ∧ ∀ v ∈ c.Ω, F v = eval (θ (c.pt v)) Q := fun w F x x' => by
    obtain ⟨Q, hDerivClosed, hInvariant16⟩ := (full w fun y => F (c.cd y)).1 ⟨(hH F).1 x, fun γ hγ y hy => by
      have := x' ⟨γ, hγ⟩ _ (c.bij.2 y hy).1
      simp only [hActionDef, (c.bij.2 y hy).2.1, ← pow_mul] at this
      exact this⟩
    exact ⟨Q, hDerivClosed, fun v hWitness => (congrArg F (c.bij.1 v hWitness).2).symm.trans (hInvariant16 _ (hPointMem v hWitness))⟩
  have hThetaWeight : ∀ k, D.IsAutomorphicForm M k₀ fun y => θ y k := fun k => mul_one k₀ ▸ (full 1 _).2
    ⟨.X k, MvPolynomial.isHomogeneous_X ℂ k, fun y _ => (MvPolynomial.eval_X k).symm⟩
  have hThetaTransform : ∀ k γ, ∀ v ∈ c.Ω, θ (c.pt (a γ v)) k = D.idx5 (domainActionMatrix D γ.1) (c.pt v) ^ k₀ * θ (c.pt v) k := fun k => f1 (hThetaWeight k)
  have hFactorPowNeZero : ∀ γ : D.level2 M, ∀ v ∈ c.Ω, D.idx5 (domainActionMatrix D γ.1) (c.pt v) ^ k₀ ≠ 0 := fun γ v hWitness z =>
    hB.model.ne _ (hPointMem _ (pa γ v hWitness).1) (funext fun k => (hThetaTransform k γ v hWitness).trans (by rw [z, zero_mul]; rfl))
  obtain ⟨j, baseForm, g1, g2, hComp⟩ := ((tendsto_id.const_mul_atTop' hWeightPos).eventually (hFrame33 D M hM h3 _ hy₁)).exists
  have hBaseFormTransform : ∀ γ, ∀ v ∈ c.Ω, baseForm (c.pt (a γ v)) = (D.idx5 (domainActionMatrix D γ.1) (c.pt v) ^ k₀) ^ j • (domainActionMatrix D γ.1 * baseForm (c.pt v)) :=
    fun γ v hWitness => by rw [(pa γ v hWitness).2.1, ← pow_mul]; exact (hComp _ (hPointMem v hWitness)).2 _ γ.2
  have mG : EntrywiseMem 𝓗 fun v => baseForm (c.pt v) := fun i l => up _ (g1 i l)
  have hActionDetSq : ∀ γ : D.level2 M, (domainActionMatrix D γ.1).det ^ 2 = 1 := fun γ => by
    rw [domainActionMatrix, ← Int.cast_det, ← Int.cast_pow, Int.isUnit_sq (Matrix.isUnits_det_units _), Int.cast_one]
  obtain ⟨x, hx⟩ : ∃ x : κ → (Fin c.N → ℂ) → ℂ, ∀ k v, x k v = θ (c.pt v) k * (θ (c.pt v) c₀)⁻¹ := ⟨_, fun _ _ => rfl⟩
  have hEmbeddingCoordEqX : ∀ v k, Siegel2.F.embed2 θ c₀ (c.pt v) k = x k v := fun v k => (div_eq_mul_inv _ _).trans (hx k v).symm
  have hEmbeddingInvariant : ∀ γ, ∀ v ∈ c.Ω, Siegel2.F.embed2 θ c₀ (c.pt (a γ v)) = Siegel2.F.embed2 θ c₀ (c.pt v) := fun γ v hWitness => funext fun k => by
    rw [Siegel2.F.embed2, hThetaTransform _ γ v hWitness, hThetaTransform _ γ v hWitness, mul_div_mul_left _ _ (hFactorPowNeZero γ v hWitness)]; rfl
  obtain ⟨J, hJacobianEntries⟩ : ∃ J : (Fin c.N → ℂ) → Matrix (Fin c.N) (Fin c.N) ℂ, ∀ v k p,
    J v k p = fderiv ℂ (x (f k)) v (Pi.single p 1) := ⟨fun v => of _, fun _ _ _ => rfl⟩
  have hFderivSum : ∀ (φ : (Fin c.N → ℂ) → ℂ) v w, fderiv ℂ φ v w = ∑ p, fderiv ℂ φ v (Pi.single p 1) * w p := fun φ v w => by
    conv_lhs => rw [pi_eq_sum_univ' w, map_sum]
    exact Finset.sum_congr rfl fun p _ => by rw [map_smul, smul_eq_mul, mul_comm]
  have hFderivEqJacobianMul : ∀ v w k, fderiv ℂ (x (f k)) v w = (J v *ᵥ w) k := fun v w k =>
    (hFderivSum _ v w).trans (Finset.sum_congr rfl fun p _ => by rw [← hJacobianEntries])
  have hXAnalyticAt : ∀ k, ∀ v ∈ c.Ω, θ (c.pt v) c₀ ≠ 0 → AnalyticAt ℂ (x k) v := fun k v hWitness n => by
    rw [funext (hx k)]
    exact (hFamilyAnalytic _ (hThetaMem _) v hWitness).mul ((hFamilyAnalytic _ (hThetaMem _) v hWitness).inv n)
  obtain ⟨weightForm, hWeightFormMem, hWeightFormTransform, hWeightFormEval⟩ : ∃ weightForm ∈ 𝓗, (∀ γ, ∀ v ∈ c.Ω, weightForm (a γ v) = D.idx5 (domainActionMatrix D γ.1) (c.pt v) ^ ((c.N + 1) * k₀ + 1) * weightForm v) ∧
      ∀ v ∈ c.Ω, θ (c.pt v) c₀ ≠ 0 → weightForm v = θ (c.pt v) c₀ ^ (c.N + 1) * (J v).det := by
    have := bounded_wronskian_power_expansion D c M k₀ (fun i y => θ y (Fin.cons (α := fun _ => κ) c₀ f i)) fun i => hThetaWeight _
    refine ⟨_, up _ this.1, f1 this, fun v hWitness n => ?_⟩
    beta_reduce
    rw [(c.bij.1 v hWitness).2]
    refine det_row_scaling_eq_pow_mul _ (fun k => x (f k) v) _ _ rfl fun k => congrArg₂ (Fin.cons (α := fun _ => ℂ)) (by rw [hx, inv_mul_cancel_right₀ n]; rfl)
      (funext fun p => ?_)
    have a0 := hFamilyAnalytic _ (hThetaMem c₀) v hWitness
    have : (fun y => θ (c.pt y) (f k)) =ᶠ[𝓝 v] (fun y => θ (c.pt y) c₀) * x (f k) :=
      (a0.continuousAt.eventually_ne n).mono fun y hy => by rw [Pi.mul_apply, hx, mul_comm, inv_mul_cancel_right₀ hy]
    rw [hJacobianEntries]
    exact (congrArg (· (Pi.single p 1)) (this.fderiv_eq.trans (fderiv_mul a0.differentiableAt
      (hXAnalyticAt _ v hWitness n).differentiableAt)) :)
  obtain ⟨P, p1, p2⟩ := f2 (j * D.n * 2 + ((c.N + 1) * k₀ + 1)) _ (mul_mem (pow_mem mG.det 2) (pow_mem hWeightFormMem k₀))
    fun γ v hWitness => by
      simp only [Pi.mul_apply, Pi.pow_apply, hBaseFormTransform γ v hWitness, det_smul, det_mul, Fintype.card_fin, mul_pow, hActionDetSq, hWeightFormTransform γ v hWitness]
      ring
  obtain ⟨w, hp, hw, h0, hEvalMem, hEvalAux⟩ : ∃ (w : ℕ) (hp : MvPolynomial κ ℂ), hp.IsHomogeneous w ∧
      (∀ x, eval x hp ≠ 0 → x c₀ ≠ 0 ∧ ∏ i ∈ T, x i ≠ 0) ∧ (fun v => eval (θ (c.pt v)) hp) ∈ 𝓗 ∧ ∀ v ∈ c.Ω,
        eval (θ (c.pt v)) hp = (baseForm (c.pt v)).det ^ 2 * weightForm v ^ k₀ * (θ (c.pt v) c₀ * ∏ i ∈ T, θ (c.pt v) i) := by
    have q := p1.mul ((MvPolynomial.isHomogeneous_X ℂ c₀).mul (MvPolynomial.IsHomogeneous.prod T (fun i => .X i)
      (fun _ => 1) fun i _ => MvPolynomial.isHomogeneous_X ℂ i))
    refine ⟨_, _, q, fun x n => ?_, up _ ((full _ _).2 ⟨_, q, fun _ _ => rfl⟩).1, fun v hWitness => ?_⟩
    · simp only [map_mul, map_prod, MvPolynomial.eval_X] at n
      exact mul_ne_zero_iff.1 (right_ne_zero_of_mul n)
    · simp only [map_mul, map_prod, MvPolynomial.eval_X, ← p2 v hWitness, Pi.mul_apply, Pi.pow_apply]
  clear p1 p2 hWeightFormTransform hThetaWeight f1 full
  have hEvalTransform : ∀ γ, ∀ v ∈ c.Ω, eval (θ (c.pt (a γ v))) hp = (D.idx5 (domainActionMatrix D γ.1) (c.pt v) ^ k₀) ^ w * eval (θ (c.pt v)) hp :=
    fun γ v hWitness => by
      rw [← MixedShimura2.AnalyticUniformization.toFiltration_smul2 hw]
      exact congrArg (eval · hp) (funext fun k => hThetaTransform k γ v hWitness)
  have hEvalNeZeroPreserved : ∀ γ, ∀ v ∈ c.Ω, eval (θ (c.pt v)) hp ≠ 0 → eval (θ (c.pt (a γ v))) hp ≠ 0 := fun γ v hWitness n =>
    hEvalTransform γ v hWitness ▸ mul_ne_zero (pow_ne_zero _ (hFactorPowNeZero γ v hWitness)) n
  obtain ⟨𝓠, le, hDerivClosed, hInvariant16⟩ := rescaleUnit c.op.1 hFamilyAnalytic hLiftToFamily hEvalMem
  have poly : ∀ φ ∈ 𝓠, (∀ γ, ∀ v ∈ c.Ω, eval (θ (c.pt v)) hp ≠ 0 → φ (a γ v) = φ v) → ∃ A, ∀ v ∈ c.Ω,
      eval (θ (c.pt v)) hp ≠ 0 → φ v = eval (affineCoord2 θ c₀ hp (c.pt v)) A := fun φ m i => by
    obtain ⟨e, F, mF, hFRelation⟩ := (hDerivClosed _ m).2.2
    obtain ⟨Q, r1, r2⟩ := f2 (w * (e + 1)) _ (mul_mem mF hEvalMem) fun γ v hWitness => by
      rw [Pi.mul_apply, Pi.mul_apply]
      by_cases n : eval (θ (c.pt v)) hp = 0
      · simp [hEvalTransform γ v hWitness, n]
      · rw [← hFRelation v hWitness n, ← hFRelation _ (pa γ v hWitness).1 (hEvalNeZeroPreserved γ v hWitness n), i γ v hWitness n, hEvalTransform γ v hWitness, pow_mul _ w]
        ring
    refine ⟨rename some Q * .X none ^ (e + 1), fun v hWitness n => ?_⟩
    have n0 := (h0 _ n).1
    have hEvalQ := r2 v hWitness
    rw [Pi.mul_apply, ← hFRelation v hWitness n, eval_homogeneous_eq_pow_mul_chart n0 r1, mul_assoc, ← pow_succ, eval_homogeneous_eq_pow_mul_chart n0 hw, mul_pow, pow_mul, mul_left_comm] at hEvalQ
    rw [map_mul, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_rename]
    show _ = eval (Siegel2.F.embed2 θ c₀ (c.pt v)) Q * (eval (Siegel2.F.embed2 θ c₀ (c.pt v)) hp)⁻¹ ^ (e + 1)
    rw [← mul_left_cancel₀ (pow_ne_zero _ (pow_ne_zero _ n0)) hEvalQ, inv_pow,
      mul_inv_cancel_right₀ (pow_ne_zero _ (right_ne_zero_of_mul (eval_homogeneous_eq_pow_mul_chart n0 hw ▸ n)))]
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hWeightPos.ne'
  have n1 : ∀ v ∈ c.Ω, eval (θ (c.pt v)) hp ≠ 0 → (baseForm (c.pt v)).det ≠ 0 ∧ IsUnit (J v).det := fun v hWitness n => by
    have := mul_ne_zero_iff.1 (left_ne_zero_of_mul (hEvalAux v hWitness ▸ n))
    exact ⟨fun e => this.1 (by rw [e, sq, zero_mul]), Ne.isUnit fun e => this.2 (by
      rw [hWeightFormEval v hWitness (h0 _ n).1, e, mul_zero, pow_succ, mul_zero])⟩
  have m0 := le (hThetaMem c₀)
  have m1 := le mG.det
  have hWeightFormMemQ := le hWeightFormMem
  have hThetaProdMemQ := le (prod_mem (t := T) fun i _ => hThetaMem i)
  have hThetaInvMemQ := hInvariant16 (fun v => θ (c.pt v) c₀) _ (mul_mem (mul_mem (pow_mem m1 2) (pow_mem hWeightFormMemQ (k' + 1))) hThetaProdMemQ) fun v hWitness _ => by
    simp only [hEvalAux v hWitness, Pi.mul_apply, Pi.pow_apply, Finset.prod_apply]; ring
  obtain ⟨G, hG⟩ : ∃ G : (Fin c.N → ℂ) → SquareMatrix D.n ℂ, G = fun v => (θ (c.pt v) c₀ ^ j)⁻¹ • baseForm (c.pt v) := ⟨_, rfl⟩
  have hGEntriesMemQ : EntrywiseMem 𝓠 G := by
    simp only [hG, ← inv_pow]
    exact EntrywiseMem.smul (pow_mem hThetaInvMemQ j) fun i l => le (mG i l)
  have hDetGMulPow : ∀ v, eval (θ (c.pt v)) hp ≠ 0 → (G v).det * (θ (c.pt v) c₀ ^ j) ^ D.n = (baseForm (c.pt v)).det := fun v n => by
    rw [hG, det_smul, Fintype.card_fin, inv_pow, mul_comm, mul_inv_cancel_left₀ (pow_ne_zero _ (pow_ne_zero _ (h0 _ n).1))]
  have hDetGUnit : ∀ v ∈ c.Ω, eval (θ (c.pt v)) hp ≠ 0 → IsUnit (G v).det := fun v hWitness n =>
    (left_ne_zero_of_mul (hDetGMulPow v n ▸ (n1 v hWitness n).1)).isUnit
  have hInvGEntriesMemQ := entrywise_inv_mem_of_det_inv hGEntriesMemQ (hInvariant16 _ _ (mul_mem (pow_mem (pow_mem m0 j) D.n) (mul_mem (mul_mem m1 (pow_mem hWeightFormMemQ (k' + 1)))
    (mul_mem m0 hThetaProdMemQ))) fun v hWitness n => by
      simp only [hEvalAux v hWitness, Pi.mul_apply, Pi.pow_apply, Finset.prod_apply, ← mul_assoc, hDetGMulPow v n]; ring)
  have hXMemQ : ∀ k, x k ∈ 𝓠 := fun k => funext (hx k) ▸ mul_mem (le (hThetaMem k)) hThetaInvMemQ
  have hJEntriesMemQ : EntrywiseMem 𝓠 J := fun k p => by
    simp only [hJacobianEntries]
    exact (hDerivClosed _ (hXMemQ _)).2.1 _
  have hInvJEntriesMemQ := entrywise_inv_mem_of_det_inv hJEntriesMemQ (hInvariant16 _ _ (mul_mem (pow_mem m0 (c.N + 1)) (mul_mem (mul_mem (pow_mem m1 2) (pow_mem hWeightFormMemQ k'))
    (mul_mem m0 hThetaProdMemQ))) fun v hWitness n => by
      simp only [hEvalAux v hWitness, Pi.mul_apply, Pi.pow_apply, Finset.prod_apply]
      rw [← mul_assoc, mul_comm (det _), ← hWeightFormEval v hWitness (h0 _ n).1]; ring)
  obtain ⟨X, hX⟩ : ∃ X : Fin c.N → (Fin c.N → ℂ) → Fin c.N → ℂ, ∀ k v, X k v = (J v)⁻¹ *ᵥ Pi.single k 1 :=
    ⟨_, fun _ _ => rfl⟩
  have hXCoordsMemQ : ∀ k p, (fun v => X k v p) ∈ 𝓠 := fun k p => by
    simp only [hX, mulVec_single_one]
    exact hInvJEntriesMemQ p k
  have hFinMod : ∀ k, ∀ φ ∈ 𝓠, (fun v => fderiv ℂ φ v (X k v)) ∈ 𝓠 := fun k φ m => by
    rw [funext fun v => hFderivSum φ v (X k v)]
    exact finset_sum_mem _ fun p => mul_mem ((hDerivClosed _ m).2.1 _) (hXCoordsMemQ k p)
  have supported_log_derivative_bounds : ∀ γ, ∀ v ∈ c.Ω, eval (θ (c.pt v)) hp ≠ 0 → ∀ φ ∈ 𝓠, ∀ ψ, (∀ y ∈ c.Ω, φ (a γ y) = ψ y) → ∀ z,
      fderiv ℂ φ (a γ v) (fderiv ℂ (a γ) v z) = fderiv ℂ ψ v z := fun γ v hWitness n φ m ψ e z => by
    have : φ ∘ a γ =ᶠ[𝓝 v] ψ := mem_of_superset (c.op.1.mem_nhds hWitness) e
    rw [← this.fderiv_eq, fderiv_comp v ((hDerivClosed _ m).1 _ (pa γ v hWitness).1 (hEvalNeZeroPreserved γ v hWitness n)).differentiableAt (pa γ v hWitness).2.2]
    rfl
  have iX : ∀ γ, ∀ v ∈ c.Ω, eval (θ (c.pt v)) hp ≠ 0 → ∀ k, X k (a γ v) = fderiv ℂ (a γ) v (X k v) := fun γ v hWitness n k => by
    have e : J (a γ v) *ᵥ fderiv ℂ (a γ) v (X k v) = J v *ᵥ X k v := funext fun l => by
      rw [← hFderivEqJacobianMul, ← hFderivEqJacobianMul]
      exact supported_log_derivative_bounds γ v hWitness n _ (hXMemQ _) _ (fun y hy => by rw [← hEmbeddingCoordEqX, ← hEmbeddingCoordEqX, hEmbeddingInvariant γ y hy]) _
    conv_rhs at e => rw [hX, mulVec_mulVec, mul_nonsing_inv _ (n1 v hWitness n).2, one_mulVec]
    rw [hX, ← e, mulVec_mulVec, nonsing_inv_mul _ (n1 _ (pa γ v hWitness).1 (hEvalNeZeroPreserved γ v hWitness n)).2, one_mulVec]
  have hAuxCoordsMemQ : ∀ o, (fun v => affineCoord2 θ c₀ hp (c.pt v) o) ∈ 𝓠 := by
    rintro (_ | k)
    · exact hInvariant16 (fun v => eval (Siegel2.F.embed2 θ c₀ (c.pt v)) hp) _ (pow_mem m0 w) fun v _ n =>
        (mul_comm _ _).trans (eval_homogeneous_eq_pow_mul_chart (h0 _ n).1 hw).symm
    · exact (funext fun v => hEmbeddingCoordEqX v k : (fun v => affineCoord2 θ c₀ hp (c.pt v) (some k)) = x k) ▸ hXMemQ k
  choose A hA using fun k o => poly _ (hFinMod k _ (hAuxCoordsMemQ o)) fun γ v hWitness n => by
    beta_reduce
    rw [iX γ v hWitness n]
    exact supported_log_derivative_bounds γ v hWitness n _ (hAuxCoordsMemQ o) _ (fun y hy => by simp only [affineCoord2, hEmbeddingInvariant γ y hy]) _
  have hInvGDerivMulGMemQ : ∀ k, EntrywiseMem 𝓠 fun v => hNoPrimeFactor ℂ (fun v => (G v)⁻¹) v (X k v) * G v := fun k =>
    EntrywiseMem.mul (f := fun v => hNoPrimeFactor ℂ (fun v => (G v)⁻¹) v (X k v)) (fun p q => hFinMod k _ (hInvGEntriesMemQ p q)) hGEntriesMemQ
  choose B hB' using fun k p q => poly _ (hInvGDerivMulGMemQ k p q) fun γ v hWitness n => by
    have e1 : ∀ y ∈ c.Ω, G (a γ y) = domainActionMatrix D γ.1 * G y := fun y hy => by
      simp only [hG, hBaseFormTransform γ y hy, hThetaTransform c₀ γ y hy, mul_pow, mul_smul_comm, smul_smul, _root_.mul_inv_rev,
        inv_mul_cancel_right₀ (pow_ne_zero j (hFactorPowNeZero γ y hy))]
    have e2 : hNoPrimeFactor ℂ (fun v => (G v)⁻¹) (a γ v) (X k (a γ v)) = hNoPrimeFactor ℂ (fun v => (G v)⁻¹) v (X k v) * (domainActionMatrix D γ.1)⁻¹ :=
      Matrix.ext fun r s => by
        rw [iX γ v hWitness n]
        exact (supported_log_derivative_bounds γ v hWitness n _ (hInvGEntriesMemQ r s) (fun y => ((G y)⁻¹ * (domainActionMatrix D γ.1)⁻¹) r s) (fun y hy => by
          beta_reduce
          rw [e1 y hy, Matrix.mul_inv_rev]) _).trans (Siegel2.AnalyticUniformization.fderiv_linearFunctional_comp (entryLinearMap ℂ ℂ r s ∘ₗ
            LinearMap.mulRight ℂ (domainActionMatrix D γ.1)⁻¹) (fun i l => ((hDerivClosed _ (hInvGEntriesMemQ i l)).1 v hWitness n).differentiableAt) _)
    beta_reduce
    rw [e1 v hWitness, e2, mul_assoc, nonsing_inv_mul_cancel_left _ _ (IsUnit.of_pow_eq_one (hActionDetSq γ) two_ne_zero)]
  refine ⟨c₀, w, hp, fun v => (G v)⁻¹, X, A, fun k => of (B k), hw, ?_, fun i => hFamilyAnalytic _ (hThetaMem i), exists_point_of_vanishing hB.model hT hw h0,
    fun v hWitness n => ?_⟩
  · have e : ⇑(fderiv ℂ (fun y p => Siegel2.F.embed2 θ c₀ (c.pt y) (f p)) v1) = (J v1).mulVec := funext fun z => by
      simp only [hEmbeddingCoordEqX]
      rw [fderiv_pi fun p => (hXAnalyticAt _ v1 hv1 t0).differentiableAt]
      exact funext fun k => hFderivEqJacobianMul v1 z k
    rw [e, mulVec_injective_iff_isUnit, isUnit_iff_isUnit_det] at inj
    rw [hEvalAux v1 hv1, hWeightFormEval v1 hv1 t0]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ g2) (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ t0) inj.ne_zero)))
      (mul_ne_zero t0 t1)
  obtain ⟨hChartAux, hAutAux⟩ := projection_inverse_identities ch aut (hPointMem v hWitness) (hDetGUnit v hWitness n) (by
    rw [hG, mul_smul_comm, smul_mul_assoc, (hComp _ (hPointMem v hWitness)).1, smul_zero])
  refine ⟨(h0 _ n).1, (isUnit_nonsing_inv_det _ (hDetGUnit v hWitness n)).ne_zero, fun p q => (hDerivClosed _ (hInvGEntriesMemQ p q)).1 v hWitness n, hChartAux, hAutAux,
    fun z => ⟨J v *ᵥ z, ?_⟩, fun k => ⟨analyticAt_pi_iff.2 fun p => (hDerivClosed _ (hXCoordsMemQ k p)).1 v hWitness n, fun o => hA k o v hWitness n,
      fun p q => ?_⟩⟩
  · simp only [hX, ← mulVec_smul, ← mulVec_sum]
    rw [← pi_eq_sum_univ', mulVec_mulVec, nonsing_inv_mul _ (n1 v hWitness n).2, one_mulVec]
  · rw [show (of (B k)).map (eval (affineCoord2 θ c₀ hp (c.pt v))) = hNoPrimeFactor ℂ (fun v => (G v)⁻¹) v (X k v) * G v from
      Matrix.ext fun p q => (hB' k p q v hWitness n).symm, mul_nonsing_inv_cancel_right _ _ (hDetGUnit v hWitness n)]
    rfl

end PureShimura2.G
