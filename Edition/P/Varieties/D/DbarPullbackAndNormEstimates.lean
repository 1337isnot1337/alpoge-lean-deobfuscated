/- Reading edition
Collects estimates and identities for the ∂̄ operator on ℂⁿ, including compact quadratic
form bounds, operator norm bounds, and commutation of ∂̄ with complex linear coordinate
pullbacks.
-/

import P.Varieties.F.FormModelAxiomsAndEstimates

set_option autoImplicit false

noncomputable section

open Filter Topology Metric Complex
open scoped ContDiff ComplexOrder

namespace ProjectiveVarieties2.OperatorModel.TauAnalytic

theorem exists_quadratic_dominated {P V : Type} [TopologicalSpace P] [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V] {K : Set P}
    (hK : IsCompact K) (f : P → V → ℝ) (h : V → ℝ) (hf : Continuous fun p : P × V => f p.1 p.2) (hh : Continuous h)
    (f2 : ∀ p (r : ℝ) v, f p (r • v) = r ^ 2 * f p v) (h2 : ∀ (r : ℝ) v, h (r • v) = r ^ 2 * h v)
    (pos : ∀ v ≠ 0, 0 < h v) : ∃ C, ∀ p ∈ K, ∀ v, f p v ≤ C * h v := by
  have ne : ∀ v ∈ sphere (0 : V) 1, v ≠ 0 := fun v hWitness => ne_of_mem_sphere hWitness one_ne_zero
  obtain ⟨C, hC⟩ := (hK.prod (isCompact_sphere (0 : V) 1)).bddAbove_image (f := fun p : P × V => f p.1 p.2 / h p.2)
    (hf.continuousOn.div (hh.comp continuous_snd).continuousOn fun p hp => (pos _ (ne _ hp.2)).ne')
  refine ⟨C, fun p hp v => ?_⟩
  by_cases hWitness : v = 0
  · have e1 := f2 p 0 v
    have e2 := h2 0 v
    rw [zero_smul] at e1 e2
    rw [hWitness, e1, e2]
    simp
  · have n0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hWitness
    have m : ‖v‖⁻¹ • v ∈ sphere (0 : V) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n0]
    have e : f p (‖v‖⁻¹ • v) / h (‖v‖⁻¹ • v) ≤ C := hC ⟨(p, ‖v‖⁻¹ • v), ⟨hp, m⟩, rfl⟩
    rwa [f2, h2, mul_div_mul_left _ _ (pow_ne_zero 2 (inv_ne_zero n0)), div_le_iff₀ (pos v hWitness)] at e

variable {n : ℕ}

theorem hermQuadForm_one_eq_sum_sq (w : E n) : hermQuadForm 1 w = ∑ j, ‖w j‖ ^ 2 := by
  simp only [hermQuadForm, Matrix.one_mulVec, dotProduct, Complex.re_sum, Pi.star_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem opNorm_le_of_herm_contract {A : E n →L[ℝ] E n} (h : ∀ w, hermQuadForm 1 (A w) ≤ hermQuadForm 1 w) : ‖A‖ ≤ n + 1 := by
  refine A.opNorm_le_bound (by positivity) fun w => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
  have h1 := h w
  rw [hermQuadForm_one_eq_sum_sq, hermQuadForm_one_eq_sum_sq] at h1
  have h2 : ‖A w j‖ ^ 2 ≤ ∑ j, ‖A w j‖ ^ 2 :=
    Finset.single_le_sum (f := fun j => ‖A w j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have h3 : ∑ j, ‖w j‖ ^ 2 ≤ n * ‖w‖ ^ 2 :=
    (Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm w j) 2).trans (by simp)
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  nlinarith [mul_nonneg (sq_nonneg (n : ℝ)) (sq_nonneg ‖w‖), mul_nonneg n0 (sq_nonneg ‖w‖), sq_nonneg ‖w‖]

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : E n → F} {y : E n}

theorem contDiffAt_of_holomorphic_near [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F] (h : HolomorphicContDiff) (hf : IsHolomorphicNear f y) :
    ContDiffAt ℝ ∞ f y := by
  obtain ⟨O, hO, op, m⟩ := _root_.eventually_nhds_iff.1 hf
  exact ((h (E n) F f O op fun z hz => (hO z hz).differentiableWithinAt).contDiffAt (op.mem_nhds m)).restrict_scalars ℝ

theorem fderiv_I_smul_eq_I_smul_fderiv [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] (hf : DifferentiableAt ℂ f y) (v : E n) :
    fderiv ℝ f y (I • v) = I • fderiv ℝ f y v := by
  rw [hf.fderiv_restrictScalars ℝ]
  exact (fderiv ℂ f y).map_smul I v

theorem dbar_partial_eq_zero_of_holomorphic (hf : DifferentiableAt ℂ f y) (k : Fin n) : antiholomorphicPartial k f y = 0 := by
  have e : (Pi.single k I : E n) = I • (Pi.single k 1 : E n) := by rw [← Pi.single_smul', smul_eq_mul, mul_one]
  rw [antiholomorphicPartial, e, fderiv_I_smul_eq_I_smul_fderiv hf, smul_smul, I_mul_I, neg_one_smul, add_neg_cancel, smul_zero]

theorem contDiffAt_clm_apply (T : F →L[ℂ] F) (hf : ContDiffAt ℝ ∞ f y) : ContDiffAt ℝ ∞ (fun z => T (f z)) y :=
  (T.restrictScalars ℝ).contDiff.contDiffAt.comp y hf

end

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : FormFiberModel n V)

theorem dbar_congr_of_eventuallyEq3 {f f' : E n → V} {y : E n} (h : f =ᶠ[𝓝 y] f') : G.fullOperator f y = G.fullOperator f' y := by
  simp only [FormFiberModel.fullOperator, FormFiberModel.delOp, FormFiberModel.zerothOrderOp, holomorphicPartial, antiholomorphicPartial, h.fderiv_eq]

theorem exists_additive_rep_of_dbar : ∃ Φ : (E n →L[ℝ] V) →+ V, ∀ f y, G.zerothOrderOp f y = Φ (fderiv ℝ f y) := by
  refine ⟨AddMonoidHom.mk' (fun D => ∑ j, G.b j ((1 / 2 : ℂ) • (D (Pi.single j 1) + I • D (Pi.single j I))))
    fun D D' => ?_, fun _ _ => rfl⟩
  simp only [ContinuousLinearMap.add_apply, smul_add, map_add, Finset.sum_add_distrib]
  abel

theorem contraction_sub_add (a b c : E n) : G.conjLinearPart (a - b + c) = G.conjLinearPart a - G.conjLinearPart b + G.conjLinearPart c := by
  simp only [FormFiberModel.conjLinearPart, smul_add, smul_sub, map_add, map_sub]
  abel

theorem antilinearAction_zero : G.endoAction 0 = 0 := by simp [FormFiberModel.endoAction, complexLinearPart3]

variable [FiniteDimensional ℂ V]

theorem pairing_invariant_under_pullback (h2 : PullbackActionProperties) (h4 : LefschetzTripleProperties) {B : E n →L[ℝ] E n} (hB : isComplexLinear B) (pos : 0 < B.det) (v : V) :
    G.q (G.Γ B v) (G.σ (pull B 1) (G.Γ B v)) / (pull B 1).det = G.q v (G.σ 1 v) := by
  obtain ⟨-, -, -, -, hGFifth, -⟩ := h2 n V G
  obtain ⟨-, -, -, -, -, -, -, l⟩ := h4 n V G 1 Matrix.PosDef.one
  obtain ⟨-, d, -, -, s⟩ := l B hB pos.ne'
  have hs : G.σ (pull B 1) (G.Γ B v) = G.Γ B (G.σ 1 v) := (congrArg (fun T : V →L[ℂ] V => T v) s).symm
  rw [d, Matrix.det_one, mul_one, hs, hGFifth, mul_div_cancel_left₀ _ (ofReal_ne_zero.2 pos.ne')]

theorem bound (h0 : ComplexLinearPullFacts) (h2 : PullbackActionProperties) (h4 : LefschetzTripleProperties) (h5 : HodgeSignPositivity) : ∃ C, ∀ (g g' : SquareMatrix n)
    (A : E n →L[ℝ] E n) (u : V), g.PosDef → g'.PosDef → isComplexLinear A → (∀ w, hermQuadForm g' (A w) ≤ hermQuadForm g w) →
      (G.q (G.Γ A u) (G.σ g (G.Γ A u)) / g.det).re ≤ C * (G.q u (G.σ g' u) / g'.det).re := by
  obtain ⟨g1, g2, hGThird, -⟩ := h2 n V G
  obtain ⟨hNFirst, hkAddTwo, -⟩ := h0 n
  haveI : ProperSpace V := FiniteDimensional.proper ℂ V
  haveI : ProperSpace (E n →L[ℝ] E n) := FiniteDimensional.proper ℝ _
  obtain ⟨h, hh⟩ : ∃ h : V → ℝ, ∀ v, h v = (G.q v (G.σ 1 v)).re := ⟨_, fun _ => rfl⟩
  have hc : Continuous h := by
    rw [funext hh]
    exact continuous_re.comp (G.q.continuous.clm_apply (G.σ 1).continuous)
  have hom : ∀ (r : ℝ) v, h (r • v) = r ^ 2 * h v := fun r v => by
    have hs : r • v = (r : ℂ) • v := rfl
    rw [hh, hh, hs, map_smulₛₗ G.q, conj_ofReal, map_smul, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul,
      smul_eq_mul, re_ofReal_mul, re_ofReal_mul]
    ring
  obtain ⟨C, hC⟩ := exists_quadratic_dominated (isCompact_closedBall (0 : E n →L[ℝ] E n) (n + 1)) (fun A v => h (G.Γ A v)) h
    (hc.comp ((hGThird.continuous.comp continuous_fst).clm_apply continuous_snd)) hc
    (fun A r v => by rw [← hom]; exact congrArg h ((G.Γ A).map_smul (r : ℂ) v)) hom
    fun v hWitness => by rw [hh]; exact (h5 n V G 1 Matrix.PosDef.one).2.2.1 v hWitness
  refine ⟨C, fun g g' A u hg hg' _ le => ?_⟩
  obtain ⟨-, -, B, hBSpec, hBProp, -, e1, e2, pB, rfl⟩ := hkAddTwo g hg
  obtain ⟨-, -, B', hBPrime3, hBPrimeAux, -, -, hE1Next, hE2Next, rfl⟩ := hkAddTwo g' hg'
  have ap : ∀ (X Y : E n →L[ℝ] E n) (v : V), G.Γ Y (G.Γ X v) = G.Γ (X ∘L Y) v := fun X Y v =>
    (congrArg (fun T : V →L[ℂ] V => T v) (g2 X Y)).symm
  obtain ⟨v, rfl⟩ : ∃ v, u = G.Γ B' v := ⟨G.Γ hBPrime3 u, by rw [ap, hE1Next, g1]; rfl⟩
  have e : G.Γ A (G.Γ B' v) = G.Γ B (G.Γ ((B' ∘L A) ∘L hBSpec) v) := by
    rw [ap, ap, ContinuousLinearMap.comp_assoc _ hBSpec, e2, ContinuousLinearMap.comp_id]
  rw [e, pairing_invariant_under_pullback G h2 h4 hBProp pB, pairing_invariant_under_pullback G h2 h4 hBPrimeAux hE2Next, ← hh, ← hh]
  refine hC _ (mem_closedBall_zero_iff.2 (opNorm_le_of_herm_contract fun w => ?_)) v
  have l := le (hBSpec w)
  rw [((hNFirst B hBProp).2.2.2.2.2 1).2.1, ((hNFirst B' hBPrimeAux).2.2.2.2.2 1).2.1,
    show B (hBSpec w) = w from congrArg (fun T : E n →L[ℝ] E n => T w) e1] at l
  exact l

theorem pullback_commutes_number_op (h3 : ContractionIdentities) {A : E n →L[ℝ] E n} (hA : isComplexLinear A) (v : V) : G.Γ A (G.N v) = G.N (G.Γ A v) := by
  obtain ⟨-, -, -, hUnique, hH3Next, -⟩ := h3 n V G
  have e := (hUnique A (complexStructure3 n) (complexStructure3 n) (ContinuousLinearMap.ext fun y => (hA y).symm)).1
  rw [hH3Next, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, map_smul]
  exact congrArg (fun T : V →L[ℂ] V => -I • T v) e

theorem two_smul_dbar_eq (h : DelBarIdentities) {f : E n → V} {y : E n} (hf : ContDiffAt ℝ ∞ f y) :
    (2 : ℂ) • G.zerothOrderOp f y = G.fullOperator f y - G.N (G.fullOperator f y) + G.fullOperator (fun z => G.N (f z)) y := by
  obtain ⟨-, -, -, -, e, -⟩ := h n V G f y hf
  have e' : G.fullOperator f y = G.delOp f y + G.zerothOrderOp f y := rfl
  linear_combination (norm := module) e - e'

theorem contDiffAt_contraction_apply (h3 : ContractionIdentities) {W : E n → E n} {f : E n → V} {y : E n} (hW : ContDiffAt ℝ ∞ W y) (hf : ContDiffAt ℝ ∞ f y) :
    ContDiffAt ℝ ∞ (fun z => G.conjLinearPart (W z) (f z)) y := by
  have hLinearSum : ∀ w, G.conjLinearPart w = ∑ j, w j • G.a' j := fun w => ((h3 n V G).1 0 w).2.2.2
  simp only [hLinearSum, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]
  exact ContDiffAt.sum fun j _ => (contDiffAt_pi.1 hW j).smul (contDiffAt_clm_apply (G.a' j) hf)

theorem split (h2 : PullbackActionProperties) (h3 : ContractionIdentities) (c : ℂ) {A : E n →L[ℝ] E n} (hA : isComplexLinear A) (w W W' : E n) (v : V) :
    c • G.Γ A (G.conjLinearPart w v) =
      ∑ j, (c * (w - A W + W') j) • G.Γ A (G.a' j v) + G.conjLinearPart W (c • G.Γ A v) - c • G.Γ A (G.conjLinearPart W' v) := by
  have e1 : ∑ j, (c * (w - A W + W') j) • G.Γ A (G.a' j v) = c • G.Γ A (G.conjLinearPart (w - A W + W') v) := by
    rw [((h3 n V G).1 0 (w - A W + W')).2.2.2, ContinuousLinearMap.sum_apply, map_sum, Finset.smul_sum]
    simp only [ContinuousLinearMap.smul_apply, map_smul, mul_smul]
  have e2 : G.Γ A (G.conjLinearPart (A W) v) = G.conjLinearPart W (G.Γ A v) :=
    congrArg (fun T : V →L[ℂ] V => T v) (((h2 n V G).2.2.2.2.2 A hA).2.2.1 W)
  rw [e1, contraction_sub_add, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, map_add, map_sub, e2, map_smul]
  module

variable (hO : HolomorphicContDiff) (h3 : ContractionIdentities) (hD : DelBarIdentities) (hN : DiffeoNaturality) {τ : E n → E n} {y : E n} (hτ : IsHolomorphicNear τ y)
include hO h3 hD hN hτ

theorem dbar_pullback_comm {f : E n → V} (hf : ContDiffAt ℝ ∞ f (τ y)) :
    G.zerothOrderOp (fun z => G.Γ (fderiv ℝ τ z) (f (τ z))) y = G.Γ (fderiv ℝ τ y) (G.zerothOrderOp f (τ y)) := by
  have sτ := contDiffAt_of_holomorphic_near hO hτ
  have n1 := hN n V G f τ y sτ hf
  have hNat := hN n V G _ τ y sτ (contDiffAt_clm_apply G.N hf)
  have ev : (fun z => G.N (G.Γ (fderiv ℝ τ z) (f (τ z)))) =ᶠ[𝓝 y] fun z => G.Γ (fderiv ℝ τ z) (G.N (f (τ z))) :=
    hτ.mono fun z hz => (pullback_commutes_number_op G h3 (fderiv_I_smul_eq_I_smul_fderiv hz) _).symm
  refine smul_right_injective V (two_ne_zero (α := ℂ)) ?_
  change (2 : ℂ) • _ = (2 : ℂ) • _
  rw [← map_smul, two_smul_dbar_eq G hD n1.1, two_smul_dbar_eq G hD hf, dbar_congr_of_eventuallyEq3 G ev, n1.2, hNat.2, map_add, map_sub,
    pullback_commutes_number_op G h3 (fderiv_I_smul_eq_I_smul_fderiv hτ.self_of_nhds)]

theorem fderiv_chain_formula {f : E n → V} (hf : ContDiffAt ℝ ∞ f (τ y)) {ψ : E n → ℂ} (hψ : IsHolomorphicNear ψ y) :
    ContDiffAt ℝ ∞ (fun z => ψ z • G.Γ (fderiv ℝ τ z) (f (τ z))) y ∧
      G.zerothOrderOp (fun z => ψ z • G.Γ (fderiv ℝ τ z) (f (τ z))) y = ψ y • G.Γ (fderiv ℝ τ y) (G.zerothOrderOp f (τ y)) := by
  have n1 := (hN n V G f τ y (contDiffAt_of_holomorphic_near hO hτ) hf).1
  have hPsi := contDiffAt_of_holomorphic_near hO hψ
  obtain ⟨-, -, -, -, -, -, -, -, -, -, e, -⟩ := hD n V G _ y n1
  refine ⟨hPsi.smul n1, ?_⟩
  rw [e ψ hPsi, dbar_pullback_comm G hO h3 hD hN hτ hf]
  simp only [dbar_partial_eq_zero_of_holomorphic hψ.self_of_nhds, zero_smul, Finset.sum_const_zero, add_zero]

theorem dbar_pullback_of_dbar_zero (h2 : PullbackActionProperties) {W w W' : E n → E n} {φ : E n → ℂ} {u : E n → V} (hφ : IsHolomorphicNear φ y)
    (hu : ContDiffAt ℝ ∞ u (τ y)) (h0 : G.zerothOrderOp u (τ y) = 0) :
    G.zerothOrderOp (fun z => φ z • G.Γ (fderiv ℝ τ z) (u (τ z))) y = 0 ∧
      (ContDiffAt ℝ ∞ W y → ContDiffAt ℝ ∞ W' (τ y) → IsHolomorphicNear (fun z => w z - fderiv ℝ τ z (W z) + W' (τ z)) y →
        ContDiffAt ℝ ∞ (fun z => φ z • G.Γ (fderiv ℝ τ z) (G.conjLinearPart (w z) (u (τ z)))) y ∧
        G.zerothOrderOp (fun z => φ z • G.Γ (fderiv ℝ τ z) (G.conjLinearPart (w z) (u (τ z)))) y =
          G.endoAction (fderiv ℝ W y) (φ y • G.Γ (fderiv ℝ τ y) (u (τ y))) -
            φ y • G.Γ (fderiv ℝ τ y) (G.endoAction (fderiv ℝ W' (τ y)) (u (τ y)))) := by
  have hLocal := fderiv_chain_formula G hO h3 hD hN hτ hu hφ
  have z0 : G.zerothOrderOp (fun z => φ z • G.Γ (fderiv ℝ τ z) (u (τ z))) y = 0 := by rw [hLocal.2, h0, map_zero, smul_zero]
  refine ⟨z0, fun hW hW' hH => ?_⟩
  have hj : ∀ j, IsHolomorphicNear (fun z => φ z * (w z - fderiv ℝ τ z (W z) + W' (τ z)) j) y := fun j =>
    (Eventually.and hφ hH).mono fun z hz => hz.1.mul (differentiableAt_pi.1 hz.2 j)
  have bu : ∀ X : E n → E n, ContDiffAt ℝ ∞ X (τ y) →
      G.zerothOrderOp (fun z => G.conjLinearPart (X z) (u z)) (τ y) = G.endoAction (fderiv ℝ X (τ y)) (u (τ y)) := fun X hX => by
    have e := ((hD n V G u (τ y) hu).2.2.2.2.2.2.2.2.2.2.2 X hX).1
    rwa [h0, map_zero, add_zero] at e
  have hDerivZero : ∀ j, G.zerothOrderOp (fun x => G.a' j (u x)) (τ y) = 0 := fun j => by
    have e := bu (fun _ => Pi.single j 1) contDiffAt_const
    rw [(hasFDerivAt_const _ _).fderiv, antilinearAction_zero] at e
    exact e
  have T1 := fun j => fderiv_chain_formula G hO h3 hD hN hτ (contDiffAt_clm_apply (G.a' j) hu) (hj j)
  have hWeightData := contDiffAt_contraction_apply G h3 hW hLocal.1
  have hDW := ((hD n V G _ y hLocal.1).2.2.2.2.2.2.2.2.2.2.2 W hW).1
  rw [z0, map_zero, add_zero] at hDW
  have hLocalW := fderiv_chain_formula G hO h3 hD hN hτ (contDiffAt_contraction_apply G h3 hW' hu) hφ
  rw [bu W' hW'] at hLocalW
  have ev : (fun z => φ z • G.Γ (fderiv ℝ τ z) (G.conjLinearPart (w z) (u (τ z)))) =ᶠ[𝓝 y] fun z =>
      ∑ j, (φ z * (w z - fderiv ℝ τ z (W z) + W' (τ z)) j) • G.Γ (fderiv ℝ τ z) (G.a' j (u (τ z))) +
        G.conjLinearPart (W z) (φ z • G.Γ (fderiv ℝ τ z) (u (τ z))) - φ z • G.Γ (fderiv ℝ τ z) (G.conjLinearPart (W' (τ z)) (u (τ z))) :=
    hτ.mono fun z hz => split G h2 h3 _ (fderiv_I_smul_eq_I_smul_fderiv hz) _ _ _ _
  refine ⟨(((ContDiffAt.sum fun j _ => (T1 j).1).add hWeightData).sub hLocalW.1).congr_of_eventuallyEq ev, ?_⟩
  obtain ⟨Φ, hΦ⟩ := exists_additive_rep_of_dbar G
  have D := (((HasFDerivAt.fun_sum (u := Finset.univ) fun j _ => ((T1 j).1.differentiableAt (by simp)).hasFDerivAt).fun_add
    (hWeightData.differentiableAt (by simp)).hasFDerivAt).fun_sub (hLocalW.1.differentiableAt (by simp)).hasFDerivAt).fderiv
  rw [hΦ, ev.fderiv_eq, D, map_sub, map_add, map_sum, ← hΦ, ← hΦ, hDW, hLocalW.2,
    Finset.sum_eq_zero fun j _ => by rw [← hΦ, (T1 j).2, hDerivZero, map_zero, smul_zero], zero_add]

end ProjectiveVarieties2.OperatorModel.TauAnalytic
