/- Reading edition
Constructs evaluation on the open regular locus of theta quotients and uses the stated
recovery hypotheses to realize model ring homomorphisms inside a period parallelotope.
-/

module
public import P.AbelianHeights.T.TwistedThetaModelInterfaces
import P.AbelianHeights.T.ThetaSeriesMeasureTheory

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MeasureTheory MvPolynomial ThetaAnalysis Filter Topology

section Values

variable {g M : ℕ} {L : Type} [Field L] {F : Type} [Field F] [Algebra L F]
  {ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F} {s : L →+* ℂ}
  {τ : Matrix (Fin g) (Fin g) ℂ} {σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M}
  {ε : ThetaCharacteristic g M → ℂ}

private theorem eval2Hom_apply_eq_evalTheta (P : MvPolynomial (ThetaCharacteristic g M) L)
    (z : Fin g → ℂ) :
    MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s)
      (fun c z => ε c * thetaSeries M τ z (σ c)) P z = evalThetaPolynomial s τ σ ε P z := by
  have h2 := MvPolynomial.eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
    ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s) (fun c z => ε c * thetaSeries M τ z (σ c)) P
  have h3 : (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z).comp
      ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s) = s := RingHom.ext fun _ => rfl
  rw [h3] at h2
  exact h2

private theorem evalThetaPolynomial_mul (P Q : MvPolynomial (ThetaCharacteristic g M) L)
    (z : Fin g → ℂ) :
    evalThetaPolynomial s τ σ ε (P * Q) z =
      evalThetaPolynomial s τ σ ε P z * evalThetaPolynomial s τ σ ε Q z := by
  simp [evalThetaPolynomial, MvPolynomial.eval₂_mul]

private theorem evalThetaPolynomial_add (P Q : MvPolynomial (ThetaCharacteristic g M) L)
    (z : Fin g → ℂ) :
    evalThetaPolynomial s τ σ ε (P + Q) z =
      evalThetaPolynomial s τ σ ε P z + evalThetaPolynomial s τ σ ε Q z := by
  simp [evalThetaPolynomial, MvPolynomial.eval₂_add]

private theorem theta_eval_eq_zero_of_map_eq_zero
    (hKer : RingHom.ker ρ = thetaRelationIdeal2 L s τ M σ ε)
    {P : MvPolynomial (ThetaCharacteristic g M) L} (h : ρ P = 0) (z : Fin g → ℂ) :
    evalThetaPolynomial s τ σ ε P z = 0 := by
  have hP : P ∈ thetaRelationIdeal2 L s τ M σ ε := by
    rw [← hKer]
    exact h
  have h1 := congrFun (RingHom.mem_ker.1 hP) z
  rw [← eval2Hom_apply_eq_evalTheta]
  exact h1

private theorem differentiable_twisted_theta_eval (hτ : sourceSiegel τ)
    (P : MvPolynomial (ThetaCharacteristic g M) L) :
    Differentiable ℂ (evalThetaPolynomial s τ σ ε P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have : evalThetaPolynomial s τ σ ε (MvPolynomial.C a) = fun _ => s a :=
      funext fun z => by simp [evalThetaPolynomial]
    rw [this]
    exact differentiable_const _
  | add p q hp hq =>
    have : evalThetaPolynomial s τ σ ε (p + q) =
        fun z => evalThetaPolynomial s τ σ ε p z + evalThetaPolynomial s τ σ ε q z :=
      funext fun z => evalThetaPolynomial_add p q z
    rw [this]
    exact hp.add hq
  | mul_X p c hp =>
    have : evalThetaPolynomial s τ σ ε (p * MvPolynomial.X c) =
        fun z => evalThetaPolynomial s τ σ ε p z * (ε c * thetaSeries M τ z (σ c)) := by
      funext z
      rw [evalThetaPolynomial_mul]
      simp [evalThetaPolynomial]
    rw [this]
    exact hp.mul ((differentiable_const _).mul (differentiable_theta_series hτ.2 (σ c)))

private theorem evalThetaPolynomial_eq_of_rho_eq
    (hKer : RingHom.ker ρ = thetaRelationIdeal2 L s τ M σ ε)
    {P Q : MvPolynomial (ThetaCharacteristic g M) L} (h : ρ P = ρ Q) (z : Fin g → ℂ) :
    evalThetaPolynomial s τ σ ε P z = evalThetaPolynomial s τ σ ε Q z := by
  have h0 : ρ (P - Q) = 0 := by rw [map_sub, h, sub_self]
  have h1 := theta_eval_eq_zero_of_map_eq_zero hKer h0 z
  simp only [evalThetaPolynomial, MvPolynomial.eval₂_sub] at h1 ⊢
  exact sub_eq_zero.1 h1

private theorem evalThetaPolynomial_ae_ne_zero (hτ : sourceSiegel τ)
    (hKer : RingHom.ker ρ = thetaRelationIdeal2 L s τ M σ ε)
    {P : MvPolynomial (ThetaCharacteristic g M) L} (h : ρ P ≠ 0) :
    ∀ᵐ z, evalThetaPolynomial s τ σ ε P z ≠ 0 := by
  refine ae_ne_zero_of_differentiable (differentiable_twisted_theta_eval hτ P) ?_
  by_contra imported_bound_spec
  push Not at imported_bound_spec
  apply h
  have hP : P ∈ thetaRelationIdeal2 L s τ M σ ε := by
    rw [thetaRelationIdeal2, RingHom.mem_ker]
    funext z
    rw [eval2Hom_apply_eq_evalTheta]
    exact imported_bound_spec z
  rw [← hKer] at hP
  exact hP

private def thetaRegularLocus (s : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M) (ε : ThetaCharacteristic g M → ℂ)
    (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F) (k : F) : Set (Fin g → ℂ) :=
  {u | ∃ AB : MvPolynomial (ThetaCharacteristic g M) L × MvPolynomial (ThetaCharacteristic g M) L,
    ρ AB.2 ≠ 0 ∧ k = ρ AB.1 / ρ AB.2 ∧ evalThetaPolynomial s τ σ ε AB.2 u ≠ 0}

open Classical in
private def regularThetaEval (s : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M) (ε : ThetaCharacteristic g M → ℂ)
    (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F) (k : F) (u : Fin g → ℂ) : ℂ :=
  if h : u ∈ thetaRegularLocus s τ σ ε ρ k then
    evalThetaPolynomial s τ σ ε h.choose.1 u / evalThetaPolynomial s τ σ ε h.choose.2 u
  else 0

private theorem regular_theta_eval_eq_div (hKer : RingHom.ker ρ = thetaRelationIdeal2 L s τ M σ ε)
    {k : F} {A B : MvPolynomial (ThetaCharacteristic g M) L} (hB : ρ B ≠ 0) (hk : k = ρ A / ρ B)
    {u : Fin g → ℂ} (hEvalNeZero32 : evalThetaPolynomial s τ σ ε B u ≠ 0) :
    regularThetaEval s τ σ ε ρ k u = evalThetaPolynomial s τ σ ε A u / evalThetaPolynomial s τ σ ε B u := by
  have hu : u ∈ thetaRegularLocus s τ σ ε ρ k := ⟨(A, B), hB, hk, hEvalNeZero32⟩
  rw [regularThetaEval, dite_eq_left hu]
  obtain ⟨hB', hk', hEq⟩ := hu.choose_spec
  have hRhoEq : ρ (hu.choose.1 * B) = ρ (A * hu.choose.2) := by
    rw [map_mul, map_mul]
    exact (div_eq_div_iff hB' hB).1 (hk'.symm.trans hk)
  have h1 := evalThetaPolynomial_eq_of_rho_eq hKer hRhoEq u
  rw [evalThetaPolynomial_mul, evalThetaPolynomial_mul] at h1
  rw [div_eq_div_iff hEq hEvalNeZero32]
  exact h1

private theorem is_open_theta_eval_ne_zero (hτ : sourceSiegel τ)
    (B : MvPolynomial (ThetaCharacteristic g M) L) :
    IsOpen {u | evalThetaPolynomial s τ σ ε B u ≠ 0} :=
  isOpen_ne_fun (differentiable_twisted_theta_eval hτ B).continuous continuous_const

private theorem is_open_theta_regular_locus (hτ : sourceSiegel τ) (k : F) :
    IsOpen (thetaRegularLocus s τ σ ε ρ k) := by
  rw [isOpen_iff_mem_nhds]
  rintro u ⟨AB, hB, hk, hEvalNeZero32⟩
  exact Filter.mem_of_superset ((is_open_theta_eval_ne_zero hτ AB.2).mem_nhds hEvalNeZero32)
    fun v hWitness => ⟨AB, hB, hk, hWitness⟩

private theorem regular_theta_eval_eventually_eq_div (hτ : sourceSiegel τ)
    (hKer : RingHom.ker ρ = thetaRelationIdeal2 L s τ M σ ε)
    {k : F} {A B : MvPolynomial (ThetaCharacteristic g M) L} (hB : ρ B ≠ 0) (hk : k = ρ A / ρ B)
    {u : Fin g → ℂ} (hEvalNeZero32 : evalThetaPolynomial s τ σ ε B u ≠ 0) :
    regularThetaEval s τ σ ε ρ k =ᶠ[𝓝 u]
      fun v => evalThetaPolynomial s τ σ ε A v / evalThetaPolynomial s τ σ ε B v := by
  filter_upwards [(is_open_theta_eval_ne_zero hτ B).mem_nhds hEvalNeZero32] with v hWitness
  exact regular_theta_eval_eq_div hKer hB hk hWitness

private theorem differentiable_at_regular_theta_eval (hτ : sourceSiegel τ)
    (hKer : RingHom.ker ρ = thetaRelationIdeal2 L s τ M σ ε) {k : F} {u : Fin g → ℂ}
    (hu : u ∈ thetaRegularLocus s τ σ ε ρ k) :
    DifferentiableAt ℂ (regularThetaEval s τ σ ε ρ k) u := by
  obtain ⟨⟨A, B⟩, hB, hk, hEvalNeZero32⟩ := hu
  have hd : DifferentiableAt ℂ
      (fun v => evalThetaPolynomial s τ σ ε A v / evalThetaPolynomial s τ σ ε B v) u := by
    simp only [div_eq_mul_inv]
    exact ((differentiable_twisted_theta_eval hτ A) u).fun_mul
      (((differentiable_twisted_theta_eval hτ B) u).fun_inv hEvalNeZero32)
  exact hd.congr_of_eventuallyEq (regular_theta_eval_eventually_eq_div hτ hKer hB hk hEvalNeZero32)

private theorem exists_denominator_eval_agreement (hτ : sourceSiegel τ)
    (hKer : RingHom.ker ρ = thetaRelationIdeal2 L s τ M σ ε) {k : F}
    (hex : ∃ PQ : MvPolynomial (ThetaCharacteristic g M) L × MvPolynomial (ThetaCharacteristic g M) L,
      ρ PQ.2 ≠ 0 ∧ k = ρ PQ.1 / ρ PQ.2) :
    ∃ Q : MvPolynomial (ThetaCharacteristic g M) L, (∀ᵐ u, evalThetaPolynomial s τ σ ε Q u ≠ 0) ∧
      ∀ u, evalThetaPolynomial s τ σ ε Q u ≠ 0 →
        evalFieldElement s τ σ ε ρ k =ᶠ[𝓝 u] regularThetaEval s τ σ ε ρ k := by
  refine ⟨hex.choose.2, evalThetaPolynomial_ae_ne_zero hτ hKer hex.choose_spec.1, fun u hu => ?_⟩
  have hFunEq : evalFieldElement s τ σ ε ρ k = fun v =>
      evalThetaPolynomial s τ σ ε hex.choose.1 v / evalThetaPolynomial s τ σ ε hex.choose.2 v := by
    funext v
    rw [evalFieldElement, dite_eq_left hex]
  rw [hFunEq]
  exact (regular_theta_eval_eventually_eq_div hτ hKer hex.choose_spec.1 hex.choose_spec.2 hu).symm

end Values

section Points

variable {g M : ℕ} {L : Type} [Field L] {F : Type} [Field F] [Algebra L F]
  {ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F} {s : L →+* ℂ}
  {τ : Matrix (Fin g) (Fin g) ℂ} {σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M}
  {ε : ThetaCharacteristic g M → ℂ}

private theorem eval_two_scale_of_is_homogeneous {S : Type} [CommSemiring S] (f : L →+* S) {d : ℕ}
    {B : MvPolynomial (ThetaCharacteristic g M) L} (hB : B.IsHomogeneous d) (a : S)
    (x : ThetaCharacteristic g M → S) :
    eval₂ f (fun c => a * x c) B = a ^ d * eval₂ f x B := by
  rw [eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hDegreeSum : ∑ i, e i = d := by
    rw [← Finsupp.degree_eq_sum]
    by_contra h
    exact (mem_support_iff.mp he) (hB.coeff_eq_zero h)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hDegreeSum]
  ring

private def modelRingEmbedding {hM : 0 < M} (m : ImportedTopFormModel L (thetaFunctionField hM ρ) g) :
    m.ring →ₐ[L] F :=
  (thetaFunctionField hM ρ).val.comp m.ring.val

private theorem model_ring_embedding_injective {hM : 0 < M}
    (m : ImportedTopFormModel L (thetaFunctionField hM ρ) g) : Function.Injective (modelRingEmbedding m) :=
  Subtype.val_injective.comp Subtype.val_injective

private theorem embed_homogeneous_theta_aeval {hM : 0 < M}
    {m : ImportedTopFormModel L (thetaFunctionField hM ρ) g} (hm : ∀ c, thetaRatio2 hM ρ c ∈ m.ring)
    {d : ℕ} {B : MvPolynomial (ThetaCharacteristic g M) L} (hB : B.IsHomogeneous d) :
    modelRingEmbedding m (aeval (fun c => (⟨thetaRatio2 hM ρ c, hm c⟩ : m.ring)) B) =
      ρ B / ρ (X (zeroCharacteristic hM)) ^ d := by
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  have ht : (fun c => modelRingEmbedding m (⟨thetaRatio2 hM ρ c, hm c⟩ : m.ring)) =
      fun c => (ρ (X (zeroCharacteristic hM)))⁻¹ * ρ (X c) := by
    funext c
    exact div_eq_inv_mul _ _
  rw [ht, aeval_def, eval_two_scale_of_is_homogeneous _ hB, ← aeval_def, inv_pow, inv_mul_eq_div]
  congr 1
  exact (DFunLike.congr_fun (aeval_unique ρ) B).symm

private theorem theta_ratio_aeval_eq_zero_of_ker {hM : 0 < M}
    {m : ImportedTopFormModel L (thetaFunctionField hM ρ) g} (hm : ∀ c, thetaRatio2 hM ρ c ∈ m.ring)
    (hhom : ∀ P ∈ RingHom.ker ρ, ∀ d, homogeneousComponent d P ∈ RingHom.ker ρ)
    {P : MvPolynomial (ThetaCharacteristic g M) L} (hP : P ∈ RingHom.ker ρ) :
    aeval (fun c => (⟨thetaRatio2 hM ρ c, hm c⟩ : m.ring)) P = 0 := by
  apply model_ring_embedding_injective m
  rw [map_zero, ← MvPolynomial.sum_homogeneousComponent P, map_sum, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [embed_homogeneous_theta_aeval hm (homogeneousComponent_isHomogeneous i P),
    RingHom.mem_ker.1 (hhom P hP i), zero_div]

private theorem theta_series_eq_one_of_is_empty [IsEmpty (Fin g)] (z : Fin g → ℂ)
    (c : ThetaCharacteristic g M) : thetaSeries M τ z c = 1 := by
  rw [thetaSeries, tsum_eq_single 0 fun n hn => absurd (Subsingleton.elim n 0) hn]
  simp [dotProduct]

private theorem rho_zero_characteristic_ne_zero (hM : 0 < M)
    (hKer : RingHom.ker ρ = thetaRelationIdeal2 L s τ M σ ε) (hε : ∀ c, ‖ε c‖ = 1)
    (m : ImportedTopFormModel L (thetaFunctionField hM ρ) g) : ρ (X (zeroCharacteristic hM)) ≠ 0 := by
  intro h0
  have hbot : ∀ k : thetaFunctionField hM ρ, ∃ a : L, algebraMap L _ a = k := by
    intro k
    have hle : thetaFunctionField hM ρ ≤ ⊥ := by
      rw [thetaFunctionField, IntermediateField.adjoin_le_iff]
      rintro _ ⟨c, rfl⟩
      have hRhoZero : ρ (X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)) = 0 := h0
      simp only [hRhoZero, div_zero]
      exact zero_mem _
    obtain ⟨a, ha⟩ := IntermediateField.mem_bot.1 (hle k.2)
    exact ⟨a, Subtype.ext ha⟩
  have hempty : IsEmpty (Fin g) := ⟨fun j => by
    obtain ⟨a, ha⟩ := hbot (m.coord j)
    apply m.isTranscendenceBasis.1.transcendental j
    rw [← ha]
    exact isAlgebraic_algebraMap a⟩
  have h1 := theta_eval_eq_zero_of_map_eq_zero (σ := σ) (ε := ε) hKer h0 0
  rw [evalThetaPolynomial, eval₂_X, theta_series_eq_one_of_is_empty, mul_one] at h1
  have h2 := hε (zeroCharacteristic hM)
  rw [h1, norm_zero] at h2
  exact zero_ne_one h2

private theorem exists_period_point_realizing_hom (hM : 0 < M) (hτ : sourceSiegel τ)
    (hshift : periodCellFundamentalDomain) (shiftExists : thetaQuasiPeriodicity)
    (hKer : RingHom.ker ρ = thetaRelationIdeal2 L s τ M σ ε)
    (hhom : ∀ P ∈ RingHom.ker ρ, ∀ d, homogeneousComponent d P ∈ RingHom.ker ρ)
    (himage : twistedPointsParametrized ρ s τ σ ε) {m : ImportedTopFormModel L (thetaFunctionField hM ρ) g}
    (hModel22 : homogeneousRatioModel hM m) (hRhoXNe2 : ρ (X (zeroCharacteristic hM)) ≠ 0)
    (φ : m.ring →+* ℂ) (hφ : φ.comp (algebraMap L m.ring) = s) :
    ∃ u ∈ periodParallelotope τ M, ∀ r : m.ring,
      u ∈ thetaRegularLocus s τ σ ε ρ ((r : thetaFunctionField hM ρ) : F) ∧
        φ r = regularThetaEval s τ σ ε ρ ((r : thetaFunctionField hM ρ) : F) u := by
  set w := ρ (X (zeroCharacteristic hM)) with hw
  let t : ThetaCharacteristic g M → m.ring := fun c => ⟨thetaRatio2 hM ρ c, hModel22.1 c⟩
  let p : ThetaCharacteristic g M → ℂ := fun c => φ (t c)
  have hφa : ∀ P, φ (aeval t P) = eval₂ s p P := by
    intro P
    rw [aeval_def, eval₂_comp_left, hφ]
    rfl
  have hTEq : t (zeroCharacteristic hM) = 1 := by
    apply model_ring_embedding_injective m
    rw [map_one]
    exact div_self hRhoXNe2
  have hp0 : p ≠ 0 := by
    intro h
    have h1 := congrFun h (zeroCharacteristic hM)
    simp only [p, hTEq, map_one, Pi.zero_apply] at h1
    exact one_ne_zero h1
  have hKerEval : ∀ P ∈ RingHom.ker ρ, eval₂ s p P = 0 := by
    intro P hP
    rw [← hφa, theta_ratio_aeval_eq_zero_of_ker hModel22.1 hhom hP, map_zero]
  obtain ⟨z, κ, hκ, hpz⟩ := himage p hp0 hKerEval
  obtain ⟨a, b, hab⟩ := hshift g M τ hM hτ z
  obtain ⟨e, he, hESpec⟩ := shiftExists g M τ σ ε hM hτ z a b
  refine ⟨z + scaledLatticeVector τ M a b, hab, fun r => ?_⟩
  set u := z + scaledLatticeVector τ M a b with hu
  have hPEq : p = fun c => (κ * e⁻¹) * twistedThetaVector M τ σ ε u c := by
    funext c
    have h1 := congrFun hpz c
    have h2 := congrFun hESpec c
    simp only [Pi.smul_apply, smul_eq_mul] at h1 h2
    rw [h1, h2, mul_assoc κ, inv_mul_cancel_left₀ he]
  have hHomogImp : ∀ {d : ℕ} {A : MvPolynomial (ThetaCharacteristic g M) L}, A.IsHomogeneous d →
      eval₂ s p A = (κ * e⁻¹) ^ d * evalThetaPolynomial s τ σ ε A u := by
    intro d A hA
    rw [hPEq, eval_two_scale_of_is_homogeneous s hA]
    rfl
  obtain ⟨d, A, B, hA, hB, hBEval, hr, β, hβ, hRepr⟩ := hModel22.2 (r : thetaFunctionField hM ρ) r.2
  have hPowNeZero : w ^ d ≠ 0 := pow_ne_zero _ hRhoXNe2
  have hBt : modelRingEmbedding m (aeval t B) = ρ B / w ^ d := embed_homogeneous_theta_aeval hModel22.1 hB
  have hAEval : modelRingEmbedding m (aeval t A) = ρ A / w ^ d := embed_homogeneous_theta_aeval hModel22.1 hA
  have hinv : aeval t B * (⟨β, hβ⟩ : m.ring) = 1 := by
    apply model_ring_embedding_injective m
    rw [map_mul, map_one, hBt]
    change ρ B / w ^ d * ((β : thetaFunctionField hM ρ) : F) = 1
    rw [hRepr, ← hw]
    field_simp
  have hRMul : r * aeval t B = aeval t A := by
    apply model_ring_embedding_injective m
    rw [map_mul, hBt, hAEval]
    change ((r : thetaFunctionField hM ρ) : F) * (ρ B / w ^ d) = ρ A / w ^ d
    rw [hr]
    field_simp
  have hPhiBNe : φ (aeval t B) ≠ 0 := by
    intro h
    have h1 := congrArg φ hinv
    rw [map_mul, h, zero_mul, map_one] at h1
    exact zero_ne_one h1
  have hEvalNeZero32 : evalThetaPolynomial s τ σ ε B u ≠ 0 := by
    intro h
    apply hPhiBNe
    rw [hφa, hHomogImp hB, h, mul_zero]
  have hk : (κ * e⁻¹) ^ d ≠ 0 := pow_ne_zero _ (mul_ne_zero hκ (inv_ne_zero he))
  have hPhiR : φ r = evalThetaPolynomial s τ σ ε A u / evalThetaPolynomial s τ σ ε B u := by
    have h1 := congrArg φ hRMul
    rw [map_mul, hφa, hφa, hHomogImp hB, hHomogImp hA] at h1
    rw [eq_div_iff hEvalNeZero32]
    apply mul_left_cancel₀ hk
    linear_combination h1
  exact ⟨⟨(A, B), hBEval, hr, hEvalNeZero32⟩, by rw [hPhiR, regular_theta_eval_eq_div hKer hBEval hr hEvalNeZero32]⟩

end Points

theorem regular_theta_evaluation_reduction : fiberComparisonFromPeriodicity := by
  intro hshift shiftExists g M hM L _ F _ _ ρ s τ σ ε m hτ hε hKer hhom himage hModel22
  have hRhoXNe2 := rho_zero_characteristic_ne_zero hM hKer hε m
  set coeffF : F := ((m.coeff : thetaFunctionField hM ρ) : F) with hFSpec
  set coordF : Fin g → F := fun j => ((m.coord j : thetaFunctionField hM ρ) : F) with hxF
  set U := thetaRegularLocus s τ σ ε ρ coeffF ∩ ⋂ j, thetaRegularLocus s τ σ ε ρ (coordF j) with hU
  set mapU : (Fin g → ℂ) → Fin g → ℂ := fun u j => regularThetaEval s τ σ ε ρ (coordF j) u with hDep
  set H := regularThetaEval s τ σ ε ρ coeffF with hH
  refine ⟨U, mapU, H, ?_, ?_, ?_, ?_, ?_⟩
  · exact (is_open_theta_regular_locus hτ _).inter (isOpen_iInter_of_finite fun j => is_open_theta_regular_locus hτ _)
  · exact differentiableOn_pi.2 fun j u hu =>
      (differentiable_at_regular_theta_eval hτ hKer (Set.mem_iInter.1 hu.2 j)).differentiableWithinAt
  · exact fun u hu => (differentiable_at_regular_theta_eval hτ hKer hu.1).differentiableWithinAt
  · have hrep : ∀ r : m.ring, ∃ PQ : MvPolynomial (ThetaCharacteristic g M) L ×
        MvPolynomial (ThetaCharacteristic g M) L,
        ρ PQ.2 ≠ 0 ∧ ((r : thetaFunctionField hM ρ) : F) = ρ PQ.1 / ρ PQ.2 := by
      intro r
      obtain ⟨d, A, B, -, -, hB, hr, -⟩ := hModel22.2 (r : thetaFunctionField hM ρ) r.2
      exact ⟨(A, B), hB, hr⟩
    obtain ⟨hQ, hQf, hf⟩ := exists_denominator_eval_agreement hτ hKer (hrep m.coeff)
    choose hQRep hQx hx using fun j => exists_denominator_eval_agreement hτ hKer (hrep (m.coord j))
    filter_upwards [hQf, ae_all_iff.2 hQx] with u hu1 hu2 _
    rw [modelJacobianFunction, (hf u hu1).eq_of_nhds]
    congr 2
    ext j k
    simp only [Matrix.of_apply]
    rw [(hx j u (hu2 j)).fderiv_eq]
  · intro z
    choose homLift homLiftSpec hHomSpec using fun φ : {φ : m.ring →+* ℂ //
        φ.comp (algebraMap L m.ring) = s ∧ ∀ j, φ (m.coord j) = z j} =>
      exists_period_point_realizing_hom hM hτ hshift shiftExists hKer hhom himage hModel22 hRhoXNe2 φ.1 φ.2.1
    let ψ : {φ : m.ring →+* ℂ // φ.comp (algebraMap L m.ring) = s ∧ ∀ j, φ (m.coord j) = z j} →
        {u // u ∈ U ∩ periodParallelotope τ M ∧ mapU u = z} := fun φ =>
      ⟨homLift φ, ⟨⟨(hHomSpec φ m.coeff).1, Set.mem_iInter.2 fun j => (hHomSpec φ (m.coord j)).1⟩, homLiftSpec φ⟩,
        funext fun j => (hHomSpec φ (m.coord j)).2.symm.trans (φ.2.2 j)⟩
    have hinj : Function.Injective ψ := by
      intro φ₁ φ₂ h
      have hu : homLift φ₁ = homLift φ₂ := congrArg Subtype.val h
      apply Subtype.ext
      apply RingHom.ext
      intro r
      rw [(hHomSpec φ₁ r).2, (hHomSpec φ₂ r).2, hu]
    refine le_trans (le_of_eq (tsum_congr fun φ => ?_))
      (ENNReal.tsum_comp_le_tsum_of_injective hinj fun u => (‖H u.1‖₊ : ENNReal) ^ 2)
    rw [(hHomSpec φ m.coeff).2]

end ArithmeticCore.AbelianHeights2
