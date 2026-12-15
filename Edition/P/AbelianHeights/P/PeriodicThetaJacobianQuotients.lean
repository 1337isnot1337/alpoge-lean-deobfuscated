/- Reading edition
Combines equal-weight representations of theta field elements with differentiation and
lattice translation identities to establish a periodic Jacobian quotient with locally
finite square integral.
-/

module
public import P.AbelianHeights.T.ThetaModelArchimedeanAndLocalInputs
import P.AbelianHeights.T.ThetaSeriesMeasureTheory
import P.AbelianHeights.T.ThetaSeriesDifferentiability
import P.AbelianHeights.T.ThetaSeriesQuasiPeriodicity
import P.AbelianHeights.P.PeriodIntegralEnergyBound

public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MeasureTheory MvPolynomial ThetaAnalysis Filter Topology ThetaDifferentiability
  ThetaQuasiPeriodicity ThetaArchimedeanEnergyBound

section Realize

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
    (hVanish33 : RingHom.ker ρ = thetaRelationIdeal2 L s τ M σ ε)
    {P : MvPolynomial (ThetaCharacteristic g M) L} (h : ρ P = 0) (z : Fin g → ℂ) :
    evalThetaPolynomial s τ σ ε P z = 0 := by
  have hP : P ∈ thetaRelationIdeal2 L s τ M σ ε := by
    rw [← hVanish33]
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

private theorem differentiable_theta_eval_fderiv (hτ : sourceSiegel τ)
    (P : MvPolynomial (ThetaCharacteristic g M) L) (v : Fin g → ℂ) :
    Differentiable ℂ fun z => fderiv ℂ (evalThetaPolynomial s τ σ ε P) z v := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have : evalThetaPolynomial s τ σ ε (MvPolynomial.C a) = fun _ => s a :=
      funext fun z => by simp [evalThetaPolynomial]
    have h0 : (fun z => fderiv ℂ (fun _ : Fin g → ℂ => s a) z v) = fun _ => 0 :=
      funext fun z => by simp
    rw [this, h0]
    exact differentiable_const _
  | add p q hp hq =>
    have : evalThetaPolynomial s τ σ ε (p + q) =
        fun z => evalThetaPolynomial s τ σ ε p z + evalThetaPolynomial s τ σ ε q z :=
      funext fun z => evalThetaPolynomial_add p q z
    have e : (fun z => fderiv ℂ (evalThetaPolynomial s τ σ ε (p + q)) z v) = fun z =>
        fderiv ℂ (evalThetaPolynomial s τ σ ε p) z v +
          fderiv ℂ (evalThetaPolynomial s τ σ ε q) z v := by
      funext z
      rw [this, fderiv_fun_add (differentiable_twisted_theta_eval hτ p z)
        (differentiable_twisted_theta_eval hτ q z)]
      rfl
    rw [e]
    exact hp.add hq
  | mul_X p c hp =>
    have hθ : Differentiable ℂ fun z => thetaSeries M τ z (σ c) :=
      differentiable_theta_series hτ.2 (σ c)
    have hh : Differentiable ℂ fun z => ε c * thetaSeries M τ z (σ c) :=
      (differentiable_const _).mul hθ
    have : evalThetaPolynomial s τ σ ε (p * MvPolynomial.X c) =
        fun z => evalThetaPolynomial s τ σ ε p z * (ε c * thetaSeries M τ z (σ c)) := by
      funext z
      rw [evalThetaPolynomial_mul]
      simp [evalThetaPolynomial]
    have e : (fun z => fderiv ℂ (evalThetaPolynomial s τ σ ε (p * MvPolynomial.X c)) z v) =
        fun z => evalThetaPolynomial s τ σ ε p z *
            (ε c * fderiv ℂ (fun w => thetaSeries M τ w (σ c)) z v) +
          ε c * thetaSeries M τ z (σ c) * fderiv ℂ (evalThetaPolynomial s τ σ ε p) z v := by
      funext z
      rw [this, fderiv_fun_mul (differentiable_twisted_theta_eval hτ p z) (hh z),
        fderiv_const_mul (hθ z)]
      simp
    rw [e]
    exact ((differentiable_twisted_theta_eval hτ p).mul
      ((differentiable_const _).mul (thetaSeries_fderiv_differentiable hτ.2 (σ c) v))).add
      (hh.mul hp)

private theorem exists_theta_eval_ne_zero_of_map_ne_zero
    (hVanish33 : RingHom.ker ρ = thetaRelationIdeal2 L s τ M σ ε)
    {P : MvPolynomial (ThetaCharacteristic g M) L} (h : ρ P ≠ 0) :
    ∃ z, evalThetaPolynomial s τ σ ε P z ≠ 0 := by
  by_contra hAe2
  push Not at hAe2
  apply h
  have hP : P ∈ thetaRelationIdeal2 L s τ M σ ε := by
    rw [thetaRelationIdeal2, RingHom.mem_ker]
    funext z
    rw [eval2Hom_apply_eq_evalTheta]
    exact hAe2 z
  rw [← hVanish33] at hP
  exact hP

private theorem evalThetaPolynomial_ae_ne_zero (hτ : sourceSiegel τ)
    (hVanish33 : RingHom.ker ρ = thetaRelationIdeal2 L s τ M σ ε)
    {P : MvPolynomial (ThetaCharacteristic g M) L} (h : ρ P ≠ 0) :
    ∀ᵐ z, evalThetaPolynomial s τ σ ε P z ≠ 0 :=
  ae_ne_zero_of_differentiable (differentiable_twisted_theta_eval hτ P)
    (exists_theta_eval_ne_zero_of_map_ne_zero hVanish33 h)

private theorem evalThetaPolynomial_eq_of_rho_eq
    (hVanish33 : RingHom.ker ρ = thetaRelationIdeal2 L s τ M σ ε)
    {P Q : MvPolynomial (ThetaCharacteristic g M) L} (h : ρ P = ρ Q) (z : Fin g → ℂ) :
    evalThetaPolynomial s τ σ ε P z = evalThetaPolynomial s τ σ ε Q z := by
  have h0 : ρ (P - Q) = 0 := by rw [map_sub, h, sub_self]
  have h1 := theta_eval_eq_zero_of_map_eq_zero hVanish33 h0 z
  simp only [evalThetaPolynomial, MvPolynomial.eval₂_sub] at h1 ⊢
  exact sub_eq_zero.1 h1

variable (s τ σ ε) in
private def HasThetaScalingWeight (d : ℕ) (P : MvPolynomial (ThetaCharacteristic g M) L) : Prop :=
  ∀ z w : Fin g → ℂ, ∀ E : ℂ, (∀ c, thetaSeries M τ w c = E * thetaSeries M τ z c) →
    evalThetaPolynomial s τ σ ε P w = E ^ d * evalThetaPolynomial s τ σ ε P z

private theorem theta_scaling_weight_const (a : L) : HasThetaScalingWeight s τ σ ε 0 (MvPolynomial.C a) :=
  fun z w E _ => by simp [evalThetaPolynomial]

private theorem theta_scaling_weight_one : HasThetaScalingWeight s τ σ ε 0 (1 : MvPolynomial _ L) :=
  fun z w E _ => by simp [evalThetaPolynomial]

private theorem theta_scaling_weight_zero (d : ℕ) :
    HasThetaScalingWeight s τ σ ε d (0 : MvPolynomial (ThetaCharacteristic g M) L) :=
  fun z w E _ => by simp [evalThetaPolynomial]

private theorem theta_scaling_weight_X (c : ThetaCharacteristic g M) :
    HasThetaScalingWeight s τ σ ε 1 (MvPolynomial.X c : MvPolynomial _ L) :=
  fun z w E hE => by simp only [evalThetaPolynomial, eval₂_X, hE]; ring

private theorem HasThetaScalingWeight.mul {d d' : ℕ} {P P' : MvPolynomial (ThetaCharacteristic g M) L}
    (h : HasThetaScalingWeight s τ σ ε d P) (h' : HasThetaScalingWeight s τ σ ε d' P') :
    HasThetaScalingWeight s τ σ ε (d + d') (P * P') := fun z w E hE => by
  rw [evalThetaPolynomial_mul, evalThetaPolynomial_mul, h z w E hE, h' z w E hE]
  ring

private theorem HasThetaScalingWeight.add {d : ℕ} {P P' : MvPolynomial (ThetaCharacteristic g M) L}
    (h : HasThetaScalingWeight s τ σ ε d P) (h' : HasThetaScalingWeight s τ σ ε d P') :
    HasThetaScalingWeight s τ σ ε d (P + P') := fun z w E hE => by
  rw [evalThetaPolynomial_add, evalThetaPolynomial_add, h z w E hE, h' z w E hE]
  ring

private theorem exists_equal_weight_theta_fraction (hM : 0 < M) (k : thetaFunctionField hM ρ) :
    ∃ (A B : MvPolynomial (ThetaCharacteristic g M) L) (d : ℕ), ρ B ≠ 0 ∧ (k : F) = ρ A / ρ B ∧
      HasThetaScalingWeight s τ σ ε d A ∧ HasThetaScalingWeight s τ σ ε d B := by
  obtain ⟨k, hk⟩ := k
  simp only
  induction hk using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨c, rfl⟩ := hx
    by_cases h0 : ρ (MvPolynomial.X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)) = 0
    · exact ⟨0, 1, 0, by simp, by simp [h0], theta_scaling_weight_zero 0, theta_scaling_weight_one⟩
    · exact ⟨MvPolynomial.X c, _, 1, h0, rfl, theta_scaling_weight_X c, theta_scaling_weight_X _⟩
  | algebraMap x =>
    exact ⟨MvPolynomial.C x, 1, 0, by simp, by simp, theta_scaling_weight_const x, theta_scaling_weight_one⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, Q, d, hQ, rfl, hP1, hRatEq⟩ := hx
    obtain ⟨P', Q', d', hQ', rfl, hP2, hRatEq2⟩ := hy
    refine ⟨P * Q' + P' * Q, Q * Q', d + d', by simp [hQ, hQ'], by
      rw [div_add_div _ _ hQ hQ']; simp only [map_add, map_mul]; ring, ?_, hRatEq.mul hRatEq2⟩
    refine (hP1.mul hRatEq2).add ?_
    rw [add_comm]
    exact hP2.mul hRatEq
  | inv x _ hx =>
    obtain ⟨P, Q, d, hQ, rfl, hP1, hRatEq⟩ := hx
    by_cases hP : ρ P = 0
    · exact ⟨0, 1, 0, by simp, by simp [hP], theta_scaling_weight_zero 0, theta_scaling_weight_one⟩
    · exact ⟨Q, P, d, hP, by rw [inv_div], hRatEq, hP1⟩
  | mul x y _ _ hx hy =>
    obtain ⟨P, Q, d, hQ, rfl, hP1, hRatEq⟩ := hx
    obtain ⟨P', Q', d', hQ', rfl, hP2, hRatEq2⟩ := hy
    exact ⟨P * P', Q * Q', d + d', by simp [hQ, hQ'], by rw [map_mul, map_mul, mul_div_mul_comm],
      hP1.mul hP2, hRatEq.mul hRatEq2⟩

private theorem exists_theta_eval_fraction (hM : 0 < M) (k : thetaFunctionField hM ρ) :
    ∃ A B : MvPolynomial (ThetaCharacteristic g M) L, ρ B ≠ 0 ∧ (k : F) = ρ A / ρ B ∧
      evalFieldElement s τ σ ε ρ (k : F) =
        fun z => evalThetaPolynomial s τ σ ε A z / evalThetaPolynomial s τ σ ε B z := by
  obtain ⟨P, Q, _, hQ, hk, -, -⟩ := exists_equal_weight_theta_fraction (s := s) (τ := τ) (σ := σ) (ε := ε) hM k
  have hex : ∃ PQ : MvPolynomial (ThetaCharacteristic g M) L × MvPolynomial (ThetaCharacteristic g M) L,
      ρ PQ.2 ≠ 0 ∧ (k : F) = ρ PQ.1 / ρ PQ.2 := ⟨(P, Q), hQ, hk⟩
  refine ⟨hex.choose.1, hex.choose.2, hex.choose_spec.1, hex.choose_spec.2, ?_⟩
  funext z
  rw [evalFieldElement, dite_eq_left_of_eq_true (eq_true hex)]

private theorem ae_locally_periodic_theta_eval (hM : 0 < M) (hτ : sourceSiegel τ)
    (hVanish33 : RingHom.ker ρ = thetaRelationIdeal2 L s τ M σ ε) (k : thetaFunctionField hM ρ)
    (p q : Fin g → ℤ) :
    ∀ᵐ z, (fun w => evalFieldElement s τ σ ε ρ (k : F) (w + scaledLatticeVector τ M p q)) =ᶠ[𝓝 z]
      evalFieldElement s τ σ ε ρ (k : F) := by
  obtain ⟨P, Q, hQ, hk, hRatEq3⟩ :=
    exists_theta_eval_fraction (s := s) (τ := τ) (σ := σ) (ε := ε) hM k
  obtain ⟨A, B, d, hB, hk', hA, hBs⟩ :=
    exists_equal_weight_theta_fraction (s := s) (τ := τ) (σ := σ) (ε := ε) hM k
  set v := scaledLatticeVector τ M p q
  have hProductEq : ∀ w, evalThetaPolynomial s τ σ ε P w * evalThetaPolynomial s τ σ ε B w =
      evalThetaPolynomial s τ σ ε A w * evalThetaPolynomial s τ σ ε Q w := by
    intro w
    have h1 : ρ (P * B) = ρ (A * Q) := by
      rw [map_mul, map_mul]
      exact (div_eq_div_iff hQ hB).1 (hk.symm.trans hk')
    have h2 := evalThetaPolynomial_eq_of_rho_eq hVanish33 h1 w
    rwa [evalThetaPolynomial_mul, evalThetaPolynomial_mul] at h2
  have hDiff26 := differentiable_twisted_theta_eval (s := s) (σ := σ) (ε := ε) hτ Q
  have hDiffB := differentiable_twisted_theta_eval (s := s) (σ := σ) (ε := ε) hτ B
  have hDiffShift : Differentiable ℂ (evalThetaPolynomial s τ σ ε Q ∘ fun z => z + v) :=
    hDiff26.comp (differentiable_id.add_const v)
  have hAeNonzero : ∀ᵐ z, evalThetaPolynomial s τ σ ε Q (z + v) ≠ 0 := by
    refine ae_ne_zero_of_differentiable hDiffShift ?_
    obtain ⟨z, hz⟩ := exists_theta_eval_ne_zero_of_map_ne_zero hVanish33 hQ
    exact ⟨z - v, by simpa using hz⟩
  filter_upwards [evalThetaPolynomial_ae_ne_zero hτ hVanish33 hQ, hAeNonzero,
    evalThetaPolynomial_ae_ne_zero hτ hVanish33 hB] with z hNeZero76 hz2 hz3
  have hU : IsOpen ({w | evalThetaPolynomial s τ σ ε Q w ≠ 0} ∩
      ({w | evalThetaPolynomial s τ σ ε Q (w + v) ≠ 0} ∩ {w | evalThetaPolynomial s τ σ ε B w ≠ 0})) :=
    (isOpen_ne_fun hDiff26.continuous continuous_const).inter
      ((isOpen_ne_fun hDiffShift.continuous continuous_const).inter
        (isOpen_ne_fun hDiffB.continuous continuous_const))
  filter_upwards [hU.mem_nhds ⟨hNeZero76, hz2, hz3⟩] with w hw
  obtain ⟨hw1, hwPeriod, hwBound⟩ := hw
  obtain ⟨E, hE, hComponent⟩ := thetaSeries_quasiPeriodic hτ.1 hM p q w
  have hAEq := hA w (w + v) E hComponent
  have hBsEq := hBs w (w + v) E hComponent
  have hPowNe : E ^ d ≠ 0 := pow_ne_zero _ hE
  rw [hRatEq3]
  simp only
  rw [div_eq_div_iff hwPeriod hw1]
  have c1 := hProductEq w
  have c2 := hProductEq (w + v)
  rw [hAEq, hBsEq] at c2
  apply mul_left_cancel₀ (mul_ne_zero hPowNe hwBound)
  linear_combination (evalThetaPolynomial s τ σ ε Q w) * c2 -
    (E ^ d * evalThetaPolynomial s τ σ ε Q (w + v)) * c1

end Realize

private theorem fderiv_div_mul_sq {g : ℕ} {A B : (Fin g → ℂ) → ℂ} (hA : Differentiable ℂ A)
    (hB : Differentiable ℂ B) {z : Fin g → ℂ} (hz : B z ≠ 0) (v : Fin g → ℂ) :
    fderiv ℂ (fun w => A w / B w) z v * B z ^ 2 =
      fderiv ℂ A z v * B z - A z * fderiv ℂ B z v := by
  have hR : DifferentiableAt ℂ (fun w => A w / B w) z := by
    simp only [div_eq_mul_inv]
    exact (hA z).fun_mul ((hB z).fun_inv hz)
  have hDivMulEq : (fun w => A w / B w * B w) =ᶠ[𝓝 z] A :=
    (hB.continuous.continuousAt.eventually_ne hz).mono fun w hw => div_mul_cancel₀ (A w) hw
  have h1 : fderiv ℂ (fun w => A w / B w * B w) z = fderiv ℂ A z := hDivMulEq.fderiv_eq
  rw [fderiv_fun_mul hR (hB z)] at h1
  have h2 := congrArg (fun T : (Fin g → ℂ) →L[ℂ] ℂ => T v) h1
  simp only [add_apply, smul_apply, smul_eq_mul] at h2
  rw [← h2]
  field_simp
  ring

private theorem differentiable_finset_prod3 {g : ℕ} {ι : Type} (u : Finset ι)
    (f : ι → (Fin g → ℂ) → ℂ) (h : ∀ i, Differentiable ℂ (f i)) :
    Differentiable ℂ fun z => ∏ i ∈ u, f i z := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact differentiable_const _
  | insert a u ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a).mul ih

private theorem differentiable_matrix_det {g : ℕ} {N : (Fin g → ℂ) → Matrix (Fin g) (Fin g) ℂ}
    (h : ∀ j k, Differentiable ℂ fun z => N z j k) : Differentiable ℂ fun z => (N z).det := by
  simp only [Matrix.det_apply']
  exact Differentiable.fun_sum fun π _ => (differentiable_const _).mul
    (differentiable_finset_prod3 Finset.univ (fun i z => N z (π i) i) fun i => h _ _)

theorem jacobian_periodic_quotient : jacobianPeriodicQuotient := by
  intro g M hM L _ _ F _ _ ρ s τ σ ε m hτ _ hVanish33 hsep hreg
  choose A B hB hk hRatEq3 using fun k : thetaFunctionField hM ρ =>
    exists_theta_eval_fraction (s := s) (τ := τ) (σ := σ) (ε := ε) hM k
  let T := evalThetaPolynomial s τ σ ε
  have hThetaDiff : ∀ P, Differentiable ℂ (T P) := fun P => differentiable_twisted_theta_eval hτ P
  let f : thetaFunctionField hM ρ := m.coeff
  let x : Fin g → thetaFunctionField hM ρ := fun j => m.coord j
  let D : (Fin g → ℂ) → Matrix (Fin g) (Fin g) ℂ := fun z => Matrix.of fun j k =>
    fderiv ℂ (T (A (x j))) z (Pi.single k 1) * T (B (x j)) z -
      T (A (x j)) z * fderiv ℂ (T (B (x j))) z (Pi.single k 1)
  let numerator : (Fin g → ℂ) → ℂ := fun z => T (A f) z * (D z).det
  let denominator : (Fin g → ℂ) → ℂ := fun z => T (B f) z * ∏ j, T (B (x j)) z ^ 2
  have hNumDiff : Differentiable ℂ numerator := (hThetaDiff _).mul (differentiable_matrix_det fun j k =>
    ((differentiable_theta_eval_fderiv hτ _ _).mul (hThetaDiff _)).sub
      ((hThetaDiff _).mul (differentiable_theta_eval_fderiv hτ _ _)))
  have hDiff26 : Differentiable ℂ denominator :=
    (hThetaDiff _).mul (differentiable_finset_prod3 Finset.univ
      (fun j z => T (B (x j)) z ^ 2) fun j => (hThetaDiff _).pow 2)
  have hAeNonzero2 : ∀ᵐ z, T (B f) z ≠ 0 ∧ ∀ j, T (B (x j)) z ≠ 0 :=
    (evalThetaPolynomial_ae_ne_zero hτ hVanish33 (hB f)).and
      (ae_all_iff.2 fun j => evalThetaPolynomial_ae_ne_zero hτ hVanish33 (hB (x j)))
  have hAeQuot : ∀ᵐ z, denominator z ≠ 0 ∧ modelJacobianFunction hM m s τ σ ε z = numerator z / denominator z := by
    filter_upwards [hAeNonzero2] with z hz
    have hProdNe : ∏ j, T (B (x j)) z ^ 2 ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hz.2 j)
    refine ⟨mul_ne_zero hz.1 hProdNe, ?_⟩
    have hDz : D z = Matrix.of fun j k => T (B (x j)) z ^ 2 *
        fderiv ℂ (evalFieldElement s τ σ ε ρ ((x j : thetaFunctionField hM ρ) : F)) z
          (Pi.single k 1) := by
      ext j k
      simp only [D, Matrix.of_apply]
      rw [hRatEq3 (x j), mul_comm (T (B (x j)) z ^ 2),
        fderiv_div_mul_sq (hThetaDiff _) (hThetaDiff _) (hz.2 j)]
    have hEval : modelJacobianFunction hM m s τ σ ε z =
        evalFieldElement s τ σ ε ρ ((f : thetaFunctionField hM ρ) : F) z *
          (Matrix.of fun j k : Fin g =>
            fderiv ℂ (evalFieldElement s τ σ ε ρ ((x j : thetaFunctionField hM ρ) : F)) z
              (Pi.single k 1)).det := rfl
    have hMatrixEq : (Matrix.of fun j k => T (B (x j)) z ^ 2 *
        fderiv ℂ (evalFieldElement s τ σ ε ρ ((x j : thetaFunctionField hM ρ) : F)) z
          (Pi.single k 1)).det = (∏ j, T (B (x j)) z ^ 2) *
        (Matrix.of fun j k : Fin g =>
          fderiv ℂ (evalFieldElement s τ σ ε ρ ((x j : thetaFunctionField hM ρ) : F)) z
            (Pi.single k 1)).det := by
      rw [← Matrix.det_mul_column]
      simp only [Matrix.of_apply]
    have hb := hz.1
    simp only [numerator, denominator]
    rw [hEval, hDz, hMatrixEq, hRatEq3 f]
    have hp := hProdNe
    simp only [T] at hb hp ⊢
    field_simp
  have hper : ∀ p q : Fin g → ℤ, ∀ᵐ z, modelJacobianFunction hM m s τ σ ε (z + scaledLatticeVector τ M p q) =
      modelJacobianFunction hM m s τ σ ε z := by
    intro p q
    filter_upwards [ae_locally_periodic_theta_eval hM hτ hVanish33 f p q,
      ae_all_iff.2 fun j => ae_locally_periodic_theta_eval hM hτ hVanish33 (x j) p q]
      with z hz hMapZ
    simp only [modelJacobianFunction]
    rw [← hz.eq_of_nhds]
    congr 2
    ext j k
    simp only [Matrix.of_apply]
    rw [← fderiv_comp_add_right, (hMapZ j).fderiv_eq]
  have hquot : ∀ p q : Fin g → ℤ, ∀ᵐ z, denominator z ≠ 0 ∧ denominator (z + scaledLatticeVector τ M p q) ≠ 0 ∧
      numerator (z + scaledLatticeVector τ M p q) / denominator (z + scaledLatticeVector τ M p q) =
        numerator z / denominator z := by
    intro p q
    have hAeShift := (measurePreserving_add_right volume
      (scaledLatticeVector τ M p q)).quasiMeasurePreserving.ae hAeQuot
    filter_upwards [hAeQuot, hAeShift, hper p q] with z h1 h2 h3
    exact ⟨h1.1, h2.1, by rw [← h2.2, ← h1.2, h3]⟩
  refine ⟨numerator, denominator, hNumDiff, hDiff26, hAeQuot.mono fun z hz => hz.1, hAeQuot.mono fun z hz => hz.2,
    fun p q => ?_, fun K hK => ?_⟩
  · filter_upwards [hquot p q] with z hz
    exact (div_eq_div_iff hz.2.1 hz.1).1 hz.2.2
  · refine lintegral_compact_lt_top_of_periodic hτ hM
      (fun p q => (hquot p q).mono fun z hz => by simp only [hz.2.2]) ?_ hK
    calc ∫⁻ z in periodParallelotope τ M, (‖numerator z / denominator z‖₊ : ENNReal) ^ 2
        = ∫⁻ z in periodParallelotope τ M, (‖modelJacobianFunction hM m s τ σ ε z‖₊ : ENNReal) ^ 2 :=
          lintegral_congr_ae (ae_restrict_of_ae (hAeQuot.mono fun z hz => by simp only [hz.2]))
      _ ≤ m.archSqNorm2 s := integral_sqNorm_le_archSqNorm hM m hτ hVanish33 hsep
      _ < ⊤ := (hreg s).2

end ArithmeticCore.AbelianHeights2
