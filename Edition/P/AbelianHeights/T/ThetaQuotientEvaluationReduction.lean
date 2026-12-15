/- Reading edition
Shows evaluations of polynomials in permuted, scaled theta functions are entire, and uses
analytic continuation to reduce theta quotient evaluations under a normal model
hypothesis.
-/

module
public import P.AbelianHeights.T.ThetaJacobianIdentityReductions

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial MeasureTheory

variable {g M : ℕ}

private lemma eval_hom_theta_series_apply {L : Type} [Field L] (s : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M)
    (ε : ThetaCharacteristic g M → ℂ) (R : MvPolynomial (ThetaCharacteristic g M) L) (z : Fin g → ℂ) :
    MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s)
        (fun c w => ε c * thetaSeries M τ w (σ c)) R z = evalThetaPolynomial s τ σ ε R z := by
  induction R using MvPolynomial.induction_on with
  | C a => rw [eval₂Hom_C]; simp [evalThetaPolynomial]
  | add p q hp hq => rw [map_add, Pi.add_apply, hp, hq]; simp [evalThetaPolynomial, eval₂_add]
  | mul_X p c hp =>
    rw [map_mul, Pi.mul_apply, hp, eval₂Hom_X']
    simp [evalThetaPolynomial, eval₂_mul]

private lemma mem_theta_ideal_iff_eval_eq_zero4 {L : Type} [Field L] (s : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M)
    (ε : ThetaCharacteristic g M → ℂ) (R : MvPolynomial (ThetaCharacteristic g M) L) :
    R ∈ thetaRelationIdeal2 L s τ M σ ε ↔ ∀ z, evalThetaPolynomial s τ σ ε R z = 0 := by
  rw [thetaRelationIdeal2, RingHom.mem_ker, funext_iff]
  simp only [eval_hom_theta_series_apply, Pi.zero_apply]

private lemma analyticOnNhd_evalThetaPolynomial2 (hAn : ThetaSeriesAnalyticity) {L : Type} [Field L]
    (s : L →+* ℂ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ)
    (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M) (ε : ThetaCharacteristic g M → ℂ)
    (R : MvPolynomial (ThetaCharacteristic g M) L) :
    AnalyticOnNhd ℂ (evalThetaPolynomial s τ σ ε R) Set.univ := by
  induction R using MvPolynomial.induction_on with
  | C a =>
    have h : evalThetaPolynomial s τ σ ε (C a) = fun _ => s a := by
      funext z; simp [evalThetaPolynomial]
    rw [h]; exact analyticOnNhd_const
  | add p q hp hq =>
    have h : evalThetaPolynomial s τ σ ε (p + q) =
        fun z => evalThetaPolynomial s τ σ ε p z + evalThetaPolynomial s τ σ ε q z := by
      funext z; simp [evalThetaPolynomial, eval₂_add]
    rw [h]; exact hp.add hq
  | mul_X p c hp =>
    have h : evalThetaPolynomial s τ σ ε (p * X c) =
        fun z => evalThetaPolynomial s τ σ ε p z * (ε c * thetaSeries M τ z (σ c)) := by
      funext z; simp [evalThetaPolynomial, eval₂_mul]
    rw [h]; exact hp.mul (analyticOnNhd_const.mul (hAn g M τ hτ (σ c)))

theorem theta_quotient_eval_reduction : thetaQuotientEvalReduction := by
  intro hAn hAeNonzero g M L _ F _ _ ρ s τ' σ ε hτ' _ hRepresentation P Q hQ
  set v := evalThetaPolynomial s τ' σ ε with hWitness
  have hae : ∀ R, ρ R ≠ 0 → ∀ᵐ z, v R z ≠ 0 := by
    intro R hR
    have hExistsNonzero : ∃ z, v R z ≠ 0 := by
      by_contra h
      simp only [not_exists, not_not] at h
      apply hR
      rw [← RingHom.mem_ker, hRepresentation, mem_theta_ideal_iff_eval_eq_zero4]
      exact h
    have hVNonzeroAe := hAeNonzero g (v R) (analyticOnNhd_evalThetaPolynomial2 hAn s hτ' σ ε R) hExistsNonzero
    rw [ae_iff]
    simpa only [not_not] using hVNonzeroAe
  have hex : ∃ PQ : MvPolynomial (ThetaCharacteristic g M) L × MvPolynomial (ThetaCharacteristic g M) L,
      ρ PQ.2 ≠ 0 ∧ ρ P / ρ Q = ρ PQ.1 / ρ PQ.2 := ⟨(P, Q), hQ, rfl⟩
  obtain ⟨hDenomNonzero, hPQ⟩ := hex.choose_spec
  set P₀ := hex.choose.1
  set Q₀ := hex.choose.2
  have hRatioEq : evalFieldElement s τ' σ ε ρ (ρ P / ρ Q) = fun z => v P₀ z / v Q₀ z := by
    funext z
    simp only [evalFieldElement, hex, ↓reduceDIte]
    rfl
  have hCrossMul : ∀ z, v P z * v Q₀ z = v P₀ z * v Q z := by
    have hmem : P * Q₀ - P₀ * Q ∈ thetaRelationIdeal2 L s τ' M σ ε := by
      rw [← hRepresentation, RingHom.mem_ker, map_sub, map_mul, map_mul, sub_eq_zero]
      exact (div_eq_div_iff hQ hDenomNonzero).mp hPQ
    intro z
    have h := (mem_theta_ideal_iff_eval_eq_zero4 s τ' σ ε _).mp hmem z
    simp only [hWitness, evalThetaPolynomial, eval₂_sub, eval₂_mul] at h ⊢
    exact sub_eq_zero.mp h
  have hcont : ∀ R, Continuous (v R) := fun R =>
    continuousOn_univ.mp (analyticOnNhd_evalThetaPolynomial2 hAn s hτ' σ ε R).continuousOn
  set U : Set (Fin g → ℂ) := {z | v Q z ≠ 0 ∧ v Q₀ z ≠ 0} with hUDef2
  have hUopen : IsOpen U :=
    (isOpen_ne_fun (hcont Q) continuous_const).inter (isOpen_ne_fun (hcont Q₀) continuous_const)
  have hAeMemU : ∀ᵐ z, z ∈ U := (hae Q hQ).and (hae Q₀ hDenomNonzero)
  have hon : ∀ z ∈ U, evalFieldElement s τ' σ ε ρ (ρ P / ρ Q) z = v P z / v Q z := by
    intro z hz
    rw [hRatioEq]
    exact (div_eq_div_iff hz.2 hz.1).mpr (hCrossMul z).symm
  refine ⟨hae Q hQ, ?_, ?_⟩
  · filter_upwards [hAeMemU] with z hz
    exact hon z hz
  · filter_upwards [hAeMemU] with z hz
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [hUopen.mem_nhds hz] with w hw
    exact hon w hw

end ArithmeticCore.AbelianHeights2
