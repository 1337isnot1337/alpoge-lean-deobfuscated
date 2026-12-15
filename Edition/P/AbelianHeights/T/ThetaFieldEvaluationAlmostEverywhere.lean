/- Reading edition
Shows evaluations of theta polynomials are analytic, depend only on their image in the
function field, and that field evaluation sends one to one almost everywhere, assembling
an evaluation result.
-/

module
public import P.AbelianHeights.T.ThetaFunctionFieldDescent

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial MeasureTheory

variable {g M : ℕ}

private theorem evalThetaPolynomial_eq_eval2Hom {L : Type} [Field L] (s : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M)
    (ε : ThetaCharacteristic g M → ℂ) (P : MvPolynomial (ThetaCharacteristic g M) L) (z : Fin g → ℂ) :
    evalThetaPolynomial s τ σ ε P z =
      MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s)
        (fun c z => ε c * thetaSeries M τ z (σ c)) P z := by
  have h := MvPolynomial.comp_eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s)
    (fun c z => ε c * thetaSeries M τ z (σ c)) (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
  exact (congrArg (fun φ : MvPolynomial (ThetaCharacteristic g M) L →+* ℂ => φ P) h).symm

private theorem analyticOnNhd_evalThetaPolynomial3 (hAn : ThetaSeriesAnalyticity) {L : Type} [Field L]
    (s : L →+* ℂ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ)
    (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M) (ε : ThetaCharacteristic g M → ℂ)
    (P : MvPolynomial (ThetaCharacteristic g M) L) :
    AnalyticOnNhd ℂ (evalThetaPolynomial s τ σ ε P) Set.univ := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have h : evalThetaPolynomial s τ σ ε (C a) = fun _ => s a := by
      funext z; simp [evalThetaPolynomial]
    rw [h]; exact analyticOnNhd_const
  | add p q hp hq =>
    have h : evalThetaPolynomial s τ σ ε (p + q) =
        fun z => evalThetaPolynomial s τ σ ε p z + evalThetaPolynomial s τ σ ε q z := by
      funext z; simp [evalThetaPolynomial]
    rw [h]; exact hp.add hq
  | mul_X p c hp =>
    have h : evalThetaPolynomial s τ σ ε (p * X c) =
        fun z => evalThetaPolynomial s τ σ ε p z * (ε c * thetaSeries M τ z (σ c)) := by
      funext z; simp [evalThetaPolynomial]
    rw [h]; exact hp.mul (analyticOnNhd_const.mul (hAn g M τ hτ (σ c)))

private theorem evalThetaPolynomial_eq_of_image_eq {L : Type} [Field L] {F : Type} [Field F]
    [Algebra L F] {ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F} {s : L →+* ℂ}
    {τ : Matrix (Fin g) (Fin g) ℂ} {σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M}
    {ε : ThetaCharacteristic g M → ℂ} (hKerEq9 : RingHom.ker ρ = thetaRelationIdeal2 L s τ M σ ε)
    {P Q : MvPolynomial (ThetaCharacteristic g M) L} (h : ρ P = ρ Q) (z : Fin g → ℂ) :
    evalThetaPolynomial s τ σ ε P z = evalThetaPolynomial s τ σ ε Q z := by
  have hmem : P - Q ∈ thetaRelationIdeal2 L s τ M σ ε := by
    rw [← hKerEq9, RingHom.mem_ker, map_sub, sub_eq_zero]
    exact h
  have h0 := congrFun (show MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s)
    (fun c z => ε c * thetaSeries M τ z (σ c)) (P - Q) = 0 from hmem) z
  rw [evalThetaPolynomial_eq_eval2Hom, evalThetaPolynomial_eq_eval2Hom, ← sub_eq_zero]
  simpa only [map_sub, Pi.sub_apply, Pi.zero_apply] using h0

private theorem ae_theta_eval_ne_zero_of_image_ne_zero (hAn : ThetaSeriesAnalyticity) (hNull : analyticZeroSetNull)
    {L : Type} [Field L] {F : Type} [Field F] [Algebra L F]
    {ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F} {s : L →+* ℂ}
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ) {σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M}
    {ε : ThetaCharacteristic g M → ℂ} (hKerEq9 : RingHom.ker ρ = thetaRelationIdeal2 L s τ M σ ε)
    {Q : MvPolynomial (ThetaCharacteristic g M) L} (hQ : ρ Q ≠ 0) :
    ∀ᵐ z, evalThetaPolynomial s τ σ ε Q z ≠ 0 := by
  have hz : ∃ z, evalThetaPolynomial s τ σ ε Q z ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    apply hQ
    have hmem : Q ∈ thetaRelationIdeal2 L s τ M σ ε := by
      show MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s)
        (fun c z => ε c * thetaSeries M τ z (σ c)) Q = 0
      funext z
      rw [← evalThetaPolynomial_eq_eval2Hom]
      exact hcon z
    rw [← hKerEq9, RingHom.mem_ker] at hmem
    exact hmem
  have hAeZero := hNull g _ (analyticOnNhd_evalThetaPolynomial3 hAn s hτ σ ε Q) hz
  exact ae_iff.2 (by simpa only [ne_eq, not_not] using hAeZero)

private theorem ae_evalFieldElement_one (hAn : ThetaSeriesAnalyticity) (hNull : analyticZeroSetNull)
    {L : Type} [Field L] {F : Type} [Field F] [Algebra L F]
    (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F) (s : L →+* ℂ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ) (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M)
    (ε : ThetaCharacteristic g M → ℂ) (hKerEq9 : RingHom.ker ρ = thetaRelationIdeal2 L s τ M σ ε) :
    ∀ᵐ z, evalFieldElement s τ σ ε ρ (1 : F) z = 1 := by
  have hex : ∃ PQ : MvPolynomial (ThetaCharacteristic g M) L × MvPolynomial (ThetaCharacteristic g M) L,
      ρ PQ.2 ≠ 0 ∧ (1 : F) = ρ PQ.1 / ρ PQ.2 := ⟨(1, 1), by simp⟩
  obtain ⟨hQ, hPQ⟩ := hex.choose_spec
  have hPQ' : ρ hex.choose.1 = ρ hex.choose.2 := by
    rw [eq_div_iff hQ, one_mul] at hPQ
    exact hPQ.symm
  filter_upwards [ae_theta_eval_ne_zero_of_image_ne_zero hAn hNull hτ hKerEq9 hQ] with z hz
  rw [evalFieldElement, dite_eq_left_of_eq_true (eq_true hex),
    evalThetaPolynomial_eq_of_image_eq hKerEq9 hPQ' z, div_self hz]

theorem theta_field_evaluation_assembly : FunctionFieldDescentReduction := by
  intro hAn hNull g M hM hRI hAlg τ hτ L _ _ i y hy hζ hKerAux F _ _ ρ hcone s τ' σ ε hτ' hε hKerEq9 k hk
  obtain ⟨c, hc⟩ := hk
  have h1 := ae_evalFieldElement_one hAn hNull ρ s hτ' σ ε hKerEq9
  obtain ⟨e, he, hE0Ne, hsum⟩ := hRI τ hτ L i y hy hKerAux F ρ hcone s τ' σ ε hτ' hε hKerEq9 2 ![k, 1]
    ![1, -c] (by intro h; simpa using congrFun h 0)
    (by filter_upwards [hc, h1] with z hz hzSecond2; simp [Fin.sum_univ_two, hz, hzSecond2])
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at hsum
  have he0 : e 0 ≠ 0 := by
    intro h0
    have hE1Zero : e 1 = 0 := by simpa [h0] using hsum
    exact hE0Ne (funext (Fin.forall_fin_two.2 ⟨h0, hE1Zero⟩))
  have hKEq : k = -(e 1) / e 0 := by
    rw [eq_div_iff he0]
    linear_combination hsum
  have halg : IsAlgebraic L k := by
    rw [hKEq, div_eq_mul_inv]
    exact isAlgebraic_iff_isIntegral.2 ((isAlgebraic_iff_isIntegral.1 (he 1)).neg.mul
      (isAlgebraic_iff_isIntegral.1 (he 0).inv))
  exact hAlg τ hτ L i y hy hKerAux hζ F ρ hcone k halg

end ArithmeticCore.AbelianHeights2
