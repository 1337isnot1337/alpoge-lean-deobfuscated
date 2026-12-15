/- Reading edition
Shows an element of the theta-generated field is zero when its theta evaluation vanishes
almost everywhere, by writing it as a polynomial ratio with continuous evaluations.
-/

module
public import P.AbelianHeights.T.ThetaWronskianRelationStatements
public import P.AbelianHeights.T.ThetaSeriesMeasureTheory

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial MeasureTheory

variable {g M : ℕ}

private theorem exists_poly_ratio_representation {L : Type} [Field L] (hM : 0 < M)
    {F : Type} [Field F] [Algebra L F] (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F)
    (k : thetaFunctionField hM ρ) :
    ∃ PQ : MvPolynomial (ThetaCharacteristic g M) L × MvPolynomial (ThetaCharacteristic g M) L,
      ρ PQ.2 ≠ 0 ∧ (k : F) = ρ PQ.1 / ρ PQ.2 := by
  have hle : thetaFunctionField hM ρ ≤ IntermediateField.adjoin L (Set.range ρ) := by
    refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro _ ⟨c, rfl⟩
    exact div_mem (IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩)
      (IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩)
  have hrange : Algebra.adjoin L (Set.range ρ) = ρ.range := by
    rw [← AlgHom.coe_range, Algebra.adjoin_eq]
  obtain ⟨r, hr, s, hs, hk⟩ := IntermediateField.mem_adjoin_iff_div.mp (hle k.2)
  rw [hrange] at hr hs
  obtain ⟨P, rfl⟩ := hr
  obtain ⟨Q, rfl⟩ := hs
  by_cases hQ : ρ Q = 0
  · refine ⟨(0, 1), by simp, ?_⟩
    simp [hk, hQ]
  · exact ⟨(P, Q), hQ, hk⟩

private theorem eval2_theta_eq_thetaPolyEval {L : Type} [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (P : MvPolynomial (ThetaCharacteristic g M) L) (z : Fin g → ℂ) :
    eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i)
        (fun c z => thetaSeries M τ z c) P z =
      evalThetaPolynomial i τ (Equiv.refl _) (fun _ => 1) P z := by
  have h := eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
    ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) (fun c z => thetaSeries M τ z c) P
  simp only [Pi.evalRingHom_apply] at h
  rw [coe_eval₂Hom, h]
  simp only [evalThetaPolynomial, Equiv.refl_apply, one_mul]
  rfl

private theorem continuous_thetaPolyEval {L : Type} [Field L] (i : L →+* ℂ)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ) (P : MvPolynomial (ThetaCharacteristic g M) L) :
    Continuous (evalThetaPolynomial i τ (Equiv.refl _) (fun _ => 1) P) := by
  have hθ : Continuous fun z : Fin g → ℂ =>
      fun c : ThetaCharacteristic g M => (1 : ℂ) * thetaSeries M τ z ((Equiv.refl _) c) :=
    continuous_pi fun c => continuous_const.mul
      (ThetaAnalysis.differentiable_theta_series hτ.2 c).continuous
  have h : evalThetaPolynomial i τ (Equiv.refl _) (fun _ => 1) P =
      fun z => eval (fun c => (1 : ℂ) * thetaSeries M τ z ((Equiv.refl _) c)) (map i P) := by
    funext z
    exact eval₂_eq_eval_map _ _ _
  rw [h]
  exact (continuous_eval _).comp hθ

theorem theta_field_eq_zero_of_ae_zero : thetaEvalInjective := by
  intro g M hM L _ _ i τ F _ _ ρ hτ hcone k hk
  have hex := exists_poly_ratio_representation hM ρ k
  obtain ⟨hQ, hQSpec⟩ := hex.choose_spec
  simp only [evalFieldElement, hex, ↓reduceDIte] at hk
  set P := hex.choose.1
  set Q := hex.choose.2
  have hcont : Continuous fun z => evalThetaPolynomial i τ (Equiv.refl _) (fun _ => 1) P z *
      evalThetaPolynomial i τ (Equiv.refl _) (fun _ => 1) Q z :=
    (continuous_thetaPolyEval i hτ P).mul (continuous_thetaPolyEval i hτ Q)
  have hae : (fun z => evalThetaPolynomial i τ (Equiv.refl _) (fun _ => 1) P z *
      evalThetaPolynomial i τ (Equiv.refl _) (fun _ => 1) Q z) =ᵐ[volume] fun _ => (0 : ℂ) := by
    filter_upwards [hk] with z hz
    rcases div_eq_zero_iff.mp hz with h | h <;> simp [h]
  have hEqConst := (hcont.ae_eq_iff_eq volume continuous_const).mp hae
  have hmem : P * Q ∈ thetaRelationIdeal L i τ M := by
    rw [thetaRelationIdeal, RingHom.mem_ker]
    funext z
    rw [map_mul, Pi.mul_apply, eval2_theta_eq_thetaPolyEval,
      eval2_theta_eq_thetaPolyEval]
    exact congrFun hEqConst z
  rw [isThetaRealization] at hcone
  rw [← hcone, RingHom.mem_ker, map_mul] at hmem
  have hP : ρ P = 0 := (mul_eq_zero.mp hmem).resolve_right hQ
  apply Subtype.ext
  rw [hQSpec, hP, zero_div]
  rfl

end ArithmeticCore.AbelianHeights2
