/- Reading edition
Combines coefficientwise differentiation and polynomial chain rules to relate field
derivations of represented fractions to directional derivatives along analytic branches.
-/

import P.Hyperbolicity.P.PeriodPointPolynomialSpecialization

noncomputable section

open MvPolynomial

namespace ArithmeticCore.Hyperbolic2

namespace PolynomialChainRule

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

def coeffPartialDeriv3 (j : Fin n) (S : Polynomial (MvPolynomial (Fin n) k)) :
    Polynomial (MvPolynomial (Fin n) k) :=
  S.sum fun m a => Polynomial.monomial m (pderiv j a)

theorem coeff_partial_deriv_add (j : Fin n) (S T : Polynomial (MvPolynomial (Fin n) k)) :
    coeffPartialDeriv3 j (S + T) = coeffPartialDeriv3 j S + coeffPartialDeriv3 j T :=
  Polynomial.sum_add_index _ _ _ (fun _ => by simp) fun _ _ _ => by simp

theorem coeff_partial_deriv_monomial (j : Fin n) (m : ℕ) (a : MvPolynomial (Fin n) k) :
    coeffPartialDeriv3 j (Polynomial.monomial m a) = Polynomial.monomial m (pderiv j a) :=
  Polynomial.sum_monomial_index _ _ (by simp)

theorem fraction_value_add (ξ : Fin n → K) (t : K) (S T : Polynomial (MvPolynomial (Fin n) k)) :
    evalPolynomialAtParams ξ t (S + T) = evalPolynomialAtParams ξ t S + evalPolynomialAtParams ξ t T := by
  simp [← residue_hom_eq_fraction_value]

theorem fraction_value_monomial (ξ : Fin n → K) (t : K) (m : ℕ) (a : MvPolynomial (Fin n) k) :
    evalPolynomialAtParams ξ t (Polynomial.monomial m a) = aeval ξ a * t ^ m := by
  simp [evalPolynomialAtParams]

theorem derivation_aeval_eq_aeval_pderiv4 {ξ : Fin n → K} (D : Derivation k K K) {j : Fin n}
    (hD : ∀ i, D (ξ i) = if i = j then 1 else 0) (a : MvPolynomial (Fin n) k) :
    D (aeval ξ a) = aeval ξ (pderiv j a) := by
  induction a using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hp, hD, pderiv_X, map_add]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]

theorem derivation_fraction_value {ξ : Fin n → K} (t : K) (D : Derivation k K K) {j : Fin n}
    (hD : ∀ i, D (ξ i) = if i = j then 1 else 0) (S : Polynomial (MvPolynomial (Fin n) k)) :
    D (evalPolynomialAtParams ξ t S) =
      evalPolynomialAtParams ξ t (coeffPartialDeriv3 j S) + evalPolynomialAtParams ξ t (Polynomial.derivative S) * D t := by
  induction S using Polynomial.induction_on' with
  | add S T hS hT =>
    simp only [fraction_value_add, map_add, coeff_partial_deriv_add, hS, hT]
    ring
  | monomial m a =>
    simp only [fraction_value_monomial, coeff_partial_deriv_monomial, Polynomial.derivative_monomial,
      Derivation.leibniz, Derivation.leibniz_pow, derivation_aeval_eq_aeval_pderiv4 D hD, smul_eq_mul, nsmul_eq_mul,
      map_mul, map_natCast]
    ring

variable [Algebra k ℂ]

theorem point_eval_monomial (p : ComplexVec n × ℂ) (m : ℕ) (a : MvPolynomial (Fin n) k) :
    evalAtPointHom p (Polynomial.monomial m a) = aeval p.1 a * p.2 ^ m := by
  simp [evalAtPointHom]

theorem point_eval_C (p : ComplexVec n × ℂ) (a : MvPolynomial (Fin n) k) :
    evalAtPointHom p (Polynomial.C a) = aeval p.1 a := by
  simp [evalAtPointHom]

theorem exists_fderiv_aeval_coord (j : Fin n) (a : MvPolynomial (Fin n) k) (y : ComplexVec n) :
    ∃ L : ComplexVec n →L[ℂ] ℂ, HasFDerivAt (fun z : ComplexVec n => aeval z a) L y ∧
      L (restrictToVar j) = aeval y (pderiv j a) := by
  induction a using MvPolynomial.induction_on with
  | C c => exact ⟨0, by simpa using hasFDerivAt_const (algebraMap k ℂ c) y, by simp⟩
  | add p q hp hq =>
    obtain ⟨L₁, h₁, e₁⟩ := hp
    obtain ⟨L₂, h₂, e₂⟩ := hq
    refine ⟨L₁ + L₂, ?_, by simp [e₁, e₂]⟩
    simp only [map_add]
    exact h₁.add h₂
  | mul_X p i hp =>
    obtain ⟨L, h, e⟩ := hp
    have hX : HasFDerivAt (fun z : ComplexVec n => z i)
        (ContinuousLinearMap.proj i : ComplexVec n →L[ℂ] ℂ) y :=
      hasFDerivAt_apply i y
    refine ⟨aeval y p • ContinuousLinearMap.proj i + y i • L, ?_, ?_⟩
    · simp only [map_mul, aeval_X]
      exact h.mul hX
    · simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, e,
        Derivation.leibniz, pderiv_X, map_add, map_mul, aeval_X]
      by_cases hij : i = j
      · subst hij
        simp [restrictToVar]
      · simp [restrictToVar, hij]

theorem exists_fderiv_point_eval_graph (j : Fin n) {g : ComplexVec n → ℂ} {g' : ComplexVec n →L[ℂ] ℂ} {y : ComplexVec n}
    (hg : HasFDerivAt g g' y) (S : Polynomial (MvPolynomial (Fin n) k)) :
    ∃ L : ComplexVec n →L[ℂ] ℂ, HasFDerivAt (fun z : ComplexVec n => evalAtPointHom (z, g z) S) L y ∧
      L (restrictToVar j) = evalAtPointHom (y, g y) (coeffPartialDeriv3 j S) +
        evalAtPointHom (y, g y) (Polynomial.derivative S) * g' (restrictToVar j) := by
  induction S using Polynomial.induction_on' with
  | add S T hS hT =>
    obtain ⟨L₁, h₁, e₁⟩ := hS
    obtain ⟨L₂, h₂, e₂⟩ := hT
    refine ⟨L₁ + L₂, ?_, ?_⟩
    · simp only [map_add]
      exact h₁.add h₂
    · simp only [add_apply, e₁, e₂, coeff_partial_deriv_add, map_add]
      ring
  | monomial m a =>
    obtain ⟨L, h, e⟩ := exists_fderiv_aeval_coord j a y
    refine ⟨aeval y a • ((m • g y ^ (m - 1)) • g') + g y ^ m • L, ?_, ?_⟩
    · simp only [point_eval_monomial]
      exact h.mul (hg.pow m)
    · simp only [add_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, e, coeff_partial_deriv_monomial,
        Polynomial.derivative_monomial, point_eval_monomial, map_mul, map_natCast]
      ring

end PolynomialChainRule

open PolynomialChainRule in
theorem right_terminal_condition2 : BranchDerivativeCompatibility := by
  intro k K _ _ _ _ n ξ t Δ Z D j s S S' hSRel hD hS hS' U τ hU y hy
  obtain ⟨hdisc, ⟨P, hP, ⟨a, b, hab⟩, hdvd⟩, -⟩ := id hSRel
  have hp : (y, τ y) ∈ Z.periodPoints2 := hU.2.2 y hy
  have hτ : HasFDerivAt τ (fderiv ℂ τ y) y :=
    (hU.2.1.differentiableAt (hU.1.mem_nhds hy)).hasFDerivAt
  have hEvalDelta : ∀ z : ComplexVec n, eval z Z.additional_joint_input_proof = aeval z Δ := fun z => by
    rw [hdisc, eval_map, aeval_def]
  have hPVanish : ∀ z ∈ U, evalAtPointHom (z, τ z) P = 0 := fun z hz => by
    rw [point_eval_eq_eval_complexification, ← hP]
    exact (hU.2.2 z hz).1
  have hPK : evalPolynomialAtParams ξ t P = 0 := (hdvd P).2 dvd_rfl
  have hEvalZero := derivation_fraction_value t D hD P
  rw [hPK, map_zero] at hEvalZero
  have e₁ : D (aeval ξ Δ * s) = D (evalPolynomialAtParams ξ t S) := by rw [hS]
  rw [Derivation.leibniz, derivation_fraction_value t D hD S, derivation_aeval_eq_aeval_pderiv4 D hD, smul_eq_mul,
    smul_eq_mul] at e₁
  have key : evalParamsVarsHom ξ t (Polynomial.C Δ * Polynomial.derivative P * S') =
      evalParamsVarsHom ξ t (Polynomial.C Δ * Polynomial.derivative P * coeffPartialDeriv3 j S -
        Polynomial.C Δ * Polynomial.derivative S * coeffPartialDeriv3 j P -
        S * Polynomial.derivative P * Polynomial.C (pderiv j Δ)) := by
    simp only [map_mul, map_sub, residue_hom_eq_fraction_value, fraction_value_C, hS', hS]
    linear_combination (aeval ξ Δ * evalPolynomialAtParams ξ t (Polynomial.derivative P)) * e₁ -
      (aeval ξ Δ * evalPolynomialAtParams ξ t (Polynomial.derivative S)) * hEvalZero
  have hKey := hSRel.point_eval_eq_of_residue_eq key hp
  simp only [map_mul, map_sub, point_eval_C] at hKey
  have hDeltaNe : aeval y Δ ≠ 0 := by
    rw [← hEvalDelta]
    exact hp.2
  have hDerivNe : evalAtPointHom (y, τ y) (Polynomial.derivative P) ≠ 0 := by
    intro h0
    have := congrArg (evalAtPointHom (k := k) (y, τ y)) hab
    simp only [map_add, map_mul, point_eval_C, hPVanish y hy, h0, mul_zero, add_zero] at this
    exact hDeltaNe this.symm
  obtain ⟨fderivP, hLP, hLPSpec⟩ := exists_fderiv_point_eval_graph j hτ P
  have hFderivZero : fderivP = 0 := by
    have hEvZero : (fun z : ComplexVec n => evalAtPointHom (z, τ z) P) =ᶠ[nhds y] fun _ => (0 : ℂ) :=
      Filter.eventually_of_mem (hU.1.mem_nhds hy) hPVanish
    exact (hLP.congr_of_eventuallyEq hEvZero.symm).unique (hasFDerivAt_const 0 y)
  rw [hFderivZero, zero_apply] at hLPSpec
  obtain ⟨fderivS, hFderivS, hLSSpec⟩ := exists_fderiv_point_eval_graph j hτ S
  obtain ⟨deltaDeriv, hDeltaEq, hDeltaSpec9⟩ := exists_fderiv_aeval_coord j Δ y
  have hFun : (fun z => evalAt4 (complexifyPolynomial S) (z, τ z) / eval z Z.additional_joint_input_proof) =
      fun z => evalAtPointHom (z, τ z) S * (aeval z Δ)⁻¹ := by
    funext z
    rw [← point_eval_eq_eval_complexification, hEvalDelta, div_eq_mul_inv]
  have hinv := (hasFDerivAt_inv hDeltaNe).comp y hDeltaEq
  have hq : HasFDerivAt (fun z => evalAtPointHom (z, τ z) S * (aeval z Δ)⁻¹) _ y := hFderivS.mul hinv
  rw [hFun, hq.fderiv, ← point_eval_eq_eval_complexification, hEvalDelta]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, hLSSpec, hDeltaSpec9]
  have h₂ : evalAtPointHom (y, τ y) S' * aeval y Δ = (evalAtPointHom (y, τ y) (coeffPartialDeriv3 j S) +
      evalAtPointHom (y, τ y) (Polynomial.derivative S) * fderiv ℂ τ y (restrictToVar j)) * aeval y Δ -
      evalAtPointHom (y, τ y) S * aeval y (pderiv j Δ) := by
    apply mul_right_cancel₀ hDerivNe
    linear_combination hKey + aeval y Δ * evalAtPointHom (y, τ y) (Polynomial.derivative S) * hLPSpec
  field_simp
  linear_combination -h₂

end ArithmeticCore.Hyperbolic2
