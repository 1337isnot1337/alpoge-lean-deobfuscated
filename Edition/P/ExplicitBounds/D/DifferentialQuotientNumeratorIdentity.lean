/- Reading edition
Under the assumed presentation of the function field, proves the weighted quotient
identity. A weighted combination of the derivative of a quotient and the derivative of the
model factor equals the evaluated differential step divided by one additional power of the
discriminant factor. The proof uses the bivariate chain rule and the model relations. The
chart binder is a differential function field chart.
-/

import P.ExplicitBounds.I.IteratedModelDifferentialOperators

noncomputable section
namespace ArithBounds.FunctionFieldReduction
open ArithmeticCore ArithmeticCore.PlaneModel2
open NumberField Polynomial IntermediateField Module WithZero ArithmeticCore.D

variable {K : Type} [Field K] [NumberField K] {δ : ℕ} {Λ : ℝ} {Ω : Type} [Field Ω] [Algebra AlgNumbers Ω]

omit [NumberField K] in
private lemma derivation_integral_constant (ι : K →+* AlgNumbers) (chart : DifferentialFunctionFieldChart Ω) (a : 𝓞 K) :
    chart.d ((((algebraMap AlgNumbers Ω).comp ι).comp (algebraMap (𝓞 K) K)) a) = 0 := by
  simp only [RingHom.comp_apply]
  exact chart.d.map_algebraMap _

omit [NumberField K] in
private lemma derivation_eval_eq_eval_derivative (ι : K →+* AlgNumbers) (chart : DifferentialFunctionFieldChart Ω) (p : (𝓞 K)[X]) :
    chart.d (eval₂RingHom (((algebraMap AlgNumbers Ω).comp ι).comp (algebraMap (𝓞 K) K)) chart.t p) =
      eval₂RingHom (((algebraMap AlgNumbers Ω).comp ι).comp (algebraMap (𝓞 K) K)) chart.t (derivative p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, derivative_add, map_add, hp, hq]
  | monomial n a =>
    rw [derivative_monomial]
    simp only [coe_eval₂RingHom, eval₂_monomial, Derivation.leibniz, Derivation.leibniz_pow, chart.derivParam,
      derivation_integral_constant, smul_eq_mul, nsmul_eq_mul, mul_zero, add_zero, map_mul, map_natCast]
    ring

omit [NumberField K] in
private lemma coeff_derivative_add (P Q : (𝓞 K)[X][X]) : coeffDerivative2 (P + Q) = coeffDerivative2 P + coeffDerivative2 Q := by
  unfold coeffDerivative2
  exact sum_add_index _ _ _ (fun _ => by simp) (fun _ _ _ => by simp [derivative_add])

omit [NumberField K] in
private lemma coeff_derivative_monomial (n : ℕ) (p : (𝓞 K)[X]) : coeffDerivative2 (monomial n p) =
    monomial n (derivative p) := by
  unfold coeffDerivative2
  exact sum_monomial_index _ _ (by simp)

omit [NumberField K] in
private lemma derivation_value_chain_rule (ι : K →+* AlgNumbers) (chart : DifferentialFunctionFieldChart Ω)
    (y : Ω) (P : (𝓞 K)[X][X]) :
    chart.d (evalBivariate ((algebraMap AlgNumbers Ω).comp ι) chart.t y P) =
        evalBivariate ((algebraMap AlgNumbers Ω).comp ι) chart.t y (coeffDerivative2 P) +
      evalBivariate ((algebraMap AlgNumbers Ω).comp ι) chart.t y (derivative P) * chart.d y := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simp only [evalBivariate, eval₂_add, map_add, coeff_derivative_add] at hP hQ ⊢
    rw [hP, hQ]; ring
  | monomial n p =>
    rw [coeff_derivative_monomial, derivative_monomial]
    simp only [evalBivariate, eval₂_monomial, Derivation.leibniz, Derivation.leibniz_pow, derivation_eval_eq_eval_derivative,
      smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
    ring

private lemma value_delta_ne_zero (M : BoundedMonicModel K δ Λ) (ι : K →+* AlgNumbers) (chart :
    DifferentialFunctionFieldChart Ω) (y : Ω) :
    evalBivariate ((algebraMap AlgNumbers Ω).comp ι) chart.t y (.C M.Δ) ≠ 0 := by
  intro h
  have hinj : Function.Injective (ι.comp (algebraMap (𝓞 K) K)) :=
    ι.injective.comp (FaithfulSMul.algebraMap_injective (𝓞 K) K)
  have hp : M.Δ.map (ι.comp (algebraMap (𝓞 K) K)) ≠ 0 :=
    (Polynomial.map_ne_zero_iff hinj).2 M.ne_zero
  apply hp
  apply transcendental_iff.1 chart.transcendental
  simpa [evalBivariate, aeval_def, eval₂_map, RingHom.comp_assoc] using h

theorem weighted_derivative_quotient_eq (M : BoundedMonicModel K δ Λ) (ι : K →+* AlgNumbers) (chart :
    DifferentialFunctionFieldChart Ω) (y : Ω)
    (hM : M.PresentsFunctionField ι chart y)
    (e c k : ℕ) (A : (𝓞 K)[X][X]) :
    (e : Ω) * evalBivariate ((algebraMap AlgNumbers Ω).comp ι) chart.t y (.C M.R) *
        chart.d (evalBivariate ((algebraMap AlgNumbers Ω).comp ι) chart.t y A / evalBivariate
            ((algebraMap AlgNumbers Ω).comp ι) chart.t y
            (.C M.Δ) ^ (k + 1)) +
      (c : Ω) * chart.d (evalBivariate ((algebraMap AlgNumbers Ω).comp ι) chart.t y (.C M.R)) *
        (evalBivariate ((algebraMap AlgNumbers Ω).comp ι) chart.t y A / evalBivariate
            ((algebraMap AlgNumbers Ω).comp ι) chart.t y
            (.C M.Δ) ^ (k + 1)) =
      evalBivariate ((algebraMap AlgNumbers Ω).comp ι) chart.t y (modelDifferentialStep M e c k A) /
        evalBivariate ((algebraMap AlgNumbers Ω).comp ι) chart.t y (.C M.Δ) ^ (k + 2) := by
  classical
  set ev := evalBivariate ((algebraMap AlgNumbers Ω).comp ι) chart.t y with hRealization
  have hD := value_delta_ne_zero M ι chart y
  rw [← hRealization] at hD
  have hg : ev M.g = 0 := hM.1
  have h0 : ev (coeffDerivative2 M.g) + ev (derivative M.g) * chart.d y = 0 := by
    rw [hRealization, ← derivation_value_chain_rule, hM.1, map_zero]
  obtain ⟨Q, hQ⟩ := M.dvdDerivativeSub
  have hB : ev M.B * ev (derivative M.g) = ev (.C M.Δ) := by
    have := congrArg ev hQ
    simp only [hRealization, evalBivariate, eval₂_sub, eval₂_mul] at this hg ⊢
    rw [hg, zero_mul, sub_eq_zero] at this
    exact this
  have hdy : ev (.C M.Δ) * chart.d y = - (ev M.B * ev (coeffDerivative2 M.g)) := by
    linear_combination ev M.B * h0 - chart.d y * hB
  have hC : ∀ p : (𝓞 K)[X], chart.d (ev (.C p)) = ev (.C (derivative p)) := by
    intro p
    rw [hRealization, derivation_value_chain_rule, derivative_C, coeffDerivative2]
    simp [evalBivariate, sum_C_index]
  have hE : ∀ P, ev P = eval₂RingHom (eval₂RingHom
      (((algebraMap AlgNumbers Ω).comp ι).comp (algebraMap (𝓞 K) K)) chart.t) y P :=
    fun _ => rfl
  have hDYEq : chart.d y = -(ev M.B * ev (coeffDerivative2 M.g)) / ev (.C M.Δ) := by
    field_simp
    linear_combination hdy
  have hEvalChainRule : chart.d (ev A) = ev (coeffDerivative2 A) + ev (derivative A) * chart.d y :=
      derivation_value_chain_rule ι chart y A
  rw [hE (modelDifferentialStep M e c k A)]
  simp only [modelDifferentialStep, map_mul, map_sub, map_add, map_natCast]
  simp only [← hE]
  rw [Derivation.leibniz_div, Derivation.leibniz_pow, hC, hC, hEvalChainRule, hDYEq]
  simp only [smul_eq_mul, nsmul_eq_mul]
  field_simp
  push_cast
  ring

end ArithBounds.FunctionFieldReduction
