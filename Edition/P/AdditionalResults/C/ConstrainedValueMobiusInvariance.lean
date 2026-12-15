/- Reading edition
Extends the SL2(ℤ) push action to complex coefficient vectors, tracks Möbius
transformation factors of conic points, quadratic evaluation and the discriminant, and
combines them to prove the constrained value is invariant.
-/

import Mathlib
import P.AdditionalResults.M.ModularLieAlgebraUniformizationSteps
import P.AdditionalResults.J.JInvariantAnalyticProperties

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.I

open scoped MatrixGroups

namespace ModularLieProofs

noncomputable section

def complexPush (g : SL(2, ℤ)) (p : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![p 0 * (g 0 0 : ℂ) ^ 2 - p 1 * (g 0 0 : ℂ) * (g 0 1 : ℂ) + p 2 * (g 0 1 : ℂ) ^ 2,
    -2 * p 0 * (g 0 0 : ℂ) * (g 1 0 : ℂ) + p 1 * ((g 0 0 : ℂ) * (g 1 1 : ℂ) + (g 0 1 : ℂ) * (g 1 0 : ℂ))
      - 2 * p 2 * (g 0 1 : ℂ) * (g 1 1 : ℂ),
    p 0 * (g 1 0 : ℂ) ^ 2 - p 1 * (g 1 0 : ℂ) * (g 1 1 : ℂ) + p 2 * (g 1 1 : ℂ) ^ 2]

def ratToComplex (q : Fin 3 → ℚ) : Fin 3 → ℂ := fun j => (q j : ℂ)

theorem eq_sum_smul_standard_basis (p : Fin 3 → ℂ) :
    p = p 0 • ratToComplex ![1, 0, 0] + p 1 • ratToComplex ![0, 1, 0] + p 2 • ratToComplex ![0, 0, 1] := by
  ext j; fin_cases j <;> simp [ratToComplex]

theorem complexPush_ratCast (g : SL(2, ℤ)) (q : Fin 3 → ℚ) : complexPush g (ratToComplex q) = ratToComplex (push g q) := by
  ext j; fin_cases j <;> simp [complexPush, push, ratToComplex]

theorem complexPush_add (g : SL(2, ℤ)) (p q : Fin 3 → ℂ) : complexPush g (p + q) = complexPush g p + complexPush g q := by
  ext j; fin_cases j <;> simp [complexPush] <;> ring

theorem complexPush_smul (g : SL(2, ℤ)) (c : ℂ) (p : Fin 3 → ℂ) : complexPush g (c • p) = c • complexPush g p := by
  ext j; fin_cases j <;> simp [complexPush] <;> ring

theorem applyLinearComplex_add (θ : (Fin 3 → ℚ) → Fin 3 → ℚ) (p q : Fin 3 → ℂ) :
    applyLinearComplex θ (p + q) = applyLinearComplex θ p + applyLinearComplex θ q := by
  ext j; simp [applyLinearComplex, Fin.sum_univ_three]; ring

theorem applyLinearComplex_smul (θ : (Fin 3 → ℚ) → Fin 3 → ℚ) (c : ℂ) (p : Fin 3 → ℂ) :
    applyLinearComplex θ (c • p) = c • applyLinearComplex θ p := by
  ext j; simp [applyLinearComplex, Fin.sum_univ_three]; ring

theorem applyLinearComplex_ratCast (θ : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ)) (q : Fin 3 → ℚ) :
    applyLinearComplex θ (ratToComplex q) = ratToComplex (θ q) := by
  have hq : q = q 0 • Pi.single 0 1 + q 1 • Pi.single 1 1 + q 2 • Pi.single 2 1 := by
    ext j; fin_cases j <;> simp
  have hθ : θ q = q 0 • θ (Pi.single 0 1) + q 1 • θ (Pi.single 1 1) + q 2 • θ (Pi.single 2 1) := by
    conv_lhs => rw [hq]
    simp only [map_add, map_smul]
  ext j
  rw [hθ]
  simp [applyLinearComplex, ratToComplex, Fin.sum_univ_three]

theorem applyLinearComplex_intertwines (θ : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ)) (g h : SL(2, ℤ))
    (hyp : ∀ p, θ (push g p) = push h (θ p)) (p : Fin 3 → ℂ) :
    applyLinearComplex θ (complexPush g p) = complexPush h (applyLinearComplex θ p) := by
  rw [eq_sum_smul_standard_basis p]
  simp only [complexPush_add, complexPush_smul, applyLinearComplex_add, applyLinearComplex_smul, complexPush_ratCast, applyLinearComplex_ratCast, hyp]

theorem evalQuadratic_smul (c : ℂ) (p : Fin 3 → ℂ) (w : ℂ) : evalQuadratic (c • p) w = c * evalQuadratic p w := by
  simp [evalQuadratic]; ring

theorem sl2_det_complex (g : SL(2, ℤ)) : (g 0 0 : ℂ) * (g 1 1 : ℂ) - (g 0 1 : ℂ) * (g 1 0 : ℂ) = 1 := by
  have h := g.det_coe
  rw [Matrix.det_fin_two] at h
  have h' : ((g 0 0 * g 1 1 - g 0 1 * g 1 0 : ℤ) : ℂ) = 1 := by rw [h]; simp
  push_cast at h'
  exact h'

theorem denom_ne_zero_of_upper (g : SL(2, ℤ)) {z : ℂ} (hz : z ∈ upperHalf) : (g 1 0 : ℂ) * z + (g 1 1 : ℂ) ≠ 0 := by
  intro h
  have hImEq := congrArg Complex.im h
  have hReEq := congrArg Complex.re h
  have hz' : 0 < z.im := hz
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
    add_zero, Complex.zero_im] at hImEq
  simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im, zero_mul,
    sub_zero, Complex.zero_re] at hReEq
  have hc : (g 1 0 : ℝ) = 0 := by
    rcases mul_eq_zero.mp hImEq with h1 | h1
    · exact h1
    · linarith
  rw [hc, zero_mul, zero_add] at hReEq
  have hDet := g.det_coe
  rw [Matrix.det_fin_two] at hDet
  have hc' : g 1 0 = 0 := by exact_mod_cast hc
  have hd' : g 1 1 = 0 := by exact_mod_cast hReEq
  rw [hc', hd'] at hDet
  simp at hDet

theorem conicPoint_mobius (g : SL(2, ℤ)) {z : ℂ} (hz : (g 1 0 : ℂ) * z + (g 1 1 : ℂ) ≠ 0) :
    (![mobius_action g z ^ 2, -2 * mobius_action g z, 1] : Fin 3 → ℂ) =
      (((g 1 0 : ℂ) * z + (g 1 1 : ℂ)) ^ 2)⁻¹ • complexPush g ![z ^ 2, -2 * z, 1] := by
  obtain ⟨D, hD⟩ : ∃ D : ℂ, D = (g 1 0 : ℂ) * z + (g 1 1 : ℂ) := ⟨_, rfl⟩
  have hm : mobius_action g z = ((g 0 0 : ℂ) * z + (g 0 1 : ℂ)) / D := by rw [hD]; rfl
  rw [← hD] at hz ⊢
  rw [hm]
  ext j; fin_cases j
  · simp only [complexPush, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta]
    field_simp
    ring
  · simp only [complexPush, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.mk_one]
    field_simp
    rw [hD]
    ring
  · simp only [complexPush, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.reduceFinMk]
    field_simp
    rw [hD]
    ring

theorem evalQuadratic_push_mobius (h : SL(2, ℤ)) (p : Fin 3 → ℂ) {w : ℂ}
    (hw : (h 1 0 : ℂ) * w + (h 1 1 : ℂ) ≠ 0) :
    evalQuadratic (complexPush h p) (mobius_action h w) * ((h 1 0 : ℂ) * w + (h 1 1 : ℂ)) ^ 2 = evalQuadratic p w := by
  have hd := sl2_det_complex h
  have e0 : ∀ Z : ℂ, evalQuadratic (complexPush h p) Z =
      p 0 * ((h 0 0 : ℂ) - (h 1 0 : ℂ) * Z) ^ 2 +
        p 1 * ((h 1 1 : ℂ) * Z - (h 0 1 : ℂ)) * ((h 0 0 : ℂ) - (h 1 0 : ℂ) * Z) +
          p 2 * ((h 1 1 : ℂ) * Z - (h 0 1 : ℂ)) ^ 2 := by
    intro Z; simp [evalQuadratic, complexPush]; ring
  obtain ⟨D, hD⟩ : ∃ D : ℂ, D = (h 1 0 : ℂ) * w + (h 1 1 : ℂ) := ⟨_, rfl⟩
  have hm : mobius_action h w = ((h 0 0 : ℂ) * w + (h 0 1 : ℂ)) / D := by rw [hD]; rfl
  rw [← hD] at hw ⊢
  have e1 : (h 0 0 : ℂ) - (h 1 0 : ℂ) * mobius_action h w = 1 / D := by
    rw [hm, eq_div_iff hw, sub_mul, mul_assoc, div_mul_cancel₀ _ hw, hD]
    linear_combination hd
  have e2 : (h 1 1 : ℂ) * mobius_action h w - (h 0 1 : ℂ) = w / D := by
    rw [hm, eq_div_iff hw, sub_mul, mul_assoc, div_mul_cancel₀ _ hw, hD]
    linear_combination w * hd
  rw [e0, e1, e2]
  simp only [evalQuadratic]
  field_simp

theorem adjustedDegree_mobius_transform (θ : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ)) (g h : SL(2, ℤ))
    (hyp : ∀ p, θ (push g p) = push h (θ p)) {z w : ℂ}
    (hz : (g 1 0 : ℂ) * z + (g 1 1 : ℂ) ≠ 0) (hw : (h 1 0 : ℂ) * w + (h 1 1 : ℂ) ≠ 0) :
    exponentialTransportMatrix θ (mobius_action g z) (mobius_action h w) * (((g 1 0 : ℂ) * z + (g 1 1 : ℂ)) ^ 2 *
      ((h 1 0 : ℂ) * w + (h 1 1 : ℂ)) ^ 2) = exponentialTransportMatrix θ z w := by
  unfold exponentialTransportMatrix
  rw [conicPoint_mobius g hz, applyLinearComplex_smul, applyLinearComplex_intertwines θ g h hyp, evalQuadratic_smul, ← evalQuadratic_push_mobius h _ hw]
  field_simp

theorem discriminant_mobius2 (g : SL(2, ℤ)) {z : ℂ} (hz : z ∈ upperHalf) :
    discriminantFn (mobius_action g z) = ((g 1 0 : ℂ) * z + (g 1 1 : ℂ)) ^ 12 * discriminantFn z := by
  let τ : UpperHalfPlane := ⟨z, hz⟩
  have hτ : (τ : ℂ) = z := rfl
  have h1 := ModularUnlikelyIntersections.I.changeCoordinates_eq_smul g τ
  have h2 := (ModularUnlikelyIntersections.J.JAnalyticFacts.j_invariant_and_discriminant_transform g τ).2
  rw [hτ] at h1 h2
  unfold discriminantFn
  rw [h1, UpperHalfPlane.ofComplex_apply, ← hτ, UpperHalfPlane.ofComplex_apply, h2, hτ]

theorem constrained_value_invariant_proof : ConstrainedValueInvariant := by
  intro θ g h hyp z hz w hw
  have hGz := denom_ne_zero_of_upper g hz
  have hHw := denom_ne_zero_of_upper h hw
  have hP := adjustedDegree_mobius_transform θ g h hyp hGz hHw
  unfold constrainedValue
  rw [discriminant_mobius2 g hz, discriminant_mobius2 h hw, ← hP]
  ring

end

end ModularLieProofs

theorem constrained_value_invariant : ConstrainedValueInvariant := ModularLieProofs.constrained_value_invariant_proof

end ModularUnlikelyIntersections.I
