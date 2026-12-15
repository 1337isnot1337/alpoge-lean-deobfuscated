/- Reading edition
Computes basis brackets and standard unit vectors, shows bracket automorphisms determine
the middle basis image and an explicit quadratic formula, and verifies the push map is a
bracket-compatible group action.
-/

import Mathlib
import P.AdditionalResults.M.ModularLieAlgebraUniformizationSteps

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.I

open scoped MatrixGroups

namespace ModularLieProofs

theorem bracket_e0_e2_eq_two_e1 : monoElt ![1, 0, 0] ![0, 0, 1] = (2 : ℚ) • ![0, 1, 0] := by
  ext j; fin_cases j <;> simp [monoElt]

theorem bracket_e0_e1_self : monoElt ![1, 0, 0] ![0, 1, 0] = ![1, 0, 0] := by
  ext j; fin_cases j <;> simp [monoElt]

theorem automorphism_middle_basis_proof (θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ)) (lam mu a c a' c' : ℚ)
    (hMul15 : ∀ p r, θ (monoElt p r) = monoElt (θ p) (θ r)) (hl : 0 < lam)
    (h1 : θ ![1, 0, 0] = lam • exists_lattice_matrix_factorization a c) (h2 : θ ![0, 0, 1] = mu • exists_lattice_matrix_factorization a' c') :
    lam * mu * (c * a' - a * c') ^ 2 = 1 ∧
      θ ![0, 1, 0] = (c * a' - a * c')⁻¹ • linearFactorProductCoeffs a c a' c' := by
  have hDataZ : θ ![0, 1, 0] = (lam * mu * (c * a' - a * c')) • linearFactorProductCoeffs a c a' c' := by
    have hThetaEq : (2 : ℚ) • θ ![0, 1, 0] = monoElt (lam • exists_lattice_matrix_factorization a c) (mu • exists_lattice_matrix_factorization a' c') := by
      rw [← map_smul, ← bracket_e0_e2_eq_two_e1, hMul15, h1, h2]
    have e : θ ![0, 1, 0] = (1 / 2 : ℚ) • ((2 : ℚ) • θ ![0, 1, 0]) := by
      rw [smul_smul]; norm_num
    rw [e, hThetaEq]
    ext j; fin_cases j <;> simp [monoElt, exists_lattice_matrix_factorization, linearFactorProductCoeffs] <;> ring
  have h3 : θ ![1, 0, 0] = monoElt (θ ![1, 0, 0]) (θ ![0, 1, 0]) := by rw [← hMul15, bracket_e0_e1_self]
  rw [hDataZ, h1] at h3
  have hThetaNe : θ ![1, 0, 0] ≠ 0 := by
    intro h
    have h' := θ.injective (h.trans (map_zero θ).symm)
    have := congrFun h' 0
    simp at this
  rw [h1] at hThetaNe
  have c0 := congrFun h3 0
  have c2 := congrFun h3 2
  simp only [monoElt, exists_lattice_matrix_factorization, linearFactorProductCoeffs, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at c0 c2
  have hac : a ≠ 0 ∨ c ≠ 0 := by
    by_contra hh
    rw [not_or, not_not, not_not] at hh
    apply hThetaNe
    rw [hh.1, hh.2]
    ext j; fin_cases j <;> simp [exists_lattice_matrix_factorization]
  have hW : lam * mu * (c * a' - a * c') ^ 2 = 1 := by
    rcases hac with ha | hc
    · have e : lam * a ^ 2 * (lam * mu * (c * a' - a * c') ^ 2 - 1) = 0 := by
        linear_combination -c0
      rcases mul_eq_zero.mp e with e | e
      · exfalso; exact (mul_ne_zero hl.ne' (pow_ne_zero 2 ha)) e
      · linarith
    · have e : lam * c ^ 2 * (lam * mu * (c * a' - a * c') ^ 2 - 1) = 0 := by
        linear_combination -c2
      rcases mul_eq_zero.mp e with e | e
      · exfalso; exact (mul_ne_zero hl.ne' (pow_ne_zero 2 hc)) e
      · linarith
  refine ⟨hW, ?_⟩
  rw [hDataZ]
  have hDetNe30 : c * a' - a * c' ≠ 0 := by
    intro h0; rw [h0] at hW; simp at hW
  congr 1
  field_simp
  linear_combination hW

end ModularLieProofs

theorem automorphism_middle_basis : AutomorphismMiddleBasis := by
  intro θ lam mu a c a' c' hMul15 hl _ h1 h2
  exact ModularLieProofs.automorphism_middle_basis_proof θ lam mu a c a' c' hMul15 hl h1 h2

end ModularUnlikelyIntersections.I

namespace ModularUnlikelyIntersections.I

open scoped MatrixGroups

namespace ModularLieProofs

theorem single_zero_eq_e0 : (Pi.single 0 1 : Fin 3 → ℚ) = ![1, 0, 0] := by
  ext j; fin_cases j <;> simp
theorem single_one_eq_e1 : (Pi.single 1 1 : Fin 3 → ℚ) = ![0, 1, 0] := by
  ext j; fin_cases j <;> simp
theorem single_two_eq_e2 : (Pi.single 2 1 : Fin 3 → ℚ) = ![0, 0, 1] := by
  ext j; fin_cases j <;> simp

theorem adjusted_degree_formula (θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ)) (lam mu a c a' c' : ℚ)
    (hMul15 : ∀ p r, θ (monoElt p r) = monoElt (θ p) (θ r)) (hl : 0 < lam)
    (h1 : θ ![1, 0, 0] = lam • exists_lattice_matrix_factorization a c) (h2 : θ ![0, 0, 1] = mu • exists_lattice_matrix_factorization a' c') (z w : ℂ) :
    exponentialTransportMatrix θ z w =
      (lam : ℂ) * (((a' : ℂ) - (c' : ℂ) * w) / (((lam * (c * a' - a * c') : ℚ)) : ℂ) -
        z * ((a : ℂ) - (c : ℂ) * w)) ^ 2 := by
  obtain ⟨hW, hDataZ⟩ := automorphism_middle_basis_proof θ lam mu a c a' c' hMul15 hl h1 h2
  have hDetNe30 : c * a' - a * c' ≠ 0 := by
    intro h0; rw [h0] at hW; simp at hW
  have hMu : mu = 1 / (lam * (c * a' - a * c') ^ 2) := by
    field_simp; linear_combination hW
  have hDetNeC : ((c * a' - a * c' : ℚ) : ℂ) ≠ 0 := by exact_mod_cast hDetNe30
  have hlc : ((lam : ℚ) : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  simp only [exponentialTransportMatrix, evalQuadratic, applyLinearComplex, Fin.sum_univ_three, single_zero_eq_e0, single_one_eq_e1, single_two_eq_e2, h1, h2, hDataZ, hMu]
  simp only [exists_lattice_matrix_factorization, linearFactorProductCoeffs, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  push_cast at hDetNeC hlc ⊢
  field_simp
  ring

theorem bracket_push_eq_det_smul (g : SL(2, ℤ)) (p r : Fin 3 → ℚ) :
    monoElt (push g p) (push g r) =
      ((g 0 0 : ℚ) * (g 1 1 : ℚ) - (g 0 1 : ℚ) * (g 1 0 : ℚ)) • push g (monoElt p r) := by
  ext j; fin_cases j <;> simp [monoElt, push] <;> ring

theorem sl2_det_rat (g : SL(2, ℤ)) : (g 0 0 : ℚ) * (g 1 1 : ℚ) - (g 0 1 : ℚ) * (g 1 0 : ℚ) = 1 := by
  have h := g.det_coe
  rw [Matrix.det_fin_two] at h
  have h' : ((g 0 0 * g 1 1 - g 0 1 * g 1 0 : ℤ) : ℚ) = 1 := by rw [h]; simp
  push_cast at h'
  exact h'

theorem push_mul (g h : SL(2, ℤ)) (p : Fin 3 → ℚ) : push (g * h) p = push g (push h p) := by
  ext j; fin_cases j <;> simp [push, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem push_one (p : Fin 3 → ℚ) : push 1 p = p := by
  ext j; fin_cases j <;> simp [push]

theorem push_translationField {n : ℕ} (γ' γ : Fin n → SL(2, ℤ)) (P : UpperHalfPlaneParametrization n) (S0 : Finset (Fin n)) (k : S0) :
    push (γ' k) (translationField γ P S0 k) = translationField (γ' * γ) P S0 k := by
  ext j; fin_cases j <;> simp [push, translationField, exists_lattice_matrix_factorization, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

end ModularLieProofs

theorem automorphism_quadratic_formula : AutomorphismQuadraticFormula := by
  intro θ lam mu a c a' c' hMul15 hl _ h1 h2 z w
  exact ModularLieProofs.adjusted_degree_formula θ lam mu a c a' c' hMul15 hl h1 h2 z w

theorem push_is_lie_action : PushIsLieAction := by
  refine ⟨fun g p r => ?_, ModularLieProofs.push_mul, ModularLieProofs.push_one,
    fun n γ' γ P S0 k => ModularLieProofs.push_translationField γ' γ P S0 k⟩
  rw [ModularLieProofs.bracket_push_eq_det_smul, ModularLieProofs.sl2_det_rat, one_smul]

end ModularUnlikelyIntersections.I
