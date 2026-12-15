/- Reading edition
Defines bounded trace dual families and conjugate lattice sections whose values match
algebraic coordinates, together with their weighted traces and first jet matrices.
-/

import P.Periods.T.ThetaJetAnalyticityAndDerivativesPart2
import P.AdditionalResults.T.ThetaSystemsAndHeightInduction

open ArithBounds.CoordinateBoundParameters
namespace PeriodLatticeRealization

open Matrix

section
variable {L κ β ι σ : Type} [Field L] [NumberField L] [Fintype κ]

open Classical in
structure BoundedTraceDualFamily (c : ℕ) (δ ω : κ → L) : Prop where
  integral : ∀ j, IsIntegral ℤ (ω j)
  dual : ∀ j y, IsIntegral ℤ y → ∃ z : ℤ, Algebra.trace ℚ L (δ j * y) = z
  norm_le : ∀ (φ : L →+* ℂ) j, ‖φ (δ j)‖ ≤ c
  sum_eq : ∀ φ ψ : L →+* ℂ, ∑ j, φ (ω j) * ψ (δ j) = if φ = ψ then 1 else 0
  bounded : ∀ φ : L →+* ℂ, ∃ γ : κ → ℂ, (∀ j, ‖γ j‖ ≤ c) ∧
    ∀ ψ : L →+* ℂ, ∑ j, γ j * ψ (δ j) = if φ = ψ then 1 else 0

noncomputable def log_form_combination_descent (δ : κ → L) (p : β → L) (v : κ × ((L ≃ₐ[ℚ] L) → β)) : ℚ :=
  Algebra.trace ℚ L (δ v.1 * ∏ s : L ≃ₐ[ℚ] L, s (p (v.2 s)))

def factorial_smul_alternating_sum [Fintype σ] [DecidableEq σ] (T : Matrix ι σ ℂ) (I : σ → ι) : ℂ := (T.submatrix I id).det

variable {g k : ℕ}

noncomputable def firstJetMatrix (ψ : ι → RealCoordinatePair (Fin g) → ℂ) (a : RealCoordinatePair (Fin g)) :
    Matrix ι (Option (Fin g)) ℂ :=
  of fun l j => j.elim (ψ l a) fun n => deriv (fun s : ℝ => ψ l (a + s • (0, Pi.single n 1))) 0

structure ArithmeticThetaSystem.ThetaFormData (X : ArithmeticThetaSystem g k ⊤) (N : ℕ) (i : L →+* ℂ) where
  form : (L ≃ₐ[ℚ] L) → BoundedCoordinatePair (Fin g) N → RealCoordinatePair (Fin g) → ℂ
  latticeSection_product_integral : ∀ s b, IsLatticeSection X.Ω X.lattice (N ^ 2) (form s b)
  triple_form_one : ∀ b a, form 1 b a = trivialAbelianVariety N X.Ω ((N : ℝ) • a) b
  value : ∀ a : RationalCoordinatePair (Fin g), (a : RationalCoordinatePair (Fin g) ⧸ X.lattice) ∈ X.fix_target_keys →
    ∃ p : BoundedCoordinatePair (Fin g) N → L, ∀ s : L ≃ₐ[ℚ] L, matchesClassValue i (s ∘ p) fun b =>
      form s b (rationalToRealPair a)

noncomputable def ArithmeticThetaSystem.ThetaFormData.trace {X : ArithmeticThetaSystem g k ⊤} {N : ℕ} {i : L →+* ℂ}
    (D : X.ThetaFormData N i)
    (δ : κ → L) (v : κ × ((L ≃ₐ[ℚ] L) → BoundedCoordinatePair (Fin g) N)) (a : RealCoordinatePair (Fin g)) : ℂ :=
  ∑ u : L ≃ₐ[ℚ] L, i (u (δ v.1)) * ∏ s, D.form (u * s) (v.2 s) a

end

end PeriodLatticeRealization
