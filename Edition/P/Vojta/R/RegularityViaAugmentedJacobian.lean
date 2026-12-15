/- Reading edition
Characterises tangent vector uniqueness by an augmented Jacobian determinant and uses
specialisation to transfer regularity back to the original solution.
-/

module
public import P.Vojta.E.EffectiveFieldReductionStatements

@[expose] public section

namespace ArithmeticCore.V.Vojta.Field
open Matrix MvPolynomial

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private noncomputable def extendedJacobian (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ) :
    Matrix ι ι (MvPolynomial ι ℤ) :=
  Matrix.of fun i l => if i ∈ T then if i = l then 1 else 0 else pderiv l (ρ i)

private lemma augmented_jacobian_mul_vec_eq_zero_iff {F : Type} [Field F] (T : Finset ι)
    (ρ : ι → MvPolynomial ι ℤ) (x v : ι → F) :
    (aeval x).mapMatrix (extendedJacobian T ρ) *ᵥ v = 0 ↔
      (∀ l ∈ T, v l = 0) ∧ ∀ i ∉ T, ∑ l, v l * aeval x (pderiv l (ρ i)) = 0 := by
  simp only [_root_.funext_iff, Matrix.mulVec, dotProduct, extendedJacobian, AlgHom.mapMatrix_apply,
    Matrix.map_apply]
  refine ⟨fun h => ⟨fun l hl => by simpa [hl] using h l, fun i hi => by
    simpa [hi, mul_comm] using h i⟩, fun ⟨h₁, h₂⟩ i => ?_⟩
  by_cases hi : i ∈ T
  · simpa [hi] using h₁ i hi
  · simpa [hi, mul_comm] using h₂ i hi

private lemma tangent_unique_iff_augmented_det_ne {F : Type} [Field F] (T : Finset ι)
    (ρ : ι → MvPolynomial ι ℤ) (x : ι → F) :
    (∀ v : ι → F, (∀ l ∈ T, v l = 0) →
      (∀ i ∉ T, ∑ l, v l * aeval x (pderiv l (ρ i)) = 0) → v = 0) ↔
      aeval x (extendedJacobian T ρ).det ≠ 0 := by
  rw [AlgHom.map_det, Ne, ← Matrix.exists_mulVec_eq_zero_iff]
  simp only [not_exists, not_and]
  have key := augmented_jacobian_mul_vec_eq_zero_iff T ρ x
  exact ⟨fun h v hWitness hM => hWitness (h v ((key v).1 hM).1 ((key v).1 hM).2),
    fun h v h₁ h₂ => by_contra fun hWitness => h v hWitness ((key v).2 ⟨h₁, h₂⟩)⟩

theorem regularity_of_specialisation : JacobianStatement := by
  classical
  intro ι K F _ _ _ T ρ w x hwx hw hx
  refine ⟨hw, (tangent_unique_iff_augmented_det_ne T ρ w).2 fun h => ?_⟩
  exact (tangent_unique_iff_augmented_det_ne T ρ x).1 hx.2 (hwx _ h)

end ArithmeticCore.V.Vojta.Field
