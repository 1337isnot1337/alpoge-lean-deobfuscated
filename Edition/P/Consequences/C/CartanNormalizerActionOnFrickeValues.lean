/- Reading edition
Transfers the Cartan normalizer condition on torsion to Fricke values, producing
invertible matrices that commute or anticommute with one anisotropic traceless matrix.
-/

module
public import P.Consequences.F.FrickeValuesAndGaloisFrame
import P.Consequences.C.ChangeOfBasisForTorsionParametrizations
import P.Consequences.M.ModularCorollaryAssemblyChain
import P.Consequences.R.RestrictionOfComplexAutomorphisms

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

open Classical in
private theorem affine_point_map_base_change {F A B : Type} [Field F] [Field A] [Field B] [Algebra F A] [Algebra F B]
    (W : WeierstrassCurve F) (f : A →ₐ[F] B) (P : (W.baseChange A).toAffine.Point) :
    (WeierstrassCurve.Affine.Point.map (W' := W.toAffine) f P).xRep 0 = f (P.xRep 0) := by
  rcases P with _ | ⟨x, y, h⟩
  · exact (map_one f).symm
  · rfl

private theorem torsion_action_signed_commute_transpose {G : Type} [AddCommGroup G] {p : ℕ}
    (e : (Fin 2 → ZMod p) →+ G) (he : Function.Injective e) (φ : G →+ G)
    (M J : Matrix (Fin 2) (Fin 2) (ZMod p)) (hM : ∀ v, φ (e v) = e (M *ᵥ v)) (s : ℤˣ)
    (hs : ∀ a b, φ (e a) = e b → φ (e (a ᵥ* J)) = (s : ℤ) • e (b ᵥ* J)) :
    M * Jᵀ = ((s : ℤ) : ZMod p) • (Jᵀ * M) := by
  have key : ∀ a, (M * Jᵀ) *ᵥ a = (((s : ℤ) : ZMod p) • (Jᵀ * M)) *ᵥ a := by
    intro a
    have h1 := hs a (M *ᵥ a) (hM a)
    rw [hM, ← map_zsmul] at h1
    have h2 := he h1
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_transpose, h2, Matrix.smul_mulVec,
      ← Matrix.mulVec_mulVec, Matrix.mulVec_transpose, Int.cast_smul_eq_zsmul]
  exact Matrix.toLin'.injective (LinearMap.ext fun a => by simpa only [Matrix.toLin'_apply] using key a)

private theorem eq_zero_of_mul_vec_eq_zero {p : ℕ} [Fact p.Prime] {A : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hA : A.det ≠ 0) {w : Fin 2 → ZMod p} (hw : A *ᵥ w = 0) : w = 0 := by
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  rw [← Matrix.one_mulVec w, ← Matrix.nonsing_inv_mul A hu, ← Matrix.mulVec_mulVec, hw,
    Matrix.mulVec_zero]

open Classical in
theorem exists_fricke_cartan_normalizer {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F)
    (p : ℕ) [Fact p.Prime] (hN : HasCartanNormalizerImage W p) (σ₀ : F →+* ℂ) (τ : ℍ)
    (e : (Fin 2 → ZMod p) →+ (W.map σ₀).toAffine.Point) (he : Function.Injective e)
    (hTorsionRange2 : ∀ T, p • T = 0 → T ∈ e.range)
    (hτ : ∀ k v, v ≠ 0 → frickeFunction k p v τ = frickeCoordinate k (σ₀ W.c₄) (σ₀ W.c₆) (σ₀ W.b₂) ((e v).xRep 0)) :
    ∃ J : Matrix (Fin 2) (Fin 2) (ZMod p), IsAnisotropicTraceless J ∧ ∀ σ : ℂ ≃+* ℂ, (∀ x, σ (σ₀ x) = σ₀ x) →
      ∃ S : Matrix (Fin 2) (Fin 2) (ZMod p), S.det ≠ 0 ∧ FrickeCompatible σ τ τ S ∧
        (S * J = J * S ∨ S * J = -(J * S)) := by
  obtain ⟨e₀, J₁, ⟨he₀, heZeroAux⟩, ⟨hJMem, hJProp⟩, hComm⟩ := hN
  let _ : Algebra F ℂ := σ₀.toAlgebra
  let f : AlgebraicClosure F →ₐ[F] ℂ := IsAlgClosed.lift
  let φ : GeometricPoints W →+ (W.map σ₀).toAffine.Point :=
    WeierstrassCurve.Affine.Point.map (W' := W.toAffine) f
  have hφ : Function.Injective φ := WeierstrassCurve.Affine.Point.map_injective (W' := W.toAffine) f
  have hXRepMap : ∀ Q, (φ Q).xRep 0 = f (Q.xRep 0) := affine_point_map_base_change W f
  obtain ⟨P, hPEq, hP⟩ := exists_torsion_change_of_basis p (φ.comp e₀) e (hφ.comp he₀) he hTorsionRange2
  have hDetUnit : IsUnit P.det := isUnit_iff_ne_zero.mpr hPEq
  have hPUnit : IsUnit P := P.isUnit_iff_isUnit_det.mpr hDetUnit
  have conj : ∀ A B : Matrix (Fin 2) (Fin 2) (ZMod p),
      (P * A * P⁻¹) * (P * B * P⁻¹) = P * (A * B) * P⁻¹ := by
    intro A B
    simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left P _ hDetUnit]
  refine ⟨P * J₁ᵀ * P⁻¹, ⟨?_, ?_⟩, fun σ hσ => ?_⟩
  · rw [Matrix.trace_mul_cycle, Matrix.nonsing_inv_mul P hDetUnit, Matrix.one_mul, Matrix.trace_transpose, hJMem]
  · rw [Matrix.det_conj hPUnit, Matrix.det_transpose]
    exact hJProp
  have hσ' : (σ : ℂ →+* ℂ).comp σ₀ = σ₀ := RingHom.ext hσ
  obtain ⟨g, hg⟩ := exists_alg_closure_aut_of_complex_aut σ₀ (f : AlgebraicClosure F →+* ℂ) f.comp_algebraMap σ hσ'
  have hgi : Function.Injective (galoisAction W g) := WeierstrassCurve.Affine.Point.map_injective _
  obtain ⟨M, hMdet, hM⟩ :=
    exists_torsion_change_of_basis p ((galoisAction W g).comp e₀) e₀ (hgi.comp he₀) he₀ heZeroAux
  obtain ⟨s, hs⟩ := hComm g
  have hEigen := torsion_action_signed_commute_transpose e₀ he₀ (galoisAction W g) M J₁ hM s hs
  refine ⟨P * M * P⁻¹, ?_, ?_, ?_⟩
  · rwa [Matrix.det_conj hPUnit]
  · intro k v
    obtain ⟨w, rfl⟩ : ∃ w, P *ᵥ w = v :=
      ⟨P⁻¹ *ᵥ v, by rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P hDetUnit, Matrix.one_mulVec]⟩
    have hConjMulVec : (P * M * P⁻¹) *ᵥ (P *ᵥ w) = P *ᵥ (M *ᵥ w) := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul_cancel_right P _ hDetUnit, Matrix.mulVec_mulVec]
    rw [hConjMulVec]
    by_cases hw : w = 0
    · subst hw
      simp only [Matrix.mulVec_zero, fricke_function_zero_vector, map_zero]
    have hPwNe : P *ᵥ w ≠ 0 := fun h => hw (eq_zero_of_mul_vec_eq_zero hPEq h)
    have hMulVecNe : P *ᵥ (M *ᵥ w) ≠ 0 := fun h =>
      hw (eq_zero_of_mul_vec_eq_zero hMdet (eq_zero_of_mul_vec_eq_zero hPEq h))
    rw [hτ k _ hPwNe, hτ k _ hMulVecNe, ← hP, ← hP, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, hXRepMap,
      hXRepMap]
    have hgx : g ((e₀ w).xRep 0) = (e₀ (M *ᵥ w)).xRep 0 := by
      rw [← hM w, AddMonoidHom.comp_apply]
      exact (affine_point_map_base_change W (g : AlgebraicClosure F →ₐ[F] AlgebraicClosure F) (e₀ w)).symm
    refine (map_fricke_coordinate (σ : ℂ →+* ℂ) k _ _ _ _).trans ?_
    have h4 : (σ : ℂ →+* ℂ) (σ₀ W.c₄) = σ₀ W.c₄ := hσ _
    have hSigmaFix : (σ : ℂ →+* ℂ) (σ₀ W.c₆) = σ₀ W.c₆ := hσ _
    have h2 : (σ : ℂ →+* ℂ) (σ₀ W.b₂) = σ₀ W.b₂ := hσ _
    have hx : (σ : ℂ →+* ℂ) (f ((e₀ w).xRep 0)) = f ((e₀ (M *ᵥ w)).xRep 0) := by
      rw [← hgx]
      exact (hg _).symm
    rw [h4, hSigmaFix, h2, hx]
  · rcases Int.units_eq_one_or s with rfl | rfl
    · left
      rw [conj, conj, hEigen, Units.val_one, Int.cast_one, one_smul]
    · right
      rw [conj, conj, hEigen, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_smul,
        Matrix.mul_neg, Matrix.neg_mul]

end ArithmeticResults.DegreeTheory
