/- Reading edition
Constructs the mod p Galois representation on p-torsion from a torsion basis,
characterizes it by its action on basis images, and shows full SL2 range gives the large
image property.
-/

module
public import P.Consequences.S.SerreUniformityReductionStatements

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open ArithmeticResults StatementData NumberField Module Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] {p : ℕ} [Fact p.Prime] {W : WeierstrassCurve F}
  {e : (Fin 2 → ZMod p) →+ GeometricPoints W}

lemma p_nsmul_eq_zero (v : Fin 2 → ZMod p) : p • v = 0 := by
  ext i
  simp [nsmul_eq_mul]

lemma galoisAction_one (P : GeometricPoints W) : galoisAction W 1 P = P := by
  cases P <;> rfl

lemma galoisAction_mul (σ τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (P : GeometricPoints W) :
    galoisAction W (σ * τ) P = galoisAction W σ (galoisAction W τ P) := by
  cases P <;> rfl

lemma galois_action_mem_torsion_basis_range (he : IsTorsionBasis W p e)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (v : Fin 2 → ZMod p) :
    galoisAction W σ (e v) ∈ e.range :=
  he.2 _ (by rw [← map_nsmul, ← map_nsmul, p_nsmul_eq_zero, map_zero, map_zero])

noncomputable def torsionGaloisCoordinates (he : IsTorsionBasis W p e)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (v : Fin 2 → ZMod p) : Fin 2 → ZMod p :=
  (AddMonoidHom.mem_range.mp (galois_action_mem_torsion_basis_range he σ v)).choose

lemma torsionCoords_spec (he : IsTorsionBasis W p e)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (v : Fin 2 → ZMod p) :
    e (torsionGaloisCoordinates he σ v) = galoisAction W σ (e v) :=
  (AddMonoidHom.mem_range.mp (galois_action_mem_torsion_basis_range he σ v)).choose_spec

noncomputable def torsionCoordsHom (he : IsTorsionBasis W p e)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) where
  toFun := torsionGaloisCoordinates he σ
  map_zero' := he.1 (by simp [torsionCoords_spec])
  map_add' v w := he.1 (by simp [torsionCoords_spec])

noncomputable def galoisMatrix (he : IsTorsionBasis W p e)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  LinearMap.toMatrix' ((torsionCoordsHom he σ).toZModLinearMap p)

lemma galoisAction_eq_matrix_mulVec (he : IsTorsionBasis W p e)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (v : Fin 2 → ZMod p) :
    galoisAction W σ (e v) = e (galoisMatrix he σ *ᵥ v) := by
  rw [galoisMatrix, LinearMap.toMatrix'_mulVec]
  exact (torsionCoords_spec he σ v).symm

lemma galoisMatrix_eq_of_action (he : IsTorsionBasis W p e)
    {σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F} {A : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (h : ∀ v, galoisAction W σ (e v) = e (A *ᵥ v)) : galoisMatrix he σ = A :=
  Matrix.toLin'.injective <| LinearMap.ext fun v => by
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply]
    exact he.1 (by rw [← galoisAction_eq_matrix_mulVec, h])

noncomputable def galoisMatrixHom (he : IsTorsionBasis W p e) :
    (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* Matrix (Fin 2) (Fin 2) (ZMod p) where
  toFun := galoisMatrix he
  map_one' := galoisMatrix_eq_of_action he fun v => by rw [galoisAction_one, Matrix.one_mulVec]
  map_mul' σ τ := galoisMatrix_eq_of_action he fun v => by
    rw [galoisAction_mul, galoisAction_eq_matrix_mulVec he τ, galoisAction_eq_matrix_mulVec he σ, Matrix.mulVec_mulVec]

noncomputable def galoisRepresentation (he : IsTorsionBasis W p e) : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* GL (Fin 2) (ZMod p) :=
  (galoisMatrixHom he).toHomUnits

theorem galoisAction_eq_rep_mulVec (he : IsTorsionBasis W p e) (σ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F))
    (v : Fin 2 → ZMod p) :
    galoisAction W σ (e v) = e ((galoisRepresentation he σ : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ v) :=
  galoisAction_eq_matrix_mulVec he σ v

theorem galoisRepresentation_eq_of_action (he : IsTorsionBasis W p e) {σ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)}
    {g : GL (Fin 2) (ZMod p)} (h : ∀ v, galoisAction W σ (e v) = e ((g : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ v)) :
    galoisRepresentation he σ = g :=
  Units.ext (galoisMatrix_eq_of_action he h)

theorem galoisImageContainsSL_of_range (he : IsTorsionBasis W p e)
    (h : ∀ g : SL(2, ZMod p), (g : GL (Fin 2) (ZMod p)) ∈ (galoisRepresentation he).range) : GaloisImageContainsSL W p := by
  refine ⟨e, he, fun g => ?_⟩
  obtain ⟨σ, hσ⟩ := MonoidHom.mem_range.mp (h g)
  exact ⟨σ, fun v => by rw [galoisAction_eq_rep_mulVec he, hσ]; rfl⟩

end ArithmeticResults.DegreeTheory
