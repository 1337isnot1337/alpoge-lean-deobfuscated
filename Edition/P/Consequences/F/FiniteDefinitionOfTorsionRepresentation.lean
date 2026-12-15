/- Reading edition
Shows Galois automorphisms fixing both coordinates of a geometric point fix the point, and
deduces that the mod p torsion representation kernel contains the fixing group of a finite
extension.
-/

module
public import P.Consequences.M.ModPGaloisRepresentationOfTorsion

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open ArithmeticResults StatementData NumberField Module Matrix
open scoped MatrixGroups Classical

private noncomputable def geometricPointX {F : Type} [Field F] {W : WeierstrassCurve F} :
    GeometricPoints W → AlgebraicClosure F
  | .zero => 0
  | .some x _ _ => x

private noncomputable def geometricPointY {F : Type} [Field F] {W : WeierstrassCurve F} :
    GeometricPoints W → AlgebraicClosure F
  | .zero => 0
  | .some _ y _ => y

private theorem galoisAction_fix_of_coords_fixed {F : Type} [Field F] {W : WeierstrassCurve F}
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (P : GeometricPoints W)
    (hx : σ (geometricPointX P) = geometricPointX P) (hy : σ (geometricPointY P) = geometricPointY P) : galoisAction W σ P = P := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · simp only [geometricPointX, geometricPointY] at hx hy
    simp only [galoisAction, WeierstrassCurve.Affine.Point.map_some]
    exact (WeierstrassCurve.Affine.Point.some.injEq ..).mpr ⟨hx, hy⟩

theorem exists_finite_field_fixing_ker {F : Type} [Field F] {p : ℕ} [Fact p.Prime]
    {W : WeierstrassCurve F} {e : (Fin 2 → ZMod p) →+ GeometricPoints W} (he : IsTorsionBasis W p e) :
    ∃ E : IntermediateField F (AlgebraicClosure F), FiniteDimensional F E ∧
      E.fixingSubgroup ≤ (galoisRepresentation he).ker := by
  set S : Set (AlgebraicClosure F) :=
    Set.range (fun v => geometricPointX (e v)) ∪ Set.range (fun v => geometricPointY (e v))
  have hS : Finite S := ((Set.finite_range _).union (Set.finite_range _)).to_subtype
  refine ⟨IntermediateField.adjoin F S,
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x, ?_⟩
  intro σ hσ
  have hfix : ∀ x ∈ S, σ x = x := fun x hx =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ x (IntermediateField.subset_adjoin F S hx)
  have hFixBasis : ∀ v, galoisAction W σ (e v) = e v := fun v =>
    galoisAction_fix_of_coords_fixed σ (e v) (hfix _ (Or.inl ⟨v, rfl⟩)) (hfix _ (Or.inr ⟨v, rfl⟩))
  have h1 : galoisRepresentation he σ = 1 := galoisRepresentation_eq_of_action he fun v => by simpa using hFixBasis v
  exact h1

end ArithmeticResults.DegreeTheory
