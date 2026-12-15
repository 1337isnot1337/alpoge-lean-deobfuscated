/- Reading edition
Shows b ↦ (b+2)^(b+2) is a growth function and that pointwise bounded rational expressions
or bounded section representations yield membership in the corresponding family ring or
section family.
-/

module
public import P.Arithmetic.B.BoundedRationalBasisRepresentations

@[expose] public section

noncomputable section

namespace ArithmeticCore.FrobeniusProjectiveFiltration
open ArithmeticCore.V.Vojta NumberField Polynomial coordinateData.V FunctionFields
open scoped Polynomial.Bivariate

private theorem isGrowthFunction_pow_self : Good fun b => (b + 2) ^ (b + 2) :=
  ⟨fun _ _ hab => (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega)),
    fun _ => le_rfl⟩

theorem mem_rational_family_ring {Ω : Type*} {F : Ω → Type} [∀ o, Field (F o)]
    [∀ o, NumberField (F o)] {H : Ω → ℝ} {K : Ω → Type} [∀ o, Field (K o)] [∀ o, Algebra (F o) (K o)]
    {x y w : ∀ o, K o} {n : ℕ} (h : ∀ o, HasBoundedRationalExpression2 (F o) (H o) (x o) (y o) n (w o)) :
    w ∈ rationalFamilyRing F H x y := by
  choose P Q hP hQ hNonzero hw using h
  obtain ⟨p, hp, -⟩ := heightControlledSize.exists_renaming_transport isGrowthFunction_pow_self (i := 0) (b := n) P hP
  obtain ⟨q, hq, -⟩ := heightControlledSize.exists_renaming_transport isGrowthFunction_pow_self (i := 0) (b := n) Q hQ
  refine ⟨p, q, fun o => ?_⟩
  rw [evalBivariateAt_eq, evalBivariateAt_eq, hp o, hq o]
  exact ⟨hNonzero o, hw o⟩

theorem bounded_section_family_of_forall {g d c k n : ℕ} {Ω : Type} {X : Ω → Datum3 g d} {J : Ω → ℝ}
    {e : ∀ o, Fin (gridDimension g d) → (X o).K} {la : Fin 3 → Fin (gridDimension g d) → Fin (c + 1)}
    {t : ∀ o, (X o).K} (h : ∀ o, (X o).BoundedSectionRepresentation (J o) (e o) la k n (t o)) :
    BoundedSectionFamily X J e la k t :=
  ⟨fun o => (h o).mem, mem_rational_family_ring fun o => (h o).small⟩

end ArithmeticCore.FrobeniusProjectiveFiltration
