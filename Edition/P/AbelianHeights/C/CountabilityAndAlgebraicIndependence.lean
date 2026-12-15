/- Reading edition
Proves number fields and subfield closures of countable sets are countable, preserves
algebraic independence under affine changes with nonzero scale, and constructs derivations
with prescribed values.
-/

module
public import P.AbelianHeights.C.CountingPrerequisiteStatements
public import Mathlib.SetTheory.Cardinal.Subfield
public import Mathlib.FieldTheory.AlgebraicClosure

@[expose] public section

noncomputable section
open ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm ArithmeticCore.AbelianHeights2.Dual NumberField IntermediateField Polynomial
open scoped NNReal
namespace ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm.WeightedBoundDescent

variable [Algebra AlgebraicNumbers3 ℂ]

omit [Algebra AlgebraicNumbers3 ℂ] in
theorem countable_number_field (K : Ground2) [NumberField K] : Countable K :=
  Finsupp.Countable.of_moduleFinite (R := ℚ)

omit [Algebra AlgebraicNumbers3 ℂ] in
theorem countable_subfield_closure {S : Set ℂ} (hS : S.Countable) : Countable (Subfield.closure S) := by
  rw [← Cardinal.mk_le_aleph0_iff]
  refine (Subfield.cardinalMk_closure_le_max S).trans (max_le ?_ le_rfl)
  exact Cardinal.mk_le_aleph0_iff.2 hS.to_subtype

theorem algebraic_independent_affine_change {J : Type} {t : J → ℂ} (ht : AlgebraicIndependent AlgebraicNumbers3 t)
    (a : J → AlgebraicNumbers3) {b : AlgebraicNumbers3} (hb : b ≠ 0) :
    AlgebraicIndependent AlgebraicNumbers3 fun j => algebraMap AlgebraicNumbers3 ℂ (a j) + algebraMap AlgebraicNumbers3 ℂ b * t j := by
  set f : J → MvPolynomial J AlgebraicNumbers3 := fun j =>
    MvPolynomial.C (a j) + MvPolynomial.C b * MvPolynomial.X j
  set g : J → MvPolynomial J AlgebraicNumbers3 := fun j =>
    MvPolynomial.C (-(a j / b)) + MvPolynomial.C b⁻¹ * MvPolynomial.X j
  have hgf : ∀ p, MvPolynomial.bind₁ g (MvPolynomial.bind₁ f p) = p := by
    intro p
    have hX : (fun j => MvPolynomial.bind₁ g (f j)) = MvPolynomial.X := by
      funext j
      simp only [f, g, map_add, map_mul, MvPolynomial.bind₁_C_right, MvPolynomial.bind₁_X_right]
      rw [mul_add, ← add_assoc, ← MvPolynomial.C_mul, ← map_add, ← mul_assoc, ← MvPolynomial.C_mul,
        mul_inv_cancel₀ hb, map_one, one_mul]
      field_simp
      simp
    rw [MvPolynomial.bind₁_bind₁, hX, MvPolynomial.bind₁_X_left, AlgHom.id_apply]
  rw [algebraicIndependent_iff]
  intro p hp
  have h0 : MvPolynomial.aeval t (MvPolynomial.bind₁ f p) = 0 := by
    rw [MvPolynomial.aeval_bind₁]
    convert hp using 2
    ext j
    simp [f]
  rw [← hgf p, ht.eq_zero_of_aeval_eq_zero _ h0, map_zero]

theorem exists_derivation_of_algebraicIndependent (hD : DerivationExtension2) {J : Type} {T : J → ℂ}
    (hT : AlgebraicIndependent AlgebraicNumbers3 T) (c : J → ℂ) :
    ∃ D : Derivation AlgebraicNumbers3 ℂ ℂ, ∀ j, D (T j) = c j := by
  obtain ⟨D, -, hDSpec⟩ := (hD J T).1 ⊥ c (hT.extendScalars _)
  exact ⟨D, hDSpec⟩

end ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm.WeightedBoundDescent
