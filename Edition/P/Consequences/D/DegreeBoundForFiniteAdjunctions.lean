/- Reading edition
Constructs an intermediate number field containing finitely many algebraic elements and
bounds its degree using the product of their polynomial degree bounds.
-/

module
public import P.Consequences.D.DegreeBoundForAdjoiningFiniteFamilies

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.UniformArithmeticBoundsReduction
open Module

theorem exists_extension_finrank_le_prod {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
    (F₁ : IntermediateField F E) [NumberField F₁] {ν : Type} [Fintype ν] (e : ν → E) (hInvol : ν → ℕ)
    (hd : ∀ l, ∃ p : Polynomial F₁, p ≠ 0 ∧ p.natDegree ≤ hInvol l ∧ Polynomial.aeval (e l) p = 0) :
    ∃ (F' : IntermediateField F E) (_ : NumberField F'), F₁ ≤ F' ∧ (∀ l, e l ∈ F') ∧
      finrank F F' ≤ finrank F F₁ * ∏ l, hInvol l := by
  classical
  obtain ⟨F'', hShifted, he, hdeg⟩ := CosetListReduction.exists_number_field_degree_le_prod (F := F₁) (E := E) e hInvol hd
  have : NumberField F'' := hShifted
  let φ : F'' ≃ₐ[F] F''.restrictScalars F :=
    { toFun := fun x => ⟨x, x.2⟩
      invFun := fun x => ⟨x, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  have : NumberField (F''.restrictScalars F) := NumberField.of_ringEquiv _ _ φ.toRingEquiv
  refine ⟨F''.restrictScalars F, inferInstance, fun x hx => ?_, he, ?_⟩
  · exact (IntermediateField.mem_restrictScalars F).2 (by simpa using F''.algebraMap_mem ⟨x, hx⟩)
  · have : Module.Free F₁ F'' := Module.Free.of_divisionRing F₁ F''
    rw [← φ.toLinearEquiv.finrank_eq, ← Module.finrank_mul_finrank F F₁ F'']
    exact Nat.mul_le_mul_left _ hdeg

end ArithmeticResults.LogCotangent2.UniformArithmeticBoundsReduction
