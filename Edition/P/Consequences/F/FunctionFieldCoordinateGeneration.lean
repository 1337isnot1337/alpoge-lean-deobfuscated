/- Reading edition
Shows that coordinate images generate the presented function field over ℚ by expressing
every element as a quotient of polynomial images.
-/

module
public import P.Consequences.P.PairHeightToNTermAbcReductions

@[expose] public section

namespace ArithmeticResults.PairHeightReductions

open MvPolynomial

private lemma map_mem_adjoin_coordinate_images {m : ℕ} {K : Type} [Field K] [CharZero K]
    (ψ : MvPolynomial (Fin m) ℚ →ₐ[ℚ] K) (p : MvPolynomial (Fin m) ℚ) :
    ψ p ∈ IntermediateField.adjoin ℚ (Set.range fun j => ψ (X j)) := by
  apply IntermediateField.algebra_adjoin_le_adjoin
  have hp : p ∈ Algebra.adjoin ℚ (Set.range (X : Fin m → MvPolynomial (Fin m) ℚ)) := by
    rw [adjoin_range_X]
    trivial
  rw [show (Set.range fun j => ψ (X j)) = ψ '' Set.range X from Set.range_comp ψ X,
    Algebra.adjoin_image]
  exact ⟨p, hp, rfl⟩

theorem coordinates_generate_function_field : FunctionFieldGeneratedByCoordinates := by
  intro m P K _ _ ψ hψ
  refine eq_top_iff.2 fun z _ => ?_
  obtain ⟨a, b, -, rfl⟩ := hψ.2 z
  exact div_mem (map_mem_adjoin_coordinate_images ψ a) (map_mem_adjoin_coordinate_images ψ b)

end ArithmeticResults.PairHeightReductions
