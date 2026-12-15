/- Reading edition
Defines two statements. The first lifts compatible homomorphisms from independent
subalgebras to the algebra they generate together. The second factors a lower integral of
a product over blocks of complex coordinates.
-/

module
public import P.AbelianHeights.M.ModularHypothesisChainStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Dual
namespace ProductModel
open MeasureTheory
open scoped ENNReal

def IndependentLiftExtension : Prop := ∀ (J : Type) [Fintype J] (E : J → Type) [∀ j, Field (E j)] [∀ j, Algebra AlgebraicNumbers3 (E j)]
  (F : Type) [Field F] [Algebra AlgebraicNumbers3 F] (i : ∀ j, E j →ₐ[AlgebraicNumbers3] F) (R : ∀ j, Subalgebra AlgebraicNumbers3 (E j)) (C : Type)
  [CommRing C] [Algebra AlgebraicNumbers3 C], AreLinearlyDisjointEmbeddings i → ∀ ρ : ∀ j, R j →ₐ[AlgebraicNumbers3] C,
    ∃ ρ' : Algebra.adjoin AlgebraicNumbers3 (⋃ j, i j '' (R j : Set (E j))) →ₐ[AlgebraicNumbers3] C,
      ∀ j (r : R j) (h : i j r ∈ Algebra.adjoin AlgebraicNumbers3 (⋃ j, i j '' (R j : Set (E j)))), ρ' ⟨i j r, h⟩ = ρ j r

def ProductLintegralFactorization : Prop := ∀ (J : Type) [Fintype J] (g G : ℕ) (e : Fin G ≃ J × Fin g)
  (f : J → (Fin g → ℂ) → ℝ≥0∞), (∀ j, ∫⁻ w, f j w < ∞) →
    ∫⁻ z : Fin G → ℂ, ∏ j, f j (fun k => z (e.symm (j, k))) = ∏ j, ∫⁻ w, f j w

end ProductModel
end ArithmeticCore.AbelianHeights2.Dual
