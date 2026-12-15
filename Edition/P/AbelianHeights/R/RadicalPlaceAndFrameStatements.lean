/- Reading edition
Defines two propositions for field towers over the algebraic closure of ℚ. One says a
discrete place extends through a radical power basis with sup-norm valuation, the other
says a frame updates by such a root.
-/

module
public import P.AbelianHeights.M.ModularHypothesisChainStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.Dual.FrameLifting

open Module Polynomial
open scoped NNReal

def PlaceExtendsByRadical : Prop := forallTowers fun E F _ _ _ _ _ _ => ∀ (s : FinitePlace5) (v : Valuation F ℝ≥0) (p : ℕ) (y : F)
  (β : ℕ → AlgebraicNumbers3) (u : E), 0 < p → IsLocallyDiscreteExtension s (v.comap (algebraMap E F)) →
  y ^ p + ∑ j ∈ Finset.range p, algebraMap AlgebraicNumbers3 F (β j) * y ^ j = algebraMap E F u →
  (∀ x : F, ∃ a : Fin p → E, x = ∑ j, algebraMap E F (a j) * y ^ (j : ℕ)) →
  (∀ a : Fin p → E, v (∑ j, algebraMap E F (a j) * y ^ (j : ℕ)) =
    Finset.univ.sup fun j => v (algebraMap E F (a j))) →
  IsLocallyDiscreteExtension s v

def FrameUpdateStatement : Prop := forallTowers fun E F _ _ _ _ _ _ => ∀ (v : Valuation F ℝ≥0) (g p : ℕ) (T : Fin g → E)
  (i : Fin g) (y : F) (β : ℕ → AlgebraicNumbers3), TopFormCoordinates → FiniteDimensional E F →
  IsBoundedDifferentialFrame (v.comap (algebraMap E F)) T → v y ≤ 1 → (∀ j < p, v (algebraMap AlgebraicNumbers3 F (β j)) ≤ 1) →
  y ^ p + ∑ j ∈ Finset.range p, algebraMap AlgebraicNumbers3 F (β j) * y ^ j = algebraMap E F (T i) →
  (∀ x : F, v x ≤ 1 → ∃ a : Fin p → E, x = ∑ j, algebraMap E F (a j) * y ^ (j : ℕ) ∧
    ∀ j, v (algebraMap E F (a j)) ≤ 1) →
  IsBoundedDifferentialFrame v (Function.update (algebraMap E F ∘ T) i y)

end ArithmeticCore.AbelianHeights2.Dual.FrameLifting
