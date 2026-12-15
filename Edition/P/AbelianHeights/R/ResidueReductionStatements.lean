/- Reading edition
Defines reduction of integral elements to the residue field, and propositions asserting
that derivation kernels are p-th powers, residues of a frame generate with p-th powers,
and dual derivations descend to residues.
-/

module
public import P.AbelianHeights.M.ModularHypothesisChainStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Dual.DifferentialFrameExchange
open Module Polynomial IntermediateField
open scoped NNReal

variable {F : Type} [Field F]

abbrev ValuationResidueField (v : Valuation F ℝ≥0) : Type := IsLocalRing.ResidueField v.valuationSubring

def residueEmbed2 (v : Valuation F ℝ≥0) (x : F) (hx : v x ≤ 1) : ValuationResidueField v :=
  IsLocalRing.residue v.valuationSubring ⟨x, (v.mem_valuationSubring_iff x).2 hx⟩

def derivationKernelIsPthPowers : Prop := ∀ (κ : Type) [Field κ] (p : ℕ) [Fact p.Prime] [CharP κ p] (g : ℕ)
  (t : Fin g → κ) (D : Fin g → Derivation ℤ κ κ), (∀ i j, D i (t j) = if i = j then 1 else 0) →
  Subfield.closure (Set.range (fun y : κ => y ^ p) ∪ Set.range t) = ⊤ →
  ∀ x, (∀ j, D j x = 0) → ∃ y, y ^ p = x

def residueFrameGenerates : Prop := ScaledPointProperties → forallFieldPlaces fun F _ _ s v => ∀ (g : ℕ) (T : Fin g → F)
  (h : IsSharpFrame s v T), Subfield.closure (Set.range (fun y : ValuationResidueField v => y ^ s.p) ∪
    Set.range fun i => residueEmbed2 v (T i) (h.frame.mem i)) = ⊤

def residueDerivationsExist : Prop := TopFormCoordinates → forallFieldPlaces fun F _ _ s v => ∀ (g : ℕ) (T : Fin g → F)
  (h : IsBoundedDifferentialFrame v T), IsLocallyDiscreteExtension s v → ∃ D : Fin g → Derivation ℤ (ValuationResidueField v) (ValuationResidueField v),
    (∀ i j, D i (residueEmbed2 v (T j) (h.mem j)) = if i = j then 1 else 0) ∧
    ∀ (f : F) (hf : v f ≤ 1) (a : Fin g → F) (ha : ∀ j, v (a j) ≤ 1),
      KaehlerDifferential.D AlgebraicNumbers3 F f = ∑ j, a j • KaehlerDifferential.D AlgebraicNumbers3 F (T j) →
        ∀ j, D j (residueEmbed2 v f hf) = residueEmbed2 v (a j) (ha j)

end ArithmeticCore.AbelianHeights2.Dual.DifferentialFrameExchange
