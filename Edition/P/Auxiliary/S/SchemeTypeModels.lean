/- Reading edition
Defines schemeSlice by prescribing frequencies of labels at each vertex. At the column
vertex, a column label i has weight s.β i minus its scaled path log-count. All other
weights vanish. Extracts column and row multiplicities from the prescribed frequencies.
-/

module

public import P.Auxiliary.S.SchemeTensorsAndDimensionLimits

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation
variable {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ] {I : Finset BinaryIndex} {E : Finset ℝ}

abbrev schemeSlice (s : PathScheme BinaryIndex ρ κ) (I : Finset BinaryIndex) (E : Finset ℝ) (j n : ℕ) (τ : SchemeVertex E → κ ⊕ ρ → ℕ) :
    (SchemeVertex E → Fin n → SchemeAlphabet ρ κ I j) → ℚ :=
  frequencySlice (Λ := fun _ => κ ⊕ ρ) (fun _ a => a.1) (schemeTensor s I E j) n τ

def typeWeights (s : PathScheme BinaryIndex ρ κ) (I : Finset BinaryIndex) (E : Finset ℝ) (j : ℕ) : SchemeVertex E → κ ⊕ ρ → ℝ
  | .inl false, .inl i => s.β i - scaledPathLogCount (s.x i) I j
  | _, _ => 0

abbrev colCount (τ : SchemeVertex E → κ ⊕ ρ → ℕ) (i : κ) : ℕ := τ (.inl false) (.inl i)
abbrev trueRowMultiplicity (τ : SchemeVertex E → κ ⊕ ρ → ℕ) (r : ρ) : ℕ := τ (.inl true) (.inr r)

end AuxiliaryTheory.PlanarValuation
