/- Reading edition
Defines the type-class restricted tensor model of a scheme, its coordinate weights
correcting coefficients by path integrals, and the column count extracted from a type
assignment.
-/

module

public import P.Auxiliary.S.SchemeTensorsAndDimensionLimitsPart2

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation
variable {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ] {I : Finset BinaryIndex} {E : Finset ℝ}

abbrev typeModel (s : PathScheme BinaryIndex ρ κ) (I : Finset BinaryIndex) (E : Finset ℝ) (j n : ℕ) (τ : SchemeVertex E → κ ⊕ ρ → ℕ) :
    (SchemeVertex E → Fin n → SchemeAlphabet ρ κ I j) → ℚ :=
  coordinateSubmodule (Λ := fun _ => κ ⊕ ρ) (fun _ a => a.1) (schemeTensor s I E j) n τ

def typeWeights (s : PathScheme BinaryIndex ρ κ) (I : Finset BinaryIndex) (E : Finset ℝ) (j : ℕ) : SchemeVertex E → κ ⊕ ρ → ℝ
  | .inl false, .inl i => s.β i - scaledPathLogCount (s.x i) I j
  | _, _ => 0

abbrev colCount (τ : SchemeVertex E → κ ⊕ ρ → ℕ) (i : κ) : ℕ := τ (.inl false) (.inl i)
abbrev trueRowMultiplicity (τ : SchemeVertex E → κ ⊕ ρ → ℕ) (r : ρ) : ℕ := τ (.inl true) (.inr r)

end AuxiliaryTheory.PlanarValuation
