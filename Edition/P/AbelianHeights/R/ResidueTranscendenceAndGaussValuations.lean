/- Reading edition
Relates Gauss independence of a family to algebraic independence of its residues, and
asserts existence of algebraically closed valued extensions with a Gauss-transcendental
element plus transcendental elements over relatively closed subfields.
-/

module
public import P.AbelianHeights.S.SemistableValuationStatements
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Semistable2.IsShiftInvariant
open Dual IsLocalRing
open scoped NNReal

variable {Φ : Type} [Field Φ]

def residueOrZero3 (w : Valuation Φ ℝ≥0) (x : Φ) : ResidueField w.valuationSubring :=
  if h : w x ≤ 1 then residue w.valuationSubring ⟨x, (Valuation.mem_valuationSubring_iff w x).2 h⟩ else 0

def residueSubfield2 (w : Valuation Φ ℝ≥0) (S : Set Φ) : Subfield (ResidueField w.valuationSubring) :=
  Subfield.closure (residueOrZero3 w '' {x ∈ S | w x ≤ 1})

def TranscendentalEmbeddingExtension2 : Prop := ∀ (κ Λ : Type) [Field κ] [Field Λ] [IsAlgClosed Λ] (κ' : Subfield κ) (t : κ)
  (θ : κ →+* Λ) (s : Λ), Transcendental κ' t → Transcendental θ.fieldRange s →
    ∃ ι : κ →+* Λ, (∀ x ∈ κ', ι x = θ x) ∧ ι t = s

def GaussIffResidueIndependent : Prop := ∀ (E Φ : Type) [Field E] [Field Φ] (b : E →+* Φ) (w : Valuation Φ ℝ≥0) (g : ℕ)
  (t : Fin g → Φ), (∀ j, w (t j) ≤ 1) → ((letI := b.toAlgebra; IsGaussValuation (w.comap b) w t) ↔
    AlgebraicIndependent (residueSubfield2 w (Set.range b)) (residueOrZero3 w ∘ t))

def ResidueTranscendenceBasis : Prop := ∀ (F Φ : Type) [Field F] [Field Φ] [Algebra AlgebraicNumbers3 F] [Algebra AlgebraicNumbers3 Φ]
  (c : F →ₐ[AlgebraicNumbers3] Φ) (s : FinitePlace5) (w : Valuation Φ ℝ≥0) (g : ℕ) (T : Fin g → F), IsSharpFrame s (segmentPoint w c) T →
    ∀ f, w (c f) ≤ 1 → IsAlgebraic (Subfield.closure (Set.range (residueOrZero3 w ∘ c ∘ T))) (residueOrZero3 w (c f))

def ExistsGaussTranscendentalExt : Prop := RealValuationExtension → GaussValuationExtension → ∀ (Φ : Type) [Field Φ] [Algebra AlgebraicNumbers3 Φ] (s : FinitePlace5)
  (w : Valuation Φ ℝ≥0), isValueCompatible s w → ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra AlgebraicNumbers3 Ω) (_ : IsAlgClosed Ω)
    (w₀ : Valuation Ω ℝ≥0) (l : Φ →ₐ[AlgebraicNumbers3] Ω) (S : Ω), isValueCompatible s w₀ ∧ segmentPoint w₀ l = w ∧
      IsAlgClosed (ResidueField w₀.valuationSubring) ∧ isGaussUnitVia l w₀ ![S]

def ExistsClosedSubfieldTranscendental : Prop := ∀ (κ : Type) [Field κ] (K : Subfield κ) (g : ℕ) (T U : Fin g → κ),
  AlgebraicIndependent K T → ¬AlgebraicIndependent K U → ∃ (κ' : Subfield κ) (i : Fin g), K ≤ κ' ∧
    Set.range U ⊆ κ' ∧ (∀ x, IsAlgebraic κ' x → x ∈ κ') ∧ Transcendental κ' (T i)

end ArithmeticCore.AbelianHeights2.Semistable2.IsShiftInvariant
