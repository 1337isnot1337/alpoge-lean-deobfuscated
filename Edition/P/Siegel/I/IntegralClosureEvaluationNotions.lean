/- Reading edition
Defines polynomial growth bounds, independence up to a height, integral closures generated
by elements, integer polynomial evaluation, valuations over primes, differential operators
from derivations, and degree data over adjoined fields.
-/

import Mathlib

set_option autoImplicit false
noncomputable section
namespace Siegel2.FrobeniusProjectiveFiltration
open MvPolynomial

def HasPermutationExpansion {σ : Type} (f : MvPolynomial σ ℤ) (D : ℕ) (B : ℝ) : Prop :=
  ∀ (t : σ → ℂ) (ρ : ℝ), 1 ≤ ρ → (∀ i, ‖t i‖ ≤ ρ) → ‖aeval t f‖ ≤ B * ρ ^ D
def Indep {σ F : Type} [Field F] (t : σ → F) (Z : ℕ) : Prop :=
  ∀ f : MvPolynomial σ ℤ, HasPermutationExpansion f Z (2 ^ Z) → aeval t f = 0 → f = 0

variable {σ L : Type} [Field L]

def IC (s : Set L) : Subring L := (integralClosure (Subring.closure s) L).toSubring
def integralHull (T : σ → L) : Subring L := IC (Set.range T)
def integralClosureSubring (T : σ → L) : Subring L := IC (Set.range T ∪ Set.range (Rat.cast : ℚ → L))
def intPolyEval (T : σ → L) : MvPolynomial σ ℤ →+* L := (aeval T : MvPolynomial σ ℤ →ₐ[ℤ] L).toRingHom
open Classical in
def val {F : Type} [Field F] {A : Subring L} (φ : A →+* F) (a : L) : F := if h : a ∈ A then φ ⟨a, h⟩ else 0
def HasRingHomPolyBound (A : Subring L) (T : σ → L) (a : L) (D : ℕ) (B : ℝ) : Prop :=
  ∀ (φ : A →+* ℂ) (ρ : ℝ), 1 ≤ ρ → (∀ i, ‖val φ (T i)‖ ≤ ρ) → ‖val φ a‖ ≤ B * ρ ^ D
def diagonalEqualizer (T : σ → L) (a : L) (D : ℕ) (B : ℝ) : Prop := a ∈ integralHull T ∧ HasRingHomPolyBound (integralClosureSubring T) T a D B
def Over {R : Type} [CommRing R] (j : R →+* L) (π : R) (O : ValuationSubring L) : Prop :=
  ∀ x : R, j x ∈ O ∧ (O.valuation (j x) < 1 ↔ π ∣ x)
def productOperator (δ : Derivation ℤ L L) (Λ : Finset (ℕ × ℕ)) : Module.End ℤ L :=
  Polynomial.aeval (R := ℤ) (A := Module.End ℤ L) δ.toLinearMap
    (∏ p ∈ Λ, (Polynomial.C (p.1 : ℤ) * Polynomial.X - Polynomial.C (p.2 : ℤ)))

variable [CharZero L]

abbrev baseKernel (T : σ → L) : IntermediateField ℚ L := IntermediateField.adjoin ℚ (Set.range T)
def indexWeight (T : σ → L) (a : L) : ℕ := (minpoly (baseKernel T) a).natDegree
def biquadratic_eval_difference_bounds (T : σ → L) (a : L) : L := Polynomial.aeval a (Polynomial.derivative (minpoly (baseKernel T) a))
structure ImportedModel {F : Type} [Field F] {m : ℕ} (S : Fin m → F) (X Z : ℕ) (T : σ → L) (ξ : Fin m → L)
    (ev : integralClosureSubring T →+* F) (N : ℕ) : Prop where
  basis : IsTranscendenceBasis ℚ T
  pos : 0 < N
  le : N ≤ 2 ^ X
  hs : ∀ i, diagonalEqualizer T (N * ξ i) X (2 ^ X)
  ev_eq_matrix_expression : ∀ i, val ev (ξ i) = S i
  poly : ∀ j, ∃ G : MvPolynomial (Fin m) ℤ, HasPermutationExpansion G X (2 ^ X) ∧ aeval ξ G = T j
  rank : Module.finrank (baseKernel T) (IntermediateField.adjoin (baseKernel T) (Set.range ξ)) ≤ X
  indep : Indep (fun j => val ev (T j)) Z
def SeparatedByPoints (T : σ → L) (rangeSubfield2 : IntermediateField (baseKernel T) L) (w : L) : Prop :=
  ∀ O : ValuationSubring L, (∀ i, T i ∈ O) → (∀ q : ℚ, (q : L) ∈ O) → O.valuation w = 1 →
    ∀ ι ι' : rangeSubfield2 →ₐ[baseKernel T] L, ι ≠ ι' → ∃ b : rangeSubfield2, (b : L) ∈ integralClosureSubring T ∧ O.valuation (ι b - ι' b) = 1
def IsSaturated2 {K E : Type} [Field K] [Field E] [Algebra K E] [Algebra K L] (O : ValuationSubring L)
    (B : Finset (E →ₐ[K] L)) : Prop :=
  ∀ ι ∈ B, ∀ ι' : E →ₐ[K] L, (∀ a : E, ι a ∈ O ↔ ι' a ∈ O) → ι' ∈ B

end Siegel2.FrobeniusProjectiveFiltration
