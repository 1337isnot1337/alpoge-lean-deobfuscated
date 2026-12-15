/- Reading edition
Defines integer combinations of monomials and Galois-invariance, then states height
bounds, integer approximation of divisibility, and a dichotomy giving either small generic
heights or explicit integer linear relations.
-/

import P.AdditionalResults.S.SmallnessCriteriaForProductDynamics

set_option autoImplicit false
noncomputable section
namespace Complexes.PairingMatrix
open Filter Set MvPolynomial Bound2.A Matrix
section cmFieldPropertiesProof
variable {ι κ M : Type}
abbrev DynamicalFieldData (κ ι : Type) (e c : ℕ) := (Fin e → κ) × (Fin c → Option ι)
def latticeMonomial {e c : ℕ} (s : κ → ℂ) (y : ι → ℂ) (w : DynamicalFieldData κ ι e c) : ℂ := (∏ i, s (w.1 i)) * ∏ i, (w.2 i).elim 1 y
def intLinearCombination [Fintype M] (a : M → ℤ) (m : M → ℂ) : ℂ := ∑ w, a w * m w
def intNormSum [Fintype M] (a : M → ℤ) : ℕ := ∑ w, (a w).natAbs
def HasFiniteGaloisOrbit (p : Ideal (Place2 ι)) : Prop := (range fun τ => conjIdeal τ p).Finite
def isGaloisInvariant (s : κ → Place2 ι) : Prop := ∀ τ, slotDegree τ s = s
def galoisSaturation (S : Set (ι → ℂ)) : Set (ι → ℂ) := {y | ∃ τ : ComplexRingAut, τ ∘ y ∈ S}
def IsGaloisInvariantHeight (A : HeightStructureWithFiniteness) : Prop := ∀ (κ : Type) [Fintype κ] (x : κ → ℂ) (τ : ComplexRingAut), (∀ k, IsAlgebraic ℚ (x k)) → A.h (τ ∘ x) = A.h x
def IsSmallScaledRelation [Fintype M] {X : Type} (S : Set X) (m : X → M → ℂ) (T : ℕ) (a b : M → ℤ) (q : ℕ) : Prop := 0 < q ∧ T * intNormSum b ≤ q ∧ ∀ x ∈ S, q * intLinearCombination a (m x) = intLinearCombination b (m x)
end cmFieldPropertiesProof

def HeightBoundsForLinearRelations : Prop := ∀ (A : HeightStructure) (M : Type) [Fintype M] (m : M → ℂ) (a b : M → ℤ), intLinearCombination a m ≠ 0 → (∀ T q, IsSmallScaledRelation univ (fun _ : Unit => m) T a b q → Real.log T ≤ A.h m) ∧
  ∀ z : ℂ, z * intLinearCombination a m = intLinearCombination b m → A.h ![1, z] ≤ A.h m + (intNormSum a + intNormSum b)
def LatticeMonomialHeightFormula : Prop := ∀ (A : HeightStructure) (ι κ : Type) [Fintype ι] [Fintype κ] e c (s : κ → ℂ) (y : ι → ℂ), s ≠ 0 → (latticeMonomial s y : DynamicalFieldData κ ι e c → ℂ) ≠ 0 ∧
  A.h (latticeMonomial s y : DynamicalFieldData κ ι e c → ℂ) = e * A.h s + c * A.h (ev (affineCoordinates4 ι) y)

def integralFunctionsAlgebraic : Prop := (∀ a : ℂ, (∀ τ : ComplexRingAut, τ a = a) → a ∈ range ((↑) : ℚ → ℂ)) ∧ ∀ a : ℂ, (range fun τ : ComplexRingAut => τ a).Finite ↔ IsAlgebraic ℚ a
def ExistsGaloisInvariantHeight : Prop := ∃ A, IsGaloisInvariantHeight A
def GenericPointComparison : Prop := ∀ (ι : Type) [Fintype ι] (y : ι → ℂ), ∃ p : Ideal (Place2 ι), p.IsPrime ∧ HasFiniteGaloisOrbit p ∧ ∃ᶠ x in gen p, x ∈ galoisSaturation {y}
def GaloisStableSubspaceIntegralSpan : Prop := ∀ (M : Type) [Fintype M] (W : Submodule ℂ (M → ℂ)), (∀ τ : ComplexRingAut, ∀ w ∈ W, τ ∘ w ∈ W) → W ≤ .span ℂ {w ∈ W | ∃ a : M → ℤ, w = fun k => (a k : ℂ)}
def coeffNatAbsSum3 {n : ℕ} (P : MvPolynomial (Fin n) ℤ) : ℕ := ∑ m ∈ P.support, (P.coeff m).natAbs
def DivisibleIntegerApproximation : Prop := ∀ n (P : MvPolynomial (Fin n) ℤ) (δ T : ℕ), P ≠ 0 → 0 < T → (∀ i, P.degreeOf i ≤ δ) → ∃ (a w : MvPolynomial (Fin n) ℤ) (q : ℕ), 0 < q ∧ T * coeffNatAbsSum3 w ≤ q ∧
  coeffNatAbsSum3 w ≤ (T * (2 * δ + 1) ^ n + 2) ^ 2 ^ n ∧ (∀ i, a.degreeOf i ≤ 2 * δ ∧ w.degreeOf i ≤ 2 * δ) ∧ P ∣ q • a - w ∧ (P ∣ a → w ≠ 0)
def RootHeightSumBound : Prop := ∀ (A : HeightStructure) (w : Polynomial ℂ) (L : ℝ), w ≠ 0 → (∀ i, IsIntegral ℤ (w.coeff i)) → (∀ τ : ComplexRingAut, ∑ i ∈ w.support, ‖τ (w.coeff i)‖ ≤ L) →
  (w.roots.map fun z => A.h ![1, z]).sum ≤ Real.log L
def GenericHeightBoundOrRelation : Prop := ∀ r, ∃ c : ℝ, ∀ (ι : Type) [Fintype ι] (p : Ideal (Place2 ι)) (s : Fin (r + 1) → Fin 2 → Place2 ι) A (Λ : ℕ), CoordIndex p r → IsGaloisInvariantHeight A → HasFiniteGaloisOrbit p → (∀ i, isGaloisInvariant (s i) ∧ s i 1 ∉ p) →
  (HasDominatingPower p fun k : Fin (r + 1) → Fin 2 => ∏ i, s i (k i)) → (∃ᶠ y in gen p, ∑ i, A.h (ev (s i) y) ≤ c * (Λ + 1)) ∨
    ∃ (e : ℕ) (a b : DynamicalFieldData (Fin (r + 1) → Fin 2) ι e 0 → ℤ) (q : ℕ), let m := fun y => latticeMonomial (fun k => ∏ i, ev (s i) y (k i)) y
      IsSmallScaledRelation (zeroLocus6 p) m (3 ^ (Λ * (e + 1))) a b q ∧ ∃ y ∈ zeroLocus6 p, intLinearCombination a (m y) ≠ 0
def PowerRelationsFromSubalgebra : Prop := ForAllDimensionData fun ι _ p _ => ∀ (κ : Type) [Fintype κ] (s : κ → Place2 ι) (u v : ℕ), HasFiniteGaloisOrbit p → isGaloisInvariant s → Sub (toFamily2 p (affineCoordinates4 ι) ^ v) (toFamily2 p s ^ u) → ∃ c, ∀ j i, ∃ a b : DynamicalFieldData κ ι (u * j) c → ℤ,
  (∀ y ∈ zeroLocus6 p, y i ^ (v * j) * intLinearCombination a (latticeMonomial (ev s y) y) = intLinearCombination b (latticeMonomial (ev s y) y)) ∧ ∃ y ∈ zeroLocus6 p, intLinearCombination a (latticeMonomial (ev s y) y) ≠ 0

end Complexes.PairingMatrix
