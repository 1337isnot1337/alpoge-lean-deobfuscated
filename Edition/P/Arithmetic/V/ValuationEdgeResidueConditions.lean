/- Reading edition
Defines normalized derivative ratios and formulates conditions for transferring scalar and
coordinate residues across edges and obtaining a support point from a valuation complex.
-/

import P.Arithmetic.L.LogDerivativeShiftStatements

noncomputable section
namespace ArithmeticCore.GaussNorm
open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

def normalizedDerivativeRatio (D : Derivation K F F) (b : Fin 4 → F) (basePoint46 : K) (i j : Fin 4) : F :=
  derivativeBracket D b j i / (b i * b j * algebraMap K F basePoint46)

def HasMaximalPairResidue (D : Derivation K F F) (b : Fin 4 → F) (basePoint46 c : K) (w : Valuation F Γ) : Prop :=
  ∀ i j, (i = 0 ∨ i = 1) → (j = 2 ∨ j = 3) → w (b i) = max (w (b 0)) (w (b 1)) →
    w (b j) = max (w (b 2)) (w (b 3)) → w (normalizedDerivativeRatio D b basePoint46 i j - algebraMap K F c) < 1

def PreservesResiduesAcrossEdges {D : Derivation K F F} {B : Set F} {T : (F → F) → Set F} (C : Complex 2 K F D B T) : Prop :=
  ∀ e e', C.Edge e e' → ∀ g ∈ T ((C.S e.1).δ e.2), ∀ c : K, (C.S e.1).w e.2 g ≤ 1 →
    (C.S e.1).w e.2 (g - algebraMap K F c) < 1 → (C.S e'.1).w e'.2 (g - algebraMap K F c) < 1
end

def Statement2.SupportPointFromFlatComplex : Prop := ∀ (K F : Type) [NormedField K] [IsUltrametricDist K] [IsAlgClosed K] [CharZero K]
  [Field F] [Algebra K F] (D : Derivation K F F) (a : Fin 4 → F) (ζ : K) (B : Set F)
  (C : Complex 2 K F D B fun δ => OcticBounds.pairing_radical_bound D δ a (algebraMap K F ζ)) (X L : Γ) (i : Fin 3),
  ‖(2 : K)‖ = 1 / 2 → ζ ^ 8 = -1 → RegularDerivationWithConstantKernel D → IsCurveFunctionField K F → OcticBounds.NondegenerateSolution D a → OcticBounds.HasBalancedPairMaxima K a →
  OcticBounds.octicBaseSet D a ⊆ B → Core C → (∀ x, isNormCompatible K (C.S x).projectedUnitValuation) → OcticBounds.DyadicOcticApproximationBounds → OcticBounds.Choice → OcticBounds.SelectionNondegeneracy →
  (∀ x, OcticBounds.Flat (C.S x) (OcticBounds.reorderCoordinates (algebraMap K F ζ) i a) X ∧
    OcticBounds.HasCommonMinorBoundAndLamApprox (C.S x) (OcticBounds.reorderCoordinates (algebraMap K F ζ) i a) L) → (∀ x, (C.S x).projectedUnitValuation 2 * L ^ 2 ≤ X) →
  ExistsResidueValuation K fun j => OcticBounds.reorderCoordinates (algebraMap K F ζ) i a j / OcticBounds.reorderCoordinates (algebraMap K F ζ) i a 3

def Statement2.VertexCompatibilityDescent : Prop := ∀ (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (B : Set F)
  (T : (F → F) → Set F) (C : Complex 2 K F D B T) (Θ : Type) (A : C.V → Θ → Prop)
  (P : (Σ x, (C.S x).Dir) → Θ → Prop) (R : Θ → Θ → Prop), Equivalence R →
  (∀ x θ θ', A x θ → R θ θ' → A x θ') → (∀ x, ∃ θ, A x θ ∧ ∀ d, P ⟨x, d⟩ θ) →
  (∀ e e' θ θ', C.Edge e e' → P e θ → P e' θ' → R θ θ') → ∃ θ, ∀ x, A x θ

def Statement2.ScalarResiduesAgreeAcrossEdges : Prop := ∀ (K F : Type) [NormedField K] [Field F] [Algebra K F] (D : Derivation K F F)
  (B : Set F) (T : (F → F) → Set F) (C : Complex 2 K F D B T) (b : Fin 4 → F) (basePoint46 c c' : K)
  (e e' : Σ x, (C.S x).Dir), (∀ i, b i ≠ 0) → PreservesResiduesAcrossEdges C → (∀ x, isNormCompatible K (C.S x).projectedUnitValuation) →
  (∀ δ i j, normalizedDerivativeRatio D b basePoint46 i j ∈ T δ) → (∀ δ i j, b i / b j ∈ T δ) → ‖c‖ ≤ 1 → ‖c'‖ ≤ 1 → C.Edge e e' →
  HasMaximalPairResidue D b basePoint46 c ((C.S e.1).w e.2) → HasMaximalPairResidue D b basePoint46 c' ((C.S e'.1).w e'.2) → ‖c - c'‖ < 1

def Statement2.CoordinateResiduesAgreeAcrossEdges : Prop := ∀ (K F : Type) [NormedField K] [Field F] [Algebra K F] (D : Derivation K F F)
  (B : Set F) (T : (F → F) → Set F) (C : Complex 2 K F D B T) (a : Fin 4 → F) (basePoint46 : K) (shifts2 secondCoords : Fin 4 → K)
  (e e' : Σ x, (C.S x).Dir), (∀ i, a i ≠ 0) → PreservesResiduesAcrossEdges C → (∀ x, isNormCompatible K (C.S x).projectedUnitValuation) →
  (∀ δ i j, la D a i j / algebraMap K F basePoint46 ∈ T δ) → (∀ δ i j, a i / a j ∈ T δ) →
  (∀ i, ‖shifts2 i‖ ≤ 1) → (∀ i, ‖secondCoords i‖ ≤ 1) → shifts2 3 = 0 → secondCoords 3 = 0 → shifts2 0 = shifts2 1 + shifts2 2 → secondCoords 0 = secondCoords 1 + secondCoords 2 →
  (∀ q : Fin 4 × Fin 4, q.1 ≠ q.2 → max ((C.S e'.1).w e'.2 (a q.1)) ((C.S e'.1).w e'.2 (a q.2)) =
    supCoordValuation ((C.S e'.1).w e'.2) a) → C.Edge e e' →
  logDerivShiftApprox D a basePoint46 shifts2 ((C.S e.1).w e.2) → logDerivShiftApprox D a basePoint46 secondCoords ((C.S e'.1).w e'.2) → ∀ i, ‖shifts2 i - secondCoords i‖ < 1

end ArithmeticCore.GaussNorm
