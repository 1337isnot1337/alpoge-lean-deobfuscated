/- Reading edition
Defines rational points, optimal-count bounds, vanishing witnesses and many implication
statements about block-diagonal products, dimensions, generation, descent and iteration
that together organize an effective unlikely-intersection argument.
-/

import P.AdditionalResults.A.AckermannOptimalComponentBounds
import P.AdditionalResults.I.IteratedExponentialTowerCalculus
import P.AdditionalResults.H.HomogeneousEquationsAndPointCounting

set_option autoImplicit false
noncomputable section
namespace GrowthBounds.U
open Siegel2 Matrix MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g j : ℕ}

def certificateBoxes (i : Fin j) (a : Fin g) : Fin (j * g) := finProdFinEquiv (i, a)
def shiftedVertexProduct (τ : Fin j → CoordinateFamily g) : CoordinateFamily (j * g) := of fun a b =>
  if a.divNat = b.divNat then τ a.divNat a.modNat b.modNat else 0
def rationalSet : Set ℂ := Set.range (Rat.cast : ℚ → ℂ)
abbrev Sub (M : ℕ) (W : Set (CoordinateFamily g)) : Prop := Subvariety2 (thetaForms M) W
abbrev complexDimension2 (M : ℕ) (W : Set (CoordinateFamily g)) : ℕ := dim (thetaForms M) W
abbrev logDetDefect (M : ℕ) (W : Set (CoordinateFamily g)) : ℤ := sectionMassDefect (thetaForms M) (diagonal_equalizer_stable g M) W
abbrev OptimalWithin2 (M : ℕ) (V W : Set (CoordinateFamily g)) : Prop := Optimal2 (thetaForms M) (diagonal_equalizer_stable g M) V W
def logT (g M : ℕ) : Prop := GradingRep g M (admissibleFamilies g M) ∧ NormalizedThetaGaloisAtLevel g M
def OptimalCountBound (K : Set ℂ) (g M δ ω : ℕ) : Prop := ∀ V : Set (CoordinateFamily g), IsCutOutByThetaEquations K M δ V →
  {W | OptimalWithin2 M V W}.Finite ∧ {W | OptimalWithin2 M V W}.ncard ≤ ω ∧ ∀ W, OptimalWithin2 M V W → HasBoundedThetaRelations Set.univ M (complexDimension2 M W) ω W
def VanishingWitness (M D : ℕ) (V : Set (CoordinateFamily g)) : Prop := ∃ Θ : MvPolynomial (LayeredIndex g M) ℂ, CoordDual Set.univ D Θ ∧
  (∃ τ ∈ V, eval (bound_of_combined_polynomial_families M τ) Θ ≠ 0) ∧ ∀ W, Sub M W → W ⊆ V → logDetDefect M W < logDetDefect M V → ∀ τ ∈ W, eval (bound_of_combined_polynomial_families M τ) Θ = 0
def HasPolynomialSpanGrowth (K : Subfield ℂ) (S : Set ℂ) (c r : ℕ) : Prop := ∀ n : ℕ,
  Module.Finite K ↥(Submodule.span K (insert 1 S) ^ n) ∧ Module.finrank K ↥(Submodule.span K (insert 1 S) ^ n) ≤ c * (n + 1) ^ r

def BlockDiagonalCompat : Prop := ∀ g j, (∀ τ : Fin j → CoordinateFamily g, (∀ i, τ i ∈ siegelProof g) → shiftedVertexProduct τ ∈ siegelProof (j * g) ∧
    ∀ M c, bound_of_combined_polynomial_families M (shiftedVertexProduct τ) c = ∏ i, bound_of_combined_polynomial_families M (τ i) (c ∘ Sum.map (certificateBoxes i) (certificateBoxes i))) ∧
  (∃ φ : ∀ (R : Type) [CommRing R], (Fin j → MatrixFamily g R) →ₐ[R] MatrixFamily (j * g) R, (∀ (R : Type) [CommRing R],
      Function.Injective (φ R) ∧ ∀ A, IsInfinitesimallySymplectic (φ R A) ↔ ∀ i, IsInfinitesimallySymplectic (A i)) ∧ (∀ A, toR (φ ℚ A) = φ ℝ fun i => toR (A i)) ∧
    ∀ τ : Fin j → CoordinateFamily g, (∀ i, τ i ∈ siegelProof g) → hcLe2 (shiftedVertexProduct τ) = φ ℝ fun i => hcLe2 (τ i)) ∧
  ∀ γ : Fin j → SubFamily g, ∃ γ' : SubFamily (j * g), ∀ τ : Fin j → CoordinateFamily g, (∀ i, τ i ∈ siegelProof g) →
    act2 γ'.1 (shiftedVertexProduct τ) = shiftedVertexProduct fun i => act2 (γ i).1 (τ i)
def DimensionUltraproduct : Prop := ∀ g j (𝔩 : Lie g) τ₀ (p : Fin j → CoordinateFamily g), TorsionMatrixCompatibility 𝔩 τ₀ → (∀ i, p i ∈ scheme_bound_of_auxiliary_inputs 𝔩 τ₀) →
  sd (shiftedVertexProduct p) ≤ 4 * g ^ 2 + ∑ i, Module.finrank ℂ ↥(slice 𝔩 (p i) ⊓ slice (partner (p i)) (p i))
def DuplicationModelHeightLowerBound : Prop := ∀ g j M (V : Set (CoordinateFamily g)) (p : Fin j → CoordinateFamily g) (k : ℕ), logT g M → Sub M V → (∀ i, p i ∈ V) →
  (∀ 𝔩 τ, TorsionMatrixCompatibility 𝔩 τ → V ⊆ relfinrank_bounds_of_orbit_card (diagonal_equalizer_stable g M) (scheme_bound_of_auxiliary_inputs 𝔩 τ) → k ≤ hFinMod 𝔩 τ) →
  (∀ τ : Fin j → CoordinateFamily g, (∀ i, τ i ∈ V) → shiftedVertexProduct τ ∈ pointSpecialClosure M (shiftedVertexProduct p)) → j * k ≤ sd (shiftedVertexProduct p)
def PrimeToPTorsionGeneration : Prop := ∀ g j M (W : Fin j → Set (CoordinateFamily g)) (K : Subfield ℂ), logT g M → logT (j * g) M → Countable K → IsAlgClosed K →
  (∀ i, Sub M (W i)) → ∃ p : Fin j → CoordinateFamily g, (∀ i, p i ∈ W i ∧ W i ⊆ F.compare_of_coordinate_dependence (siegelProof g) (bound_of_combined_polynomial_families M) K (p i)) ∧
    (∀ τ : Fin j → CoordinateFamily g, (∀ i, τ i ∈ W i) → shiftedVertexProduct τ ∈ F.compare_of_coordinate_dependence (siegelProof (j * g)) (bound_of_combined_polynomial_families M) K (shiftedVertexProduct p)) ∧
    ∑ i, complexDimension2 M (W i) ≤ complexDimension2 M (F.compare_of_coordinate_dependence (siegelProof (j * g)) (bound_of_combined_polynomial_families M) K (shiftedVertexProduct p))
def EquationHeightBound : Prop := ∀ g M ω R (W : Set (CoordinateFamily g)), logT g M → ContainsSpecialLinear2 R → M ^ (2 * g) ≤ R → ω ≤ R → Sub M W →
  HasBoundedThetaRelations Set.univ M (complexDimension2 M W) ω W → IsCutOutByThetaEquations Set.univ M (E 1 R) W
def KeyVanishingStatement : Prop := ∀ g j M μ δ ω R (V : Set (CoordinateFamily g)), logT g M → logT (j * g) M → ContainsSpecialLinear2 R → M ^ (2 * (j * g)) ≤ R → ω ≤ R →
  μ + 4 * g ^ 2 < j → Sub M V → OptimalCountBound rationalSet (j * g) M δ ω →
  HasBoundedThetaRelations rationalSet M (μ + j * complexDimension2 M V) δ (shiftedVertexProduct '' {τ : Fin j → CoordinateFamily g | ∀ i, τ i ∈ V}) → VanishingWitness M (E 2 R) V
def KeyFromInputs : Prop := BlockDiagonalCompat → DimensionUltraproduct → DuplicationModelHeightLowerBound → PrimeToPTorsionGeneration → EquationHeightBound → KeyVanishingStatement
def FiniteGrowthAlgebra : Prop := ∀ (K : Subfield ℂ) (S : Set ℂ) (c r e : ℕ), (∀ T : Finset ℂ, T.card ≤ r → HasPolynomialSpanGrowth K T 1 r) ∧ (HasPolynomialSpanGrowth K S c r →
  (∀ S' ⊆ S, HasPolynomialSpanGrowth K S' c r) ∧
  (∀ T : Finset ℂ, (∀ y ∈ T, ∃ P : Polynomial ℂ, P ≠ 0 ∧ P.natDegree ≤ e ∧ P.eval y = 0 ∧
      ∀ k, P.coeff k ∈ Submodule.span K (insert 1 S) ^ e) → HasPolynomialSpanGrowth K (S ∪ T) (c * ((e + 1) ^ (r + 1)) ^ T.card) r) ∧
  (∀ T : Finset ℂ, (∀ y ∈ T, y ^ 4 ∈ Submodule.span K (insert 1 S) ^ e * Submodule.span K (T : Set ℂ)) →
    HasPolynomialSpanGrowth K (S ∪ T) (c * 4 ^ T.card * (e + 1) ^ r) r) ∧
  ∀ y : Fin (r + 1) → ℂ, (∀ i, y i ∈ Submodule.span K (insert 1 S) ^ e) → ∃ P : MvPolynomial (Fin (r + 1)) K, P ≠ 0 ∧
    P.totalDegree ≤ (r + 1) * (c * ((r + 1) * e + 1) ^ r) ∧ aeval y P = 0)
def AlgebraicRelationProperty : Prop := ∀ g M M', 0 < M' → 2 ∣ M → M ∣ M' → (∀ c : LayeredIndex g M, ∃ c' : LayeredIndex g M', ∀ τ, bound_of_combined_polynomial_families M τ c = bound_of_combined_polynomial_families M' τ c') ∧
  ∀ x : LayeredIndex g M', ∃ (k : (SymplecticIndex g → Fin 2) → ℕ) (a : (SymplecticIndex g → Fin 2) → LayeredIndex g M') (b : (SymplecticIndex g → Fin 2) → LayeredIndex g M), ∀ τ ∈ siegelProof g,
    2 ^ g * bound_of_combined_polynomial_families M' τ x ^ 4 = ∑ m, seq2 M' ^ k m * (bound_of_combined_polynomial_families M' τ (a m) * bound_of_combined_polynomial_families M τ (b m) ^ 3)
def uniformGeneralTypeBound : Prop := ∀ g M M' (V : Set (CoordinateFamily g)), logT g M → logT g M' → M ∣ M' → Sub M V → ∃ V', Sub M' V' ∧
  relfinrank_bounds_of_orbit_card (diagonal_equalizer_stable g M) V' = V ∧ complexDimension2 M' V' = complexDimension2 M V ∧ logDetDefect M' V' = logDetDefect M V
def RegularityToGeneralType : Prop := AlgebraicRelationProperty → uniformGeneralTypeBound
def DuplicationFromBlock : Prop := BlockDiagonalCompat → DuplicationModelHeightLowerBound
def BlockDiagonalToUltraproduct : Prop := BlockDiagonalCompat → DimensionUltraproduct
def GenerationFromBlock : Prop := BlockDiagonalCompat → PrimeToPTorsionGeneration
def segmentProfile (g M e : ℕ) : ℕ := M ^ (2 * g) * (e + 1) ^ (M ^ (2 * g) + 2)
def ProductEquationBound : Prop := ∀ g j M M' e R (V V' : Set (CoordinateFamily g)), logT g M → logT g M' → logT (j * g) M' → M ∣ M' → ContainsSpecialLinear2 R → j ≤ R → M' ≤ R →
  M' ^ (2 * g) ≤ R → segmentProfile g M e ≤ R → Sub M V → Sub M' V' → relfinrank_bounds_of_orbit_card (diagonal_equalizer_stable g M) V' = V → HasBoundedThetaRelations Set.univ M (complexDimension2 M V) e V →
  HasBoundedThetaRelations rationalSet M' (segmentProfile g M e + j * complexDimension2 M V) (E 1 R) (shiftedVertexProduct '' {τ : Fin j → CoordinateFamily g | ∀ i, τ i ∈ V'})
def ProductBoundFromInputs : Prop := BlockDiagonalCompat → PrimeToPTorsionGeneration → FiniteGrowthAlgebra → AlgebraicRelationProperty → ProductEquationBound
def DescentVanishing : Prop := ∀ g M M' e R (V V' : Set (CoordinateFamily g)), logT g M → logT g M' → M ∣ M' → ContainsSpecialLinear2 R → M' ≤ R → M' ^ (2 * g) ≤ R → e ≤ R →
  Sub M V → Sub M' V' → relfinrank_bounds_of_orbit_card (diagonal_equalizer_stable g M) V' = V → logDetDefect M' V' = logDetDefect M V → HasBoundedThetaRelations Set.univ M (complexDimension2 M V) e V → VanishingWitness M' R V' →
  VanishingWitness M (E 1 R) V
def DescentFromInputs : Prop := FiniteGrowthAlgebra → AlgebraicRelationProperty → uniformGeneralTypeBound → DescentVanishing
def IterationCountBound : Prop := ∀ g M b (f : ℕ → ℕ), logT g M → BoundedThetaRatioEquations g M b → ContainsSpecialLinear2 b → M ^ (2 * g) ≤ b → Monotone f → (∀ x, x ≤ f x) →
  (∀ e (V : Set (CoordinateFamily g)), Sub M V → HasBoundedThetaRelations Set.univ M (complexDimension2 M V) (e : ℕ) V → VanishingWitness M (f e) V) →
  ∀ δ, OptimalCountBound Set.univ g M δ ((fun e => E 1 (f e))^[b + 2] (δ + b + 1))
def BaseCaseAndSquaring : Prop := (∀ g M δ, 0 < M → level2 g ∣ M → logT g M ∧ BoundedThetaRatioEquations g M (ackermannBound2 M) ∧ OptimalCountBound rationalSet g M δ (SampleDomain g M δ 1)) ∧
  ∀ g M (C : ℕ → ℕ), logT g M → (∀ δ, OptimalCountBound Set.univ g M δ (C δ)) → HasComponentBounds g M fun δ => C δ ^ 2
def uniformFromCore : Prop := KeyVanishingStatement → uniformGeneralTypeBound → ProductEquationBound → DescentVanishing → IterationCountBound → BaseCaseAndSquaring → AckermannComponentBoundsForm

end GrowthBounds.U
