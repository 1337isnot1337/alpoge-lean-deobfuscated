/- Reading edition
Defines tamely ramified field tower data with Frobenius and inertia automorphisms,
compatibility with local data, and the hypotheses on Galois actions and conjugator bounds
feeding the unipotent growth argument.
-/

import P.PureShimura.F.FrobeniusChartTransportStatements

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel
open Matrix IsLocalRing
open Transfer4 (WeightedLieData)
structure AdmissibleSubspaceSequence (p ε : ℕ) (K F : Type) [Field K] [Field F] where
  ι : K →+* F
  W : ValuationSubring K
  O : ValuationSubring F
  ϖ : Kˣ
  v : Fˣ
  ζ : Fˣ
  σ : K ≃+* K
  s : F ≃+* F
  τ : F ≃+* F
  int : ∀ a, ι a ∈ O ↔ a ∈ W
  basics2 : FiniteGrowthAlgebra.IsDVRWithUniformizer W ϖ ∧ FiniteGrowthAlgebra.IsDVRWithUniformizer O v ∧ ϖ.1 = p ∧ v.1 ^ ε = p ∧ p.Prime ∧ 0 < ε
  torsion_bound_of_projection_inputs : IsAdicComplete (maximalIdeal W) W ∧ IsAdicComplete (maximalIdeal O) O ∧ IsAlgClosed (ResidueField W) ∧
    IsAlgClosed (ResidueField O)
  is_galois_of_algebraic_alg_closed : (∀ a, s (ι a) = ι (σ a)) ∧ s v = v ∧ τ v = ζ * v ∧ τ ζ = ζ ∧ τ ^ ε = 1 ∧ ζ ^ ε = 1 ∧ (∀ x, τ x = x ↔ ∃ a, ι a = x) ∧
    ∀ i : ℕ, (ζ.1 ^ i - 1) / v ∈ O → ε ∣ i
  iso : ∀ x, (s x ∈ O ↔ x ∈ O) ∧ (τ x ∈ O ↔ x ∈ O) ∧ (x ∈ O → (s x - x ^ p) / v ∈ O ∧ (τ x - x) / v ∈ O ∧
    ∃ P : Polynomial W, P.eval₂ (ι.comp W.subtype) v = x)
variable {p : ℕ} (e : Loc p)
def Loc.EquivariantBasisChanges (τ : ℂ ≃+* ℂ) : Prop := ∀ a, e.v.ν (τ a) = e.v.ν a
structure Loc.Has2 {ε : ℕ} {F : Subfield ℂ} (T : AdmissibleSubspaceSequence p ε e.K F) : Prop where
  base : (∀ a, (T.ι a : ℂ) = a) ∧ T.W = e.W ∧ T.ϖ = e.ϖ ∧ T.σ = e.σ ∧ ∀ x : F, x ∈ T.O ↔ e.v.ν x ≤ 1
  ext : ∀ g ∈ ({T.s, T.τ} : Set (F ≃+* F)), ∃ τ, e.EquivariantBasisChanges τ ∧ ∀ x : F, (g x : ℂ) = τ x
  root : ∀ d, d ∣ ε → ∀ (Γ : Subgroup (ℂ ≃+* ℂ)) (Q : Type) [Group Q] (φ : Γ →* Q), (∀ τ, τ ∈ Γ ↔ e.EquivariantBasisChanges τ ∧ ∀ a ∈ e.K, τ a = a) →
    Nat.card Q ∣ d → ∀ x, IsAlgebraic e.K x → (∀ τ, φ τ = 1 → τ.1 x = x) → x ∈ F ∧
      (x ≠ 0 → ∃ r : ℤ, e.v.ν x = e.v.ν (T.v.1 : F) ^ ((ε / d : ℕ) * r))
def GaloisActionOnDomainPoints : Prop := ∀ p (e : Loc p) (F : IntermediateField e.K ℂ) (x y : ℂ), Algebra.IsAlgebraic e.K F → IsAlgebraic F x →
  Polynomial.aeval y (minpoly F x) = 0 → ∃ τ, e.EquivariantBasisChanges τ ∧ (∀ a ∈ F, τ a = a) ∧ τ x = y
def AdmissibleTowerExists : Prop := ∀ p (e : Loc p) ε, 0 < ε → ε < p → ∃ (F : Subfield ℂ) (T : AdmissibleSubspaceSequence p ε e.K F), e.Has2 T
def TowerExistenceReduction : Prop := boundedFiberWitnesses → GaloisActionOnDomainPoints → AdmissibleTowerExists
def FieldEnlargementBound : Prop := FiniteGrowthAlgebra.everyAtom fun H c Λ => ∀ (K F : Type) [Field K] [Field F] (ι : K →+* F), FiniteGrowthAlgebra.withinBounds c (⊤ : Subring K) →
  ∀ g : SquareMatrix _ K, g.map ι ∈ FiniteGrowthAlgebra.G H Λ ⊤ → g ∈ FiniteGrowthAlgebra.G H Λ ⊤
def GaloisEquivThetaRatios : Prop := ∀ s : TaggedSlotIndex, ∃ ε c, 0 < ε ∧ ∀ p (e : Loc p), e.toTaggedSlotIndex = s → c < p → ∀ (F : Subfield ℂ) (T : AdmissibleSubspaceSequence p ε e.K F), e.Has2 T →
  ∀ Λ ϱ (B : ℕ), e.DiagonalTorsion Λ ϱ → (∀ i j, e.v.ν (ϱ i j) ≤ p ^ B) → ∃ t ∈ FiniteGrowthAlgebra.T e.H ⊤, ∃ rhoInv ∈ FiniteGrowthAlgebra.G e.H Λ (⊤ : Subring F),
    rhoInv.map F.subtype = ϱ * t ∧ (∀ i j, (p : F) ^ (c * B) * rhoInv i j ∈ T.O) ∧
      ∀ g ∈ ({T.s, T.τ} : Set (F ≃+* F)), rhoInv⁻¹ * rhoInv.map g ∈ FiniteGrowthAlgebra.N e.H Λ T.O.toSubring
def GaloisThetaImplication : Prop := FieldEnlargementBound → GaloisEquivThetaRatios
def DuplicationModelHeightLowerBound : Prop := FiniteGrowthAlgebra.everyAtom fun H c Λ => ∀ μ, (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → ∀ (F : Type) [Field F] (O : ValuationSubring F) (v : Fˣ),
  FiniteGrowthAlgebra.IsDVRWithUniformizer O v → FiniteGrowthAlgebra.withinBounds c O.toSubring → ∀ k ∈ FiniteGrowthAlgebra.G H Λ O.toSubring, (∀ i j, H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ → k i j / v ∈ O) →
    ∃ Z : Vec2 _ F, ActiveKeysBounded H μ Λ Z ∧ (∀ i, Z i / v ∈ O) ∧ isWeightTriangular H μ (k * ex H Z)
def hMulBound6 {n : ℕ} {F : Type} [Field F] (O : ValuationSubring F) (v : Fˣ) (k : SquareMatrix n F) : Prop := ∀ i j, (k - 1) i j / v ∈ O
def uniformLevelBound : Prop := FiniteGrowthAlgebra.everyAtom fun {n _} H c Λ => ∀ p ε (K F : Type) [Field K] [Field F] (T : AdmissibleSubspaceSequence p ε K F) μ b ϱ, c + 2 * ε < p →
  (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → PadicFrobeniusLift.InDoubleCoset H Λ T.W.toSubring T.ϖ μ b → b.map T.σ = b → ϱ ∈ FiniteGrowthAlgebra.G H Λ ⊤ →
  ϱ⁻¹ * b.map T.ι * ϱ ∈ FiniteGrowthAlgebra.T H ⊤ → (∀ g ∈ ({T.s, T.τ} : Set (F ≃+* F)), ϱ⁻¹ * ϱ.map g ∈ FiniteGrowthAlgebra.N H Λ T.O.toSubring) →
  ∃ h ∈ FiniteGrowthAlgebra.G H Λ (⊤ : Subring K), (∃ k ∈ FiniteGrowthAlgebra.G H Λ T.W.toSubring, h⁻¹ * b * h.map T.σ = k * H.scale2 μ T.ϖ) ∧
    (∀ i j, (p : F) * (ϱ⁻¹ * h.map T.ι) i j ∈ T.O) ∧
    (∀ j ∈ FiniteGrowthAlgebra.G H Λ (⊤ : Subring K), hMulBound6 T.O T.v (ϱ⁻¹ * j.map T.ι * ϱ) → h⁻¹ * j * h ∈ FiniteGrowthAlgebra.G H Λ T.W.toSubring) ∧
    h⁻¹ * h.map (T.σ ^ (n.factorial * ε.factorial * (p ^ (n.factorial * ε.factorial) - 1)) : K ≃+* K) ∈ FiniteGrowthAlgebra.G H Λ T.W.toSubring ∧
    ∃ w ∈ FiniteGrowthAlgebra.N H Λ (⊤ : Subring F), ∃ k ∈ FiniteGrowthAlgebra.G H Λ T.O.toSubring, hMulBound6 T.O T.v k ∧ isWeightTriangular H μ ((ϱ * w)⁻¹ * h.map T.ι * k)
def levelBoundFromInputs : Prop := FiniteGrowthAlgebra.FrobeniusTwistedSurjectivity → FiniteGrowthAlgebra.KummerInertiaRootGeneration → uniformLevelBound
def UnipotentGrowthReduction : Prop := AdmissibleTowerExists → FieldEnlargementBound → GaloisEquivThetaRatios → DuplicationModelHeightLowerBound → uniformLevelBound → unipotentGrowth

end PureShimura2.LatticeModel
