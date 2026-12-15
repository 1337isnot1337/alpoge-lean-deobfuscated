/- Reading edition
Defines admissible root parameters, Galois-compatible permutation structures at small
prime levels, and valuation, inertia and tower hypotheses, then states assemblies yielding
uniform coordinate bounds for every scheme.
-/

import P.PureShimura.F.FiniteSiegelCellCover
import P.PureShimura.C.CoreStatementsAndTheirImplications
import P.Siegel.R.RamificationHeightStatements
import P.PureShimura.V.ValuationsOverPrimesAndGaloisAction

set_option autoImplicit false
noncomputable section
namespace PureShimura2.H
open Matrix Complex MvPolynomial PureShimura2.Datum2 Filter Topology Metric
open Siegel2.FrobeniusProjectiveFiltration (integralHull integralClosureSubring baseKernel val intPolyEval diagonalEqualizer HasPermutationExpansion IC IsBoundedMonic)
open Siegel2.F (embed2)
open PureShimura2.FunctionalTranscendence (ThetaCoordinateChange)
open PureShimura2.N (thetaChar Support2)
open scoped IntermediateField

abbrev gatherAt {n : ℕ} (l : ℕ) (A : SquareMatrix n ℤ) : SquareMatrix n (ZMod l) := A.map Int.cast
variable {D : Datum2} (C : D.ThetaFamilyData)
def zFamily (ζ : ℂ) : Prop := IsIntegral ℤ ζ ∧ C.ζ 3 ∈ ℚ⟮ζ⟯
structure BoxOutputIndex (ζ : ℂ) (m l Y : ℕ) where
  k : ℕ
  j : ℕ
  G : Subgroup (Equiv.Perm (Fin k))
  red : G →* SquareMatrix D.n (ZMod l)
  ι : D.level2 3 →* G
  b : Vec2 D.n ℝ → Fin m × Fin k → ℂ
  card : k ≤ Y ∧ Nat.card G ≤ Y
  holomorphic : ∀ a, (fun x => b x a) ∈ D.polynomialGrowthFunctions
  level2 : ∀ γ, red (ι γ) = gatherAt l γ.1.1
  sigma_equivariant : ∀ γ, ∀ x ∈ D.X, ∀ a ω i,
    b (act2 γ.1 x) (a, (ι γ).1 ω) * C.θ 3 x i ^ j = b x (a, ω) * C.θ 3 (act2 γ.1 x) i ^ j
  is_galois_of_algebraic_alg_closed : ∀ σ x x' u, σ ζ = ζ → C.GaloisCompatibleData σ x x' u → ∃ g : G, red g = gatherAt l (u l) ∧ ∀ i a ω,
    σ (b x (a, ω) / C.θ 3 x i ^ j) = b x' (a, g.1 ω) / C.θ 3 x' i ^ j
  small : ∀ i, ∃ p, IsBoundedMonic p Y ∧ ∀ x ∈ D.X, C.θ 3 x i ≠ 0 → ∀ a,
    p.eval₂ (intPolyEval (embed2 (C.θ 3) i x)) (b x a / C.θ 3 x i ^ j) = 0
  sep : ∀ x ∈ D.X, ∀ ω ω', (∀ a, b x (a, ω) = b x (a, ω')) → ω = ω'
variable {C}
def BoxOutputIndex.U {ζ m l Y} (Λ : BoxOutputIndex C ζ m l Y) (c₀ : Fin (C.r 3)) (x : Vec2 D.n ℝ) (a : Fin m × Fin Λ.k) : ℂ := Λ.b x a / C.θ 3 x c₀ ^ Λ.j
def BoxOutputIndex.slotDegree {ζ m l Y} (Λ : BoxOutputIndex C ζ m l Y) {F : Type} (g : Λ.G) (U : Fin m × Fin Λ.k → F) (a : Fin m × Fin Λ.k) : F := U (a.1, g.1 a.2)
variable (C)
def HasSmallPrimeLevelStructure (ζ : ℂ) (m : ℕ) : Prop := ∃ c : ℕ, ∀ Z N : ℕ, 2 ≤ Z → 0 < N → N ≤ 2 ^ Z →
  ∃ l : ℕ, l.Prime ∧ Z < l ∧ l ≤ Z ^ c ∧ ¬ l ∣ N ∧ Nonempty (BoxOutputIndex C ζ m l (Z ^ c))
def uniformCoordinateSystemBound (S : Scheme2) : Prop := ∀ D : Datum2, ∃ ζ m, zFamily (S.C D) ζ ∧ HasSmallPrimeLevelStructure (S.C D) ζ m

def BilinearAlgebraicityCriterion : Prop := ∀ (P ι κ : Type) [Fintype ι] [Fintype κ] (e : ι → P → ℂ) (f : κ → P → ℂ) (r : ι → ℂ) (s : κ → ℂ),
  (∀ p, (∀ i, IsAlgebraic ℚ (e i p)) ∧ (∀ i, IsAlgebraic ℚ (f i p)) ∧ (∑ i, r i * e i p) * (∑ i, s i * f i p) ≠ 0 ∧
    IsAlgebraic ℚ ((∑ i, r i * e i p) * ∑ i, s i * f i p)) →
  (∀ (a : ι → ℂ) (b : κ → ℂ), (∀ i, IsAlgebraic ℚ (a i)) → (∀ i, IsAlgebraic ℚ (b i)) →
    (∀ p, (∑ i, a i * e i p) * ∑ i, b i * f i p = 0) → a = 0 ∨ b = 0) → ∀ i j, IsAlgebraic ℚ (r i * s j)
def EigenDecomposition : Prop := ∀ (n : ℕ) (κ : Type) [Fintype κ] (φ : κ → MvPowerSeries (Fin n) ℂ),
  (∀ i, IsAlgebraic (MvPolynomial (Fin n) ℂ) (φ i)) → ∃ c : ℕ, ∀ P : MvPolynomial κ ℂ,
    ((c * P.totalDegree : ℕ) : ℕ∞) < (aeval φ P).order → aeval φ P = 0
def segmentProfile (D : Datum2) (y : Vec2 D.n ℝ) (a : ℂ) : SquareMatrix D.n ℂ := a • D.bracket2 y + a⁻¹ • D.pm y + (1 - D.bracket2 y - D.pm y)
def ConditionalRationalTorsionBound : Prop := ∀ (D : Datum2) y, D.IsSpecialPoint y → ∃ (K : ComplexSubfield) (s : List (ℂ ≃+* ℂ)), FiniteDimensional ℚ K ∧ IsGalois ℚ K ∧
  (∀ i j, D.bracket2 y i j ∈ K ∧ D.pm y i j ∈ K) ∧ (∀ τ : K ≃ₐ[ℚ] K, ∃! i : Fin s.length, ∀ a : K, s.get i a = τ a) ∧
  (∀ (σ : ℂ ≃+* ℂ) a b, Commute ((segmentProfile D y a).map σ) (segmentProfile D y b)) ∧
  ∀ a ∈ K, a ≠ 0 → ∃ g, D.EquivariantBasisChanges D g ∧ modularAction D g y = y ∧ g.map Rat.cast = (s.map fun σ : ℂ ≃+* ℂ => (segmentProfile D y a).map σ).prod
def uniformLevelBound : Prop := ∀ (D : Datum2), ∀ y ∈ D.X, (∀ i j, IsAlgebraic ℚ (D.bracket2 y i j)) → ∃ (N₀ : ℕ) (Δ : Finset (D.level2 3)), 0 < N₀ ∧
  ∀ (O : ValuationSubring ℂ) (w : SquareMatrix D.n ℤ), O.valuation (N₀ : ℂ) = 1 → O.valuation (w.det : ℂ) = 1 →
    (∀ a i j, O.valuation ((w * ad D.L ℤ a - ad D.L ℤ (w *ᵥ a) * w) i j : ℂ) < 1) →
    (∀ a, (∀ x ∈ D.X, ad D.L ℝ x *ᵥ countable_algebraicClosure_rat (matrixCentralizer a) = 0) → ∀ i, O.valuation ((w *ᵥ a - a) i : ℂ) < 1) →
    (∀ δ ∈ Δ, ∀ (σ : ℂ ≃+* ℂ) i j, O.valuation (((1 - (D.bracket2 (act2 δ.1 y)).map σ) * w.map (Int.cast : ℤ → ℂ) *
      (D.bracket2 (act2 δ.1 y)).map σ : SquareMatrix D.n ℂ) i j) < 1) → ∀ i j, O.valuation ((w - 1) i j : ℂ) < 1
def levelBoundFromInputs : Prop := Lie.Comparison2 → Lie.PeriodDomainCompatibility → N.BoundedFrobeniusPrime → N.domainAutomorphismProperties → OrbitDensityOnSubvarieties → uniformLevelBound
def GaloisThetaRatiosAssembly : Prop := FunctionalTranscendence.PeriodCoordinateTopology → FunctionalTranscendence.DefiningMatrixHeightBound → FunctionalTranscendence.BoundedWronskianPowerExpansion → F.PointMorphisms → GaloisTransportOfHomomorphisms → LevelThreeSpecialSetSpec → BilinearAlgebraicityCriterion → GaloisEquivThetaRatios
def UniformCoordinateBoundAssembly : Prop := F.CanonicalHeights2 → F.SpecialPointCountabilityAndDensity → F.PointMorphisms → FunctionalTranscendence.PeriodCoordinateTopology → FunctionalTranscendence.DefiningMatrixHeightBound → FunctionalTranscendence.BoundedWronskianPowerExpansion → EntrywiseAnalyticAt.automorphicFormsClosure → EntrywiseAnalyticAt.ProjectiveThetaImageInvariance → GaloisTransportOfLieDomains → GaloisTransportOfHomomorphisms → GaloisEquivThetaRatios → LargePrimeDividesPolyValue → ConditionalRationalTorsionBound → uniformLevelBound → EigenDecomposition →
  N.GaloisAnnihilatorHeightBound → N.cuspFactorCountingBound → ∀ S, uniformCoordinateSystemBound S

def PolynomialGrowthBound2 : Prop := ∀ n : ℕ, ∃ c : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (T : Fin n → L) (κ : Type) [Fintype κ]
  (x : κ → L) (Y : ℕ), IsTranscendenceBasis ℚ T → 2 ≤ Y → Fintype.card κ ≤ Y → (∀ i, diagonalEqualizer T (x i) Y (2 ^ Y)) →
  Module.finrank (baseKernel T) (IntermediateField.adjoin (baseKernel T) (Set.range x)) ≤ Y → (∀ φ : integralClosureSubring T →+* ℂ, ∃ i, val φ (x i) ≠ 0) →
  ∃ N : ℕ, 0 < N ∧ N ≤ 2 ^ Y ^ c ∧ ∀ 𝔪 : Ideal (integralHull T), 𝔪.IsPrime → (∀ i h, ⟨x i, h⟩ ∈ 𝔪) → (N : integralHull T) ∈ 𝔪
def ExtendAutomorphismMatchingValuation : Prop := ∀ (σ L F : Type) [Fintype σ] [Field L] [CharZero L] [IsAlgClosed L] [Field F] (T : σ → L)
  (E : IntermediateField (baseKernel T) L) (φ ψ : integralHull T →+* F), IsTranscendenceBasis ℚ T → (∀ a : integralHull T, (a : L) ∈ E → φ a = ψ a) →
    ∃ ρ : L ≃ₐ[baseKernel T] L, (∀ a ∈ E, ρ a = a) ∧ ∀ a ∈ integralHull T, val φ (ρ a) = val ψ a
def IsFixedByInertia {σ L : Type} [Field L] [CharZero L] (T : σ → L) (V : ValuationSubring L) (a : L) : Prop :=
  ∀ O, thetaChar (intPolyEval T) V O → a ∈ O ∧ ∀ g : L ≃ₐ[baseKernel T] L, Support2 (intPolyEval T) O g → g a = a
def DifferenceCoefficientValuationBound : Prop := PureShimura2.N.everyAtom fun σ L _ _ _ T => ∀ (V : ValuationSubring L) (g : L ≃ₐ[baseKernel T] L) η (Q : Polynomial (MvPolynomial σ ℤ))
  (ν : σ →₀ ℕ), (∀ i, T i ∈ V) → Support2 (intPolyEval T) V g → IsFixedByInertia T V η → Q.eval₂ (intPolyEval T) (g η - η) = 0 → ν.degree = (Q.coeff 0).totalDegree →
    V.valuation (((∏ i, (ν i).factorial : ℕ) * (Q.coeff 0).coeff ν : ℤ) : L) < 1
def InertiaFixedValuationPower : Prop := PureShimura2.N.everyAtom fun _ L _ _ _ T => ∀ i₀ (V : ValuationSubring L) (φ : L) (A : ℕ), (∀ i, T i ∈ V) → φ ≠ 0 →
  V.valuation (A.factorial : L) = 1 → IsFixedByInertia T V φ → (∀ O, thetaChar (intPolyEval T) V O → T i₀ ^ A / φ ∈ O) →
    ∃ a ≤ A, ∀ O, thetaChar (intPolyEval T) V O → O.valuation φ = O.valuation (T i₀) ^ a
def IsAdaptedTower {n : ℕ} {K : Type} [Field K] [CharZero K] (Ψ : Finset K) (N e : ℕ) (a : K → ℕ) (t : Fin n → K) : Prop :=
  AlgebraicIndependent ℚ t ∧ (∀ i, t i ∈ Ψ) ∧ (∀ ψ ∈ Ψ, N * ψ ∈ integralHull t) ∧
  ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (j : K →+* L),
    (∀ ι : L ≃+* L, (∀ i, ι (j (t i)) = j (t i)) → (∀ ψ ∈ Ψ, (ι ^ e) (j ψ) = j ψ) ∧ ((∀ ψ ∈ Ψ, ι (j ψ) = j ψ) ∨
      ∃ ψ ∈ Ψ, ∃ ψ' ∈ Ψ, ∃ b ∈ integralHull t, (ι (j ψ) - j ψ) * j b = N * j ψ')) ∧
    ∀ (σ : Type) [Fintype σ] (T : σ → L) (i₀ : σ) (f : Fin n ↪ σ) (W : ValuationSubring ℂ) (q : integralHull T →+* ℂ)
      (V : ValuationSubring L) (A E : ℕ), IsTranscendenceBasis ℚ T → 0 < E →
      (∀ i, f i ≠ i₀ ∧ j (t i) = T i₀ ^ (e * E * a (t i)) * T (f i)) →
      (∀ b, q b ∈ W ∧ b.1 ∈ V ∧ (V.valuation b < 1 ↔ W.valuation (q b) < 1)) →
      val q (T i₀) ≠ 0 → W.valuation (val q (T i₀)) < 1 → W.valuation ((N * (e * E * A).factorial : ℕ) : ℂ) = 1 →
      (∀ ψ ∈ Ψ, a ψ ≤ A ∧ W.valuation (val q (N * j ψ)) = W.valuation (val q (T i₀)) ^ (e * E * a ψ)) →
      ∀ O, thetaChar (intPolyEval T) V O → ∀ ψ ∈ Ψ, O.valuation (j ψ) = O.valuation (T i₀) ^ (e * E * a ψ)
def TowerCompletionExists : Prop := ∀ (n : ℕ) (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : Fin n → K) (Φ : Finset K),
  AlgebraicIndependent ℚ x → (∀ φ ∈ Φ, φ ≠ 0 ∧ φ ∈ integralHull x) → ∃ (Ψ : Finset K) (N e : ℕ), Φ ⊆ Ψ ∧ 0 < N ∧ 0 < e ∧
    (∀ ψ ∈ Ψ, ψ ≠ 0 ∧ ψ ∈ integralHull x) ∧ ∀ a, ∃ t : Fin n → K, IsAdaptedTower Ψ N e a t
def TowerCompletionAssembly : Prop := N.InertiaAutomorphismRoot → InertiaFixedValuationPower → Siegel2.FrobeniusProjectiveFiltration.ShearToMonicLeadingTerm → TowerCompletionExists
def KummerInertiaRootGeneration : Prop := ∀ (k : ComplexSubfield) [NumberField k] (O : ValuationSubring ℂ) (z π t : ℂ) (l E j : ℕ), l.Prime → 0 < E → z ∈ k → π ∈ k →
  π ≠ 0 → O.valuation π < 1 → (∀ x ∈ k, O.valuation x < 1 → O.valuation x ≤ O.valuation π) → O.valuation z = O.valuation π ^ j →
  ¬ l ∣ j → O.valuation (E : ℂ) = 1 → t ^ E = z → ∃ σ, Siegel2.uniformHeightOrSubspace.IsInertiaOnAlgebraic O σ ∧ (∀ x ∈ k, σ x = x) ∧
    ∀ (ε : ℂ) (i : ℕ), ε ^ E = 1 → ε ^ l ^ i = 1 → ∃ r : ℕ, ε = (σ t / t) ^ r
def PrimeAvoidanceFiniteness : Prop := ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (h : Ideal R → R), (∀ P : Ideal R, P.IsPrime → h P ∉ P) →
  ∃ s : Finset (Ideal R), (∀ P ∈ s, P.IsPrime) ∧ ∀ Q : Ideal R, Q.IsPrime → ∃ P ∈ s, P ≤ Q ∧ h P ∉ Q
def ForAllLevels (P : ∀ (D : Datum2) (_ : D.ThetaFamilyData), ℂ → Prop) : Prop := ∀ (D : Datum2) (C : D.ThetaFamilyData) ζ, zFamily C ζ → P D C ζ
def IsAdapted {F : Type} [CommRing F] (u : Fin (C.r 3) → F) : Prop := ∃ T ∈ C.𝒯 3, ∏ c ∈ T, u c ≠ 0
def ThetaEquations : Prop := ForAllLevels fun D C ζ => ∀ c₀, ∃ 𝓔 : Finset (MvPolynomial (Option (Fin (C.r 3))) ℤ), ∀ u, IsAdapted C u →
  ((∀ f ∈ 𝓔, aeval (fun o : Option _ => o.elim ζ u) f = 0) ↔ ∃ x ∈ D.X, C.θ 3 x c₀ ≠ 0 ∧ embed2 (C.θ 3) c₀ x = u)
def SlotPermutationRigidity : Prop := ForAllLevels fun D C ζ => ∀ m l Y (Λ : BoxOutputIndex C ζ m l Y) c₀, ∀ x ∈ D.X, ∀ x' ∈ D.X, ∀ U', C.θ 3 x c₀ ≠ 0 → C.θ 3 x' c₀ ≠ 0 →
  (∀ f : MvPolynomial (Option (Fin (C.r 3)) ⊕ Fin m × Fin Λ.k) ℤ,
    aeval (Sum.elim (fun o : Option _ => o.elim ζ (embed2 (C.θ 3) c₀ x)) (Λ.U c₀ x)) f = 0 →
    aeval (Sum.elim (fun o : Option _ => o.elim ζ (embed2 (C.θ 3) c₀ x')) U') f = 0) → ∃ g, U' = Λ.slotDegree g (Λ.U c₀ x')
def explicitStabilizerConstants : Prop := ForAllLevels fun D C ζ => ∀ m, ∃ c : ℕ, ∀ l Y (Λ : BoxOutputIndex C ζ m l Y), 2 ≤ Y → ∃ N : ℕ, 0 < N ∧ N ≤ 2 ^ Y ^ c ∧
  ∀ x ∈ D.X, ∀ c₀ (O : ValuationSubring ℂ), C.θ 3 x c₀ ≠ 0 → O.valuation (N : ℂ) = 1 → (∀ c, embed2 (C.θ 3) c₀ x c ∈ O) →
    (∃ T ∈ C.𝒯 3, O.valuation (∏ c ∈ T, embed2 (C.θ 3) c₀ x c) = 1) →
    ∀ ω ω', (∀ a, O.valuation (Λ.U c₀ x (a, ω) - Λ.U c₀ x (a, ω')) < 1) → ω = ω'
def residueSeparationFromInputs : Prop := ThetaEquations → SlotPermutationRigidity → PolynomialGrowthBound2 → explicitStabilizerConstants
end PureShimura2.H
