/- Reading edition
Defines criteria relating good reduction of marked curves to valuation rings, integral
closures, formally unramified quotients, Laurent expansions and discriminants in genus
zero.
-/

import P.Curves.C.CurveArithmeticDependencyAssembly
import P.Curves.P.PointedDivisorPairs

noncomputable section
namespace ArithmeticCore.SmoothCurveData
open MilnorWood2 CategoryTheory AlgebraicGeometry Module IntermediateField NumberField Polynomial IsLocalRing
open ArithmeticCore.MilnorWood2.Field (IsRegularAwayFromCenter forAllLocalDerivations)
open scoped LaurentSeries

section
variable {R K : Type} [CommRing R] [Field K] [Algebra R K]

def HasFiniteUnramifiedQuotient (B : Subalgebra R K) (T : Set (ValuationSubring K)) : Prop := ∃ J : Ideal B,
  (∀ f, f ∈ J ↔ ∀ P ∈ T, P.valuation f.1 < 1) ∧ Module.Finite R (B ⧸ J) ∧ Algebra.FormallyUnramified R (B ⧸ J)

def ShiftChainCondition (𝒜 : Set (Subalgebra R K × K)) (T : Set (ValuationSubring K)) : Prop := ∀ c ∈ 𝒜, ∃ J : Ideal c.1,
  (∀ f ∈ J, ∀ P ∈ T, (c.1 : Set K) ⊆ P → P.valuation f.1 < 1) ∧ Algebra.FormallyUnramified R (c.1 ⧸ J)

variable (R) in
def LiesOverClosedPoint [IsLocalRing R] (W : ValuationSubring K) : Prop :=
  Over R W ∧ ∀ a ∈ maximalIdeal R, W.valuation (algebraMap R K a) < 1

end

section
variable {k K : Type} [Field k] [Field K] [Algebra k K]

def GoodReductionWitness (g : ℕ) (w : AbsoluteValue k ℝ) {V : ValuationSubring K} (φ : V) : Prop := ∃ (κ L : Type) (_ : Field κ)
  (_ : Field L) (_ : Algebra κ L) (ρ : V →+* L), (∀ a, algebraMap k K a ∈ V ↔ w a ≤ 1) ∧ Function.Surjective ρ ∧
    ρ '' {f | f.1 ∈ (algebraMap k K).range} = (algebraMap κ L).range ∧ HasRiemannRochGenus κ L g ∧
    ρ φ ∉ (algebraMap κ L).range ∧ finrank κ⟮ρ φ⟯ L = finrank k⟮φ.1⟯ K

def IsReduciblePoleParameter (g : ℕ) (w : AbsoluteValue k ℝ) (j : K →ₐ[k] k⸨X⸩) {V : ValuationSubring K} (φ : V) : Prop :=
  GoodReductionWitness g w φ ∧ IsRegularAwayFromCenter j φ.1 ∧ (j φ.1).order < 0

def HasMarkedParameterReduction (g : ℕ) (w : AbsoluteValue k ℝ) (O : ValuationSubring k) (j : K →ₐ[k] k⸨X⸩)
    (T : Set (ValuationSubring K)) : Prop := ∃ (V : ValuationSubring K) (φ : V), IsReduciblePoleParameter g w j φ ∧ HasFiniteUnramifiedQuotient (integralClosureAdjoin O φ.1) T

end

def valuationRingsAt {X : Scheme.{0}} [IsIntegral X] (T : Set X) : Set (ValuationSubring X.functionField) :=
  {W | ∃ y ∈ T, W.toSubring = localRing2 y}

def ForFinitePlaceExpansions (P : ∀ {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] (_ : ℕ) (_ : FinitePlace F)
    (_ : ValuationSubring F) (_ : K →ₐ[F] F⸨X⸩), Prop) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K]
  [Algebra F K] (g : ℕ) (w : FinitePlace F) (O : ValuationSubring F) (j : K →ₐ[F] F⸨X⸩), (∀ a, a ∈ O ↔ w a ≤ 1) →
    HasRiemannRochGenus F K g → (∃ t, (j t).order = 1) → P g w O j

structure MarkedAffineModel {M : ImportedModel} (Γ : RelativeHeightBounds M) (P₀ : ValuationSubring M.K) (T : Set (ValuationSubring M.K))
    (B : Subalgebra M.O M.K) : Prop where
  finite : T.Finite
  off : P₀ ∉ T
  place : ∀ P ∈ insert P₀ T, Over M.F P ∧ P ≠ ⊤
  components2 : ShiftChainCondition M.toImportedCharts (insert P₀ T)
  mem : ∀ f, f ∈ B ↔ f ∈ Γ.V ∧ ∀ P ≠ P₀, Over M.F P → f ∈ P
  generic2 : IsAffineDedekindModel (Algebra.adjoin M.F (B : Set M.K))
  fibre : ∃ B' : Subalgebra M.residueField4 Γ.L, (B' : Set Γ.L) = Γ.ρ '' {f | f.1 ∈ B} ∧ IsAffineDedekindModel B'

def PoleOrderDegreeAndClosure : Prop := forAllLocalDerivations fun {k K} _ _ _ _ j => ∀ (y : K) (n : ℕ), IsRegularAwayFromCenter j y → (j y).order = -(n : ℤ) →
  0 < n → Transcendental k y ∧ finrank k⟮y⟯ K = n ∧ ∀ f, f ∈ integralClosureAdjoin k y ↔ IsRegularAwayFromCenter j f

def GenusZeroGeneratorCriterion : Prop := ∀ (k K : Type) [Field k] [PerfectField k] [Field K] [Algebra k K],
  (∀ u : K, Transcendental k u → k⟮u⟯ = ⊤ → HasRiemannRochGenus k K 0 ∧ integralClosureAdjoin k u = Algebra.adjoin k {u}) ∧
    ∀ j : K →ₐ[k] k⸨X⸩, HasRiemannRochGenus k K 0 → (∃ t, (j t).order = 1) → (∃ u : K, k⟮u⟯ = ⊤ ∧ (j u).order < 0) ∧
      ∀ u : K, k⟮u⟯ = ⊤ → (j u).order < 0 → IsRegularAwayFromCenter j u ∧ (j u).order = -1

def NormalizedLaurentExpansion : Prop := ForFinitePlaceExpansions fun {F K} _ _ _ _ g w _ j => ∀ (V : ValuationSubring K) (φ : V), GoodReductionWitness g w.1 φ →
  ∃ (μ : Fˣ) (Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩), Genus2.IsLeadingScaledAuto μ Φ ∧
    (∀ f, IsRegularAwayFromCenter j f → (f ∈ V ↔ ∀ n, w ((Φ (j f)).coeff n) ≤ 1)) ∧ ∀ n : ℕ, 2 * g ≤ n → ∃ f : V, IsRegularAwayFromCenter j f.1 ∧
      (Φ (j f.1)).order = -(n : ℤ) ∧ (Φ (j f.1)).leadingCoeff = 1 ∧ (0 < n → IsReduciblePoleParameter g w.1 j f)

def SmoothFiniteParameterClosures : Prop := ForFinitePlaceExpansions fun {_ K} _ _ _ _ g w O _ => ∀ (V : ValuationSubring K) (φ : V), GoodReductionWitness g w.1 φ →
  ∀ ψ ∈ ({φ.1, φ.1⁻¹} : Set K), Algebra.Smooth O (integralClosureAdjoin O ψ) ∧
    Module.Finite (Algebra.adjoin O {ψ}) (integralClosure (Algebra.adjoin O {ψ}) K)

def PoleParameterClosureProperties : Prop := ForFinitePlaceExpansions fun {F K} _ _ _ _ g w O j => ∀ (V : ValuationSubring K) (φ : V), IsReduciblePoleParameter g w.1 j φ →
  (∀ f, f ∈ integralClosureAdjoin O φ.1 ↔ IsRegularAwayFromCenter j f ∧ f ∈ V) ∧ Algebra.adjoin F (integralClosureAdjoin O φ.1 : Set K) = integralClosureAdjoin F φ.1 ∧
    (∀ f ∈ integralClosureAdjoin F φ.1, ∃ a : O, a ≠ 0 ∧ a • f ∈ integralClosureAdjoin O φ.1) ∧
      ∃ s : integralClosureAdjoin O φ.1⁻¹ →ₐ[O] O, ∀ b, 0 ≤ (j b.1).order ∧ (s b : F) = (j b.1).coeff 0

def ReductionOfParameterClosure : Prop := ForFinitePlaceExpansions fun {F K} _ _ _ _ g w O _ => ∀ (V : ValuationSubring K) (φ : V) (κ L : Type)
  [Field κ] [Field L] [Algebra κ L] (ρ : V →+* L), GoodReductionWitness g w.1 φ → Function.Surjective ρ →
  ρ '' {f | f.1 ∈ (algebraMap F K).range} = (algebraMap κ L).range →
    Transcendental κ (ρ φ) ∧ ρ '' {f | f.1 ∈ integralClosureAdjoin O φ.1} = integralClosureAdjoin κ (ρ φ)

def DominatedGermExistence : Prop := ∀ (M : ImportedModel) (Γ : RelativeHeightBounds M) (W : ValuationSubring M.K), LiesOverClosedPoint M.O W →
  ∃ Q A, IsComponentGerm Γ Q A ∧ InvClosedOnUnits W (A : Set M.K)

def MarkedGermUniquenessAndLifting : Prop := ∀ (M : ImportedModel) (Γ : RelativeHeightBounds M) Q A (T : Set (ValuationSubring M.K)), IsComponentGerm Γ Q A →
  ShiftChainCondition M.toImportedCharts T → (∀ P ∈ T, Over M.F P ∧ P ≠ ⊤) → ∀ P ∈ T, (A : Set M.K) ⊆ P →
    (∀ P' ∈ T, (A : Set M.K) ⊆ P' → P' = P) ∧ ∀ f : Γ.V, f.1 ∈ A → Q.valuation (Γ.ρ f) < 1 →
      ∃ c ∈ maximalIdeal M.O, ∃ a ∈ A, P.valuation (f.1 - c • a) < 1

def MarkedValuationRefinement : Prop := ∀ (M : ImportedModel) (Γ : RelativeHeightBounds M) P₀ T B, MarkedAffineModel Γ P₀ T B → ∀ P ∈ T, ∀ W ≤ P, LiesOverClosedPoint M.O W →
  (∀ y, W.valuation y < 1 → ∃ c ∈ maximalIdeal M.O, ∃ y' ∈ W, y = c • y') ∧ ∀ Q A, IsComponentGerm Γ Q A →
    InvClosedOnUnits W (A : Set M.K) → B ≤ A ∧ ∀ y, y ∈ W ↔ ∃ a ∈ A, P.valuation (y - a) < 1

def SimultaneousMarkedApproximation : Prop := ∀ (M : ImportedModel) (Γ : RelativeHeightBounds M) P₀ T B, MarkedAffineModel Γ P₀ T B → ∀ y,
  (∀ P ∈ T, ∀ W ≤ P, LiesOverClosedPoint M.O W → y ∈ W) → ∃ b ∈ B, ∀ P ∈ T, ∀ W ≤ P, LiesOverClosedPoint M.O W → W.valuation (y - b) < 1

def FiniteUnramifiedOfResidueLifting : Prop := ForDvrFractionFields fun O F _ _ _ _ => PerfectField F → PerfectField (ResidueField O) → ∀ (E : Type)
  [CommRing E] [IsReduced E] [Algebra F E] [Algebra O E] [IsScalarTower O F E] [FiniteDimensional F E]
  (C : Subalgebra O E) (π : O), Irreducible π → C ≤ integralClosure O E →
  (∀ e ∈ integralClosure O E, ∃ c ∈ C, ∃ e' ∈ integralClosure O E, e = c + π • e') →
  (∀ e ∈ integralClosure O E, ∀ e' ∈ integralClosure O E, e ^ 2 = π • e' → ∃ e'' ∈ integralClosure O E, e = π • e'') →
    Module.Finite O C ∧ Algebra.FormallyUnramified O C

def MarkedModelUnramifiedQuotient : Prop := ∀ (M : ImportedModel) (Γ : RelativeHeightBounds M) P₀ T B, MarkedAffineModel Γ P₀ T B → HasFiniteUnramifiedQuotient B T

def MarkedReductionOfAtlas : Prop := ForFinitePlaceExpansions fun {F K} _ _ _ _ g w O j => ∀ (𝒜 : Set (Subalgebra O K × K))
  (P₀ : ValuationSubring K) (T : Set (ValuationSubring K)), IsEtaleAtlas 𝒜 → (∀ f, 0 ≤ (j f).order ↔ f ∈ P₀) → T.Finite →
  P₀ ∉ T → (∀ P ∈ T, Over F P ∧ P ≠ ⊤) → ShiftChainCondition 𝒜 (insert P₀ T) → HasMarkedParameterReduction g w.1 O j T

def DivisorReductionOfMarkedParameter : Prop := ForFinitePlaceExpansions fun {_ K} _ _ _ _ g w O j => ∀ (T : Set (ValuationSubring K))
  (I : Ideal (regularOff2 j)), (∀ f (a : regularOff2 j), j f = a.1 → (a ∈ I ↔ ∀ P ∈ T, P.valuation f < 1)) →
    HasMarkedParameterReduction g w.1 O j T → DivisorReduction2 g I w.1

def PoleParameterOfSmoothFormDisk : Prop := ForFinitePlaceExpansions fun {F K} _ _ _ _ g w O j => 0 < g → ∀ (ι : regularOff2 j →ₐ[F] F⸨X⸩) (μ : F)
  (B : Subalgebra O.toSubring (regularOff2 j)), IsSmoothFormDisk g w.1 ι μ → (∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1) →
  Submodule.span F (B : Set (regularOff2 j)) = ⊤ → Algebra.Smooth O.toSubring B → ∃ (V : ValuationSubring K) (φ : V),
    IsReduciblePoleParameter g w.1 j φ ∧ ∀ f (a : regularOff2 j), j f = a.1 → (a ∈ B ↔ f ∈ V)

def MarkedParameterOfDivisorReduction : Prop := ForFinitePlaceExpansions fun {_ K} _ _ _ _ g w O j => 0 < g → ∀ (T : Set (ValuationSubring K))
  (I : Ideal (regularOff2 j)), (∀ f (a : regularOff2 j), j f = a.1 → (a ∈ I ↔ ∀ P ∈ T, P.valuation f < 1)) →
    DivisorReduction2 g I w.1 → HasMarkedParameterReduction g w.1 O j T

def UnramifiedAdjoinRootIffUnitDiscr : Prop := ∀ (O : Type) [CommRing O] [IsLocalRing O] (g : O[X]), g.Monic →
  (Algebra.FormallyUnramified O (AdjoinRoot g) ↔ IsUnit g.discr)

def GenusZeroParameterClosures : Prop := ForFinitePlaceExpansions fun {F K} _ _ _ _ g w O j => g = 0 → (∀ y : K, F⟮y⟯ = ⊤ → (j y).order < 0 →
  ∃ (V : ValuationSubring K) (φ : V), φ.1 = y ∧ IsReduciblePoleParameter g w.1 j φ ∧ integralClosureAdjoin O y = Algebra.adjoin O {y}) ∧
    ∀ (V : ValuationSubring K) (φ : V), IsReduciblePoleParameter g w.1 j φ →
      ∃ y : K, F⟮y⟯ = ⊤ ∧ (j y).order < 0 ∧ integralClosureAdjoin O φ.1 = Algebra.adjoin O {y}

def GenusZeroPolynomialReductionIff : Prop := ForFinitePlaceExpansions fun {F K} _ _ _ _ g w O j => g = 0 → ∀ (T : Set (ValuationSubring K)) (u : K)
  (f : F[X]), F⟮u⟯ = ⊤ → (j u).order < 0 → f.Monic → (∀ p : F[X], f ∣ p ↔ ∀ P ∈ T, P.valuation (aeval u p) < 1) →
    (HasMarkedParameterReduction g w.1 O j T ↔ HasGoodReductionAt4 f w)

def LocalCharacterization : Prop := ∀ (F : Type) [Field F] (C : SmoothCurveData F) (y : C.X) (W : ValuationSubring C.field),
  W.toSubring = localRing2 y → (∀ f, VanishesAt2 y f ↔ W.valuation f < 1) ∧ (IsClosed {y} ↔ W ≠ ⊤) ∧
    ∀ (Ω : Type) [Field Ω] [Algebra F Ω] (ρ : W →+* Ω), Function.Surjective ρ →
      (∀ (a : F) (f : W), f.1 = algebraMap F _ a → ρ f = algebraMap F Ω a) → C.hom.residueDegree y = finrank F Ω

def ModelFunctionFieldAndLocalRings : Prop := ForModels2 fun {F} _ C O 𝒳 t i => ∃ (_ : IsIntegral 𝒳) (e : 𝒳.functionField ≃+* C.field),
  (∀ a : O, e (constants2 t a) = algebraMap F C.field a) ∧ ∀ y, e '' localRing2 (i y) = localRing2 y

def MarkedAtlasOfEtaleSubscheme : Prop := ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (X Z : Scheme.{0}) [IsIntegral X]
  (t : X ⟶ Spec (.of R)) [SmoothOfRelativeDimension 1 t] [IsProper t] (z : Z ⟶ X) [IsClosedImmersion z] [Etale (z ≫ t)]
  (e : X.functionField ≃+* K), (∀ a, e (constants2 t a) = algebraMap R K a) → ∃ 𝒜 : Set (Subalgebra R K × K),
    IsEtaleAtlas 𝒜 ∧ ShiftChainCondition 𝒜 {P | ∃ y ∈ Set.range z, (P : Set K) = e '' localRing2 y}

def CurveAsGluedGenericFiber : Prop := ∀ (F : Type) [Field F] [PerfectField F] (C : SmoothCurveData F) (O : ValuationSubring F)
  (φ : C.field) (G : Auxiliary3 O φ), Transcendental F φ → ∃ i : C.X ⟶ G.X, IsPullback i C.hom G.t (spec O.subtype) ∧
    C.X.fromSpecStalk (genericPoint C.X) ≫ i = spec (integralClosureAdjoin O φ).val.toRingHom ≫ G.a

def GluedChartPointCriterion : Prop := ∀ (F : Type) [Field F] (C : SmoothCurveData F) (O : ValuationSubring F) (φ : C.field)
  (G : Auxiliary3 O φ) (i : C.X ⟶ G.X), i ≫ G.t = C.hom ≫ spec O.subtype →
  C.X.fromSpecStalk (genericPoint C.X) ≫ i = spec (integralClosureAdjoin O φ).val.toRingHom ≫ G.a →
  ∀ (y : C.X) (W : ValuationSubring C.field), W.toSubring = localRing2 y →
    (∀ p : PrimeSpectrum (integralClosureAdjoin O φ), i y = G.a p ↔ φ ∈ W ∧ ∀ f, f ∈ p.asIdeal ↔ W.valuation f.1 < 1) ∧
      ∀ p : PrimeSpectrum (integralClosureAdjoin O φ⁻¹), i y = G.b p ↔ φ⁻¹ ∈ W ∧ ∀ f, f ∈ p.asIdeal ↔ W.valuation f.1 < 1

def EtaleSubschemeOfChartIdeals : Prop := ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (φ : K) (G : Auxiliary3 R φ)
  (J : Ideal (integralClosureAdjoin R φ)) (s : integralClosureAdjoin R φ⁻¹ →ₐ[R] R), φ ≠ 0 → Module.Finite R (integralClosureAdjoin R φ ⧸ J) →
  Algebra.Etale R (integralClosureAdjoin R φ ⧸ J) → (∀ b, b.1 = φ⁻¹ → s b = 0) → ∃ (Z : Scheme.{0}) (z : Z ⟶ G.X),
    IsClosedImmersion z ∧ Etale (z ≫ G.t) ∧ ∀ y, y ∈ Set.range z ↔
      (∃ p : PrimeSpectrum (integralClosureAdjoin R φ), J ≤ p.asIdeal ∧ y = G.a p) ∨
        ∃ p : PrimeSpectrum (integralClosureAdjoin R φ⁻¹), RingHom.ker s ≤ p.asIdeal ∧ y = G.b p

def ForPairExpansions (Q : ∀ {F : Type} [Field F] [NumberField F] (P : Pair F) (_ : FinitePlace F) (_ : ValuationSubring F)
    (_ : P.C.field →ₐ[F] F⸨X⸩), Prop) : Prop := ∀ (F : Type) [Field F] [NumberField F] (P : Pair F) (w : FinitePlace F)
  (O : ValuationSubring F) j, (∀ a, a ∈ O ↔ w a ≤ 1) → IsExpansion2 P.x j → Q P w O j

def MarkedReductionOfGoodPair : Prop := ForPairExpansions fun P w O j => P.HasEtaleReductionAt O → HasMarkedParameterReduction P.C.genus2 w.1 O j (valuationRingsAt (P.Δ : Set P.C.X))

def GoodPairOfMarkedReduction : Prop := ForPairExpansions fun P w O j => HasMarkedParameterReduction P.C.genus2 w.1 O j (valuationRingsAt (P.Δ : Set P.C.X)) → P.HasEtaleReductionAt O

end ArithmeticCore.SmoothCurveData
