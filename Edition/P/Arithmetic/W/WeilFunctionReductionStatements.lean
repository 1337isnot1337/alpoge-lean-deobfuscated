/- Reading edition
States propositions on Weil functions, canonical divisors, height upper bounds for
rational functions, ample height comparisons and bigness criteria, plus reductions linking
them.
-/

module
public import P.Arithmetic.A.ArithmeticReductionStatements
public import P.Vojta.S.SchemeTopFormHeightInequality
public import Mathlib.AlgebraicGeometry.Morphisms.Etale

@[expose] public section

noncomputable section
namespace ArithmeticCore.Complete2
open AlgebraicGeometry CategoryTheory NumberField Module IsLocalRing TopologicalSpace ArithmeticCore.V.SchemeSetting2 Variety2

def WeilFunctionFromLocalEquations : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : Variety2 k) (q s : ℕ) (𝒜 : V.Atlas2 q s)
  (D : V.Divisor2) (f : Fin (q + 1) → V.K) (l : V.LocalHeight2), (∀ i, D.IsEquationOn2 (𝒜.U i) (f i)) →
  (∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.RationalPoint2 F) (w : IndexSet F),
    ∃ i, 𝒜.IsMaximizingPair P w i ∧ l F P w = -Real.log (w.norm (P.value2 (f i)))) → D.IsWeilFunction2 l

def WeilFunctionsExist : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : Variety2 k) (D : V.Divisor2),
  ∃ l, D.IsWeilFunction2 l

def CanonicalDivisorExistence : Prop := ∀ (k : Type) [Field k] (V : Variety2 k),
  (∀ ω, ω ≠ 0 → ∃ K : V.Divisor2, K.IsDivisorOf2 ω) ∧ ∃ K : V.Divisor2, K.IsCanonical2

def RationalFunctionHeightBound : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : Variety2 k) (ι : Type) [Fintype ι]
  (D : ι → V.Divisor2) (l : ι → V.LocalHeight2) (n : ι → ℤ) (f : V.K), (∀ i, (D i).IsWeilFunction2 (l i)) → f ≠ 0 →
  (∀ x, IsRegularAt2 x (f * ∏ i, (D i).eqn x ^ n i)) → ∃ (Z : Closeds V.X) (N : ℕ+), Z ≠ ⊤ ∧
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.RationalPoint2 F) (w : IndexSet F), P.pt ∉ Z →
      Real.log (w.norm (P.value2 f)) ≤ ∑ i, n i * l i F P w + Real.log (w.bound N)

def AmpleHeightComparison : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : Variety2 k) (A : V.Divisor2)
  (l : V.LocalHeight2) (M : ℕ) (σ : Fin M → V.K), A.IsWeilFunction2 l → (∀ i, A.PoleOrderAtMost 1 (σ i)) →
  (∀ x, ∃ i, IsUnitAt2 x (σ i * A.eqn x)) → ∃ (Z : Closeds V.X) (N : ℕ+) (C : ℝ), Z ≠ ⊤ ∧
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.RationalPoint2 F), P.pt ∉ Z →
      (∀ w, |l F P w - Real.log (⨆ i, w.norm (P.value2 (σ i)))| ≤ Real.log (w.bound N)) ∧
        |l.height2 P - Height.logHeight (P.value2 ∘ σ) / finrank k F| ≤ C

def BigDivisorCriterion : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : Variety2 k) (A : V.Divisor2) (m : ℕ)
  (σ : Fin (V.dim + 1) → V.K), A.IsBigBy2 m σ → A.IsBig2

def CompletedCotangentIndependence : Prop := ∀ (A : Type) [CommRing A] [IsRegularLocalRing A] (h : A) (n : ℕ)
  (y : Fin n → AdicCompletion (maximalIdeal A) A) (J : Finset (Fin n)), (n : WithBot ℕ∞) = ringKrullDim A →
  Ideal.span (Set.range y) = maximalIdeal _ → Associated (algebraMap A _ h) (∏ i ∈ J, y i) → IsNormalCrossing h

def CompletedParameterCriterion : Prop := ∀ (k : Type) [Field k] (V : Variety2 k) (D : V.Divisor2) (Y : Scheme.{0}) (π : Y ⟶ V.X)
  [Etale π] (I : Y.IdealSheafData), Function.Surjective π → IsStrictNormalCrossingsDivisor I →
  (∀ y : Y, ∃ (h : V.X.presheaf.stalk (π y)) (W : Y.affineOpens) (hy : y ∈ W.1), algebraMap _ V.K h = D.eqn (π y) ∧
    (I.ideal W).map (Y.presheaf.germ W.1 y hy).hom = Ideal.span {π.stalkMap y h}) → D.IsNormalCrossings2

def AffineValuationCenter : Prop := ∀ (k : Type) [Field k] (V : Variety2 k) (U : V.X.affineOpens) (O : ValuationSubring V.K),
  (∃ x, x ∈ U.1) → (∀ f, (∀ x ∈ U.1, IsRegularAt2 x f) → f ∈ O) →
    ∃ x ∈ U.1, Dominates2 O (algebraMap (V.X.presheaf.stalk x) V.K)

def ValuativeCenterUnique : Prop := ∀ (k : Type) [Field k] (V : Variety2 k) (O : ValuationSubring V.K) (x y : V.X),
  Dominates2 O (algebraMap (V.X.presheaf.stalk x) V.K) → Dominates2 O (algebraMap (V.X.presheaf.stalk y) V.K) → x = y

def AtlasWeilFunctionReduction : Prop := ProductFormulaProperties → AdjoinBoundedValues → AffineValuationCenter → ValuativeCenterUnique → WeilFunctionFromLocalEquations
def finiteWeilFromAtlas : Prop := FiniteAtlasExistence → WeilFunctionFromLocalEquations → WeilFunctionsExist
def TopFormDivisorExistence : Prop := AffineCoordinatesExist → RegularFractionOnAffine → LocalCoordDifferentialBasis → KaehlerRankEqDim →
  WedgeSumCollapse → CanonicalDivisorExistence
def RegularDivisorHeightBound : Prop := ProductFormulaProperties → FiniteAtlasExistence → DualBasisAndAlgebraicRelations → AdjoinBoundedValues → LocalWeilEquationBound →
  GenericProperClosedFacts → ∀ G, AtlasCoordinateBound G → RationalFunctionHeightBound
def AmpleHeightComparisonReduction : Prop := ProductFormulaProperties → FiniteAtlasExistence → DualBasisAndAlgebraicRelations → AdjoinBoundedValues → LocalWeilEquationBound →
  GenericProperClosedFacts → ∀ G, AtlasCoordinateBound G → AmpleHeightComparison
def BigDivisorSectionEstimates : Prop := BoundedFunctionsDimBound → FiniteAtlasExistence → DualBasisAndAlgebraicRelations → ValuativeCenterExists → BigDivisorCriterion

end ArithmeticCore.Complete2
