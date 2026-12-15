/- Reading edition
Defines the variety underlying a projective model, local-equation domination of ideal
sheaves, hyperplane divisors, and several reduction statements about normal crossings
divisors, canonical sections, Weil bounds and the uniform abc target.
-/

module
public import P.Arithmetic.W.WeilFunctionReductionStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.Complete2
open AlgebraicGeometry NumberField Module MvPolynomial TopologicalSpace ArithmeticCore.V.SchemeSetting2 Variety2

abbrev toVariety3 {k : Type} [Field k] (V : SmoothProjModel k) : Variety2 k where
  X := V.X
  toBase := V.toBase
  dim := V.dim
  algebraMap_eq := V.algebraMap_eq

def IsLocalEquationOf {k : Type} [Field k] {V : Variety2 k} (D' : V.Divisor2) (D : V.X.IdealSheafData) : Prop :=
  ∀ (U : V.X.affineOpens) (h : Γ(V.X, U.1)) (x : V.X) (hx : x ∈ U.1), D.ideal U = Ideal.span {h} →
    IsUnitAt2 x (algebraMap _ V.K (V.X.presheaf.germ U.1 x hx h) / D'.eqn x)

def IsHyperplaneDivisor {k : Type} [Field k] (V : SmoothProjModel k) (A : (toVariety3 V).Divisor2) : Prop :=
  ∀ b, A.IsEquationOn2 (V.chart2 b) (V.coord 0 / V.coord b)

def NormalCrossingDivisorExists : Prop := ∀ (k : Type) [Field k] (V : Variety2 k) (D : V.X.IdealSheafData), IsStrictNormalCrossingsDivisor D →
  ∃ D' : V.Divisor2, IsLocalEquationOf D' D ∧ D'.IsNormalCrossings2 ∧ D'.support2 = D.support

def HyperplaneDivisorIsBig : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : SmoothProjModel k),
  ∃ A, IsHyperplaneDivisor V A ∧ A.IsBig2

def PointCoordinatesProportional : Prop := ∀ (k : Type) [Field k] (V : SmoothProjModel k) (F : Type) [Field F]
  [Algebra k F] (P : V.RationalPoint2 F), ∃ P' : (toVariety3 V).RationalPoint2 F, P'.pt = P.pt ∧
    ∀ (ι E : Type) [AddCommGroup E] [Module V.K E] (e : E) (f : ι → V.K) (z : ι → F), e ≠ 0 →
      (∀ i, f i = 0 ∨ IsUnitAt2 (V := toVariety3 V) P.pt (f i)) →
      SmoothProjModel.IsProjectiveReduction P (fun i => f i • e) z → ∃ c : F, c ≠ 0 ∧ z = c • (P'.value2 ∘ f)

def CanonicalSectionRegularity : Prop := ∀ (k : Type) [Field k] (V : SmoothProjModel k) (D : V.X.IdealSheafData)
  (K D' A : (toVariety3 V).Divisor2) (ω : ⋀[V.K]^V.dim Ω[V.K⁄k]) (a : ℕ) (f : V.K), K.IsDivisorOf2 ω →
  IsLocalEquationOf D' D → IsHyperplaneDivisor V A → V.IsSaturatedForm D a (f • ω) →
    ∀ x, IsRegularAt2 x (f * (K.eqn x * D'.eqn x * A.eqn x ^ a))

def WeilBoundAwayFromSupport : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : SmoothProjModel k)
  (D : V.X.IdealSheafData) (D' : (toVariety3 V).Divisor2) (l : (toVariety3 V).LocalHeight2), IsStrictNormalCrossingsDivisor D →
  IsLocalEquationOf D' D → D'.IsWeilFunction2 l → ∃ (Z : Closeds V.X) (N : ℕ+), Z ≠ ⊤ ∧
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : (toVariety3 V).RationalPoint2 F) (c : F), P.pt ∉ Z → c ≠ 0 →
      {w | V.IsBadPlace D (c • fun i => P.value2 (V.coord i / V.coord 0)) w}.Finite ∧ ∀ w : FinitePlace F,
        ¬ V.IsBadPlace D (c • fun i => P.value2 (V.coord i / V.coord 0)) w.maximalIdeal →
          l F P (.inr w) ≤ Real.log (IndexSet.bound (.inr w) N)

def NormalCrossingDivisorReduction : Prop := CompletedParameterCriterion → NormalCrossingDivisorExists
def HyperplaneBigReduction : Prop := RegularFractionOnAffine → FiniteAtlasExistence → DualBasisAndAlgebraicRelations → BigDivisorCriterion → HyperplaneDivisorIsBig
def WeilBoundAwayFromSupportReduction : Prop := ProductFormulaProperties → NonvanishingFormOffSupport → WeilFunctionsExist → HyperplaneDivisorIsBig → RationalFunctionHeightBound →
  AmpleHeightComparison → GenericProperClosedFacts → WeilBoundAwayFromSupport
def UniformAbcReduction : Prop := ProductFormulaProperties → WeilFunctionsExist → WeilFunctionFiniteSupport → CanonicalDivisorExistence → RationalFunctionHeightBound → AmpleHeightComparison →
  GenericProperClosedFacts → KaehlerRankEqDim → NormalCrossingDivisorExists → HyperplaneDivisorIsBig → PointCoordinatesProportional → CanonicalSectionRegularity →
    WeilBoundAwayFromSupport → boundedDegreeLocalHeightBound → SchemeTopFormHeightBound

end ArithmeticCore.Complete2
