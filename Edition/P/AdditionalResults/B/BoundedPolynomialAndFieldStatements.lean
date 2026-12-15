/- Reading edition
Defines equality and valuation comparisons and formulates quantitative bounds for
polynomial operations, tuple extensions, vanishing ideals, algebraic coordinates, and
heights under specialization.
-/

import P.AdditionalResults.I.ImportedNamespaceScaffolding
import P.AdditionalResults.B.BoundedPolynomialPredicates
import P.SpecialPoints.Q.QuantitativeAlgebraAndDefinabilityStatements
import P.AdditionalResults.V.ValuationBoundedGradedSubspaces
set_option autoImplicit false
set_option linter.unusedVariables false
open MvPolynomial IntermediateField BoundContext ArithmeticBackground BoundConditions EffectiveAlgebra.Vojta
open SupportingFramework (affineHeight3)
open Fintype (card)
open scoped ENNReal Classical
noncomputable section
namespace ImportedFramework

def equalityComparison (K : Type) : PureShimuraBounds2.thetaChar K := ⟨Unit, fun _ x y => x = y⟩
def valuationComparison (K : Type) [Field K] : PureShimuraBounds2.thetaChar K := ⟨{O : ValuationSubring K // O ≠ ⊤}, fun O x y => O.1.valuation x ≤ O.1.valuation y⟩
def ForAllBoundedSizes (P : ∀ (K σ κ : Type) [Field K] [Algebra Qbar K] [Fintype σ] [Fintype κ], ℕ → Prop) : Prop :=
  ∀ (K σ κ : Type) [Field K] [Algebra Qbar K] [Fintype σ] [Fintype κ] g, card σ + card κ ≤ g → P K σ κ g
def ForAllFieldExtensions (P : ∀ (K σ κ : Type) [Field K] [Algebra Qbar K] [Fintype σ] [Fintype κ], ℕ → Prop) : Prop :=
  ForAllBoundedSizes fun K σ κ _ _ _ _ g => IsAlgClosed K → P K σ κ g
def ValuationOrderEquivalent {σ K K' : Type} [Field K] [Algebra Qbar K] [Field K'] [Algebra Qbar K'] (g : ℕ) (O : ValuationSubring K) (z : σ → K)
    (O' : ValuationSubring K') (z' : σ → K') : Prop :=
  ∀ P Q, productCoeff g P → productCoeff g Q → (O.valuation (aeval z P) ≤ O.valuation (aeval z Q) ↔ O'.valuation (aeval z' P) ≤ O'.valuation (aeval z' Q))

def polynomialClosureProperties : Prop := ForAllBoundedSizes fun K σ κ _ _ _ _ g => (∀ P : MvPolynomial σ Qbar, productCoeff g P → (∀ e, productCoeff g (homogeneousComponent e P)) ∧
    (∀ i, productCoeff (U 1 g) (pderiv i P)) ∧ (∀ f : σ → MvPolynomial κ Qbar, (∀ i, productCoeff g (f i)) → productCoeff (U 1 g) (bind₁ f P)) ∧
    (∀ f : σ → MvPolynomial σ Qbar, (∀ i, productCoeff g (f i)) → ∀ b ≤ g, productCoeff (U 1 g) ((bind₁ f)^[b] P)) ∧
    (∀ f : σ → κ, productCoeff (U 1 g) (rename f P)) ∧ ∀ c : σ → Qbar, (∀ i, IsExceptionalNumber g (c i)) → IsExceptionalNumber (U 1 g) (aeval c P)) ∧
  (∀ f : κ → MvPolynomial σ Qbar, (∀ l, productCoeff g (f l)) → productCoeff (U 1 g) (∑ l, f l) ∧ productCoeff (U 1 g) (∏ l, f l)) ∧
  (∀ H : MvPolynomial σ ℤ, Bounded2 g H → productCoeff (g + 2) (map (algebraMap ℤ Qbar) H)) ∧ {P : MvPolynomial σ Qbar | productCoeff g P}.encard ≤ U 1 g ∧
  {I : Ideal (MvPolynomial σ Qbar) | KernelConsequences g I}.encard ≤ U 1 g ∧ (∀ z : σ → K, (∃ P ≠ 0, productCoeff g P ∧ aeval z P = 0) → Exceptional2 (U 1 g) z) ∧
  ∀ y : κ → K, AlgebraicIndependent Qbar y → {a | BoundedAlgebraicPresentation y g a}.encard ≤ U 1 g ∧ ∀ w : σ → K, (∀ l, BoundedAlgebraicPresentation y g (w l)) →
    (∀ a, boundedRationalExpr g w a → BoundedAlgebraicPresentation y (U 1 g) a) ∧ ∀ δ : Derivation Qbar K K, (∀ t, BoundedAlgebraicPresentation y g (δ (y t))) → ∀ l, BoundedAlgebraicPresentation y (U 1 g) (δ (w l))
def AdditionalConsequences : Prop := ForAllFieldExtensions fun K σ _ _ _ _ _ g => PureShimuraBounds2.K.equivalenceExtension (equalityComparison K) ∧ PureShimuraBounds2.K.equivalenceExtension (valuationComparison K) ∧ (Uncountable K → PureShimuraBounds2.K.boundedFiberWitnesses (equalityComparison K)) ∧
  (∀ c : K, PureShimuraBounds2.flagWeightsSatisfy g c → ∃ c', IsExceptionalNumber (g + 2) c' ∧ algebraMap Qbar K c' = c) ∧ (∀ c, IsExceptionalNumber g c → PureShimuraBounds2.flagWeightsSatisfy (U 1 g) (algebraMap Qbar K c)) ∧
  (∀ S : Set (σ → K), (sectionDefect g S → PureShimuraBounds2.isTypeInvariant (equalityComparison K) (U 2 g) fun _ z => z ∈ S) ∧ (PureShimuraBounds2.isTypeInvariant (equalityComparison K) g (fun _ z => z ∈ S) → sectionDefect (U 2 g) S))
def equivalenceExtension : Prop := ForAllFieldExtensions fun K σ κ _ _ _ _ g => (∀ (L : Type) [Field L] [Algebra Qbar L] (z : σ → L) (z' : σ → K) (w : κ → L), Condition (U 9 g) z z' →
    ∃ w', Condition g (Sum.elim z w) (Sum.elim z' w')) ∧ (∀ z : σ → K, ∃ c : σ → Qbar, (∀ i, IsExceptionalNumber (U 9 g) (c i)) ∧ Condition g z c) ∧
  (∀ S : Set (σ → Qbar), sectionDefect g S → S.Finite → S.ncard ≤ U 9 g ∧ ∀ c ∈ S, ∀ i, IsExceptionalNumber (U 9 g) (c i)) ∧
  ∀ (O O' : ValuationSubring K) (z z' : σ → K) (w : κ → K), O ≠ ⊤ → O' ≠ ⊤ → ValuationOrderEquivalent (U 9 g) O z O' z' → ∃ w', ValuationOrderEquivalent g O (Sum.elim z w) O' (Sum.elim z' w')
def boundedCommonFieldExtension : Prop := ∀ (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (_ : IsAlgClosed K) (_ : Algebra Ω K)
  (_ : IsScalarTower k Ω K), Uncountable K ∧ ∀ (σ : Type) [Finite σ], (∀ p : Ideal (MvPolynomial σ k), p.IsPrime → ∃ z : σ → K, defectIdeal k z = p) ∧
    ∀ p : Ideal (MvPolynomial σ Ω), p.IsPrime → ∃ z : σ → K, defectIdeal Ω z = p

def fiberIdealAndSubspaceBounds : Prop := ForAllFieldExtensions fun K σ κ _ _ _ _ g => (∀ (S : Set (κ ⊕ σ → K)) (a : κ → K), Uncountable K → sectionDefect g S → let I := vanishingIdeal K {x | Sum.elim a x ∈ S}
    I.minimalPrimes.ncard ≤ U 9 g ∧ ∀ q ∈ insert I I.minimalPrimes, degreeGenerated (U 9 g) q ∧
      (IsEmpty κ → q = Ideal.span {f ∈ q | ∃ P, productCoeff (U 15 g) P ∧ map (algebraMap Qbar K) P = f})) ∧
  ∀ V : Submodule Qbar (σ → Qbar), sectionDefect g (V : Set (σ → Qbar)) → V = Submodule.span Qbar {c ∈ V | ∀ i, IsExceptionalNumber (U 15 g) (c i)}
def HolomorphicCoordinateHeightComparison : Prop := ForAllBoundedSizes fun K σ _ _ _ _ _ g => ∀ (S : Set (σ → K)) z, sectionDefect g S → z ∈ S →
  ∃ p : Ideal (MvPolynomial σ Qbar), p.IsPrime ∧ KernelConsequences (U 20 g) p ∧ p ≤ defectIdeal Qbar z ∧ ∀ z', FrameworkConditions g p z' → z' ∈ S
def tupleAndIdealClosureBounds : Prop := ForAllBoundedSizes fun K σ κ _ _ _ _ g => (∀ (a : σ → K) (b : κ → K), BoundedDefectTuple g a → (∀ l, boundedRationalExpr g a (b l)) → BoundedDefectTuple (U 35 g) b) ∧
  (∀ I : Ideal (MvPolynomial σ Qbar), KernelConsequences g I → ∀ p ∈ I.minimalPrimes, KernelConsequences (U 25 g) p) ∧
  (∀ p : Ideal (MvPolynomial σ Qbar), p.IsPrime → (∃ P ∉ p, productCoeff (U 2 g) P ∧ ∀ Q ∉ p, productCoeff g Q → Q ∣ P) ∧
    ∃ P ∉ p, productCoeff (U 2 g) P ∧ (∃ e, P.IsHomogeneous e) ∧ ∀ Q ∉ p, productCoeff g Q → (∃ e, Q.IsHomogeneous e) → Q ∣ P) ∧
  (∀ (a : σ → K) (f : κ → σ), degreeGenerated g (defectIdeal Qbar a) → degreeGenerated (U 20 g) (defectIdeal Qbar (a ∘ f))) ∧
  ∀ (a : σ → K) (t : K), BoundedDefectTuple g a → Transcendental (adjoin Qbar (Set.range a)) t → BoundedDefectTuple (g + 1) fun o : Option σ => o.elim t a
def coordinateSizeAndIdealBounds : Prop := ForAllBoundedSizes fun K σ κ _ _ _ _ g => ∀ (a : σ → K) (y : κ → K), AlgebraicIndependent Qbar y → ((∀ l, BoundedAlgebraicPresentation y g (a l)) → BoundedDefectTuple (U 60 g) a) ∧
  ((∀ l, BoundedDegreeAlgebraic y g (a l)) → degreeGenerated (U 40 g) (defectIdeal Qbar a)) ∧ (BoundedDefectTuple g a → Set.range y ⊆ Set.range a → ∀ l, a l ∈ relativeAlgebraicClosureOfSet (Set.range y) → BoundedAlgebraicPresentation y (U 40 g) (a l))
def GaloisAnnihilatorHeightBound : Prop := ForAllBoundedSizes fun K σ _ _ _ _ _ g => ∀ a : σ → K, (BoundedDefectTuple g a → ∀ c : σ → Qbar, ∑ i, c i • a i = 0 →
    c ∈ Submodule.span Qbar {c' : σ → Qbar | ∑ i, c' i • a i = 0 ∧ ∀ i, IsExceptionalNumber (U 30 g) (c' i)}) ∧
  ∀ P : MvPolynomial σ Qbar, P.totalDegree ≤ g → BoundedDefectTuple g (fun o : Option σ => o.elim (aeval a P) a) →
    ∃ P', productCoeff (U 70 g) P' ∧ P'.support ⊆ P.support ∧ aeval a P' = aeval a P
def valuationSpecializationBounds : Prop := ForAllBoundedSizes fun K σ κ _ _ _ _ g => ∀ (a : σ → K) (b : κ → K), BoundedDefectTuple g (Sum.elim a b) →
  (∀ O : ValuationSubring K, Over Qbar O → maxValuation2 O a ≤ maxValuation2 O b) → ∃ N : ℕ, 0 < N ∧ N ≤ U 90 g ∧ ∀ (α : σ → Qbar) (β : κ → Qbar),
    defectIdeal Qbar (Sum.elim a b) ≤ defectIdeal Qbar (Sum.elim α β) → (∀ v : NumberField.InfinitePlace Qbar, ⨆ i, v (α i) ≤ N * ⨆ i, v (β i)) ∧
      (∀ q : NontrivialValuationSubring, q.v N * maxValuation2 q.1 α ≤ maxValuation2 q.1 β) ∧ (α ≠ 0 → algebraicTupleLogHeight α ≤ algebraicTupleLogHeight β + U 91 g)
def BoundedSizeFieldAndHeight : Prop := (∀ g (a : Qbar), (minpoly ℚ a).natDegree ≤ g → affineHeight3 a ≤ g → IsExceptionalNumber (U 1 g) a) ∧
  BoundConditions.On2 fun Ω _ _ _ _ G M => ∀ g, U 1 g ≤ G → (∀ t, M.val (M.y t) ∈ exceptionalField g) → ∃ E : HeightElimination, Module.finrank ℚ E.F ≤ U 2 g ∧ ∀ a, BoundedAlgebraicPresentation M.y g a →
    M.val a ∈ E.F ∧ M.ht a ≤ U 1 g * (∑ t, M.ht (M.y t) + 1)
end ImportedFramework
