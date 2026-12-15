/- Reading edition
Specifies Wronskian identities, height bounds, base change properties and descent criteria
together with the implications needed to assemble them.
-/

import P.Arithmetic.C.CurveFramesAndWronskianCrossRatios

noncomputable section

namespace ArithmeticCore.CurveModuli.IsometryClass

open ValuedFunctionFields Conjugation Height curve2 IntermediateField Module
open scoped Classical

set_option linter.unusedVariables false

def WronskianTransformationLaws : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] (D : Derivation k F F) (r : ℕ) (e : Fin r → F),
  (∀ f g : F, wronskian5 (f • D) (fun l => g * e l) = f ^ r.choose 2 * g ^ r * wronskian5 D e) ∧
  (∀ a : Matrix (Fin r) (Fin r) k, wronskian5 D (fun l => ∑ m, a l m • e m) = a.det • wronskian5 D e) ∧
  ∀ (k' F' : Type) [Field k'] [Field F'] [Algebra k' F'] (D' : Derivation k' F' F') (j : F →+* F'),
    (∀ f, D' (j f) = j (D f)) → wronskian5 D' (j ∘ e) = j (wronskian5 D e)

def WronskianBasisInvariance : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] (D : Derivation k F F) (W : Submodule k F)
  (r r' : ℕ) (e : Fin r → F) (e' : Fin r' → F), IsBasisOf k e W → IsBasisOf k e' W →
    r = r' ∧ ∃ c : k, c ≠ 0 ∧ wronskian5 D e' = c • wronskian5 D e

def LogWronskianOrderFormula : Prop := forAllCurveFunctionFields fun k F _ _ _ _ X => ∀ (y : Place5 k F) (z : F), y.order3 z = 1 →
  ∀ (r : ℕ) (e : Fin r → F), (∀ l, e l ≠ 0) → (Function.Injective fun l => y.order3 (e l)) →
    wronskian5 ((z / X.D z) • X.D) e ≠ 0 ∧ y.order3 (wronskian5 ((z / X.D z) • X.D) e) = ∑ l, y.order3 (e l)

def PluricanonicalWronskianBounds : Prop := forAllCurveFunctionFields fun k F _ _ _ _ X => 2 ≤ genus2 k F → ∀ n : ℕ, 2 ≤ n → ∀ (r : ℕ) (e : Fin r → F),
  IsBasisOf k e (X.R n 0) → r = (2 * n - 1) * (genus2 k F - 1) ∧ wronskian5 X.D e ≠ 0 ∧ wronskian5 X.D e ∈ X.R (wt n r) 0 ∧
    ∀ y : Place5 k F, y.order3 (wronskian5 X.D e) + wt n r * X.K y ≤ r * genus2 k F

def ArbitrarilyManyWronskianZeros : Prop := forAllCurveFunctionFields fun k F _ _ _ _ X => 2 ≤ genus2 k F → ∀ m : ℕ, ∃ n : ℕ, 2 ≤ n ∧
  (wronskianZeroLocus X n).Finite ∧ m ≤ (wronskianZeroLocus X n).ncard

def FrameBaseChangeExistence : Prop := ∀ (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] [Field k'] [Field F']
  [Algebra k' F'] [IsCurveFunctionField k' F'] (X : Frame k F) (X' : Frame k' F') (i : k →+* k') (j : F →+* F'),
  IsFunctionFieldBaseChange i j → ∃ π u, FrameBaseChange X X' i j π u

def WronskianLocusBaseChange : Prop := ForAllFrameBaseChanges fun k F _ _ _ _ _ _ _ _ X X' _ π => 2 ≤ genus2 k F → ∀ n : ℕ, 2 ≤ n →
  wronskianZeroLocus X' n = π '' wronskianZeroLocus X n

def CrossRatioBaseChange : Prop := ForAllFrameBaseChanges fun _ _ _ _ _ _ _ _ _ _ X X' i π => ∀ S, sectionCrossRatios X' (π '' S) = i '' sectionCrossRatios X S

def CrossRatioFiniteness : Prop := forAllCurveFunctionFields fun k F _ _ _ _ X => ∀ S : Set (Place5 k F), S.Finite → (sectionCrossRatios X S).Finite

def WronskianNormVolumeBound : Prop := forAllCopyFamilies fun L Ω F _ _ _ _ _ _ t C => ∀ n : ℕ, 2 ≤ n → ∀ (r : ℕ) (e : Fin r → F),
  (∀ l, e l ∈ C.X.R n 0) → ∀ b, C.ν (wt n r) b (wronskian5 C.X.D e) ≤ determinantNorm Ω (C.ν n b) e

def VanishingSectionHeightBound : Prop := forAllCopyFamilies fun L Ω F _ _ _ _ _ _ t C => ∀ c ≥ (2 : ℤ), ∀ s ∈ C.X.R c 0, s ≠ 0 →
  ∀ y h, HasPointHeight C y h → Vanishes C.X c y s → (2 * genus2 Ω F - 2) * vectorDegree (C.ν c) s + h ≤ c * C.twelveLambdaSubMeanDelta

def WronskianPointHeightBound : Prop := forAllCopyFamilies fun L Ω F _ _ _ _ _ _ t C => ∀ n : ℕ, 2 ≤ n → ∀ y ∈ wronskianZeroLocus C.X n,
  ∀ h, HasPointHeight C y h → h ≤ wt n ((2 * n - 1) * (genus2 Ω F - 1)) * C.twelveLambdaSubMeanDelta

def TricanonicalDegreeLowerBound : Prop := forAllCopyFamilies fun L Ω F _ _ _ _ _ _ t C => ∀ (η : ℝ) (T : Finset (Place5 Ω F)),
  (∀ y ∈ T, ∀ h, HasPointHeight C y h → h ≤ η) → -(3 * T.card * η) ≤ vanishingSpaceDegree C 3 (placeDivisor T)

def SectionCrossRatioHeightBound : Prop := forAllCopyFamilies fun L Ω F _ _ _ _ _ _ t C => ∀ (η : ℝ) (S : Set (Place5 Ω F)), S.Finite →
  (∀ y ∈ S, ∀ h, HasPointHeight C y h → h ≤ η) → ∀ c ∈ sectionCrossRatios C.X S, ht L t id {c} ≤ 6 * (S.ncard + 1) * η

def HeightLeSumSingletonHeights : Prop := ∀ (L Ω K : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), FunctionFieldBase L t →
  ∀ (i : K → Ω) (A : Finset K), ht L t i A ≤ ∑ a ∈ A, ht L t id {i a}

def TricanonicalSpanOfManyPlaces : Prop := forAllCurveFunctionFields fun k F _ _ _ _ X => ∀ S : Set (Place5 k F), 6 * genus2 k F < S.ncard →
  Submodule.span k (tricanonicalSectionGenerators X S) = X.R 3 0

def BoundedGeneratorsWithCrossRatioValues : Prop := forAllCurveFunctionFields fun k F _ _ _ _ X => 2 ≤ genus2 k F → ∀ S : Set (Place5 k F),
  200 * genus2 k F ^ 2 ≤ S.ncard → ∃ (U : Finset F) (E : Divisor2 k F) (Y : Finset (Place5 k F)),
    adjoin k (U : Set F) = ⊤ ∧ 0 ≤ E ∧ E.indexWeight ≤ (6 * genus2 k F : ℕ) ∧ 4 * (6 * genus2 k F) ^ 2 < Y.card ∧
      (∀ y ∈ Y, E y = 0) ∧ ∀ u ∈ U, u ∈ riemannRochSpace2 k E ∧ ∀ y ∈ Y, y.val u ∈ sectionCrossRatios X S

def MonomialDependenceOfManyValues : Prop := ∀ (k₀ k F : Type) [Field k₀] [Field k] [Field F] [Algebra k₀ k] [Algebra k F] [Algebra k₀ F]
  [IsScalarTower k₀ k F] [IsCurveFunctionField k F] (E : Divisor2 k F) (e : ℕ) (Y : Finset (Place5 k F)) (u v : F), 0 < e → 0 ≤ E →
  E.indexWeight ≤ e → 4 * e ^ 2 < Y.card → u ∈ riemannRochSpace2 k E → v ∈ riemannRochSpace2 k E →
  (∀ y ∈ Y, E y = 0 ∧ y.val u ∈ Set.range (algebraMap k₀ k) ∧ y.val v ∈ Set.range (algebraMap k₀ k)) →
    ¬LinearIndependent k₀ fun p : ℕ × ℕ => u ^ p.1 * v ^ p.2

def Sub : Prop := ∀ (k₀ k F : Type) [Field k₀] [Field k] [Field F] [Algebra k₀ k] [Algebra k F] [Algebra k₀ F]
  [IsScalarTower k₀ k F] [IsCurveFunctionField k F] [IsAlgClosed k₀] (U : Finset F), adjoin k (U : Set F) = ⊤ →
  (∀ u ∈ U, ∀ v ∈ U, ¬LinearIndependent k₀ fun p : ℕ × ℕ => u ^ p.1 * v ^ p.2) → DescendsTo k₀ k F

def KernelHeightBound : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (d : Derivation ℤ k k),
  ∃ k₀ : Subfield k, IsAlgClosed k₀ ∧ (∀ a, d a = 0 → a ∈ k₀) ∧ (DescendsTo k₀ k F → curve2.Flat F d)

def OrbitRigidityStatement : Prop := ∀ (k Ω F : Type) [Field k] [Field Ω] [Field F] [Algebra k Ω] [Algebra Ω F] (χ : Set Ω), χ.Finite →
  (∀ (Ω' F' : Type) [Field Ω'] [Field F'] [Algebra k Ω'] [Algebra Ω' F'] [IsAlgClosed Ω'] (i e : Ω →ₐ[k] Ω')
    (j j' : F →+* F'), IsFunctionFieldBaseChange i.toRingHom j → IsFunctionFieldBaseChange e.toRingHom j' → i '' χ = e '' χ) →
  ∀ c ∈ χ, IsAlgebraic (fieldOfModuli2 k Ω F) c

def DescentFromWronskianCrossRatios : Prop := forAllCurveFunctionFields fun k F _ _ _ _ X => 2 ≤ genus2 k F → ∃ n : ℕ, 2 ≤ n ∧ (wronskianZeroLocus X n).Finite ∧
  (sectionCrossRatios X (wronskianZeroLocus X n)).Finite ∧ ∀ (k₀ : Type) [Field k₀] [Algebra k₀ k] [IsAlgClosed k₀],
    sectionCrossRatios X (wronskianZeroLocus X n) ⊆ Set.range (algebraMap k₀ k) → DescendsTo k₀ k F

def WronskianLawsGoal : Prop := WronskianTransformationLaws
def BasisInvarianceOfWronskianLaws : Prop := WronskianTransformationLaws → WronskianBasisInvariance
def LogWronskianOrderOfInputs : Prop := AuxiliaryResults13 → LogWronskianOrderFormula
def WronskianBoundsOfLocalOrder : Prop := AuxiliaryResults13 → WronskianTransformationLaws → WronskianBasisInvariance → LogWronskianOrderFormula → PluricanonicalWronskianBounds
def WronskianZeroCountReduction : Prop := AuxiliaryResults13 → WronskianBasisInvariance → PluricanonicalWronskianBounds → ArbitrarilyManyWronskianZeros
def FrameBaseChangeOfInputs : Prop := AuxiliaryResults13 → FrameBaseChangeExistence
def WronskianBaseChangeOfBounds : Prop := AuxiliaryResults13 → WronskianTransformationLaws → WronskianBasisInvariance → PluricanonicalWronskianBounds → WronskianLocusBaseChange
def CrossRatioBaseChangeOfInputs : Prop := AuxiliaryResults13 → CrossRatioBaseChange
def CrossRatioFinitenessOfInputs : Prop := AuxiliaryResults13 → CrossRatioFiniteness
def WronskianVolumeBoundOfLaws : Prop := AuxiliaryResults13 → WronskianTransformationLaws → WronskianNormVolumeBound
def SectionHeightBoundOfInputs : Prop := AuxiliaryResults13 → VanishingSectionHeightBound
def PointHeightOfWronskianBounds : Prop := AuxiliaryResults13 → PluricanonicalWronskianBounds → WronskianNormVolumeBound → VanishingSectionHeightBound → WronskianPointHeightBound
def DegreeLowerBoundOfInputs : Prop := AuxiliaryResults13 → TricanonicalDegreeLowerBound
def CrossRatioHeightOfDegreeBound : Prop := AuxiliaryResults13 → TricanonicalDegreeLowerBound → SectionCrossRatioHeightBound
def HeightSubadditivityOfInputs : Prop := AuxiliaryResults13 → HeightLeSumSingletonHeights
def TricanonicalSpanOfInputs : Prop := AuxiliaryResults13 → TricanonicalSpanOfManyPlaces
def ControlledGeneratorsOfSpan : Prop := AuxiliaryResults13 → TricanonicalSpanOfManyPlaces → BoundedGeneratorsWithCrossRatioValues
def MonomialDependenceOfInputs : Prop := AuxiliaryResults13 → MonomialDependenceOfManyValues
def SubStatement : Prop := Sub
def FlatnessByDescentOfInputs : Prop := AuxiliaryResults13 → KernelHeightBound
def InvariantSetAlgebraicityGoal : Prop := OrbitRigidityStatement
def CrossRatioDescentReduction : Prop := ArbitrarilyManyWronskianZeros → CrossRatioFiniteness → BoundedGeneratorsWithCrossRatioValues → MonomialDependenceOfManyValues → Sub → DescentFromWronskianCrossRatios
def SpecialLinearContainmentReduction : Prop := AuxiliaryResults13 → DescentFromWronskianCrossRatios → KernelHeightBound → FrameBaseChangeExistence → WronskianLocusBaseChange → CrossRatioBaseChange → WronskianPointHeightBound → SectionCrossRatioHeightBound →
  HeightLeSumSingletonHeights → FlatnessWitnessHeightBound
def QuantitativeMatrixDescentReduction : Prop := AuxiliaryResults13 → DescentFromWronskianCrossRatios → OrbitRigidityStatement → FrameBaseChangeExistence → WronskianLocusBaseChange → CrossRatioBaseChange → CurveDescentToAlgebraicClosure

end ArithmeticCore.CurveModuli.IsometryClass
