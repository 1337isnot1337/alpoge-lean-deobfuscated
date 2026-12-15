/- Reading edition
Defines quantifiers over curve data and many intermediate statements on rationality,
Newton bounds, local valuations, growth bases and obstruction radii, each paired with a
reduction implication, bundled into a frame facts structure.
-/

import P.SurfaceInequalities.P.PointCoordinatePrerequisites
import P.SurfaceInequalities.V.ValuationBoxStatements

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame

open Module ValuedFunctionFields NumberField Coordinates4 Polynomial Val
open scoped NNReal Classical

def ForallCurveData (p : ∀ (F K : Type) [Field F] [NumberField F] [Algebra F Qbar] [Field K] [Algebra Qbar K] (n : ℕ),
    GaloisEquivariantPlaneModel F K n → Prop) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Algebra F Qbar] [Field K] [Algebra Qbar K]
  [IsCurveFunctionField Qbar K] (n : ℕ) (C : GaloisEquivariantPlaneModel F K n), p F K n C

def ForallBranchFrame (p : ∀ (K : Type) [Field K] [Algebra Qbar K] (_ : Frame Qbar K) (s : ℕ), (Fin s → Qbar) → Prop) : Prop :=
  ∀ (K : Type) [Field K] [Algebra Qbar K] [IsCurveFunctionField Qbar K] (X : Frame Qbar K) (s : ℕ) (b : Fin s → Qbar),
    GoodReductionData X b → p K X s b

section

variable {F K : Type} [Field F] [Algebra F Qbar] [Field K] [Algebra Qbar K] {n : ℕ} (C : GaloisEquivariantPlaneModel F K n)
  (β : Valuation Qbar ℝ≥0) (X : Frame Qbar K) {s : ℕ} (b : Fin s → Qbar) (W : Finset ℕ) {g : ℕ}
  (G : ∀ w, Fin (dim g w) → K)

structure SectionPairData (N : ℕ) : Prop where
  branch : GoodReductionData X b
  points : PointBounds2 F b
  rat : C.IsDefinedOver F X.x
  le : indexWeight X + s ≤ N

def ActiveKeysBounded : Prop := ∀ w ∈ W, ∀ j c, ∀ ρ > 0, ∀ μ, IsGaussValuationAt β X.x c ρ μ → μ (G w j) * ρ ^ w ≤ 1

def HasUniformBoxBound (ν : ℕ) : Prop := ∀ i, ∃ Z : Finset ℝ, ∀ ρ > 0, ρ ∉ Z → ∀ μ, IsGaussValuationAt β X.x (b i) ρ μ →
  (∀ w ∈ W, ∀ j j', μ (G w j * X.D (G w j') - G w j' * X.D (G w j)) * ρ ^ (2 * w + 1) < 1) ∧
    ∀ j : Fin (dim g 2), ν ≤ j → μ (G 2 j) * ρ ^ 2 < 1

structure Good (ν : ℕ) : Prop where
  controlled_approx_of_same_point : ∀ w ∈ W, LocalCondition2 (valuationReal β) X b w (G w) 0
  low : ActiveKeysBounded β X W G
  thin : HasUniformBoxBound β X b W G ν

abbrev changeBasisFamily (c : ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F) (w : ℕ) (i : Fin (dim g w)) : K :=
  ∑ j, up (c w i j) • G w j

variable (F) in
def HasBoundedFinitePlaceApproximation [NumberField F] (N : ℕ) (B : ℝ) : Prop := ∃ κ : FinitePlace F → ℝ, 0 ≤ κ ∧
  (∀ S : Finset (FinitePlace F), ∑ l ∈ S, κ l ≤ B) ∧ ∀ l : FinitePlace F, l N.factorial = 1 →
    ∃ (v : AbsoluteValue Qbar ℝ) (t : ℝ), IsNonarchimedean v ∧ 0 < t ∧ (∀ a : F, v (up a) = l a ^ t) ∧
      ∀ w ∈ W, LocalCondition2 v X b w (G w) (t * κ l)

end

def RationalityFacts : Prop := ForallCurveData fun F K _ _ _ _ _ _ C =>
  (∀ X : Frame Qbar K, C.IsDefinedOver F X.x → ∀ γ φ, C.ρ γ (X.D φ) = X.D (C.ρ γ φ)) ∧
  (∀ (r : ℕ) (e : Fin r → K) (a : Fin r → Qbar), LinearIndependent Qbar e → (∀ i, C.IsDefinedOver F (e i)) →
    C.IsDefinedOver F (∑ i, a i • e i) → ∀ i, IsInBaseField F (a i)) ∧
  ∀ (r : ℕ) (a : Fin r → Qbar) (ψ : Fin r → K), LinearIndependent F a → (∀ i, C.IsDefinedOver F (ψ i)) →
    ∑ i, a i • ψ i = 0 → ∀ i, ψ i = 0
def RationalityFactsReduction : Prop := FunctionFieldInputs → PlaceProperties → RationalityFacts

def TraceDescentStatement : Prop := ForallCurveData fun F K _ _ _ _ _ _ C => ∀ (X : Frame Qbar K) (s N : ℕ) (b : Fin s → Qbar),
  SectionPairData C X b N → C.IsDefinedOver F (exists_conjugating X b) ∧ ∀ φ, C.IsDefinedOver F φ → TracePolyRepresents X φ → ∀ γ : Qbar ≃ₐ[F] Qbar,
    (translateWitt X φ).map (γ : Qbar →+* Qbar) = translateWitt X φ
def TraceDescentReduction : Prop := Val.BoxEstimates → TraceDescentStatement

def PairingRationalStatement : Prop := ForallCurveData fun F K _ _ _ _ _ _ C => ∀ (X : Frame Qbar K) (s N : ℕ) (b u : Fin s → Qbar),
  SectionPairData C X b N → (∀ (γ : Qbar ≃ₐ[F] Qbar) i j, γ (b i) = b j → γ (u i) = u j) →
    ∀ η ∈ X.R 2 0, C.IsDefinedOver F η → IsInBaseField F (pair2 X b u η)
def PairingRationalReduction : Prop := PlaceProperties → Val.BoxEstimates → TraceDescentStatement → PairingRationalStatement

def MainInputs2 : Prop := ∀ (K : Type) [Field K] [Algebra Qbar K] [IsCurveFunctionField Qbar K] (X : Frame Qbar K),
  (∀ g w : ℕ, genus2 Qbar K = g → 2 ≤ g → 2 ≤ w → finrank Qbar (X.R w 0) = dim g w ∧ ∀ e : Fin (dim g w) → K,
    Submodule.span Qbar (.range e) = X.R w 0 → LinearIndependent Qbar e) ∧
  (∀ w i : ℕ, ∀ φ ∈ X.R w 0, φ ^ i ∈ X.R (w * i : ℕ) 0) ∧
  ∀ Y : Frame Qbar K, Y.D X.x ≠ 0 ∧ (∀ u, Y.D u = Y.D X.x * X.D u) ∧ ∀ w : ℕ,
    (∀ φ, φ ∈ X.R w 0 ↔ φ * Y.D X.x ^ w ∈ Y.R w 0) ∧ (∀ A φ, IsScaledLogDerivativePower X A w φ → IsScaledLogDerivativePower Y A w (φ * Y.D X.x ^ w)) ∧
    ∀ (r : ℕ) (e : Fin r → K), Submodule.span Qbar (.range e) = X.R w 0 →
      Submodule.span Qbar (.range fun j => e j * Y.D X.x ^ w) = Y.R w 0
def WeightNormalizationAndRestrictionReduction : Prop := FunctionFieldInputs → MainInputs2

def GoodSplitFrameIndependence : Prop := ForallCurveData fun F K _ _ _ _ _ _ C => ∀ (X Y : Frame Qbar K) (g ν : ℕ) (l : FinitePlace F),
  C.IsDefinedOver F X.x → C.IsDefinedOver F Y.x → ExistsAdaptedRationalGenerators C X g l ν → ExistsAdaptedRationalGenerators C Y g l ν
def GoodSplitIndependenceReduction : Prop := RationalityFacts → MainInputs2 → GoodSplitFrameIndependence

def NewtonRootBoundStatement : Prop := ∀ (v : AbsoluteValue Qbar ℝ) (e p : ℕ → Qbar) (n : ℕ) (z : Qbar) (t : ℝ), 0 ≤ t → e 0 = 1 →
  (∀ j : ℕ, j * e j = -∑ i ∈ Finset.range j, e i * p (j - i)) → ∑ j ∈ Finset.range (n + 1), e j * z ^ (n - j) = 0 →
  (∀ i < n, v (p (i + 1)) ≤ t ^ (i + 1)) →
    ((∀ j : ℕ, v j = j) → v z ≤ n * t) ∧ (IsNonarchimedean v → v n.factorial * v z ≤ t)
def NewtonRootBound : Prop := NewtonRootBoundStatement

def PointNewtonRelation : Prop := ForallBranchFrame fun K _ _ X _ b => ∀ w : ℕ, ∀ φ ∈ X.R w 0, ∀ Q : Place5 Qbar K, Q.OrderAtLeast3 0 X.x →
  Q.val X.x ∉ Set.range b → Q.OrderAtLeast3 0 φ ∧ ∃ e : ℕ → Qbar, e 0 = 1 ∧
    (∀ j : ℕ, j * e j = -∑ i ∈ Finset.range j, e i * (translateWitt X ((φ * exists_conjugating X b ^ w) ^ (j - i))).eval (Q.val X.x)) ∧
    ∑ j ∈ Finset.range (indexWeight X + 1), e j * (Q.val φ * (∏ i, (Q.val X.x - b i)) ^ w) ^ (indexWeight X - j) = 0
def PointNewtonRelationReduction : Prop := FunctionFieldInputs → Val.BoxEstimates → TraceRecurrenceAndAnnihilation → PointNewtonRelation

def DiscMeanValueStatement : Prop := ∀ (N : ℕ) (α : ℝ), 0 ≤ α → ∃ A > (0 : ℝ), ∀ (p : ℂ[X]) (c : ℂ) (ρ : ℝ), p.natDegree ≤ N → 0 < ρ →
  ENNReal.ofReal (A * ‖p.eval c‖ ^ α * ρ ^ 2) ≤ ∫⁻ T in Metric.ball c ρ, ENNReal.ofReal (‖p.eval T‖ ^ α)
def DiscMeanValue : Prop := DiscMeanValueStatement

def ArchimedeanEvaluationBound : Prop := ∀ N m : ℕ, 0 < m → ∃ A : ℝ, 0 ≤ A ∧ ForallCurveData fun _ K _ _ _ _ _ _ C => ∀ (X Y : Frame Qbar K)
  (s : ℕ) (b : Fin s → Qbar) (σ : Qbar →+* ℂ), SectionPairData C Y b N → ∀ φ ∈ X.R m 0, HasUnitTraceIntegralBound C X σ m φ →
    ∀ Q : Place5 Qbar K, Q.OrderAtLeast3 0 Y.x → ∀ ρ > (0 : ℝ), (∀ j, ρ ≤ ‖σ (Q.val Y.x - b j)‖) →
      ‖σ (Q.val (φ * Y.D X.x ^ m))‖ * ρ ^ m ≤ Real.exp A
def ArchimedeanEvaluationBoundReduction : Prop := Val.BoxEstimates → MainInputs2 → NewtonRootBoundStatement → PointNewtonRelation → DiscMeanValueStatement → ArchimedeanEvaluationBound

def LocalValuationScaling : Prop := ForallBranchFrame fun K _ _ X _ _ => ∀ (v : AbsoluteValue Qbar ℝ) (β : Valuation Qbar ℝ≥0) (N : ℕ),
  ⇑v = valuationReal β → indexWeight X ≤ N → ∀ c, ∀ ρ > 0, ∀ μ, IsGaussValuationAt β X.x c ρ μ → LiesOverAbsoluteValue μ.valuationSubring v ∧
    (∀ a, μ (algebraMap Qbar K a) = β a) ∧ ∀ (w : ℕ) (φ : K),
    (IsScaledLogDerivativePower X μ.valuationSubring w φ → v N.factorial ^ (N ^ 2 * w) * (μ φ * ρ ^ w) ≤ 1) ∧
    (IsScaledLogDerivativePower X μ.valuationSubring.nonunits w φ → v N.factorial ^ (N ^ 2 * w) * (μ φ * ρ ^ w) < 1)
def LocalValuationScalingReduction : Prop := Val.BoxEstimates → LocalValuationScaling

def NonarchimedeanEvaluationBound : Prop := ForallBranchFrame fun K _ _ X _ b => ∀ (v : AbsoluteValue Qbar ℝ) (N m : ℕ), IsNonarchimedean v →
  indexWeight X ≤ N → ∀ φ ∈ X.R m 0, (∀ V : ValuationSubring K, LiesOverAbsoluteValue V v → IsScaledLogDerivativePower X V m φ) → ∀ Q : Place5 Qbar K, Q.OrderAtLeast3 0 X.x → ∀ ρ > (0 : ℝ),
    (∀ j, ρ ≤ v (Q.val X.x - b j)) → v N.factorial ^ (N ^ 2 * m + 1) * (v (Q.val φ) * ρ ^ m) ≤ 1
def NonarchimedeanEvaluationBoundReduction : Prop := Val.BoxEstimates → NewtonRootBoundStatement → PointNewtonRelation → LocalValuationScaling → NonarchimedeanEvaluationBound

def FiniteRadiiOfRestrictedValuationRings : Prop := ForallCurveData fun F K _ _ _ _ _ _ C => ∀ (X : Frame Qbar K) (s N : ℕ) (b : Fin s → Qbar)
  (β : Valuation Qbar ℝ≥0) (p : ℕ) (T : Finset (Set K)) (i : Fin s), SectionPairData C X b N → p ≠ 0 → β p < 1 →
    {ρ | 0 < ρ ∧ ∃ μ, IsGaussValuationAt β X.x (b i) ρ μ ∧ {φ ∈ μ.valuationSubring | C.IsDefinedOver F φ} ∈ T}.Finite
def FiniteRadiusSetReduction : Prop := Val.BoxEstimates → TraceDescentStatement → FiniteRadiiOfRestrictedValuationRings

def WronskianCondition : Prop := ForallBranchFrame fun K _ _ X _ _ => ∀ (β : Valuation Qbar ℝ≥0) (N w : ℕ), indexWeight X ≤ N →
  β N.factorial = 1 → ∀ c, ∀ ρ > 0, ∀ μ, IsGaussValuationAt β X.x c ρ μ → ∀ (θ φ ψ : K) (a a' : Qbar), θ ≠ 0 → μ θ * ρ ≤ 1 →
    μ (φ / θ ^ w) ≤ 1 → μ (ψ / θ ^ w) ≤ 1 → μ (φ / θ ^ w - algebraMap Qbar K a) < 1 →
    μ (ψ / θ ^ w - algebraMap Qbar K a') < 1 → μ (φ * X.D ψ - ψ * X.D φ) * ρ ^ (2 * w + 1) < 1
def WronskianCriterionReduction : Prop := Val.BoxEstimates → WronskianCondition

def ControlledApproxCriterion : Prop := ForallBranchFrame fun K _ _ X _ b => ∀ (v : AbsoluteValue Qbar ℝ) (β : Valuation Qbar ℝ≥0)
  (N w r p : ℕ) (e : Fin r → K), ⇑v = valuationReal β → indexWeight X ≤ N → v N.factorial = 1 → p ≠ 0 → v p < 1 → 0 < w →
  LinearIndependent Qbar e → Submodule.span Qbar (.range e) = X.R w 0 →
  (∀ j c, ∀ ρ > 0, ∀ μ, IsGaussValuationAt β X.x c ρ μ → μ (e j) * ρ ^ w ≤ 1) →
  (∀ (a : Fin r → Qbar) (U : Finset K), (∀ j, v (a j) ≤ 1) → (∃ j, v (a j) = 1) → ∃ V, LiesOverAbsoluteValue V v ∧
    ∀ u ∈ U, (X.D u / u) ^ w / ∑ j, a j • e j ∈ V) → LocalCondition2 v X b w e 0
def ControlledApproxReduction : Prop := Val.BoxEstimates → ControlledApproxCriterion

def GrowthBasisExistence : Prop := ForallCurveData fun F K _ _ _ _ _ _ C => ∀ (X : Frame Qbar K) (s N g ν : ℕ) (b : Fin s → Qbar)
  (l : FinitePlace F) (W : Finset ℕ), SectionPairData C X b N → genus2 Qbar K = g → 2 ≤ g → (∀ w ∈ W, 2 ≤ w) →
  l N.factorial = 1 → ExistsAdaptedRationalGenerators C X g l ν → ∃ G : ∀ w, Fin (dim g w) → K, (∀ w ∈ W, ∀ j, C.IsDefinedOver F (G w j)) ∧
    ∀ v β, IsCompatible6 v l → ⇑v = valuationReal β → Good β X b W G ν
def GrowthBasisReduction : Prop := PlaceProperties → MainInputs2 → LocalValuationScaling → FiniteRadiiOfRestrictedValuationRings → WronskianCondition → ControlledApproxCriterion → GrowthBasisExistence

def GrowthStableUnderPerturbation : Prop := ForallBranchFrame fun K _ _ X _ b => ∀ (β : Valuation Qbar ℝ≥0) (W : Finset ℕ) (g ν : ℕ)
  (G G' : ∀ w, Fin (dim g w) → K), 2 ∈ W → Good β X b W G ν → (∀ w ∈ W, ∃ A : Matrix (Fin (dim g w)) (Fin (dim g w)) Qbar,
    (∀ i j, β (A i j) < 1) ∧ ∀ i, G' w i = G w i + ∑ j, A i j • G w j) → Good β X b W G' ν
def GrowthPerturbationReduction : Prop := Val.BoxEstimates → GrowthStableUnderPerturbation

def ObstructionFiniteRadii : Prop := ForallBranchFrame fun K _ _ X _ b => ∀ (β : Valuation Qbar ℝ≥0) (g ν n₀ n₁ : ℕ)
  (G : ∀ w, Fin (dim g w) → K) (q : Qbar), 0 < n₀ → Odd n₁ → β q < 1 → Good β X b (auxiliaryWeights n₀ n₁) G ν →
    ∀ η ∈ quadraticMultiplierSet (valuationReal β) X n₀ n₁ G q ν, η ∈ X.R 2 0 ∧ ∀ i, {ρ | 0 < ρ ∧ 1 ≤ auxiliaryImage (valuationReal β) X b 2 η (b i) ρ}.Finite
def ObstructionRadiiReduction : Prop := Val.BoxEstimates → MainInputs2 → ObstructionFiniteRadii

def ObstructionRationalDescent : Prop := ForallCurveData fun F K _ _ _ _ _ _ C => ∀ (X : Frame Qbar K) (g ν n₀ n₁ : ℕ)
  (G : ∀ w, Fin (dim g w) → K) (q : F) (v : AbsoluteValue Qbar ℝ) (l : FinitePlace F), C.IsDefinedOver F X.x → IsCompatible6 v l →
  (∀ w ∈ auxiliaryWeights n₀ n₁, ∀ j, C.IsDefinedOver F (G w j)) → ∀ η ∈ quadraticMultiplierSet v X n₀ n₁ G (up q) ν,
    η ∈ linearCombinations (k := Qbar) v {η' ∈ quadraticMultiplierSet v X n₀ n₁ G (up q) ν | C.IsDefinedOver F η'}
def ObstructionDescentReduction : Prop := PlaceProperties → RationalityFacts → ObstructionRationalDescent

def GrowthParametersAtPlace : Prop := ForallCurveData fun F K _ _ _ _ _ _ C => ∀ (P : PrimeUniformizerData F) (X : Frame Qbar K) (s r N g ν n₀ n₁ : ℕ)
  (b : Fin s → Qbar) (u : Fin r → Fin s → Qbar) (η : ℝ) (G : ∀ w, Fin (dim g w) → K) (q : F)
  (v : AbsoluteValue Qbar ℝ) (β : Valuation Qbar ℝ≥0) (l : FinitePlace F), SectionPairData C X b N → AdmissibleCoords F b u η →
  0 < n₀ → Odd n₁ → IsCompatible6 v l → ⇑v = valuationReal β → q ≠ 0 → l q < 1 → (∀ w ∈ auxiliaryWeights n₀ n₁, ∀ j, C.IsDefinedOver F (G w j)) →
  Good β X b (auxiliaryWeights n₀ n₁) G ν → ApproximationCondition v X b n₀ n₁ G (up q) ν u 0 (Real.log (v (up (P.π l / P.p l))))
def GrowthParametersReduction : Prop := Val.BoxEstimates → LogMinorBounds → PairingRationalStatement → ObstructionFiniteRadii → ObstructionRationalDescent → GrowthParametersAtPlace

def OpenGrowthNeighborhood : Prop := ForallCurveData fun F K _ _ _ _ _ _ C => ∀ (X : Frame Qbar K) (s N g ν : ℕ) (b : Fin s → Qbar)
  (l : FinitePlace F) (W : Finset ℕ) (e : ∀ w, Fin (dim g w) → K) (v₀ : AbsoluteValue Qbar ℝ) (t κ : ℝ),
  SectionPairData C X b N → genus2 Qbar K = g → 2 ≤ g → (∀ w ∈ W, 2 ≤ w) → 2 ∈ W → l N.factorial = 1 → ExistsAdaptedRationalGenerators C X g l ν →
  (∀ w ∈ W, ∀ j, C.IsDefinedOver F (e w j)) → IsNonarchimedean v₀ → 0 < t → 0 ≤ κ → (∀ a : F, v₀ (up a) = l a ^ t) →
  (∀ w ∈ W, LocalCondition2 v₀ X b w (e w) (t * κ)) → ∃ c₀ : ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F,
    (∀ w i j, l (c₀ w i j) ≤ Real.exp κ) ∧ ∀ c : ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F,
      (∀ w ∈ W, ∀ i j, l (c w i j - c₀ w i j) < Real.exp (-κ)) →
        (∀ w ∈ W, (c w).det ≠ 0) ∧ ∀ v β, IsCompatible6 v l → ⇑v = valuationReal β → Good β X b W (changeBasisFamily e c) ν
def OpenGrowthReduction : Prop := Val.BoxEstimates → RationalityFacts → MainInputs2 → GrowthBasisExistence → GrowthStableUnderPerturbation → OpenGrowthNeighborhood

def DeltaThresholdCharacterization : Prop := ∀ d : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ForallCurveData fun F K _ _ _ _ _ _ C => finrank ℚ F ≤ d → ∀ (P : PrimeUniformizerData F)
  (X : Frame Qbar K) (s r N g n₀ n₁ : ℕ) (b : Fin s → Qbar) (u : Fin r → Fin s → Qbar) (η B : ℝ)
  (e : ∀ w, Fin (dim g w) → K) (S : Finset (FinitePlace F)) (ν : FinitePlace F → Fin g), SectionPairData C X b N →
  AdmissibleCoords F b u η → genus2 Qbar K = g → 2 ≤ g → 2 ≤ n₀ → 2 ≤ n₁ → Odd n₁ → (∀ w ∈ auxiliaryWeights n₀ n₁, ∀ j, C.IsDefinedOver F (e w j)) →
  HasBoundedFinitePlaceApproximation F X b (auxiliaryWeights n₀ n₁) e N B → (∀ l ∈ S, l N.factorial = 1 ∧ ExistsAdaptedRationalGenerators C X g l (ν l)) →
  ∃ (c : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F) (q : F), q ≠ 0 ∧
    ht (fun _ : Fin g => up q) ≤ A * (B + ∑ l ∈ S, logAbsNorm l + logAbsDiscriminant2 F + 1) ∧
    (∀ k, ∀ w ∈ auxiliaryWeights n₀ n₁, (c k w).det ≠ 0 ∧
      ∀ i, ht (fun j => up (c k w i j)) ≤ A * (B + ∑ l ∈ S, logAbsNorm l + logAbsDiscriminant2 F + 1)) ∧
    ∀ l ∈ S, l q = l (P.π l) ∧ ∀ v, IsCompatible6 v l →
      ApproximationCondition v X b n₀ n₁ (changeBasisFamily e (c (ν l))) (up q) (ν l) u 0 (Real.log (v (up (P.π l / P.p l))))
def DeltaThresholdReduction : Prop := PlaceProperties → Val.BoxEstimates → GrowthParametersAtPlace → OpenGrowthNeighborhood → DeltaThresholdCharacterization

structure FrameFacts : Prop where
  form : MainInputs2
  liftBound : GoodSplitFrameIndependence
  eq : PointNewtonRelation
  inf : ArchimedeanEvaluationBound
  fin : NonarchimedeanEvaluationBound
  delta_threshold_characterization_holds : DeltaThresholdCharacterization

end ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame
