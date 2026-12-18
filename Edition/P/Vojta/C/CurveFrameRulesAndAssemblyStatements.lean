/- Reading edition
Collects definitions and Prop-valued statements, without proof: the input
bundles EffectiveFormInputs and AuxiliaryHypotheses, the curve definability
rules CurveDefinabilityRules, the countability assertions DirectionalRigidity,
existsAdmissibleFrame, placeEnumerationBound, Lift to a complex
PlaneCurveField, and the ratio rules matrixHeightRatioRules, weightRatioRule,
layoutLogRatioRule and frameGramLogRatioRule. It then states implication
propositions assembling these inputs, ending in curveInterpolationStatement,
wideScaleStatement and finalAssemblyStatement.

Name warnings. BasePointFreePencilTrick contains no pencil and no
base-point-free hypothesis: it bundles UniformlyFilteredDefinable for the curve
family, definability of the frame point and parameters, and a
ShiftChainCondition; its field card is that ShiftChainCondition, not a
cardinality. PointedCurveExistence is only the index type
Σ w : auxiliaryWeights n₀ n₁, Fin (dim g w), with no pointed curve and no
existence assertion. DirectionalRigidity asserts countability only, with no
direction or rigidity conclusion. Several field names do not match their
types: EffectiveFormInputs.liftData5 : DefinableComplexFunctions and
.coordinateForm : PlaneCurveCoordinateFacts; AuxiliaryHypotheses
.point_bound_inputs : GaloisBasis, .orderData2 : DimensionFormula2 and
.extendByZero8 : HasBoundedFibers.BoxEstimates; and in CurveDefinabilityRules,
vanishing_weights concludes IsEvaluationBound while
tower_submodules_polynomial_directions concludes IsTangentCondition.
-/

import P.Vojta.C.CurveFunctionFieldDefinabilityInterface
import P.Vojta.H.HeightBoundStatementsAndImplications
import P.SurfaceInequalities.B.BmyEffectiveInputStatements
import P.SurfaceInequalities.W.WeightSetsBoxesAndHeightBounds
import P.SurfaceInequalities.M.MinorDataForWronskianHeights

noncomputable section

set_option linter.unusedVariables false

namespace ArithmeticCore.Vojta

open Module ValuedFunctionFields IntermediateField Coordinates4 BogomolovMiyaokaYauTheory BogomolovMiyaokaYauTheory.CyclicGraphData BogomolovMiyaokaYauTheory.HasBoundedFibers
open BogomolovMiyaokaYauTheory.HasDefinableGraph (weightedMaxMinor distortionFactor weightedCramerRatio)
open scoped Classical

structure EffectiveFormInputs : Prop where
  defs : DefinableLogic
  liftData5 : DefinableComplexFunctions
  closingBound : CountableDefinableFinite
  functionDegree : degreeAxiomsHold
  form : frameDifferentialAxiomsHold
  coeff_bounds2 : planeModelDegreeBounds
  coordinateForm : PlaneCurveCoordinateFacts
  fn : DefinableFieldArithmetic
  pl : DefinablePlaceQuantifiers
  cur : DefinableCurveFamilies
  alg : AlgebraicClosureRules
  mon : RatioClosureRules
  trop : LogRatioClosureRules
  height : AlgebraicMapHeightBound
  clear : CommonDenominatorBound2
  transfer : LowerBoundOfNonnegativeFirstMoment

structure AuxiliaryHypotheses : Prop where
  point_bound_inputs : GaloisBasis
  orderData2 : DimensionFormula2
  val : Val.BoxEstimates
  place : TangentFrame.PlaceProperties
  term : HasDefinableGraph.BoxEstimates
  extendByZero8 : HasBoundedFibers.BoxEstimates

instance : HasSize AuxiliaryParameters2 := ⟨fun S => S.g + S.n₀ + S.n₁ + S.A + S.m + S.s + S.r + S.M + S.M' + S.M₁ + S.L + S.L' + S.L₁⟩

section
variable {k K : Type} [Field k] [Field K] [Algebra k K]

def ImportedModel {n : ℕ} (a : Fin (n + 1) × Fin (n + 1) → k) (z : Fin 2 → K) : Prop :=
  a ≠ 0 ∧ ∑ t, a t • (z 0 ^ (t.1 : ℕ) * z 1 ^ (t.2 : ℕ)) = 0

def IsSmallOrPlaceValue (N : ℕ) (X : Frame k K) {s : ℕ} (b : Fin s → k) : Prop :=
  ∀ i, (∃ n ≤ N, b i = (n : ℕ)) ∨ ∃ y : Place5 k K, y.OrderAtLeast3 0 X.x ∧ X.K y ≠ 0 ∧ y.val X.x = b i

end

abbrev PointedCurveExistence (g n₀ n₁ : ℕ) : Type := Σ w : auxiliaryWeights n₀ n₁, Fin (dim g w)

structure BasePointFreePencilTrick (Γ : GaussianRayAgreement) (C : ∀ π, Γ.X π → PlaneCurveField) (X : ∀ π x, Frame ℂ (C π x).K) (s : Γ.P → ℕ)
    (b : ∀ π, Γ.X π → Fin (s π) → ℂ) : Prop where
  cur : UniformlyFilteredDefinable Γ C
  x : definableFunctionFamily Γ C fun π x => (X π x).x
  card : ShiftChainCondition s
  parameterCoords : IsDefinableFamily Γ (fun π => Fin (s π)) b

structure CurveDefinabilityRules : Prop where
  model {Γ : GaussianRayAgreement} {C} {n : Γ.P → ℕ} {a} : UniformlyFilteredDefinable Γ C → ShiftChainCondition n → IsDefinableFamily Γ (fun π => Fin (n π + 1) × Fin (n π + 1)) a →
    UniformlyDefinable Γ fun π x => ImportedModel (a π x) (C π x).z
  branch {Γ C X s b} : BasePointFreePencilTrick Γ C X s b → UniformlyDefinable Γ fun π x => GoodReductionData (X π x) (b π x)
  exact {Γ : GaussianRayAgreement} {C X s b} {N : Γ.P → ℕ} : BasePointFreePencilTrick Γ C X s b → ShiftChainCondition N → UniformlyDefinable Γ fun π x => IsSmallOrPlaceValue (N π) (X π x) (b π x)
  progressionPlaces {Γ : GaussianRayAgreement} {C X s b} {L M : Γ.P → ℕ} {Q} : BasePointFreePencilTrick Γ C X s b → ShiftChainCondition L → ShiftChainCondition M →
    uniformlyDefinablePlaces Γ C (fun π => Fin (M π)) Q → UniformlyDefinable Γ fun π x => Set.range (Q π x) = progressionPlaces (X π x) (b π x) (L π)
  vanishing_weights {Γ : GaussianRayAgreement} {C X s b} {w L : Γ.P → ℕ} : BasePointFreePencilTrick Γ C X s b → ShiftChainCondition L →
    UniformlyDefinable Γ fun π x => IsEvaluationBound (X π x) (s π) (w π) (L π)
  basis {Γ : GaussianRayAgreement} {C X s b} {w r : Γ.P → ℕ} {f} : BasePointFreePencilTrick Γ C X s b → ShiftChainCondition w → ShiftChainCondition r →
    uniformlyDefinableFunctions Γ C (fun π => Fin (r π)) f → UniformlyDefinable Γ fun π x => IsSectionBasis (X π x) (w π) (f π x)
  pair {Γ : GaussianRayAgreement} {C X s b u φ} : BasePointFreePencilTrick Γ C X s b → IsDefinableFamily Γ (fun π => Fin (s π)) u → definableFunctionFamily Γ C φ →
    (∀ π x, GoodReductionData (X π x) (b π x) ∧ φ π x ∈ (X π x).R 2 0) → IsDefinableValue Γ fun π x => pair2 (X π x) (b π x) (u π x) (φ π x)
  fixed {Γ : GaussianRayAgreement} {C X s b} {g n₀ n₁ N : Γ.P → ℕ} {e : ∀ π x w, Fin (dim (g π) w) → (C π x).K} :
    BasePointFreePencilTrick Γ C X s b → ShiftChainCondition g → ShiftChainCondition n₀ → ShiftChainCondition n₁ → ShiftChainCondition N →
    (uniformlyDefinableFunctions Γ C (fun π => PointedCurveExistence (g π) (n₀ π) (n₁ π)) fun π x j => e π x j.1 j.2) →
      UniformlyDefinable Γ fun π x => IsNormalizedFrameData (g π) (n₀ π) (n₁ π) (N π) (N π) (C π x).z (X π x) (b π x) (e π x)
  definable_exists_frame_family {Γ : GaussianRayAgreement} {C} {s g n₀ n₁ N : Γ.P → ℕ} {b : ∀ π, Γ.X π → Fin (s π) → ℂ}
    {R : ∀ π x, Frame ℂ (C π x).K → (PointedCurveExistence (g π) (n₀ π) (n₁ π) → (C π x).K) → Prop} : UniformlyFilteredDefinable Γ C → ShiftChainCondition s →
    IsDefinableFamily Γ (fun π => Fin (s π)) b → ShiftChainCondition g → ShiftChainCondition n₀ → ShiftChainCondition n₁ → ShiftChainCondition N → (∀ (Γ' : GaussianRayAgreement) (ρ : Hom Γ' Γ)
      (X : ∀ π x, Frame ℂ (ρ.pullback5 C π x).K) (e : ∀ π x w, Fin (dim (g (ρ.par π)) w) → (ρ.pullback5 C π x).K),
      (definableFunctionFamily Γ' (ρ.pullback5 C) fun π x => (X π x).x) → (uniformlyDefinableFunctions Γ' (ρ.pullback5 C)
        (fun π => PointedCurveExistence (g (ρ.par π)) (n₀ (ρ.par π)) (n₁ (ρ.par π))) fun π x j => e π x j.1 j.2) →
      (∀ π x, IsNormalizedFrameData (g (ρ.par π)) (n₀ (ρ.par π)) (n₁ (ρ.par π)) (N (ρ.par π)) (N (ρ.par π)) (ρ.pullback5 C π x).z (X π x)
        (b _ (ρ.pt x)) (e π x)) → UniformlyDefinable Γ' fun π x => R _ (ρ.pt x) (X π x) fun j => e π x j.1 j.2) →
      UniformlyDefinable Γ fun π x => ∃ X e, IsNormalizedFrameData (g π) (n₀ π) (n₁ π) (N π) (N π) (C π x).z X (b π x) e ∧
        R π x X fun j => e j.1 j.2
  tower_submodules_polynomial_directions {Γ : GaussianRayAgreement} {s r n' a : Γ.P → ℕ} {b} {u : ∀ π, Γ.X π → Fin (r π) → Fin (s π) → ℂ}
    (p : ∀ π, Fin (n' π) → MvPolynomial (Fin (s π)) ℤ) : ShiftChainCondition s → ShiftChainCondition r → ShiftChainCondition n' → ShiftChainCondition a →
    (∀ π j, polynomialSize3 (p π j) ≤ a π) → IsDefinableFamily Γ (fun π => Fin (s π)) b →
    (IsDefinableFamily Γ (fun π => Fin (r π) × Fin (s π)) fun π x j => u π x j.1 j.2) → UniformlyDefinable Γ fun π x => IsTangentCondition (p π) (b π x) (u π x)

def DirectionalRigidity : Prop := forAllCurveFunctionFields fun k K _ _ _ => ∀ (z : Fin 2 → K) (g n₀ n₁ N s : ℕ),
  {X : Frame k K | ∃ (j : Fin 2) (l l' : ℕ), X.x = l' + (z j - l)⁻¹}.Countable ∧ ∀ X : Frame k K,
    {b : Fin s → k | IsSmallOrPlaceValue N X b}.Countable ∧ ∀ b : Fin s → k, {f : PointedCurveExistence g n₀ n₁ → K |
      ∃ e, IsNormalizedFrameData g n₀ n₁ N N z X b e ∧ f = fun j => e j.1 j.2}.Countable

def existsAdmissibleFrame : Prop := ∃ c : ℕ × ℕ × ℕ → ℕ, ShiftChainCondition c ∧ ∀ (K : Type) [Field K] [Algebra Qbar K] [IsCurveFunctionField Qbar K]
  (z : Fin 2 → K) (G : MvPolynomial (Fin 2) Qbar) (g n n₀ n₁ N : ℕ), SmoothCurveData.IsBoundedPlanePresentation n z G → genus2 Qbar K = g →
  2 ≤ g → 2 ≤ n₀ → 2 ≤ n₁ → c (n, n₀, n₁) ≤ N → ∃ (X : Frame Qbar K) (s : ℕ) (b : Fin s → Qbar)
    (e : ∀ w, Fin (dim g w) → K), IsSmallOrPlaceValue N X b ∧ IsNormalizedFrameData g n₀ n₁ N N z X b e

def placeEnumerationBound : Prop := Val.ForAllCoveredFrames fun k K _ _ _ X s b => ∀ L, ∃ M ≤ s * s * (L + 1) * indexWeight X,
  ∃ Q : Fin M → Place5 k K, Set.range Q = progressionPlaces X b L

def Lift : Prop := ∀ (K : Type) [Field K] [Algebra Qbar K] [IsCurveFunctionField Qbar K] (z : Fin 2 → K) (X : Frame Qbar K),
  adjoin Qbar (Set.range z) = ⊤ → ∃ (σ : Qbar →+* ℂ) (C : PlaneCurveField) (j : K →+* C.K) (X' : Frame ℂ C.K)
    (sp : Place5 Qbar K → Place5 ℂ C.K), C.z = j ∘ z ∧ X'.x = j X.x ∧
    EventuallyGeneratingHom (pure () : Ultrafilter Unit) (F := fun _ => C.K) (fun _ => σ) (fun _ => j) ∧
    PlaceSpecialization2 (pure () : Ultrafilter Unit) (F := fun _ => C.K) (fun _ => σ) (fun _ => j) (fun _ => sp) ∧
    (∀ (n : ℕ) (a : Fin (n + 1) × Fin (n + 1) → Qbar), ImportedModel a z → ImportedModel (σ ∘ a) C.z ∧ C.HasBoundedRelation3 (2 * n)) ∧
    ∀ (N s : ℕ) (b : Fin s → Qbar), IsSmallOrPlaceValue N X b → IsSmallOrPlaceValue N X' (σ ∘ b)

def matrixHeightRatioRules : Prop := ∀ (P : Type) [HasSize P] (V J : P → Type) (r : P → ℕ)
  (A : ∀ π (τ : ValuedPoint (V π)), Matrix (Fin (r π)) (J π) τ.k) (ω : ∀ π, ValuedPoint (V π) → J π → ℝ), ShiftChainCondition r → IsAdmissible8 J →
  (ForallComputablePullback (fun π => Fin (r π) × J π) fun _ _ ρ j => IsRegularFamily2 (fun π => V (ρ π)) fun π τ => A (ρ π) τ (j π).1 (j π).2) →
  (ForallComputablePullback J fun _ _ ρ j => IsRatioOfValuationSuprema (fun π => V (ρ π)) fun π τ => ω (ρ π) τ (j π)) →
    (IsRatioOfValuationSuprema V fun π τ => weightedMaxMinor τ.v (A π τ) (ω π τ)) ∧ (IsRatioOfValuationSuprema V fun π τ => distortionFactor τ.v (A π τ) (ω π τ)) ∧
      ∀ p : ∀ π (τ : ValuedPoint (V π)), Fin (r π) → τ.k, IsAlgebraicFamily V (fun π => Fin (r π)) p →
        IsRatioOfValuationSuprema V fun π τ => weightedCramerRatio τ.v (A π τ) (ω π τ) (p π τ)

def weightRatioRule : Prop := ∀ (P : Type) [HasSize P] (V : P → Type) (s M w : P → ℕ) (b : ∀ π, Fin (s π) → V π)
  (ξ : ∀ π, Fin (M π) → V π) (j : ∀ π, Fin (M π)), ShiftChainCondition s → ShiftChainCondition w →
    IsRatioOfValuationSuprema V fun π τ => wt τ.v (fun i => τ.φ (b π i)) (fun i => τ.φ (ξ π i)) (w π) (j π)

def layoutLogRatioRule : Prop := ∀ (P : Type) [HasSize P] (V : P → Type) (S : P → AuxiliaryParameters2) (z : ∀ π, AuxiliaryCoordinates2 (V π) (S π)) (J : P → ℕ),
  ShiftChainCondition S → ShiftChainCondition J → IsLogRatioDefinable V fun π τ => ((z π).map τ.φ).volumeDeficit2 (J π) τ.v

def frameGramLogRatioRule : Prop := ∀ (P : Type) [HasSize P] (V : P → Type) (g s M : P → ℕ)
  (z : ∀ π, ActiveKeysBounded.FrameGramIdentities.FrameEvaluationMatrices (V π) (g π) (s π) (M π)), ShiftChainCondition g → ShiftChainCondition s → ShiftChainCondition M →
    (IsLogRatioDefinable V fun π τ => ((z π).map τ.φ).hSecondRow τ.v) ∧ (IsLogRatioDefinable V fun π τ => ((z π).map τ.φ).logGap τ.v) ∧
      IsLogRatioDefinable V fun π τ => ((z π).map τ.φ).parameterExtension τ.v

def curveRulesStatement : Prop := AuxiliaryHypotheses → EffectiveFormInputs → CurveDefinabilityRules
def MainImplication2 : Prop := AuxiliaryHypotheses → EffectiveFormInputs → DirectionalRigidity
def frameExistenceStatement : Prop := AuxiliaryHypotheses → EffectiveFormInputs → CurveDefinabilityRules → Lift → existsAdmissibleFrame
def placeEnumerationStatement : Prop := AuxiliaryHypotheses → EffectiveFormInputs → placeEnumerationBound
def liftStep5 : Prop := AuxiliaryHypotheses → Lift
def matrixRulesStatement : Prop := AlgebraicClosureRules → RatioClosureRules → matrixHeightRatioRules ∧ weightRatioRule
def layoutRuleStatement : Prop := AlgebraicClosureRules → RatioClosureRules → LogRatioClosureRules → matrixHeightRatioRules → weightRatioRule → layoutLogRatioRule
def gramRuleStatement : Prop := AlgebraicClosureRules → RatioClosureRules → LogRatioClosureRules → matrixHeightRatioRules → weightRatioRule → frameGramLogRatioRule
def curveInterpolationStatement : Prop := AuxiliaryHypotheses → EffectiveFormInputs → CurveDefinabilityRules → DirectionalRigidity → existsAdmissibleFrame → placeEnumerationBound → Lift → matrixHeightRatioRules → weightRatioRule → CyclicGraphData.CurveInterpolation
def wideScaleStatement : Prop := AuxiliaryHypotheses → EffectiveFormInputs → WeightedLocalEstimates → GlobalBoundOfLocalDrop → CurveDefinabilityRules → DirectionalRigidity → placeEnumerationBound → Lift → layoutLogRatioRule →
  CyclicGraphData.IsAdmissible9.WideScaleLowerBound
def finalAssemblyStatement : Prop := AuxiliaryHypotheses → EffectiveFormInputs → BranchNormAgreement → ActiveKeysBounded.FrameSlopeInequality → ActiveKeysBounded.WronskianCondition → ActiveKeysBounded.ApproximateDeterminantBound → CurveDefinabilityRules → DirectionalRigidity → placeEnumerationBound → Lift →
  frameGramLogRatioRule → CyclicGraphData.CurveInterpolation → ActiveKeysBounded.SegmentOutputBound2

end ArithmeticCore.Vojta
