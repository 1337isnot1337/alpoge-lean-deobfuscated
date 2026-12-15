/- Reading edition
Defines conditions for rounded parameters and balanced degrees together with statements
governing tuple selection, rule system well-formedness, product weights and coordinate
weight bounds.
-/

import P.Arithmetic.C.CoordinateVanishingRuleConstruction
import P.Arithmetic.R.RuleCoordinatesAndDimensionComparison
import P.Arithmetic.S.StageSubmoduleDefinition

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.ConstantTuple2.CoordinateVanishing
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
open AuxiliaryTheory.CoordinateModels (LatticeExpression dimensionGain)
open ArithmeticCore.E

variable [Size2]

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

def RoundedParameters (x : RuleParameters2 ι φ s k) (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) : Prop :=
  (∀ (i : Fin s) (f : φ), x.2.2.2 i f = true → (x.2.2.1 i f : ℕ) = g i f ∧ 1 ≤ g i f) ∧
  (∀ l, τ l + hEvalAux7 k / k ≤ coordinateWeight5 x l ∧ (coordinateWeight5 x l : ℝ) ≤ τ l + hEvalAux7 k / k + 3 / Size2.sz k) ∧
  (∀ i : Fin s, γ i + 2 * hEvalAux7 k ≤ roundedGamma x i)

open Classical in
def StageWeightedGapBounds (x : RuleParameters2 ι φ s k) (dq : Fin s → φ → ℝ) : Prop :=
  (∀ (i : Fin s) (f : φ), x.2.2.2 i f = true → 0 ≤ dq i f) ∧
  (∀ i : Fin s, adjustedWeightThreshold k s (i + 1) (roundedGamma x i) + growthScale k s (i + 1) * hEvalAux7 k ≤
      ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
          dq i f * nonnegativeOffsetGap k s (i + 1) (x.2.2.1 i f)) ∧
  (∀ i : Fin s, ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
      dq i f * nonnegativeOffsetGap k s (i + 1) (x.2.2.1 i f) ≤ growthScale k s (i + 1) * (k : ℝ) ^ 2 / 3)
end

def TupleRuleSystemsWellFormed : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → ScaleBounds3 ι κ φ n s k →
  k < Size2.sz k ∧ ∀ x : RuleParameters2 ι φ s k, (Auxiliary4 ι κ φ n s k x).WellFormed

def BalancedTupleSelection : Prop := ∀ (ι φ : Type) [Fintype ι] [Fintype φ] (s k : ℕ), Fintype.card ι ≤ k →
    Fintype.card φ ≤ k → 1 ≤ k →
  s ≤ k → ∀ (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (weights23 : ℕ → φ → ℝ),
      (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, (∀ f, g j f ≤ k ∧ 0 ≤ weights23 j f ∧ weights23 j f ≤ 1 / 4) ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ ∑ f,
        g j f * weights23 j f) →
    ∃ x : RuleParameters2 ι φ s k, RoundedParameters x g τ γ ∧ StageWeightedGapBounds x (fun i f => weights23 i f) ∧
      ∀ (i : Fin s) (f : φ), x.2.2.2 i f = true ↔ (1 ≤ g i f ∧ 1 / (Size2.sz k : ℝ) ≤ weights23 i f)

def StageProductWeightEstimate : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (x : RuleParameters2 ι φ s k) (p : ℕ) [Fact p.Prime] (N : ℝ),
    RoundedParameters x g τ γ → (Size2.sz k : ℝ) ≤ N →
        ∀ (i : Fin s) (m : ℕ) (P : Fin m → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n)),
    (m : ℝ) ≤ growthScale k s (i + 1) * N → (∀ a, P a ∈ weightAtMost p _ _ 1 k ⊓ weightAtMost p _ _ τ (γ i)) →
    ∀ R : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ φ n s),
        R ∈ weightAtMost p _ _ (indicatorWeight2 (stageSlots2 κ i)) (stageError k s (i + 1) * N) →
      (∏ a, copyIndex (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈
        weightBelow p (coordinateDepth ι κ φ n s) (PrimeCoordinates.PrimeFieldClosure p) (fun l => (stageWeight3 κ x i l : ℝ))
                (adjustedWeightThreshold k s (i + 1) (roundedGamma x i) * N)

def TupleWeightsAtMostOne : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ)
    (x : RuleParameters2 ι φ s k), 1 ≤ k →
  ∀ l, (Auxiliary4 ι κ φ n s k x).τ l ≤ 1

end ArithmeticCore.ConstantTuple2.CoordinateVanishing
