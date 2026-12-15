/- Reading edition
Defines a weighted mass gap criterion and implications connecting it to auxiliary
polynomial existence for Witt matrices and a specialized nonvanishing condition over
infinite fields.
-/

import P.Arithmetic.P.PowerFourGrowthOffsets
import Q.AdditionalResults.P.ParameterChoiceForMassInequality
import Q.AdditionalResults.A.AuxiliaryPolynomialConstruction

open MvPolynomial
open scoped ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.GrowthParameters
open AuxiliaryTheory.CoordinateModels.WittPolynomials

def WeightedMassGap (n q c m l : ℕ) : Prop :=
  ∀ p : ℕ, 0 < p → ∀ T : ℕ, (m + 1) * (m + 2) * p ^ m ≤ T → ∃ x : ℝ≥0∞, 0 < x ∧ x < 1 ∧
    (q : ℝ≥0∞) * (∑ i : Fin n, WittAuxiliary.mass2 (m := m) x (WittAuxiliary.linearSlotWeight p)
        (fun a => WittAuxiliary.WittMultiIndex.wt (WittAuxiliary.copyWeight p i) a < l * T)
      + ∑ i : Fin n, WittAuxiliary.mass2 (m := m) x (WittAuxiliary.linearSlotWeight p)
          (fun a => (l + c) * T < WittAuxiliary.WittMultiIndex.wt (WittAuxiliary.copyWeight p i) a)
      + ∑' e : Fin n → ℕ, ∑ i0 : Fin n, WittAuxiliary.mass2 (m := m) x (WittAuxiliary.tailSlotWeight p)
          (fun a => (∀ i, l * T ≤ a (i, 0)) ∧ (l + c) * T + 2 * T * ∑ i,
              e i < WittAuxiliary.WittMultiIndex.wt (WittAuxiliary.copyTailWeight p i0) a))
    < WittAuxiliary.mass2 (n := n) (m := m) x (WittAuxiliary.linearSlotWeight p) (fun _ => True)

def PowerFourMassGapCriterion (n q b c' : ℕ) : Prop :=
  8 * q * n ≤ 2 ^ b → 8 * q * n * 2 ^ n * 2 ^ ((b + 1) * n) ≤ 2 ^ c' →
    ∀ l : ℕ, WeightedMassGap n q (b + 1 + 2 * c') (powerFourBound b l) l
def UniformPowerFourMassGap : Prop := ∀ n q b c' : ℕ, PowerFourMassGapCriterion n q b c'

def WittMatrixAuxiliaryExistence (n q c m l : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (T : ℕ), (m + 1) * (m + 2) * p ^ m ≤ T →
      ∀ (k : Type) [Field k] [CharP k p]
    (B' : Fin q → Matrix (Fin n) (Fin n) (WittVector p k)), ∃ P,
        WittAuxiliary.AuxVar B' m (l * T) ((l + c) * T) T P

def MatrixAuxiliaryOfMassGap : Prop := ∀ n q c m l : ℕ, WeightedMassGap n (q + 1) c m l → WittMatrixAuxiliaryExistence n q c m l

def NonzeroSizeBoundedExistence (s m l : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] [CharP K p] (r T : ℕ), r < p →
    (m + 1) * (m + 2) ≤ T → ∃ P, P ≠ 0 ∧ P ∈ hasSizeBound p K m r l T s

def SizeBoundedOfMatrixAuxiliary : Prop := ∀ c m l : ℕ, WittMatrixAuxiliaryExistence 2 3 c m l → NonzeroSizeBoundedExistence (c + 2) m l

end ArithmeticCore.E.GrowthParameters
