/- Reading edition
States propositions bounding tower exponentials, constant sequences and lattice counts by
Ackermann function values ack 12 (g+5), and packages their combination into a single bound
at level r+15.
-/

import P.AbelianHeights.T.ThetaTransformationMultiplierStatementsPart2
import P.AbelianHeights.Q.QuarticNormalizationAssemblyPart2
import P.AbelianHeights.A.AckermannHeightBoundAssembly
import P.Periods.S.SiegelReductionDefinitions


noncomputable section

namespace ArithmeticCore.AbelianHeights2

open FaltingsHeightBounds

def TowerPowLeAck : Prop :=
  ∀ x : ℕ, 2 ^ 2 ^ 2 ^ (x + 2) ≤ ack 4 (x + 5)

def PowLeAckShift : Prop :=
  ∀ r x a j : ℕ, a ≤ ack r x → a ^ 2 ^ j ≤ ack (r + 3 * j) x

def ConstantLeThreePow : Prop :=
  ∀ g : ℕ, ThetaLinearIndependence.expAbsLatticeSum g ≤ 3 ^ g

def ConstantLowerBound : Prop :=
  ∀ g : ℕ, 1 / (2 : ℝ) ^ (2 * g * g + g + 1) ≤ siegelDomainConstant g

def CountBound : Prop :=
  ∀ (g : ℕ) (c : ℝ), 0 < c → c ≤ 1 / 2 → latticeGaussianSum g c ≤ (1 + 4 / c ^ 2) ^ g

def PolyCountBound : Prop :=
  ∀ (g : ℕ) (c : ℝ), 0 < c → c ≤ 1 / 2 →
    secondMomentLatticeSum g c ≤ g * (16 / c ^ 6) * (1 + 4 / c ^ 2) ^ g

def FirstConstantAckBound : Prop :=
  TowerPowLeAck → ConstantLeThreePow → ConstantLowerBound →
    ∀ g : ℕ, reductionLevelBound g ≤ shiftedAck 4 g

def SecondConstantAckBound : Prop :=
  TowerPowLeAck → ConstantLowerBound → CountBound →
    ∀ g : ℕ, decayThreshold g (siegelDomainConstant g) ≤ shiftedAck 4 g

def ThirdConstantAckBound : Prop :=
  TowerPowLeAck → ConstantLowerBound → PolyCountBound →
    ∀ g : ℕ, frameLevel g ≤ shiftedAck 4 g

def LatticeConstantAckBound : Prop :=
  ∀ g : ℕ, 4 * PeriodLatticeRealization.reductionConstant g ≤ shiftedAck 4 g

def FactorialAckDominance : Prop :=
  ∀ g M : ℕ, 1 ≤ 1 / 16 * (1 / (2 * ((g + 1).factorial : ℝ))) ^ g * (shiftedAck 4 (g + M) : ℝ)

def CombinedAckBoundReduction : Prop :=
  TowerPowLeAck → PowLeAckShift →
    (∀ g, reductionLevelBound g ≤ shiftedAck 4 g) →
    (∀ g, decayThreshold g (siegelDomainConstant g) ≤ shiftedAck 4 g) →
    (∀ g, frameLevel g ≤ shiftedAck 4 g) →
    ∀ (r : ℕ) (k : ℕ → ℕ) (m : ℕ → ℕ → ℕ → ℕ) (Lower jacobianLevel : ℕ → ℕ), 4 ≤ r →
      (∀ g, m g 2 (k g) ≤ shiftedAck r g) → (∀ g, Lower g ≤ shiftedAck r g) →
      (∀ g, jacobianLevel g ≤ shiftedAck r g) → ∀ g,
        quarticNormalizationLevel k m frameLevel reductionLevelBound
            (fun g => decayThreshold g (siegelDomainConstant g)) (fun _ => 4) (fun _ => 12) Lower jacobianLevel g ≤
          shiftedAck (r + 15) g

def AckermannBoundsPackage : Prop :=
  (∀ g, reductionLevelBound g ≤ shiftedAck 4 g) ∧
    (∀ g, decayThreshold g (siegelDomainConstant g) ≤ shiftedAck 4 g) ∧
    (∀ g, frameLevel g ≤ shiftedAck 4 g) ∧ LatticeConstantAckBound ∧
    FactorialAckDominance ∧
    ∀ (r : ℕ) (k : ℕ → ℕ) (m : ℕ → ℕ → ℕ → ℕ) (Lower jacobianLevel : ℕ → ℕ), 4 ≤ r →
      (∀ g, m g 2 (k g) ≤ shiftedAck r g) → (∀ g, Lower g ≤ shiftedAck r g) →
      (∀ g, jacobianLevel g ≤ shiftedAck r g) → ∀ g,
        quarticNormalizationLevel k m frameLevel reductionLevelBound
            (fun g => decayThreshold g (siegelDomainConstant g)) (fun _ => 4) (fun _ => 12) Lower jacobianLevel g ≤
          shiftedAck (r + 15) g

end ArithmeticCore.AbelianHeights2
