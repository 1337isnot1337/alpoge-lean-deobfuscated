/- Reading edition
Defines a last-level row identity involving a power of p and a squared norm identity for
averages of auxiliary coordinate rows.
-/

import P.NumberFields.W.WittFrameCombinationPropertiesPart3

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.NumberFields
open AuxiliaryTheory.CoordinateModels (MatchedGenerated ControlledApprox mapFilt)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeCoordinates.ResidueClosureModel p} {n : ℕ}

def rowMatrix {A : Type} (r : A → ResidueClosureWittVectors p) : Matrix Unit A (ResidueClosureWittVectors p) := Matrix.of fun _ => r

def lastLevel (j : Fin n) : Fin n := ⟨n - 1, by have := j.isLt; omega⟩

def RowLiftToLastLevelIdentity (ξ : WittFrameCombination W n) : Prop :=
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → SampleDomain → ZMod (p ^ n)) (V : SampleDomain → ZMod (p ^ n)) (v : A → ResidueClosureWittVectors p)
    (j : Fin n), Uniform2 (fun ω α => Sum.elim Z (fun _ : Unit => V) α ω) → IsFrame2 (rowMatrix v) →
    (ξ (Sum.elim Z fun _ : Unit => V) (rowMatrix (Sum.elim v 0)) (Pi.single ((), j) 1) ⊞₂
        ξ (Sum.elim Z fun _ : Unit => V) (rowMatrix (Sum.elim 0 1))
          (fun q => if (q.2 : ℕ) + j + 2 = n then 1 else 0)) ⊞₂
      ξ (Sum.elim Z fun _ : Unit => V) (rowMatrix (Sum.elim 0 1)) (Pi.single ((), lastLevel j) 1) =
    ξ (Sum.elim Z fun _ : Unit => V) (rowMatrix (Sum.elim ((p : ResidueClosureWittVectors p) ^ (n - 1 - j) • v) 1))
        (Pi.single ((), lastLevel j) 1) ⊞₂
      ξ (Sum.elim Z fun _ : Unit => V) (rowMatrix (Sum.elim 0 1)) (Pi.single ((), lastLevel j) 1)

def AuxiliaryRowAverageNormIdentity (ξ : WittFrameCombination W n) : Prop :=
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → SampleDomain → ZMod (p ^ n)) (N : ℕ) (V : Fin (N + 1) → SampleDomain → ZMod (p ^ n))
    (b : Fin n → ℝ≥0), Uniform2 (fun ω α => Sum.elim Z V α ω) →
    norm2 (((N + 1 : ℕ) : ℝ≥0)⁻¹ • boxSum (fun s => if h : s < N + 1 then
            ξ (Sum.elim Z V) (rowMatrix (Pi.single (Sum.inr ⟨s, h⟩) 1)) (fun q => b q.2) else 0) (N + 1)) ^ 2 =
      norm2 (ξ (Sum.elim Z V) (rowMatrix (Pi.single (Sum.inr 0) 1)) (fun q => b q.2)) ^ 2 / (N + 1)

def RowLiftIdentityOfFrameTransport : Prop := FiltrationApproximationLaws → ForAllAdmissibleFrameData fun ζ ξ κ => frameTransport ξ → WittFrameCombinationLaws ζ ξ κ → RowLiftToLastLevelIdentity ξ

def RowAverageNormOfCombinationLaws : Prop := ForAllAdmissibleFrameData fun ζ ξ κ => WittFrameCombinationLaws ζ ξ κ → AuxiliaryRowAverageNormIdentity ξ

end ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2
