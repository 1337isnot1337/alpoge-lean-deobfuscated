/- Reading edition
Defines auxiliary row sums and an averaging estimate for extending compatibility from
two-coordinate Teichmüller rows to arbitrary rows using digit expansions and integral
compatibility.
-/

import P.NumberFields.C.CrossLevelResidueFrameReductionsPart3
import P.NumberFields.T.TruncatedTeichmullerExpansionPart3

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector ResidueClosureModel WeightedSupportSystem Core)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} {n : ℕ}

def singleRowMatrix {A : Type} (r : A → ResidueClosureWittVectors p) : Matrix Unit A (ResidueClosureWittVectors p) := Matrix.of fun _ => r

def teichmullerDigitRow {A L : Type} [Fintype L] [DecidableEq A] (k : L → A) (c : L → ℕ) (t : L → PrimeFieldClosure p) : A → ResidueClosureWittVectors p :=
  ∑ l, Pi.single (k l) ((p : ResidueClosureWittVectors p) ^ c l * WittVector.teichmuller p (t l))

def auxiliaryRowBoxSum (ξ : WittFrameCombination W n) {A L N : Type} [Fintype A] [Fintype L] [Fintype N] [DecidableEq A] [DecidableEq L]
    [DecidableEq N] (Z : A → SampleDomain → ZMod (p ^ n)) (V : N × L → SampleDomain → ZMod (p ^ n)) (k : L → A) (c : L → ℕ)
    (t : L → PrimeFieldClosure p) (j : Fin n) (i : N) : W.M.F :=
  ξ (Sum.elim Z V) (singleRowMatrix (Sum.elim 0 fun q => if q.1 = i then 1 else 0)) (Pi.single ((), j) 1) ⊞₂
    PrimeCoordinates.coneSum Finset.univ fun l => ξ (Sum.elim Z V)
      (singleRowMatrix (Sum.elim (Pi.single (k l) ((p : ResidueClosureWittVectors p) ^ c l * WittVector.teichmuller p (t l))) (Pi.single (i, l) 1)))
      (Pi.single ((), j) 1)

def ExpandedFrameAveraging : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueClosureModel p) (n : ℕ) (ζ : PrimePowerCombination W n) (ξ : WittFrameCombination W n) (κ : ℝ),
    WittFrameCombinationLaws ζ ξ κ → ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → SampleDomain → ZMod (p ^ n)) (N L : ℕ)
      (V : Fin (N + 1) × Fin L → SampleDomain → ZMod (p ^ n)) (k : Fin L → A) (c : Fin L → ℕ) (t : Fin L → PrimeFieldClosure p) (j : Fin n),
      Uniform2 (fun ω α => Sum.elim Z V α ω) → IsFrame2 (singleRowMatrix (teichmullerDigitRow k c t)) →
      dist (ξ Z (singleRowMatrix (teichmullerDigitRow k c t)) (Pi.single ((), j) 1))
          (PrimeCoordinates.coneSum Finset.univ fun i => ((N + 1 : ℕ) : ℝ≥0)⁻¹ • auxiliaryRowBoxSum ξ Z V k c t j i) ^ 2 ≤
        L * ((j : ℝ) + 1) * κ / (N + 1)

def GeneralRowsOfTeichmullerRows : Prop := teichmullerExpansionModPow → ExpandedFrameAveraging → IntegralRowLevelCompatibility →
  ForAllAdmissibleSchemes fun S U lam m => RowLevelCompatibility S U lam m IsTwoCoordinateTeichmullerRow → RowLevelCompatibility S U lam m fun _ => True

end ArithmeticCore.NumberFields.AuxiliaryEstimates
