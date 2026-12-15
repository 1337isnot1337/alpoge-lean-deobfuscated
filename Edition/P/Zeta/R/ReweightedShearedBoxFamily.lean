/- Reading edition
Defines a graded family on a product of boxes by pulling back a sheared family along
coordinatewise addition and reweighting by the first projection.
-/

module

public import P.Zeta.S.ShearedBoxFamilies

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.IsAdmissibleZeta.GradedFamilies2

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.IsAdmissibleZeta

variable {w : ZeroEstimates.Setup2} {Pl Rest σ : Type} [Fintype σ] [DecidableEq σ] (e : PairDecomposition Pl Rest σ)

def reweightedShearedFamily {Q : σ → ℕ} [∀ α, NeZero (Q α)] (J : ∀ α, StructuralData w (ZMod (Q α))) (u : ℤ) (N : σ → ℕ)
    [∀ α, NeZero (N α)] : StructuralData w (Box Q × Box N) :=
  TransferCertificate.reweight 1 Prod.fst (TransferCertificate.comap2 (fun V : Box Q × Box N => liftAdd V.1 V.2) shiftAdd_isBalanced (shearedFamily e J u))

end ZetaTheory.IsAdmissibleZeta.GradedFamilies2
