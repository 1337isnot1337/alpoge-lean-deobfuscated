/- Reading edition
Registers iteration bounds for three numerical constants and derives explicit iteration
levels for auxiliary height sums, even factorial bounds, and height increments.
-/

import P.Periods.C.ConcreteEstimateInterfaces
import P.Periods.T.ThetaAndTorsionGrowthEstimates

namespace PeriodLatticeRealization.ConcreteEstimates.TranscendenceBasisAlgSize

open Finset PeriodLatticeRealization.Closed2

variable {H : ℕ → ℕ} {E C : ℕ → ℕ → ℕ} {s x y z u v i j k l m : ℕ} [IterateBound H s x i] [IterateBound H s y j]
  [IterateBound H s z k] [IterateBound H s u l] [IterateBound H s v m] [BoundedEstimate H E] [BoundedBy H C]

instance recursiveStepSixtyFour : IterateBound H s 64 2 := .of_le_ten_thousand (by decide)

instance recursiveStepOneTwentyEight : IterateBound H s 128 2 := .of_le_ten_thousand (by decide)

instance recursiveStepOneThousand : IterateBound H s 1000 2 := .of_le_ten_thousand (by decide)

instance : IterateBound H s (factorialDegreeBound3 x y z) (max i (max j k) + 30) := .lift₃ x y z fun _ => by
  unfold factorialDegreeBound3
  exact .mono35 inferInstance (by decide)

instance : IterateBound H s (auxiliaryHeightSum E C x y z) (max i (max j k) + 150) := .lift₃ x y z fun t => by
  intro _ _ _
  unfold auxiliaryHeightSum thetaSamplingDegree
  have : IterateBound H t (thetaSamplingHeightFactor x y z) _ := inferInstance
  have (q) (k : ImportedBelow H t q) := IterateBound.value2 (H := H) (s := t) (x := k.val) (y := thetaHeightBoundInput x y (thetaSamplingHeightFactor x y z))
    (C := fun k => Bound3.bound (E k))
  exact .mono35 inferInstance (by decide)

instance : IterateBound H s (evenFactorialBound E C x y) (max i j + 300) := .lift₂ x y fun _ => by
  unfold evenFactorialBound
  exact .mono35 inferInstance (by decide)

instance : IterateBound H s (heightIncrementBound E C x y) (max i j + 300) := .lift₂ x y fun t => by
  unfold heightIncrementBound
  exact .mono35 (.sum2 (b := fun _ => .sum2 (b := fun _ => by
    extract_lets N D
    have : IterateBound H t N _ := inferInstance
    have : IterateBound H t D _ := inferInstance
    infer_instance))) (by decide)

end PeriodLatticeRealization.ConcreteEstimates.TranscendenceBasisAlgSize
