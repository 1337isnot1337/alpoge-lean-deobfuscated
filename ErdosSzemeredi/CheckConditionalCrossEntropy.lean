import ErdosSzemeredi.ConditionalCrossEntropy
import ErdosSzemeredi.EntropyProofAudit
import P.Consequences.C.ConditionalEntropyCrossEntropyBound

open ErdosSzemerediTeaching
open ArithmeticResults.SumProduct2.ConditionalEntropyCrossEntropy (cond_entropy_le_cross_entropy)

example : (type_of% @conditionalEntropyLeExpectedLogLoss) =
    (type_of% @cond_entropy_le_cross_entropy) := rfl

set_option maxHeartbeats 4000000 in
run_cmd
  EntropyProofAudit.check ``conditionalEntropyLeExpectedLogLoss ``cond_entropy_le_cross_entropy
