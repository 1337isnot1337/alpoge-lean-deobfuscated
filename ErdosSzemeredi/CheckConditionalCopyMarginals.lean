import ErdosSzemeredi.ConditionalCopyMarginals
import ErdosSzemeredi.EntropyProofAudit
import P.Consequences.E.EntropyLawsAndCouplingMarginals

open ErdosSzemerediTeaching
open ArithmeticResults.SumProduct2.DistributionIdentities (coupling_fst_prob coupling_snd_prob)

example : (type_of% @firstMarginalOfConditionalCopies) = (type_of% @coupling_fst_prob) := rfl
example : (type_of% @secondMarginalOfConditionalCopies) = (type_of% @coupling_snd_prob) := rfl

set_option maxHeartbeats 4000000 in
run_cmd do
  EntropyProofAudit.check ``firstMarginalOfConditionalCopies ``coupling_fst_prob
  EntropyProofAudit.check ``secondMarginalOfConditionalCopies ``coupling_snd_prob
