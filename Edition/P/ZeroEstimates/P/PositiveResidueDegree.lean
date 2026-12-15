/- Reading edition
Uses primality of the residue map kernel and the quotient cardinality formula to show that
the residue degree is at least one.
-/

module
public import P.ZeroEstimates.S.SphereCapCopyProfilesAndScaling
public import P.ZeroEstimates.U.UnramifiedPrimeFactorization

@[expose] public section

noncomputable section
open scoped NumberField
namespace ZeroEstimates.Field.Quantitative2.LowerBound.PrimeBounds3
open ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem one_le_residue_degree (p : Place2 L) : 1 ≤ residueDegree3 p := by
  haveI : (RingHom.ker p.1.ι).IsPrime := RingHom.ker_isPrime _
  exact (residueDegree_pos_and_card_quotient (RingHom.ker p.1.ι) (natCast_mem_ker p.1.ι)).1

end ZeroEstimates.Field.Quantitative2.LowerBound.PrimeBounds3
