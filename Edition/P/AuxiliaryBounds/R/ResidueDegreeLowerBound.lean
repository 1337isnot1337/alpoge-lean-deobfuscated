/- Reading edition
Uses primality of the kernel of a residue map and its containment of the rational prime to
show the residue degree is at least one.
-/

module
public import P.AuxiliaryBounds.S.SphereCapTranslatedCopyData
public import P.ZeroEstimates.U.UnramifiedPrimeFactorization

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NumberField
namespace ZeroEstimates.Field.Quantitative2.LowerBound.ResidueDegreeBounds
open ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem one_le_residue_degree (p : Place2 L) : 1 ≤ residueDegree3 p := by
  haveI : (RingHom.ker p.1.ι).IsPrime := RingHom.ker_isPrime _
  exact (residueDegree_pos_and_card_quotient (RingHom.ker p.1.ι) (natCast_mem_ker p.1.ι)).1

end ZeroEstimates.Field.Quantitative2.LowerBound.ResidueDegreeBounds
