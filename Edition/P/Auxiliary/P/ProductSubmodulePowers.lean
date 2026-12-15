/- Reading edition
Proves that forming powers commutes with assembling component submodules into a product by
exchanging the two universal quantifiers in membership.
-/

module

public import P.Auxiliary.G.GeneratedSubmodulesAndHomDescent

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.SystemUltralimits
universe u
open SubmoduleModel
variable {R : Type} [CommRing R] {I : Type} {M : I → SubmoduleModel.{u} R} {ι : Type} [Fintype ι]

theorem piSub_pow (S : ∀ i, (M i).Sub Unit) : piSub (fun i => (S i).pow ι) = (piSub S).pow ι :=
  Sub.ext fun _ => mem_piSub.trans <| (forall_congr' fun _ => Sub.mem_step_iff_fixed).trans <| forall_comm.trans <|
    (Sub.mem_step_iff_fixed.trans (forall_congr' fun _ => mem_piSub)).symm

end AuxiliaryTheory.SystemUltralimits
