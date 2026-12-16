/- Reading edition
From HasFourVertexRepresentation with w ≤ s, constructs HasPairGadget (for x' ≤
x) and HasTaggedGadget of size 1000(x + 2)²(s + 1) via reduced four-vertex data.
-/

module

public import P.Auxiliary.S.SelectorGadgetSpecifications
import P.Auxiliary.P.PairGadgetFromFourVertexFactors
import P.Auxiliary.T.TaggedGadgetFromFourVertexFactors

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct
variable [Val] {D i x x' w s : ℕ} {p : GadgetParams}
theorem has_pair_gadget_of_four_vertex_rep (h : HasFourVertexRepresentation D i p x' w s) (hx : x' ≤ x) (hs : w ≤ s) :
    HasPairGadget D i p x x' w (1000 * (x + 2) ^ 2 * (s + 1)) :=
  (FourVertexGadgets.reduced_data_of_four_vertex_rep h).elim fun S => FourVertexGadgets.has_pair_gadget_of_vertex_data S hx hs
theorem has_tagged_gadget_of_four_vertex_rep (h : HasFourVertexRepresentation D i p x w s) (hs : w ≤ s) : HasTaggedGadget D i p x w (1000 *
    (x + 2) ^ 2 * (s + 1)) :=
  (FourVertexGadgets.reduced_data_of_four_vertex_rep h).elim fun S => FourVertexGadgets.has_tagged_gadget_of_vertex_data S hs

end AuxiliaryTheory.SignedSumProduct
