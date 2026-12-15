/- Reading edition
Shows that a four-vertex representation yields, after monotone weakening of parameters, a
corresponding gadget and a tagged gadget whose size is bounded by 1000(x+2)²(s+1).
-/

module

public import P.Auxiliary.S.SelectorGadgetSpecificationsPart2
import P.Auxiliary.C.CyclicPairGadgetConstruction
import P.Auxiliary.T.TaggedFourVertexGadgetAssembly

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct
variable [Val] {D i x x' w s : ℕ} {p : GadgetParams}
theorem local_factor_bound_of_le (h : HasFourVertexRepresentation D i p x' w s) (hx : x' ≤ x) (hs : w ≤ s) :
    HasPairGadget D i p x x' w (1000 * (x + 2) ^ 2 * (s + 1)) :=
  FourVertexGadgets.has_pair_gadget_of_vertex_data (FourVertexGadgets.reduced_data_of_four_vertex_rep h).some hx hs
theorem local_factor_bound (h : HasFourVertexRepresentation D i p x w s) (hs : w ≤ s) :
    HasTaggedGadget D i p x w (1000 * (x + 2) ^ 2 * (s + 1)) :=
  FourVertexGadgets.has_tagged_gadget_of_vertex_data (FourVertexGadgets.reduced_data_of_four_vertex_rep h).some hs

end AuxiliaryTheory.SignedSumProduct
