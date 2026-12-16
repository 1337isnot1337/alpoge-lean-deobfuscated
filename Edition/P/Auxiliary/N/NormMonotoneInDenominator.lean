/- Reading edition
Shows the weighted coefficient norm decreases as its positive denominator parameter
increases, and deduces that the split-gadget property persists when the denominator
parameter is enlarged.
-/

module
public import P.Auxiliary.L.LaurentNormAndPrefixEvaluation

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct
open Finset FiniteConstructions Classical
open Fintype (card)
noncomputable section

lemma norm_antitone_denominator {D D' : ℕ} (h0 : 0 < D) (h : D ≤ D') (w : LaurentPoly) : norm2 D' w ≤ norm2 D w := by
  unfold norm2
  refine Finset.sum_le_sum fun e _ => ?_
  have hD : (0 : ℝ) < D := by exact_mod_cast h0
  have hDLe : (D : ℝ) ≤ D' := by exact_mod_cast h
  dsimp only
  gcongr
  · norm_num
lemma IsSplitGadget.mono_degree3 {D D' i : ℕ} {p : GadgetParams} {I : Prop} {g : TriState → LaurentPoly} (H : IsSplitGadget D i p I g) (h0 : 0 < D) (h : D ≤ D') :
    IsSplitGadget D' i p I g :=
  ⟨H.varsInRange, H.sum, H.small, H.pole, H.div, fun s => (norm_antitone_denominator h0 h _).trans (H.norm s)⟩

end
end AuxiliaryTheory.SignedSumProduct
