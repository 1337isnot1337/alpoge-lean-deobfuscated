/- Reading edition
Combines a dense period subspace property with an addition property to derive a
holomorphic coordinate height comparison, inducting over finite suprema of intermediate
fields.
-/

import P.AdditionalResults.V.ValuationsDerivationsAndGeneralType
import P.AdditionalResults.R.RootBoundsAndHeightDenominators
set_option autoImplicit false

namespace UniformBounds2.AdaptedBasisValuations
open GT

theorem composeLeft (sub : UniformBounds2.GeneralTypeStableUnderBaseChange) (add : UniformBounds2.GeneralTypeTower) : UniformBounds2.HolomorphicCoordinateHeightComparison := by
  classical
  intro k L _ _ _ _ ι _ W h
  let _ := Fintype.ofFinite ι
  have key : ∀ s : Finset ι, GeneralType2 k (s.sup W : IntermediateField k L) := fun s => by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sup_empty]
      exact ⟨(fg_top_iff_fg _).2 IntermediateField.fg_bot, 0, Fin.elim0, Fin.elim0, 1, 1, isTranscendenceBasis_empty, Subsingleton.elim _ _, one_pos,
        one_ne_zero, fun O _ _ => ⟨1, Fin.elim0, by simp⟩, fun i => i.elim0⟩
    | insert i s _ ih =>
      rw [Finset.sup_insert]
      obtain ⟨_, _, j, f, a⟩ := exists_algebra_sup_fg_and_isAlgebraic (W i) (s.sup W) ((fg_top_iff_fg _).1 (h i).1) ((fg_top_iff_fg _).1 ih.1)
      exact add k (W i) _ (h i) (sub k (W i) _ _ j ih f a)
  rw [← Finset.sup_univ_eq_iSup]
  exact key _

end UniformBounds2.AdaptedBasisValuations
