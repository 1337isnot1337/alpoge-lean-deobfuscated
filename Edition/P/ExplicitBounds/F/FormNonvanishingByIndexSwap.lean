/- Reading edition
Uses an injective index selection obtained by swapping indices to prove that every form in
a family satisfying the stated hypothesis is nonzero.
-/

import P.Roth.G.GeneralPositionFrameCountingStatements
section

noncomputable section
namespace ArithBounds.SubspaceTheorem2
open ArithmeticCore ArithmeticCore.Roth2 ArithmeticCore.Roth2.Subspace2
open _root_.NumberField

theorem forms_ne_zero_of_selection_hypothesis : GeneralPositionFormsNonzero := by
  intro K _ _ n q L hn hnq hL j
  have hs : Function.Injective fun i : Fin n =>
      Equiv.swap (Fin.castLE hnq ⟨0, hn⟩) j (Fin.castLE hnq i) :=
    (Equiv.injective _).comp (Fin.castLE_injective hnq)
  have h := (hL _ hs).ne_zero ⟨0, hn⟩
  simpa using h

end ArithBounds.SubspaceTheorem2
