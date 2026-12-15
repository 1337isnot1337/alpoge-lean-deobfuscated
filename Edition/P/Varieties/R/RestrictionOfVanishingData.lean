/- Reading edition
Proves that admissible vanishing data for one derivation frame restricts to nonzero
admissible vanishing data for a frame over an intermediate constant field.
-/

import P.Varieties.I.ImportedAssumptionsAndReductions
import P.Varieties.M.MultilinearFrameExpansion

namespace ProjectiveVarieties2.K

theorem coordinateTransfer_of_imported : ImportedAssumptions → CoordinateTransferStatement := by
  intro o k Ω E _ _ _ _ _ _ _ _ n r m z D y D' μ w π hz hy hw h
  obtain ⟨m', π', p, q⟩ := MultilinearFrameExpansion.exists_multilinear_frame_expansion o.left_supplement_of_base hz hy.tb hw
  refine ⟨m', π', p, fun O u i D₁ d un f I => ?_⟩
  obtain ⟨u', i', D₂, d', e, f', a⟩ := q O u i D₁ d f
  obtain ⟨J, b, c⟩ := a I
  have := h O u' i' D₂ d' (e ▸ un) f' J
  rw [e, show wt J i' = wt I i from b] at this
  exact (congrArg (fun x => O.valuation (x * _)) c).trans_le this

end ProjectiveVarieties2.K
