/- Reading edition
Derives the single-place index bound from a square matrix estimate and an auxiliary
hypothesis involving minors.
-/

import P.Arithmetic.L.LocalMatrixIndexReductions

noncomputable section
namespace ArithmeticCore.FixedDegree2
open NumberField Matrix

theorem single_place_index_of_minor_bound : SinglePlaceBoundFromSquareMatrix := by
  intro hRecInput hTate F ι _ _ _ _ n M Φ G w o hG hinj hDetLe hint hbound
  obtain ⟨τ, hτ, -, hTauDet⟩ := hRecInput F ι n M Φ w hinj hDetLe hint
  have hTateApp := hTate F n ((Φ w * M).submatrix τ id) w G (hG.trans hTauDet) hτ
    (fun i k => hint (τ i) k)
  have hpos : 0 < w ((Φ w * M).submatrix τ id).det := FinitePlace.pos_iff.mpr hτ
  calc Real.exp (-o) = (Real.exp o)⁻¹ := Real.exp_neg o
    _ ≤ (w ((Φ w * M).submatrix τ id).det)⁻¹ := inv_anti₀ hpos (hbound τ)
    _ ≤ _ := hTateApp

end ArithmeticCore.FixedDegree2
