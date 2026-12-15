/- Reading edition
Derives the imported model result from the series hypotheses using order and gap bounds
for the residue image of a standard filtration ring.
-/

import P.GeometricBounds.F.FiltrationTheoremDependencies
import P.GeometricBounds.R.ResidueImageOrderAndGapBounds
import P.GeometricBounds.R.ResidueFiltrationLifting

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations

open ArithmeticCore.MilnorWood2.Genus2

theorem reduction_gap_bound : ImportedModelFromSeries := by
  intro hS O K _ _ _ _ _ _ g C hg hC hy hf
  obtain ⟨hValEq, hGapLe⟩ := ResidueImageBounds.residue_image_order_and_gap_bounds hS C hg hC hy hf
  obtain ⟨Cb, hCbMem, hCbVal, hCbAux⟩ :=
    (hS.hMinimalVectors (ResidueField O) g (ResidueSubalgebra.reductionSubalgebra C.ring)).1 hValEq hGapLe
  obtain ⟨C', hC', -, hCPrimeSpec, hlift⟩ := ResidueFiltrationLifting.exists_standard_lift_from_residue hS C hg hC hy Cb hCbMem hCbVal hCbAux
  choose y hyAux hyk using hlift
  have hCoeffRange : ∀ j w, C'.c j w ∈ (algebraMap O K).range := fun j w =>
    ⟨(y j).coeff (w - j), by rw [SaturatedFiltration.c, ← hyAux]; rfl⟩
  obtain ⟨D, hD, hDSpec, -, -⟩ :=
    (hS.hReduce K g C' hC').2.2.2.2.2.2 O (algebraMap O K) (IsFractionRing.injective O K) hCoeffRange
  refine ⟨D, hD, by rw [hDSpec]; exact hCPrimeSpec, ?_⟩
  have hDf : ∀ j, D.f j = y j := by
    intro j
    ext n
    apply IsFractionRing.injective O K
    have := congrArg (fun E : SaturatedFiltration K g => (E.f j).coeff n) hDSpec
    simp only [SaturatedFiltration.map] at this
    rw [← hyAux j] at this
    simpa using this
  intro j w hw
  have := hCbVal j w hw
  simp only [SaturatedFiltration.c, SaturatedFiltration.map] at this ⊢
  rw [hDf j, hyk j]
  exact this

end ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations
