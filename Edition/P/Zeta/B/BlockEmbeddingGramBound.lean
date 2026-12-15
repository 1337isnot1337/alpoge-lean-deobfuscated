/- Reading edition
Bounds the absolute Gram pairing between a block-embedded supported vector and another
supported vector by the product of their norms from zero, and shows the fixed projection
of zero has norm zero.
-/

module

public import P.Zeta.L.LocalIndependenceSetupData
public import P.Auxiliary.C.ConeMetricInnerProductLemmas
public import P.PrimeCoordinates.F.FixedPointProjectionsInConeGeometry
public import P.PrimeCoordinates.C.ClosedSubconeAndFixedProjectionEstimates
public import P.ZeroEstimates.D.DisjointSupportDecompositionAndGram

@[expose] public section

noncomputable section

namespace ZetaTheory.ScalarExtensionEquiv.ConstantChoice

open AuxiliaryTheory AuxiliaryTheory.MetricCone AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field ZetaTheory.ScalarExtensionEquiv ZetaTheory.ScalarExtensionEquiv.Closed2
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem abs_gram_blockEmbedding_le (h : Ext L) {I J : Finset CoordSlot} {y z : h.W.M.F} (hy : SupportedOn I y)
    (hIndexJ : AvoidsZeroDirection J) (hz : SupportedOn J z) : |pairing2 ((permutingSymmetry h).φ y) z| ≤ norm2 (fixedProj y) * norm2 z := by
  haveI := h.isDense
  obtain ⟨g, hg⟩ := exists_smul_eq_copyEmbed (ext_generatedDense h) I
  have hc : (permutingSymmetry h).φ y = g • y := hg y hy
  have hImagePhi : SupportedOn (I.image (CoordSlot.copyIndex 0)) ((permutingSymmetry h).φ y) := supportedOn_copyEmbed (ext_generatedDense h) hy
  have hd : Disjoint (I.image (CoordSlot.copyIndex 0)) J := by
    rw [Finset.disjoint_left]
    intro n hn hn'
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn
    exact hIndexJ _ hn' m rfl
  have hip := (h.box_interchange_and_gram_of_disjoint _ _ hd _ _ _ _ hImagePhi hImagePhi hz hz).2.1
  rw [hip, hc, (fixed_proj_invariant_and_fixed g y).1]
  calc |pairing2 (fixedProj y) (fixedProj z)| ≤ norm2 (fixedProj y) * norm2 (fixedProj z) := MetricCone.abs_inner_le_norm_mul_norm _ _
    _ ≤ norm2 (fixedProj y) * norm2 z :=
      mul_le_mul_of_nonneg_left (ForwardStep.norm_proj_le (globally_fixed_closed_subcone (X := h.W.M.F)).1 (globally_fixed_closed_subcone (X := h.W.M.F)).2 z)
        dist_nonneg

theorem normFromZero_fixedProj_zero (h : Ext L) : norm2 (fixedProj (0 : h.W.M.F)) = 0 :=
  le_antisymm ((ForwardStep.norm_proj_le (globally_fixed_closed_subcone (X := h.W.M.F)).1 (globally_fixed_closed_subcone (X := h.W.M.F)).2 0).trans
    (le_of_eq (dist_self _))) dist_nonneg

end ZetaTheory.ScalarExtensionEquiv.ConstantChoice
