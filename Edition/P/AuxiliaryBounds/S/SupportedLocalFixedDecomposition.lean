/- Reading edition
Shows globally fixed and disjointly supported vectors are adapted, proves cone properties
for fixed and polar sets, and decomposes supported vectors into local and fixed parts.
-/

module
public import P.AuxiliaryBounds.F.FixedProjectionAndPolarDecomposition
public import P.AuxiliaryBounds.R.RationalApproximationAndExpansionData
public import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem isAdapted_of_globallyFixed {p : h.W.M.F} (hp : GloballyFixed p) (I : Finset CoordSlot) : (SignedDigitExpansion.copySupport I).IsAdapted h.W p := by
  haveI := h.isDense
  have h0 : SupportedOn (∅ : Finset CoordSlot) p := fun g _ _ _ => hp g
  have := h0.agreeOff (W := h.W) (Finset.disjoint_empty_right I)
  simpa [SignedDigitExpansion.IsAdapted, SignedDigitExpansion.copySupport] using this

theorem isAdapted_of_disjoint_support2 {I J : Finset CoordSlot} (hIJ : Disjoint I J) {u : h.W.M.F} (hu : SupportedOn J u) :
    (SignedDigitExpansion.copySupport I).IsAdapted h.W u := by
  haveI := h.isDense
  have := hu.agreeOff (W := h.W) hIJ
  simpa [SignedDigitExpansion.IsAdapted, SignedDigitExpansion.copySupport] using this

theorem copySupport_on_of_supported {I : Finset CoordSlot} {u : h.W.M.F} (hu : SupportedOn I u) : (SignedDigitExpansion.copySupport I).On2 u := by
  simpa [SignedDigitExpansion.On2, SignedDigitExpansion.copySupport] using hu

theorem polar_on_set_is_cone (I : Finset CoordSlot) :
    IsBoxCone {y : h.W.M.F | InFixedPolar y ∧ (SignedDigitExpansion.copySupport I).On2 y} := by
  have hc := (on_closed_subcone (X := h.W.M.F) (SignedDigitExpansion.copySupport I)).1
  obtain ⟨_, hb, hs⟩ := h.polar_weighted_box
  refine ⟨?_, ?_, ?_⟩
  · simp only [Set.mem_setOf_eq]
    exact ⟨fun p _ => by simp, hc.zero⟩
  · intro c x hx
    simp only [Set.mem_setOf_eq] at hx ⊢
    exact ⟨hs c x hx.1, hc.smul c x hx.2⟩
  · intro x hx y hy
    simp only [Set.mem_setOf_eq] at hx hy ⊢
    exact ⟨hb x y hx.1 hy.1, hc.box x hx.2 y hy.2⟩

theorem globallyFixed_is_additive_cone : FlatSubcone {y : h.W.M.F | GloballyFixed y} := by
  have hc := (globally_fixed_closed_subcone (X := h.W.M.F)).1
  refine ⟨hc.zero, hc.smul, hc.box, fun x _ y _ z hz => ?_⟩
  rw [inner_comm, (h.fixed_add_properties z hz x y).1, inner_comm x z, inner_comm y z]

theorem local_fixed_decomposition {I : Finset CoordSlot} {x : h.W.M.F} (hx : SupportedOn I x) :
    h.normalizedFiltration x ∈ {y : h.W.M.F | InFixedPolar y ∧ (SignedDigitExpansion.copySupport I).On2 y} ∧ GloballyFixed (fixedProj x) ∧ x = h.normalizedFiltration x ⊞₂ fixedProj x :=
  ⟨⟨(h.polar_part_decomposition x).1, h.copySupport_on_of_supported ((h.polar_part_preserves_support x I (fun _ => (0 : ℕ))).1 hx)⟩,
    (h.fixed_proj_properties x x 0 1).1, (h.polar_part_decomposition x).2.1⟩

theorem box_interchange_and_gram_of_disjoint (I J : Finset CoordSlot) (hIJ : Disjoint I J) (x x' u u' : h.W.M.F) (hx : SupportedOn I x)
    (hx' : SupportedOn I x') (hu : SupportedOn J u) (hu' : SupportedOn J u') :
    (x ⊞₂ u) ⊞₂ (x' ⊞₂ u') = (x ⊞₂ x') ⊞₂ (u ⊞₂ u') ∧ pairing2 x u = pairing2 (fixedProj x) (fixedProj u) ∧
      pairing2 (x ⊞₂ u) (x' ⊞₂ u') = pairing2 x x' + pairing2 u u' + pairing2 (fixedProj x) (fixedProj u') + pairing2 (fixedProj x') (fixedProj u) := by
  haveI := h.isDense
  have hJI : Disjoint J I := hIJ.symm
  set polarSetI := {y : h.W.M.F | InFixedPolar y ∧ (SignedDigitExpansion.copySupport I).On2 y}
  set polarSetJ := {y : h.W.M.F | InFixedPolar y ∧ (SignedDigitExpansion.copySupport J).On2 y}
  have hTangentI : IsBoxCone polarSetI := h.polar_on_set_is_cone I
  have hTangentJ : IsBoxCone polarSetJ := h.polar_on_set_is_cone J
  have hMemI : ∀ y ∈ polarSetI, InFixedPolar y ∧ (SignedDigitExpansion.copySupport I).On2 y := fun y hy => hy
  have hMemJ : ∀ y ∈ polarSetJ, InFixedPolar y ∧ (SignedDigitExpansion.copySupport J).On2 y := fun y hy => hy
  obtain ⟨hXMem, hXFixed, ex⟩ := h.local_fixed_decomposition hx
  obtain ⟨hXPrimeMem, hXPrimeFixed, ex'⟩ := h.local_fixed_decomposition hx'
  obtain ⟨hUMem, hUFixed, hU⟩ := h.local_fixed_decomposition hu
  obtain ⟨hUPrimeMem, hUPrimeFixed, hUPrime⟩ := h.local_fixed_decomposition hu'
  set localX := h.normalizedFiltration x
  set localXPrime := h.normalizedFiltration x'
  set localU := h.normalizedFiltration u
  set localUPrime := h.normalizedFiltration u'
  set px := fixedProj x
  set pxPrime := fixedProj x'
  set pu := fixedProj u
  set pu' := fixedProj u'
  have hFixedOnI := fun {p : h.W.M.F} (hp : GloballyFixed p) => h.isAdapted_of_globallyFixed hp I
  have hFixedOnJ := fun {p : h.W.M.F} (hp : GloballyFixed p) => h.isAdapted_of_globallyFixed hp J
  have hConeI := (steps_disjoint_generated_closed_cone (W := h.W) (SignedDigitExpansion.copySupport I).I).1
  have hConeJ := (steps_disjoint_generated_closed_cone (W := h.W) (SignedDigitExpansion.copySupport J).I).1
  have hAdaptedI : ∀ y y' : h.W.M.F, (SignedDigitExpansion.copySupport I).IsAdapted h.W y → (SignedDigitExpansion.copySupport I).IsAdapted h.W y' →
      (SignedDigitExpansion.copySupport I).IsAdapted h.W (y ⊞₂ y') := by
    intro y y' hy hy'
    simp only [SignedDigitExpansion.IsAdapted, SignedDigitExpansion.copySupport, inv_one, one_smul] at hy hy' ⊢
    exact hConeI.box y hy y' hy'
  have hAdaptedJ : ∀ y y' : h.W.M.F, (SignedDigitExpansion.copySupport J).IsAdapted h.W y → (SignedDigitExpansion.copySupport J).IsAdapted h.W y' →
      (SignedDigitExpansion.copySupport J).IsAdapted h.W (y ⊞₂ y') := by
    intro y y' hy hy'
    simp only [SignedDigitExpansion.IsAdapted, SignedDigitExpansion.copySupport, inv_one, one_smul] at hy hy' ⊢
    exact hConeJ.box y hy y' hy'
  have hDisjU := h.isAdapted_of_disjoint_support2 hIJ hu
  have hDisjUPrime := h.isAdapted_of_disjoint_support2 hIJ hu'
  have F := h.globallyFixed_is_additive_cone
  have hFixedAdd : ∀ a b : h.W.M.F, GloballyFixed a → GloballyFixed b → GloballyFixed (a ⊞₂ b) := fun a b ha hb =>
    (globally_fixed_closed_subcone (X := h.W.M.F)).1.box a ha b hb
  have A1 : x ⊞₂ u = localX ⊞₂ (px ⊞₂ u) := by
    rw [(dist_box_and_assoc_of_adapted hXMem.1 hXMem.2 (hFixedOnI hXFixed) hDisjU).2, ← ex]
  have A2 : x' ⊞₂ u' = localXPrime ⊞₂ (pxPrime ⊞₂ u') := by
    rw [(dist_box_and_assoc_of_adapted hXPrimeMem.1 hXPrimeMem.2 (hFixedOnI hXPrimeFixed) hDisjUPrime).2, ← ex']
  have B := subcone_adapted_product_formulas hTangentI hMemI hXMem hXPrimeMem (hAdaptedI _ _ (hFixedOnI hXFixed) hDisjU) (hAdaptedI _ _ (hFixedOnI hXPrimeFixed) hDisjUPrime)
  rw [← A1, ← A2] at B
  have C := subcone_adapted_product_formulas hTangentI hMemI hXMem hXPrimeMem (hFixedOnI hXFixed) (hFixedOnI hXPrimeFixed)
  rw [← ex, ← ex'] at C
  have D1 : px ⊞₂ u = localU ⊞₂ (pu ⊞₂ px) := by
    rw [(dist_box_and_assoc_of_adapted hUMem.1 hUMem.2 (hFixedOnJ hUFixed) (hFixedOnJ hXFixed)).2, ← hU, box_comm]
  have D2 : pxPrime ⊞₂ u' = localUPrime ⊞₂ (pu' ⊞₂ pxPrime) := by
    rw [(dist_box_and_assoc_of_adapted hUPrimeMem.1 hUPrimeMem.2 (hFixedOnJ hUPrimeFixed) (hFixedOnJ hXPrimeFixed)).2, ← hUPrime, box_comm]
  have D := subcone_adapted_product_formulas hTangentJ hMemJ hUMem hUPrimeMem (hFixedOnJ (hFixedAdd _ _ hUFixed hXFixed)) (hFixedOnJ (hFixedAdd _ _ hUPrimeFixed hXPrimeFixed))
  rw [← D1, ← D2] at D
  have E := subcone_adapted_product_formulas hTangentJ hMemJ hUMem hUPrimeMem (hFixedOnJ hUFixed) (hFixedOnJ hUPrimeFixed)
  rw [← hU, ← hUPrime] at E
  have hGramExpand : pairing2 (pu ⊞₂ px) (pu' ⊞₂ pxPrime) = pairing2 pu pu' + pairing2 pu pxPrime + (pairing2 px pu' + pairing2 px pxPrime) := by
    rw [F.add _ hUPrimeFixed _ hXPrimeFixed _ (hFixedAdd _ _ hUFixed hXFixed), inner_comm (pu ⊞₂ px) pu', inner_comm (pu ⊞₂ px) pxPrime,
      F.add _ hUFixed _ hXFixed _ hUPrimeFixed, F.add _ hUFixed _ hXFixed _ hXPrimeFixed, inner_comm pu' pu, inner_comm pu' px,
      inner_comm pxPrime pu, inner_comm pxPrime px]
    ring
  have hRearrange : (pu ⊞₂ px) ⊞₂ (pu' ⊞₂ pxPrime) = (pu ⊞₂ pu') ⊞₂ (px ⊞₂ pxPrime) := by
    rw [FlatSubcone.box_assoc2 F hUFixed hXFixed (hFixedAdd _ _ hUPrimeFixed hXPrimeFixed), ← FlatSubcone.box_assoc2 F hXFixed hUPrimeFixed hXPrimeFixed,
      box_comm px pu', FlatSubcone.box_assoc2 F hUPrimeFixed hXFixed hXPrimeFixed, ← FlatSubcone.box_assoc2 F hUFixed hUPrimeFixed (hFixedAdd _ _ hXFixed hXPrimeFixed)]
  refine ⟨?_, ?_, ?_⟩
  ·
    have hBoxX := hTangentI.box _ hXMem _ hXPrimeMem
    have hBoxU := hTangentJ.box _ hUMem _ hUPrimeMem
    rw [B.2.2, C.2.2, (dist_box_and_assoc_of_adapted hBoxX.1 hBoxX.2 (hFixedOnI (hFixedAdd _ _ hXFixed hXPrimeFixed))
        (hAdaptedI _ _ hDisjU hDisjUPrime)).2.symm]
    congr 1
    rw [D.2.2, hRearrange, box_comm (px ⊞₂ pxPrime), E.2.2,
      (dist_box_and_assoc_of_adapted hBoxU.1 hBoxU.2 (hFixedOnJ (hFixedAdd _ _ hUFixed hUPrimeFixed)) (hFixedOnJ (hFixedAdd _ _ hXFixed hXPrimeFixed))).2]
  ·
    have hResX := (subcone_adapted_product_formulas hTangentI hMemI hXMem hTangentI.zero (hFixedOnI hXFixed) hDisjU).2.1
    rw [← ex, zero_box, inner_zero_right2, zero_add] at hResX
    have hResU := (subcone_adapted_product_formulas hTangentJ hMemJ hUMem hTangentJ.zero (hFixedOnJ hUFixed) (hFixedOnJ hXFixed)).2.1
    rw [← hU, zero_box, inner_zero_right2, zero_add] at hResU
    rw [hResX, inner_comm px u, hResU, inner_comm pu px]
  ·
    rw [B.2.1, D.2.1, hGramExpand, C.2.1, E.2.1, inner_comm pxPrime pu]
    ring

end Ext

end ZeroEstimates.Field
