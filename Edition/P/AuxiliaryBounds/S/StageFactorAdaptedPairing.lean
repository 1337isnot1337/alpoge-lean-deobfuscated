/- Reading edition
Shows that the stage factor has zero section mass defect on adapted points, and that its
pairing is monotone when opposite filtrations cancel on the relevant steps.
-/

module
public import P.AuxiliaryBounds.P.PolarOutputClosureAndIsometry
public import P.AuxiliaryBounds.S.SectionMassDefectPairingBounds
public import P.AuxiliaryBounds.B.BusemannAdditivityForSplitVectors
public import P.Auxiliary.F.FiltrationPairingAndOpposites

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory MetricCone AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : LocalExpansionData L}

theorem stage_pairing_adapted_eq_zero (p : Place2 L) {u x : h.W.M.F} (hu : InAdaptedPathRange h u) (hx : InAdaptedPathRange h x) :
    sectionMassDefect (h.stageFactor p) u x = 0 := by
  have hu0 := hu.first_moment_eq_zero2
  have hx0 := hx.first_moment_eq_zero2
  have hiso := hu.first_joint_of_inputs (adapted_path_distance_identity h) p hx
  have hb := ((h.stageFactor p).inner_le_busemann u x).2 ((h.stageFactor p).nu2 x) ((h.stageFactor p).center_properties x x).2.1
  rw [(h.stageFactor p).dist_center_origin, centered_of_first_moment_zero hu0, centered_of_first_moment_zero hx0, dist_comm, hiso, MetricCone.dist_sq_eq_norm_sq_sub_inner] at hb
  have hnn := section_mass_defect_nonneg (h.stageFactor p) hu0 hx0
  unfold sectionMassDefect at hnn ⊢
  linarith

theorem stage_bilin_mono (p : Place2 L) {x x' T T' Λ : h.W.M.F} (hx : InAdaptedPathRange h x) (hx' : InAdaptedPathRange h x')
    (hT : InAdaptedPathRange h T) (hT' : InAdaptedPathRange h T') (hTopNegCompatible : Filtration2.IsOpposite T T') (he : x ⊞₂ T = x' ⊞₂ T)
    (hkx : Filtration2.CancelsOnSteps T T' x') (hCancelsLam : Filtration2.CancelsOnSteps T T' Λ) (hΛ : Λ.mean2 = 0) :
    (h.stageFactor p).b Λ ((h.stageFactor p).nu2 x) ≤ (h.stageFactor p).b Λ ((h.stageFactor p).nu2 x') := by
  have hx0 := hx.first_moment_eq_zero2
  have hXPrimeDegreeZero := hx'.first_moment_eq_zero2
  have hTDegreeZero := hT.first_moment_eq_zero2
  have hTPrimeDegreeZero := hT'.first_moment_eq_zero2
  have hd := stage_pairing_adapted_eq_zero p hT hx
  have h1 := pairing_box_lower_bound_of_defect (h.stageFactor p) hΛ hx0 hTDegreeZero
  rw [hd, mul_zero, Real.sqrt_zero, mul_zero, sub_zero, he] at h1
  have hk : Filtration2.CancelsOnSteps T T' (x' ⊞₂ T) := hTopNegCompatible.compatible_box hkx hTopNegCompatible.compatible_left
  have hip : pairing2 (x' ⊞₂ T) T' + pairing2 (x' ⊞₂ T) T = 0 := by
    have := (hTopNegCompatible.compatible_iff_inner_add_eq_zero (x' ⊞₂ T)).1 hk
    linarith
  have hm : (x' ⊞₂ T).mean2 = 0 := by rw [Filtration2.degree_box, hXPrimeDegreeZero, hTDegreeZero, add_zero]
  have hsum : T' ⊞₂ T = 0 := hTopNegCompatible.symm
  have h2 := busemann_add_gram_le (h.stageFactor p) hm hTPrimeDegreeZero hTDegreeZero hΛ hsum (hT'.dist_nu_smul (adapted_path_distance_identity h) p hT) hip
  rw [hTopNegCompatible.box_opposite_cancel hkx] at h2
  have hOppositeBound := (hTopNegCompatible.compatible_iff_inner_add_eq_zero Λ).1 hCancelsLam
  linarith

end ZeroEstimates.Field.Quantitative2
