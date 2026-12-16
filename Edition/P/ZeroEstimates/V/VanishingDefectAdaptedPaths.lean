/- Reading edition
Under an isometry-type condition on the parameter data, shows the section mass defect
vanishes for adapted paths with independent labels and zero first moment, and deduces a
superadditivity inequality for the associated bilinear pairing after concatenation.
-/

module
public import P.ZeroEstimates.P.PlacePairingSectionDefectInequality
public import P.ZeroEstimates.A.AdaptedPathDistanceIdentity
public import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry
public import P.ZeroEstimates.I.IndependentStagePairingNonpositivity

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory MetricCone AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : LocalExpansionData L} {Γ Δ : Type}

theorem pairing_eq_zero_of_indep (hI : AdaptedPathDistanceIdentity h) (p : Place2 L) {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (hDataZ : Indep Z Z')
    {a : PartitionPath CoordSlot} (ha : a.IsFinitelyAdapted) (hu : Invariant2 Z (h.W.F a)) {x : h.W.M.F} (hx : Invariant2 Z' x) (hx0 : x.mean2 = 0) :
    sectionMassDefect (h.stageFactor p) (h.W.F a) x = 0 := by
  have hu0 : (h.W.F a).mean2 = 0 := (h.W.degree_norm_embed ha).1
  haveI := h.isDense
  have hip : pairing2 (h.W.F a) x = 0 := gram_eq_zero_of_indep hDataZ (polar_of_adapted_path ha) hu hx
  have hnn := section_mass_defect_nonneg (h.stageFactor p) hu0 hx0
  have hb := pairing_nonpos_of_indep hI p hDataZ ha hu hx hx0
  unfold sectionMassDefect at hnn ⊢
  rw [hip] at hnn ⊢
  linarith

theorem pairing_add_gram_le (hI : AdaptedPathDistanceIdentity h) (p : Place2 L) {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (hDataZ : Indep Z Z')
    {a : PartitionPath CoordSlot} (ha : a.IsFinitelyAdapted) (hu : Invariant2 Z (h.W.F a)) {x : h.W.M.F} (hx : Invariant2 Z' x) (hx0 : x.mean2 = 0)
    {y : h.W.M.F} (hy : y.mean2 = 0) :
    (h.stageFactor p).b y ((h.stageFactor p).nu2 x) + pairing2 y (h.W.F a) ≤ (h.stageFactor p).b y ((h.stageFactor p).nu2 (x ⊞₂ h.W.F a)) := by
  have hd := pairing_eq_zero_of_indep hI p hDataZ ha hu hx hx0
  have h' := pairing_box_lower_bound_of_defect (h.stageFactor p) hy hx0 (h.W.degree_norm_embed ha).1
  rw [hd, mul_zero, Real.sqrt_zero, mul_zero, sub_zero] at h'
  exact h'

end ZeroEstimates.Field.Quantitative2
