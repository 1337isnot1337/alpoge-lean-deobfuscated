/- Reading edition
Shows full digit reduction is the identity, projective companions are determined by the
pair, and cones and paired cones built from nondegenerate residues are fixed by their
stabilizers.
-/

module
public import P.AuxiliaryBounds.C.ConeFibreInterpolationInequalities
public import P.AuxiliaryBounds.P.ProjectiveFramesAndLayeredDigitSums
public import P.AuxiliaryBounds.C.CATZeroProjectiveLimitBounds
public import P.PrimeCoordinates.R.RenamingGroupStabilizerProjections
public import P.AuxiliaryBounds.N.NondegeneratePairToolkit

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone.Invariance2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W} (S : Scheme2 D)
  {n : ℕ} {a c : ℕ → ℝ → ℝ≥0}

theorem reduce_top_comp (E : SampleDomain → ZMod (p ^ n)) : reduce2 p n ∘ E = E := by
  funext ω
  simp [reduce2]

theorem Invariant2.of_cone {E : SampleDomain → ZMod (p ^ n)} (ha : IsDecreasingProfile n a) (hE : Uniform2 E) : Invariant2 E (layeredDigitSum S n a E) := by
  have h := (layered_digit_sum_truncate S ha le_rfl hE).1
  rwa [reduce_top_comp] at h

theorem projective_form_determined_by_pair2 (E₁ E₂ : SampleDomain → ZMod (p ^ n)) (v : OnePoint (ZMod p)) :
    determinedBy (projectiveForm E₁ E₂ v) (pair2 E₁ E₂) := by
  intro ω ω' h
  simp only [pair2, Prod.mk.injEq] at h
  cases v with
  | infty => simp [projectiveForm, h.2]
  | coe s => simp [projectiveForm, h.1, h.2]

theorem projectiveCompanion_determinedBy_pair (E₁ E₂ : SampleDomain → ZMod (p ^ n)) (v : OnePoint (ZMod p)) :
    determinedBy (projectiveCompanion (p := p) E₁ E₂ v) (pair2 E₁ E₂) := by
  intro ω ω' h
  simp only [pair2, Prod.mk.injEq] at h
  cases v with
  | infty => simp [projectiveCompanion, h.1]
  | coe s => simp [projectiveCompanion, h.2]

theorem Invariant2.of_pairedCone (ha : IsDecreasingProfile n a) (hc : IsDecreasingProfile n c) {E₁ E₂ : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 (pair2 E₁ E₂))
    (v : OnePoint (ZMod p)) : Invariant2 (pair2 E₁ E₂) (pairedCone S n a c E₁ E₂ v) := by
  have hl := (nondegenerate_shear (p := p) hE v).1
  exact EquivariantPartitions.fixed_box ((Invariant2.of_cone S ha hl.of_pair_left).mono (projective_form_determined_by_pair2 E₁ E₂ v))
    ((Invariant2.of_cone S hc hl.snd).mono (projectiveCompanion_determinedBy_pair E₁ E₂ v))

end ZeroEstimates.Cone.Invariance2
