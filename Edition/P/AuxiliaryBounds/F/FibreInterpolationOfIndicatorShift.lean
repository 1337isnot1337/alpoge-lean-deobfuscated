/- Reading edition
For an admissible indicator weight, computes the fibre interpolation of a family shifted
by rescaled ratio and base vectors as a limiting coordinate term plus a weighted multiple
of the base vector.
-/

module
public import P.AuxiliaryBounds.P.ProjectiveFibreOrthogonality
public import P.ZeroEstimates.I.IdentityScoreAndLimitSlopeFixedPoints
public import P.Auxiliary.B.BoxMidpointGramIdentities

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone.PerturbedInterpolationNorm
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace AuxiliaryTheory.PrimeCoordinates.ImportedGap

variable {p : ℕ} [Fact p.Prime] {M : FiniteRankModel.{0} (PrimeFieldClosure p)} (B : TransportedFamily p M)

theorem fibre_interp_shift_indicator {γ : ℝ → ℝ≥0} (hγ : isAdmissibleWeight p γ) {I : Set ℝ} (hI : γ = I.indicator Real.toNNReal)
    (N : Finset (OnePoint (ZMod p))) (ω β : OnePoint (ZMod p) → ℝ≥0) {y : OnePoint (ZMod p) → M.F}
    (hy : ∀ v ∈ N, SlotIndex B γ (y v)) (s : OnePoint (ZMod p)) :
    fibreInterp p N (fun v => (ω v • ImportedGap.ratio_scalar_descends B γ v ⊞₂ β v • ImportedGap.V B γ) ⊞₂ y v) s =
      (limitDensity N ω • coordinateSetoid B γ (limitSlopeMap N ω s) ⊞₂ fibreInterp p N y s) ⊞₂
        (∑ v ∈ N, (ω v * (1 / 2) + β v)) • ImportedGap.V B γ := by
  have hV : Filtration2.IsOpposite (V B γ) (V' B γ) := opposite_V B hγ
  have hCone : ∀ (a : ℝ≥0) u, MetricCone.Orthogonal2 (V B γ) (V' B γ) (a • coordinateSetoid B γ u) := fun a u =>
    orthogonal_smul_left (orthogonal_plane_pair B hγ hγ u).1 a
  have hA : ∀ v ∈ N, (ω v • ImportedGap.ratio_scalar_descends B γ v ⊞₂ β v • ImportedGap.V B γ) ⊞₂ y v =
      (ω v • coordinateSetoid B γ v ⊞₂ y v) ⊞₂ (ω v * (1 / 2) + β v) • ImportedGap.V B γ := by
    intro v hWitness
    rw [← (midpoint_box_half_plane B hγ v).1, smul_box, smul_smul, MetricCone2.box_smul_box_smul_add]
    exact box_smul_swap_of_orthogonal hV (hCone _ v) (SlotIndex.orthogonal_plane_pair hγ (hy v hWitness)) _
  rw [projective_op_congr N s hA,
    fibreInterp_boxAdd_smul hV (fun v hWitness => orthogonal_boxAdd_of_opposite hV (hCone _ v) (SlotIndex.orthogonal_plane_pair hγ (hy v hWitness)))]
  congr 1
  unfold fibreInterp
  have h := support_fiber_limit_weighted_add p (mass_eq_one B) (isProjectiveTripleExtension_of_indicator (B := B) hγ hI) N
    (fun u => y (Function.invFun (embed2 (K := PrimeFieldClosure p) p) u)) (fun v hWitness => by simpa using SlotIndex.cancelsOnTriple_midpoints hγ (hy v hWitness)) ω
    (fun u => ω (Function.invFun (embed2 (K := PrimeFieldClosure p) p) u)) (fun v _ => by simp) s
  simpa using h

end ZeroEstimates.Cone.PerturbedInterpolationNorm
