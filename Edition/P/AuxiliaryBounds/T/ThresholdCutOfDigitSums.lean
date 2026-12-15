/- Reading edition
Shows that subtracting a threshold from the zero profile gives zero and that the cut of
zero vanishes. Cutting a combination of two layered digit sums subtracts the threshold
from each profile separately.
-/

module
public import P.AuxiliaryBounds.T.ThresholdSubtractionAndGramIdentity

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone.Threshold
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W} (S : Scheme2 D)
  {n : ℕ} {a c : ℕ → ℝ → ℝ≥0}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0} {F : SampleDomain → σ → ZMod (p ^ n)}

omit [Fact p.Prime] in
theorem isDecreasingProfile_zero (n : ℕ) : IsDecreasingProfile n (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

omit [Fact p.Prime] in
theorem zero_sub_threshold (θ : ℝ≥0) : (fun i μ => (0 : ℕ → ℝ → ℝ≥0) i μ - θ) = 0 := by
  funext i μ
  simp

include S in
theorem cut_zero2 (θ : ℝ≥0) : PrimeCoordinates.cut2 W θ (0 : W.M.F) = 0 := by
  have h := cut_layeredDigitSum S (isDecreasingProfile_zero 1) (isDecreasingProfile_zero 1) θ (j := 0)
  rw [zero_sub_threshold, layered_digit_sum_zero S (DigitPartitions.generalPosition_evenBasisForm 0).exists_uniform_multiplier_of_lifts, layered_digit_sum_zero S (DigitPartitions.generalPosition_evenBasisForm 1).exists_uniform_multiplier_of_lifts, box_zero] at h
  exact h

theorem cut_layeredDigitSum_pair {j : ℕ} (ha : IsDecreasingProfile (j + 1) a) (hc : IsDecreasingProfile (j + 1) c) (θ : ℝ≥0)
    {E E' : SampleDomain → ZMod (p ^ (j + 1))} (hE : Uniform2 (pair2 E E')) :
    PrimeCoordinates.cut2 W θ (layeredDigitSum S (j + 1) a E ⊞₂ layeredDigitSum S (j + 1) c E') =
      layeredDigitSum S (j + 1) (fun i μ => a i μ - θ) E ⊞₂ layeredDigitSum S (j + 1) (fun i μ => c i μ - θ) E' := by
  have hDigitPartitionPair : DigitPartitions.GeneralPosition2 (DigitPartitions.pairDigitIndices p j 0 1) (DigitPartitions.evenBasisPair p j 0 1) := DigitPartitions.generalPosition_pair_evenBasisForm (by norm_num)
  have u0 : Uniform2 (DigitPartitions.evenBasisForm p j 0) := (DigitPartitions.generalPosition_evenBasisForm 0).exists_uniform_multiplier_of_lifts
  have u1 : Uniform2 (DigitPartitions.evenBasisForm p j 1) := (DigitPartitions.generalPosition_evenBasisForm 1).exists_uniform_multiplier_of_lifts
  have hu : Invariant2 (DigitPartitions.evenBasisPair p j 0 1)
      (layeredDigitSum S (j + 1) a (DigitPartitions.evenBasisForm p j 0) ⊞₂ layeredDigitSum S (j + 1) c (DigitPartitions.evenBasisForm p j 1)) :=
    fixed_box (((equivariant_polar_layered_digit_sum S ha).eqv.perm_apply_eq_of_fixes_torsion u0).mono fst_factors_through_pair) (((equivariant_polar_layered_digit_sum S hc).eqv.perm_apply_eq_of_fixes_torsion u1).mono snd_factors_through_pair)
  obtain ⟨g, hg, hg'⟩ := Uniform2.conj_pair hDigitPartitionPair.exists_uniform_multiplier_of_lifts hE
  subst hg hg'
  rw [← (equivariant_polar_layered_digit_sum S ha).eqv g _ u0, ← (equivariant_polar_layered_digit_sum S hc).eqv g _ u1, ← smul_box2, ← smul_weight_cut g (hu.fixed_by_finite_coord_stabilizer hDigitPartitionPair.exists_uniform_multiplier_of_lifts.1) θ,
    cut_layeredDigitSum S ha hc θ, smul_box2, (equivariant_polar_layered_digit_sum S (isDecreasingProfile_sub ha θ)).eqv g _ u0,
    (equivariant_polar_layered_digit_sum S (isDecreasingProfile_sub hc θ)).eqv g _ u1]

theorem weighted_sum_depth_zero (a : ℕ → ℝ → ℝ≥0) (E : SampleDomain → ZMod (p ^ 0)) : layeredDigitSum S 0 a E = 0 := by
  simp [layeredDigitSum, coneSum]

end ZeroEstimates.Cone.Threshold
