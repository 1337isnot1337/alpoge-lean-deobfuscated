/- Reading edition
Computes the Gram pairing of an independent partition element with a cone shell point as
the sum of the masses of the decreasing profiles.
-/

module
public import P.Zeta.S.ShellPointTriangularInvariance
public import P.Zeta.S.ScaledConeTelescoping
public import P.Zeta.W.WittOrbitLineSpecifications
public import P.ZeroEstimates.S.SingleCoordinateLayeredDigitSumProperties
public import P.PrimeCoordinates.N.NondegenerateVariablesAndDigitRecombination
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells.PartitionGramMass
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone Matrix ZetaTheory.WittFrameConstruction

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D)

theorem gram_pair_partition_eq_sum_mass_of_indep {σ Δ : Type} [Fintype σ] [DecidableEq σ] {n : ℕ} {A : σ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ α, ZeroEstimates.IsDecreasingProfile n (A α)) {E : SampleDomain → σ → ZMod (p ^ n)} (hE : Uniform2 E) {Y : SampleDomain → Δ} (hY : Indep E Y) :
    pairing2 (partitionValue W (pair2 E Y)) (ZeroEstimates.Cone.coneSum2 S n A E) = ∑ α, ZeroEstimates.Cone.mass2 p n (A α) := by
  have hIndep := (nondegenerate_family_iff (E := fun α ω => E ω α)).1 hE
  have key := indep_sum_with_extra_factor (Z := fun α ω => E ω α) (Z' := Y) hIndep.2 hY
    (fun α => (S.generator_cone_flat_polar_fixed (hIndep.1 α)).1.toClosedCone) (fun α x hx => (S.generator_cone_flat_polar_fixed (hIndep.1 α)).2 x hx)
    (x := fun α => partitionValue W fun ω => E ω α) (x' := fun α => ZeroEstimates.layeredDigitSum S n (A α) fun ω => E ω α)
    (fun α => Cone.gen (Or.inr (Or.inr rfl))) (fun α => ZeroEstimates.Cone.layered_digit_sum_mem_cone S (hA α))
    (partitionElement_fixedByStabilizer hY.2.1) ((stabilizer_fixed_closed_subcone Y).1.zero)
  have hSumEq : partitionValue W E = coneSum Finset.univ fun α => partitionValue W fun ω => E ω α :=
    partitionElement_eq_boxSum (e := fun α ω => E ω α) hE Finset.univ fun ω ω' => by
      simp only [Finset.mem_univ, true_implies]
      exact funext_iff
  have hsum := key.2.2.1
  rw [box_zero, inner_zero_right2, add_zero] at hsum
  rw [(partitionElement_pair_of_indep hY).1, hSumEq, ZeroEstimates.Cone.coneSum2, hsum]
  exact Finset.sum_congr rfl fun α _ => ZeroEstimates.Cone.gram_partition_layered_sum_eq_mass S (hA α) (hIndep.1 α)

end ZetaTheory.ProjectiveLineShells.PartitionGramMass
