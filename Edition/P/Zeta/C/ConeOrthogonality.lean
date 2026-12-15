/- Reading edition
Proves the Gram pairing between a partition element of Z and a cone built from residues
independent of Z vanishes, for primes P at least 7.
-/

module

public import P.Zeta.G.GatheredPointResidueApproximation
public import P.ZeroEstimates.V.VanishingApproximantGramBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.RealizationSystem.ConeOrthogonality
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem gram_partition_cone_eq_zero2 (w : Setup2 L) (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) {n : ℕ}
    [NeZero ((P : ℕ) ^ n)] {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ i, IsDecreasingProfile n (A i)) {E : σ → SampleDomain → ZMod ((P : ℕ) ^ n)} (hE : Uniform2 fun o i => E i o) {Γ : Type}
    {Z : SampleDomain → Γ} (hIndepPairZ : Indep (fun o i => E i o) Z) :
    pairing2 (partitionValue (w.A.res P) Z) (w.toBase5.coneSum2 P n A E) = 0 := by
  have hConeEq : w.toBase5.coneSum2 P n A E =
      (w.toBase5.core P).shiftIncrement (ZeroEstimates.Cone.coneSum2 (w.toBase5.sys P hP) n A fun o i => E i o) := by
    unfold ZeroEstimates.Setup2.coneSum2 ZeroEstimates.Cone.coneSum2
    simp only [ZeroEstimates.Setup2.cone2, dif_pos hP]
    exact (AuxiliaryTheory.PrimeCoordinates.LogCircle.map_filtration_box_sum _ _ _ _).symm
  rw [hConeEq]
  show pairing2 (partitionValue (w.toBase5.A.res P) Z) _ = 0
  rw [← (w.toBase5.core P).pushforward_partitionElement hIndepPairZ.2.1, ((w.toBase5.core P).gram_norm_pushforward _ _).1, inner_comm]
  have hCone := ZeroEstimates.Cone.cone_sum_equivariant_polar (w.toBase5.sys P hP) hA
  exact gram_eq_zero_of_indep hIndepPairZ (hCone.outputNode _ hE) (ZeroEstimates.Cone.cone_sum_fixed_by_stabilizer (w.toBase5.sys P hP) hA hE) (partitionElement_fixedByStabilizer hIndepPairZ.2.1)

end ZetaTheory.RealizationSystem.ConeOrthogonality
