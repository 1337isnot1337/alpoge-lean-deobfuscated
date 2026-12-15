/- Reading edition
Shows the Gram pairing of a joint partition element with the cone of residues equals the
sum of the individual profile masses, for primes P at least 7.
-/

module

public import P.Zeta.G.GatheredPointResidueApproximation
public import P.ZeroEstimates.V.VanishingApproximantGramBounds
public import P.ZeroEstimates.P.PartitionPairingsAndSignedDigits

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.RealizationSystem.ConeMassGram
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem gram_joint_partition_cone_eq_mass (w : Setup2 L) (P : Nat.Primes) [Fact (P : ℕ).Prime] (hP : 7 ≤ (P : ℕ)) {n : ℕ}
    [NeZero ((P : ℕ) ^ n)] {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ i, IsDecreasingProfile n (A i)) {E : σ → SampleDomain → ZMod ((P : ℕ) ^ n)} {Θ : Type} [Fintype Θ] [DecidableEq Θ]
    {Q : SampleDomain → Θ} (hConeInput : Uniform2 (pair2 (fun o i => E i o) Q)) :
    pairing2 (partitionValue (w.A.res P) (pair2 (fun o i => E i o) Q)) (w.toBase5.coneSum2 P n A E) = ∑ i, ZeroEstimates.Cone.mass2 P n (A i) := by
  classical
  have hConeMapEq : w.toBase5.coneSum2 P n A E =
      (w.toBase5.core P).shiftIncrement (ZeroEstimates.Cone.coneSum2 (w.toBase5.sys P hP) n A fun o α => E α o) := by
    unfold ZeroEstimates.Setup2.coneSum2 ZeroEstimates.Cone.coneSum2
    simp only [ZeroEstimates.Setup2.cone2, dif_pos hP]
    exact (AuxiliaryTheory.PrimeCoordinates.LogCircle.map_filtration_box_sum _ _ _ _).symm
  have hF : (w.toBase5.core P).shiftIncrement (partitionValue (w.toBase5.core P).W' (pair2 (fun o i => E i o) Q)) =
      partitionValue (w.A.res P) (pair2 (fun o i => E i o) Q) := (w.toBase5.core P).pushforward_partitionElement hConeInput.1
  rw [hConeMapEq, ← hF]
  refine (((w.toBase5.core P).gram_norm_pushforward _ _).1).trans ?_
  have hENondeg : Uniform2 fun o i => E i o := nondegenerate_fst_of_pair hConeInput
  have hEachENondeg : ∀ α, Uniform2 fun ω => E α ω := fun α => ((nondegenerate_family_iff (E := E)).1 hENondeg).1 α
  have hEachFactorsThroughPair : ∀ α, determinedBy (fun ω => E α ω) (pair2 (fun o i => E i o) Q) :=
    fun α ω ω' h => congrFun (fst_factors_through_pair _ _ ω ω' h) α
  have hPartitionGram : ∀ α, pairing2 (partitionValue (w.toBase5.core P).W' (pair2 (fun o i => E i o) Q))
      (ZeroEstimates.layeredDigitSum (w.toBase5.sys P hP) n (A α) fun ω => E α ω) = ZeroEstimates.Cone.mass2 P n (A α) := by
    intro α
    obtain ⟨m, Y, hind, h₁, h₂⟩ := ZeroEstimates.Cone.exists_independent_refinement hConeInput (hEachENondeg α) (hEachFactorsThroughPair α)
    rw [partitionElement_eq_of_refines h₂ h₁]
    exact ZeroEstimates.Cone.gram_indep_pair_layered_sum_eq_mass (w.toBase5.sys P hP) (hA α) (hEachENondeg α) hind
  have hfix : ∀ α ∈ (Finset.univ : Finset σ).toList, Invariant2 (pair2 (fun o i => E i o) Q)
      (ZeroEstimates.layeredDigitSum (w.toBase5.sys P hP) n (A α) fun ω => E α ω) :=
    fun α _ => ((ZeroEstimates.Cone.equivariant_polar_layered_digit_sum (w.toBase5.sys P hP) (hA α)).eqv.perm_apply_eq_of_fixes_torsion (hEachENondeg α)).mono (hEachFactorsThroughPair α)
  have h := (ZeroEstimates.Cone.foldr_add_fixed_and_gram_sum hConeInput (fun α => ZeroEstimates.layeredDigitSum (w.toBase5.sys P hP) n (A α) fun ω => E α ω) _
    hfix).2
  show pairing2 _ (coneSum Finset.univ fun α => ZeroEstimates.layeredDigitSum (w.toBase5.sys P hP) n (A α) fun ω => E α ω) = _
  rw [coneSum, h, Finset.sum_map_toList]
  exact Finset.sum_congr rfl fun α _ => hPartitionGram α

end ZetaTheory.RealizationSystem.ConeMassGram
