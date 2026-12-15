/- Reading edition
Uses nearby points with nonnegative Gram pairing to bound the distance between prime
evaluations of two gathered points for most good primes.
-/

module
public import P.Zeta.G.GatheredPointResidueApproximation
public import P.Zeta.R.ResidueConeSumGramNonnegativity

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.RealizationSystem.GatheredGramLowerBounds.GatheredPairPrimeDistance
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZetaTheory.RealizationSystem

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : ZeroEstimates.Field.Quantitative2.Setup2 L} {sc : InfiniteDepthScaling} {c : ℕ} {B : ℝ}
  (R : RealizationSystem w sc c B)

theorem dist_le_sqrt_of_rel_le {X : Type*} [MetricSpace X] [MetricCone X] {y y' z z' : X} {e N N' : ℝ}
    (h1 : dist y z ≤ e) (h2 : dist y' z' ≤ e) (hip : 0 ≤ pairing2 z z') (hN : norm2 y ≤ N) (hN' : norm2 y' ≤ N') :
    dist y y' ≤ 2 * e + √((N + e) ^ 2 + (N' + e) ^ 2) := by
  have hz : norm2 z ≤ N + e := by
    have := dist_triangle z y 0
    have hZNonneg3 : norm2 z = dist z 0 := rfl
    have hy0 : norm2 y = dist y 0 := rfl
    rw [dist_comm] at h1
    linarith
  have hz' : norm2 z' ≤ N' + e := by
    have := dist_triangle z' y' 0
    have hZNonneg3 : norm2 z' = dist z' 0 := rfl
    have hy0 : norm2 y' = dist y' 0 := rfl
    rw [dist_comm] at h2
    linarith
  have hDistLeSqrt : dist z z' ≤ √((N + e) ^ 2 + (N' + e) ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    rw [dist_sq_eq_norm_sq_sub_inner]
    have a1 := pow_le_pow_left₀ (normOf_nonneg z) hz 2
    have a2 := pow_le_pow_left₀ (normOf_nonneg z') hz' 2
    linarith
  have ht := dist_triangle4 y z z' y'
  rw [dist_comm z' y'] at ht
  linarith

theorem most_primes_gather_pair_dist_le {m m' q q' : ℕ} [NeZero q] [NeZero q'] {a a' : GaloisWeightFamily L} (hc : 1 ≤ c)
    (ha : ShiftChainCondition w sc c B m a) (ha' : ShiftChainCondition w sc c B m' a') (hq : IsAdmissibleExtension w sc m q) (hq' : IsAdmissibleExtension w sc m' q')
    {X : SampleDomain → ResidueVector w.D q} {X' : SampleDomain → ResidueVector w.D q'} (hX : Uniform2 X) (hX' : Uniform2 X') :
    sc.ω.ForMostGoodPrimes (1 / 5) fun P => dist (w.reduce2 P (R.evalOrZero a q X)) (w.reduce2 P (R.evalOrZero a' q' X')) ≤
      2 * sc.e + √((norm2 (R.evalOrZero a q X) + sc.e) ^ 2 + (norm2 (R.evalOrZero a' q' X') + sc.e) ^ 2) := by
  obtain ⟨-, hIn, hn⟩ := GatheredPointApproximation.normalized_model_identities ha
  obtain ⟨-, -, hn'⟩ := GatheredPointApproximation.normalized_model_identities ha'
  obtain ⟨-, -, g, -, -, hgSpec⟩ := id ha
  obtain ⟨-, -, g', -, -, hgPrimeSpec⟩ := id ha'
  obtain ⟨-, -, hM1⟩ := GatheredPointApproximation.is_good_combined_point_gather_at R ha hq hX
  obtain ⟨-, -, hM2⟩ := GatheredPointApproximation.is_good_combined_point_gather_at R ha' hq' hX'
  rw [hn] at hM1
  rw [hn'] at hM2
  change sc.ω.ForMostGoodPrimes (1 / 10) _ at hM1 hM2
  have hτ : sc.τ / 4 ≤ sc.τ := by
    have := sc.tauPos
    linarith
  refine PrimeWeights2.ForMostGoodPrimes.mono _ (PrimeWeights2.ForMostGoodPrimes.conj2 _ hM1 hM2) (by norm_num) ?_
  rintro P hP ⟨hPBound, hQBound⟩
  obtain ⟨E, hE⟩ := GatheredPointApproximation.prime_power_reduction_estimate hc ha hq hX P hP
  obtain ⟨E', hEPrime⟩ := GatheredPointApproximation.prime_power_reduction_estimate hc ha' hq' hX' P hP
  have hc1 := hPBound E ⟨hE.1, fun α τ' => (hE.2 α τ').trans hτ⟩
  have hEPrimeBound := hQBound E' ⟨hEPrime.1, fun α τ' => (hEPrime.2 α τ').trans hτ⟩
  have hip := ResidueConeGramNonnegativity.gram_cone_sums_nonneg w P (A := fun p : Unit × (L ≃ₐ[ℚ] L) => a p.2)
    (A' := fun p : Unit × (L ≃ₐ[ℚ] L) => a' p.2) (fun i => (hgSpec i.2).1) (fun i => (hgPrimeSpec i.2).1) hE hEPrime
  have hSp : P ∈ w.SubFamily := hIn hP
  exact dist_le_sqrt_of_rel_le hc1 hEPrimeBound hip (le_of_eq (w.reduceAt_firstMoment_and_norm hSp _).2) (le_of_eq (w.reduceAt_firstMoment_and_norm hSp _).2)

end ZetaTheory.RealizationSystem.GatheredGramLowerBounds.GatheredPairPrimeDistance
