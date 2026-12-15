/- Reading edition
Bounds the distance between prime evaluations of a gathered point and a local partition
element using the gathered norm and partition entropy for most good primes.
-/

module

public import P.Zeta.G.GatheredPointResidueApproximation
public import P.ZeroEstimates.L.LocalConePositivityAndGlobalGramBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.RealizationSystem.GatheredGramLowerBounds.PartitionPrimeDistance
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZetaTheory.RealizationSystem

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : ZeroEstimates.Field.Quantitative2.Setup2 L} {sc : InfiniteDepthScaling} {c : ℕ} {B : ℝ}
  (R : RealizationSystem w sc c B)

theorem for_most_primes_dist_partition_le {m q : ℕ} [NeZero q] {a : GaloisWeightFamily L} (hc : 1 ≤ c) (ha : ShiftChainCondition w sc c B m a)
    (hq : IsAdmissibleExtension w sc m q) {X : SampleDomain → ResidueVector w.D q} (hX : Uniform2 X) {Δ : Type} [Fintype Δ] {Z : SampleDomain → Δ} (hDataZ : Loc Z) :
    sc.ω.ForMostGoodPrimes (1 / 10) fun P => dist (w.reduce2 P (R.evalOrZero a q X)) (w.reduce2 P (partitionValue w.W Z)) ≤
      sc.e + √((norm2 (R.evalOrZero a q X) + sc.e) ^ 2 + H Z) := by
  obtain ⟨-, hIn, hn⟩ := GatheredPointApproximation.normalized_model_identities ha
  have hst : ∀ τ, IsDecreasingProfile m (a τ) := by
    obtain ⟨-, -, g, -, -, hForallTau⟩ := ha
    exact fun τ => (hForallTau τ).1
  obtain ⟨-, -, hM⟩ := GatheredPointApproximation.is_good_combined_point_gather_at R ha hq hX
  rw [hn] at hM
  refine PrimeWeights2.ForMostGoodPrimes.mono _ hM le_rfl ?_
  intro P hP hQ
  have hSp : P ∈ w.SubFamily := hIn hP
  obtain ⟨E, hE⟩ := GatheredPointApproximation.prime_power_reduction_estimate hc ha hq hX P hP
  have hConstantFamily : w.conjugatesNearResidues P m sc.τ E (fun _ => w.galoisIntegerLift 1 X) :=
    ⟨hE.1, fun α τ' => (hE.2 α τ').trans (by linarith [sc.tauPos])⟩
  set x := R.evalOrZero a q X with hx
  set c : (w.A.res P).M.F := coneSum Finset.univ fun i : Unit × (L ≃ₐ[ℚ] L) => w.toBase5.cone2 P m (a i.2) (E i)
    with hcEq
  have h1 : dist (w.reduce2 P x) c ≤ sc.e := hQ E hConstantFamily
  have hpos : 0 ≤ pairing2 c (partitionValue (w.A.res P) Z) := by
    classical
    haveI : NeZero ((P : ℕ) ^ m) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    rw [inner_comm]
    refine le_trans ?_ (AuxiliaryTheory.PrimeCoordinates.sum_inner_le_inner_finset_box_sum _ _ _)
    refine Finset.sum_nonneg fun i _ => ?_
    exact (w.gram_cone_partition_nonneg P (hst i.2) (ZeroEstimates.nondegenerate_component3 (q := fun _ => (P : ℕ) ^ m) (by convert hE.1) i) hDataZ).trans_eq (inner_comm _ _)
  rw [w.reduceAt_partitionElement hSp hDataZ]
  have hNormSqEqH : norm2 (partitionValue (w.A.res P) Z) ^ 2 = H Z := normFromZero_partitionElement_sq hDataZ
  have hr : norm2 (w.reduce2 P x) = norm2 x := (w.reduceAt_firstMoment_and_norm hSp x).2
  have hnc : norm2 c ≤ norm2 x + sc.e := by
    have hDistTriangle := dist_triangle c (w.reduce2 P x) 0
    have hDistCLe : dist c (w.reduce2 P x) ≤ sc.e := by rw [dist_comm]; exact h1
    have hc0 : norm2 c = dist c 0 := rfl
    have hr0 : norm2 (w.reduce2 P x) = dist (w.reduce2 P x) 0 := rfl
    linarith
  have hdc : dist c (partitionValue (w.A.res P) Z) ≤ √((norm2 x + sc.e) ^ 2 + H Z) := by
    apply Real.le_sqrt_of_sq_le
    rw [dist_sq_eq_norm_sq_sub_inner]
    have h0 := normOf_nonneg c
    nlinarith
  calc dist (w.reduce2 P x) (partitionValue (w.A.res P) Z)
      ≤ dist (w.reduce2 P x) c + dist c (partitionValue (w.A.res P) Z) := dist_triangle _ _ _
    _ ≤ sc.e + √((norm2 x + sc.e) ^ 2 + H Z) := add_le_add h1 hdc

end ZetaTheory.RealizationSystem.GatheredGramLowerBounds.PartitionPrimeDistance
