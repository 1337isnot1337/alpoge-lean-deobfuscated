/- Reading edition
Bounds the distance between a reduced combined approximant and a box sum of cones for most
good primes and all sufficiently accurate nondegenerate residues.
-/

module

public import P.ZeroEstimates.D.DyadicBandProfilesAndScaleParameters
public import P.ZeroEstimates.N.NondegenerateModularWitnesses
public import P.ZeroEstimates.P.PathApproximationBoxSumsAndReductions
public import P.ZeroEstimates.W.WeightPairingNormEstimates
public import P.ZeroEstimates.P.PartitionPathApproximationBounds
public import P.ZeroEstimates.W.WeightedRationalApproximantAssembly
public import P.ZeroEstimates.E.EntropyAndCenteredConeSumBounds
public import P.ZeroEstimates.M.ModularCouplingsAndConeDistanceFormula
public import P.ZeroEstimates.E.ExplicitApproximationErrorEstimates
public import P.Zeta.A.ApproximantComparisonAcrossPrimes

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SelectedCoordinatePairs.PrimeReductionTransfer

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable (w : ZeroEstimates.Setup2) {σ : Type} [Fintype σ] [DecidableEq σ]

set_option maxHeartbeats 800000 in
theorem dist_reduced_combined_cones_le {sc : InfiniteDepthScaling} {q : σ → ℕ} [∀ α, NeZero (q α)] {a : σ → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.VanishingWeights sc (q α) (a α)) {X : ∀ α, SampleDomain → ZMod (q α)} (hX : Uniform2 fun ω α => X α ω)
    (hN : 10 * (Fintype.card σ : ℝ) ≤ sc.T) :
    sc.ω.ForMostGoodPrimes (1 / 8) fun P =>
      ∀ E : σ → SampleDomain → ZMod ((P : ℕ) ^ sc.n), Uniform2 (fun ω α => E α ω) →
        (∀ α, prob (fun ω => E α ω ≠ project2 _ (lift2 (X α)) ω) ≤ sc.τ) →
        dist (w.A.restrictValue P (w.combinedApproximant J X)) (coneSum Finset.univ fun α => w.cone2 P sc.n (a α) (E α)) ≤
          22 * Fintype.card σ * sc.e := by
  classical
  set N := Fintype.card σ with hNDef5
  have hT : 100 ≤ sc.T := sc.hundred_le_T
  have hTLeG : sc.T ≤ sc.G := sc.threshold_le_half
  have he : 0 < sc.e := sc.tPowInvPos
  have hELeOneDivT : sc.e ≤ 1 / sc.T := sc.power_bound
  have he1 : sc.e ≤ 1 / 100 := hELeOneDivT.trans (one_div_le_one_div_of_le (by norm_num) hT)
  have hG : 100 ≤ sc.G := hT.trans hTLeG
  rcases isEmpty_or_nonempty σ with hσ | hσ
  ·
    refine PrimeWeights2.ForMostGoodPrimes.mono sc.ω (PrimeWeights2.for_most_good_primes_of_forall_mem sc.ω (Q := fun _ => True)
      fun _ _ => trivial) (by norm_num) ?_
    intro P _ _ E _ _
    have hBoxSumZero : w.combinedApproximant J X = 0 := by
      unfold Setup2.combinedApproximant coneSum
      simp [Finset.univ_eq_empty]
    have hConeBoxSumZero : (coneSum Finset.univ fun α => w.cone2 P sc.n (a α) (E α)) = 0 := by
      unfold coneSum
      simp [Finset.univ_eq_empty]
    have hNCastEqZero : (N : ℝ) = 0 := by simp [hNDef5, Fintype.card_eq_zero]
    rw [hBoxSumZero, hConeBoxSumZero, hNCastEqZero]
    have h1 : dist (w.A.restrictValue P 0) 0 = norm2 (w.A.restrictValue P 0) := rfl
    have h2 : norm2 (0 : w.A.M.F) = dist (0 : w.A.M.F) 0 := rfl
    rw [h1, ArithmeticModel.norm_reduce, h2, dist_self]
    norm_num
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Fintype.card_pos
  have hELeNE : sc.e ≤ N * sc.e := le_mul_of_one_le_left he.le hN1
  have hNe : (N : ℝ) * sc.e ≤ 1 / 10 := by
    have h1 : (N : ℝ) * sc.e ≤ N * (1 / sc.T) := mul_le_mul_of_nonneg_left hELeOneDivT (by positivity)
    have h2 : (N : ℝ) * (1 / sc.T) ≤ 1 / 10 := by
      rw [mul_one_div, div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith
  have hTenNLeG : 10 * (N : ℝ) ≤ sc.G := hN.trans hTLeG
  have hCoordNondeg : ∀ α, Uniform2 (X α) := nondegenerate_component3 hX
  obtain ⟨-, hcomm⟩ := w.weighted_box_sum_path_approx Finset.univ (N := N) le_rfl Fintype.card_pos
    (fun α => (J α).Y (X α)) (fun _ => 1) sc.ω (R₀ := sc.G) (B₀ := sc.G) (e₀ := sc.e) (e₁ := sc.e / 4)
    (S := N * (sc.G + 2)) (fun α _ => (J α).mean _ (hCoordNondeg α)) (fun α _ => (J α).approx _ (hCoordNondeg α))
    (fun _ _ => le_rfl) (by linarith) (by linarith) he (by linarith) (by positivity) rfl
    (log_scale_cost_le_lambda hG he he1 hN1 hTenNLeG sc.lambdaLe)
  simp only [one_smul] at hcomm
  have hMostPrimesAllIndices : sc.ω.ForMostGoodPrimes (∑ _α ∈ Finset.univ, sc.e) fun P => ∀ α ∈ Finset.univ,
      ∀ E : SampleDomain → ZMod ((P : ℕ) ^ sc.n), IsApproximateReduction sc.τ E (lift2 (X α)) →
        dist (w.A.restrictValue P ((J α).Y (X α))) (w.cone2 P sc.n (a α) E) ≤ sc.e :=
    PrimeWeights2.forMostGoodPrimes_finset_conj sc.ω Finset.univ (fun _ => sc.e)
      (fun α P => ∀ E : SampleDomain → ZMod ((P : ℕ) ^ sc.n), IsApproximateReduction sc.τ E (lift2 (X α)) →
        dist (w.A.restrictValue P ((J α).Y (X α))) (w.cone2 P sc.n (a α) E) ≤ sc.e)
      fun α _ => (J α).names (X α) (hCoordNondeg α)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hNDef5] at hMostPrimesAllIndices
  refine PrimeWeights2.ForMostGoodPrimes.mono sc.ω (PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω hMostPrimesAllIndices hcomm) (by linarith) ?_
  rintro P - ⟨hPrimePowLe, hPc⟩ E hENondeg hEEstimate
  set C := coneSum Finset.univ fun α => w.cone2 P sc.n (a α) (E α) with hCDef
  set reducedBoxSum := coneSum Finset.univ fun α => w.A.restrictValue P ((J α).Y (X α)) with hSumDef3
  have hDistCReducedSumLe : dist C reducedBoxSum ≤ N * sc.e := by
    have h1 := ZetaTheory.ApproximantComparison.dist_finset_box_sum_le4 Finset.univ
      (fun α => w.cone2 P sc.n (a α) (E α)) (fun α => w.A.restrictValue P ((J α).Y (X α)))
    have h2 : ∑ α ∈ Finset.univ, dist (w.cone2 P sc.n (a α) (E α)) (w.A.restrictValue P ((J α).Y (X α))) ≤
        ∑ _α ∈ Finset.univ, sc.e := Finset.sum_le_sum fun α hα => by
      rw [dist_comm]
      exact hPrimePowLe α hα (E α) ⟨nondegenerate_component3 hENondeg α, hEEstimate α⟩
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hNDef5] at h2
    linarith only [h1, h2]
  have hDistReducedBoxSumLe : dist reducedBoxSum (w.A.restrictValue P (w.combinedApproximant J X)) ≤ 20 * N * sc.e + sc.e / 4 := by
    rw [dist_comm]; exact hPc
  have t := dist_triangle (w.A.restrictValue P (w.combinedApproximant J X)) reducedBoxSum C
  rw [dist_comm (w.A.restrictValue P (w.combinedApproximant J X)) reducedBoxSum, dist_comm reducedBoxSum C] at t
  linarith only [t, hDistCReducedSumLe, hDistReducedBoxSumLe, hELeNE, he]

end ZetaTheory.SelectedCoordinatePairs.PrimeReductionTransfer
