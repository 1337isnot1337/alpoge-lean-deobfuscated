/- Reading edition
Shows the Gram pairing of cones with partition elements is monotone in pointwise-ordered
profiles, locally and for cell families with a 1000eT error, and finds nondegenerate
prime-power approximations of lifts.
-/

module

public import P.ZeroEstimates.D.DyadicBandProfilesAndScaleParameters
public import P.ZeroEstimates.P.PathApproximationBoxSumsAndReductions
public import P.ZeroEstimates.N.NondegenerateModularWitnesses
public import P.ZeroEstimates.W.WeightPairingNormEstimates
public import P.ZeroEstimates.P.PartitionPathApproximationBounds
public import P.ZeroEstimates.R.ReducedDistanceTransferWithCommonSummand
public import P.Zeta.L.LayeredDigitSumGramComparison

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SelectedCoordinatePairs

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable (w : ZeroEstimates.Setup2)

theorem gram_le_gram_reduce_filtration (P : Nat.Primes) (a b : w.A.M.F) :
    pairing2 a b ≤ pairing2 (w.A.restrictValue P a) (w.A.restrictValue P b) := by
  have h1 := dist_sq_eq_norm_sq_sub_inner a b
  have h2 := dist_sq_eq_norm_sq_sub_inner (w.A.restrictValue P a) (w.A.restrictValue P b)
  rw [ArithmeticModel.norm_reduce, ArithmeticModel.norm_reduce] at h2
  have h3 := w.reduceFiltration_dist_le P a b
  have h4 := dist_nonneg (x := w.A.restrictValue P a) (y := w.A.restrictValue P b)
  nlinarith

theorem gram_cone_partition_mono (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {n : ℕ} {ξ η : ℕ → ℝ → ℝ≥0} (hξ : IsDecreasingProfile n ξ)
    (hη : IsDecreasingProfile n η) (hle : ∀ m μ, ξ m μ ≤ η m μ) {E : SampleDomain → ZMod ((P : ℕ) ^ n)} (hE : Uniform2 E)
    {Γ : Type} {V : SampleDomain → Γ} (hV : Loc V) :
    pairing2 (w.cone2 P n ξ E) (partitionValue (w.A.res P) V) ≤ pairing2 (w.cone2 P n η E) (partitionValue (w.A.res P) V) := by
  unfold Setup2.cone2
  rw [dif_pos h7, dif_pos h7, ← (w.core P).pushforward_partitionElement hV, ((w.core P).gram_norm_pushforward _ _).1,
    ((w.core P).gram_norm_pushforward _ _).1]
  exact gram_layered_mono (w.sys P h7) hξ hη hle hE hV

theorem exists_nondegenerate_mod_approx {sc : InfiniteDepthScaling} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.VanishingWeights sc q a)
    {X : SampleDomain → ZMod q} (hX : Uniform2 X) {P : Nat.Primes} (hP : P ∈ sc.ω.S) :
    ∃ E : SampleDomain → ZMod ((P : ℕ) ^ sc.n), IsApproximateReduction sc.τ E (lift2 X) := by
  haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  obtain ⟨E, hE⟩ := exists_nondegenerate_mod_approx2 (m := (P : ℕ) ^ sc.n) hX
  refine ⟨E, hE.mono ?_⟩
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hPLeY : (P : ℝ) ≤ sc.Y := (sc.bounded2 P hP).2
  have hP0 : (0 : ℝ) ≤ P := by positivity
  have hPrimePowLeYPow : ((P : ℕ) ^ sc.n : ℕ) ≤ sc.Y ^ sc.n := by
    push_cast
    exact pow_le_pow_left₀ hP0 hPLeY _
  have hHat := J.hat
  have hτ := sc.tauPos
  rw [div_le_iff₀ hq]
  have hYPowNonneg : 0 ≤ sc.Y ^ sc.n := le_trans (by positivity) hPrimePowLeYPow
  push_cast at hPrimePowLeYPow ⊢
  nlinarith

theorem gram_partition_mono_of_le {sc : InfiniteDepthScaling} {q : ℕ} [NeZero q] {ξ η : ℕ → ℝ → ℝ≥0} (J : w.VanishingWeights sc q ξ)
    (J' : w.VanishingWeights sc q η) (hle : ∀ m μ, ξ m μ ≤ η m μ) {X : SampleDomain → ZMod q} (hX : Uniform2 X) {Γ : Type}
    {V : SampleDomain → Γ} (hV : Loc V) (hEntropyVLe : H V ≤ sc.T) :
    pairing2 (J.Y X) (partitionValue w.A.toEquivariantModel V) ≤ pairing2 (J'.Y X) (partitionValue w.A.toEquivariantModel V) + 1000 * sc.e * sc.T := by
  have hT : 100 ≤ sc.T := sc.hundred_le_T
  have hTLeG : sc.T ≤ sc.G := sc.threshold_le_half
  have he : 0 < sc.e := sc.tPowInvPos
  have hELeInvT : sc.e ≤ 1 / sc.T := sc.power_bound
  have he1 : sc.e ≤ 1 / 100 :=
    le_trans hELeInvT (by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  have hG : 100 ≤ sc.G := le_trans hT hTLeG
  have hΛ : (sc.G / sc.e) ^ 20 ≤ sc.ω.Λ := sc.lambdaLe
  obtain ⟨t, htDef⟩ : ∃ t, t = sc.G / sc.e := ⟨_, rfl⟩
  rw [← htDef] at hΛ
  have hTMulE : t * sc.e = sc.G := by rw [htDef, div_mul_cancel₀ _ he.ne']
  have ht : 10 ^ 4 ≤ t := by rw [htDef, le_div_iff₀ he]; linarith only [he1, hG]
  have hGLeT : sc.G ≤ t := by
    rw [htDef, le_div_iff₀ he]
    have h1 := mul_le_mul_of_nonneg_left he1 (by linarith : (0 : ℝ) ≤ sc.G)
    linarith only [h1, hG]
  have htPos : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have htLeCube : t ≤ t ^ 3 := by
    have h1 : (1 : ℝ) ≤ t := by linarith
    nlinarith [mul_nonneg (mul_nonneg htPos.le (sub_nonneg.2 h1)) (by linarith : (0 : ℝ) ≤ t + 1)]
  have hSqrtTSq : √sc.T ^ 2 = sc.T := Real.sq_sqrt (by linarith)
  have hSqrtTNonneg : 0 ≤ √sc.T := Real.sqrt_nonneg _
  have hOneLeSqrtT : 1 ≤ √sc.T := by nlinarith only [hSqrtTSq, hSqrtTNonneg, hT]
  have hsq : √sc.T ≤ sc.T := by nlinarith only [hOneLeSqrtT, hSqrtTNonneg, hSqrtTSq]
  set f := partitionValue w.A.toEquivariantModel V with hfDef
  have hNormSqEqH : norm2 f ^ 2 = H V := normFromZero_partitionElement_sq hV
  have hNormNonneg : 0 ≤ norm2 f := normOf_nonneg f
  have hNormLeSqrtT : norm2 f ≤ √sc.T := by nlinarith only [hNormSqEqH, hEntropyVLe, hSqrtTSq, hNormNonneg, hSqrtTNonneg]
  have hf : w.PathApproximation f (10 * √sc.T ^ 2 / sc.e) (2000 * (√sc.T + 1)) sc.e :=
    pathApprox_partitionElement w hV hOneLeSqrtT he (by linarith) (by rw [hSqrtTSq]; exact hEntropyVLe)
  have hx' : w.PathApproximation (J'.Y X) sc.G sc.G sc.e := J'.approx X hX
  have hNormYLe : norm2 (J'.Y X) ≤ 2 * √sc.T := J'.norm_le_of_boundedBy w hX
  obtain ⟨δ, hDeltaDef⟩ : ∃ δ, δ = sc.e / 100 := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hDeltaDef]; positivity
  have hS1 : sc.G + 2 * δ ≤ 12 * t := by rw [hDeltaDef]; linarith
  have hTDivELeT : sc.T / sc.e ≤ t := by rw [htDef]; exact div_le_div_of_nonneg_right hTLeG he.le
  have hS2 : 10 * √sc.T ^ 2 / sc.e + 2 * δ ≤ 12 * t := by
    have hSqrtSqDivE : 10 * √sc.T ^ 2 / sc.e = 10 * (sc.T / sc.e) := by rw [hSqrtTSq]; ring
    rw [hSqrtSqDivE, hDeltaDef]; linarith
  obtain ⟨y, z, hy, hz, -, -, -, hm⟩ := w.exists_box_sum_approx hx' hf hδ hS1 hS2
  obtain ⟨K, hKDef⟩ : ∃ K, K = sc.e ^ 2 / (8 * (12 * t)) := ⟨_, rfl⟩
  have hK : 0 < K := by rw [hKDef]; positivity
  have hSK : 8 * (12 * t) * K = sc.e ^ 2 := by rw [hKDef]; field_simp
  have hq : 2 * (12 * t) / δ ≤ 2400 * t ^ 2 := by
    have h1 : 2400 * t ^ 2 * δ = 24 * t * sc.G := by rw [hDeltaDef, ← hTMulE]; ring
    rw [div_le_iff₀ hδ, h1]; nlinarith only [htPos, hG]
  have hH : sc.G + 2000 * (√sc.T + 1) + 2000 * (12 * t) * (2 * (12 * t) / δ) ≤ 10 ^ 8 * t ^ 3 := by
    have h1 : 2000 * (12 * t) * (2 * (12 * t) / δ) ≤ 2000 * (12 * t) * (2400 * t ^ 2) :=
      mul_le_mul_of_nonneg_left hq (by linarith)
    have h2 : 2000 * (12 * t) * (2400 * t ^ 2) = 57600000 * t ^ 3 := by ring
    linarith only [h1, h2, hsq, hTLeG, hGLeT, htLeCube, htPos, ht]
  have hOneLeKTimesFourth : 1 ≤ K * t ^ 4 := by
    have h1 : K * t ^ 4 = sc.G ^ 2 * t / 96 := by rw [hKDef, ← hTMulE]; field_simp; ring
    have hTenPowFourLeGSq : (10 : ℝ) ^ 4 ≤ sc.G ^ 2 := by nlinarith only [hG]
    rw [h1, le_div_iff₀ (by norm_num)]; nlinarith only [hTenPowFourLeGSq, ht]
  have hMain := ratio_le_one_tenth_of_power_bounds ht (by norm_num) hH hOneLeKTimesFourth hΛ
  have hJointGoodPrimes := PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω (PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω (J.names X hX) (J'.names X hX)) (hm sc.ω K hK)
  obtain ⟨P, hP, ⟨hNamesJ, hNamesJPrime⟩, -, hd⟩ := PrimeWeights2.ForMostGoodPrimes.exists sc.ω hJointGoodPrimes (by linarith)
  rw [hSK] at hd
  obtain ⟨E, hE⟩ := exists_nondegenerate_mod_approx w J hX hP
  have h7 : 7 ≤ (P : ℕ) := sc.ω.primeGe P hP
  set reducedF := partitionValue (w.A.res P) V with hPartitionDef
  have hrf : w.A.restrictValue P f = reducedF := reduce_partitionElement P hV
  have hReducedFNormEq : norm2 reducedF = norm2 f := by rw [← hrf, ArithmeticModel.norm_reduce]
  have hx := hNamesJ E hE
  have hSupport9 := hNamesJPrime E hE
  have s1 : pairing2 (J.Y X) f ≤ pairing2 (w.A.restrictValue P (J.Y X)) reducedF := by
    rw [← hrf]; exact gram_le_gram_reduce_filtration w P _ _
  have s2 : pairing2 (w.A.restrictValue P (J.Y X)) reducedF ≤ pairing2 (w.cone2 P sc.n ξ E) reducedF + norm2 reducedF * sc.e := by
    have h1 := inner_sub_le_norm_mul_dist reducedF (w.A.restrictValue P (J.Y X)) (w.cone2 P sc.n ξ E)
    rw [inner_comm reducedF, inner_comm reducedF] at h1
    have h2 := mul_le_mul_of_nonneg_left hx (normOf_nonneg reducedF)
    linarith only [h1, h2]
  have hBoundedStepComparison := gram_cone_partition_mono w P h7 J.toBoundedStep J'.toBoundedStep hle hE.exists_uniform_multiplier_of_lifts hV
  have hGramLeReduced : pairing2 (w.cone2 P sc.n η E) reducedF ≤ pairing2 (w.A.restrictValue P (J'.Y X)) reducedF + norm2 reducedF * sc.e := by
    have h1 := inner_sub_le_norm_mul_dist reducedF (w.cone2 P sc.n η E) (w.A.restrictValue P (J'.Y X))
    rw [inner_comm reducedF, inner_comm reducedF, dist_comm] at h1
    have h2 := mul_le_mul_of_nonneg_left hSupport9 (normOf_nonneg reducedF)
    linarith only [h1, h2]
  have hDistReducedY : dist (w.A.restrictValue P y) (w.A.restrictValue P (J'.Y X)) ≤ sc.e + 2 * δ :=
    (w.reduceFiltration_dist_le P y _).trans hy
  have hDistReducedZ : dist (w.A.restrictValue P z) reducedF ≤ sc.e + 2 * δ := by
    rw [← hrf]; exact (w.reduceFiltration_dist_le P z f).trans hz
  have hReduceDistLe : dist (w.A.restrictValue P y) (w.A.restrictValue P z) ≤
      dist (w.A.restrictValue P (J'.Y X)) reducedF + 2 * (sc.e + 2 * δ) := by
    have h1 := dist_triangle4 (w.A.restrictValue P y) (w.A.restrictValue P (J'.Y X)) reducedF (w.A.restrictValue P z)
    rw [dist_comm reducedF] at h1
    linarith
  have hD0 : 0 ≤ dist (w.A.restrictValue P (J'.Y X)) reducedF := dist_nonneg
  have hyz : dist y z ≤ dist (w.A.restrictValue P (J'.Y X)) reducedF + 2 * (sc.e + 2 * δ) + sc.e := by
    have h0 : 0 ≤ dist y z := dist_nonneg
    have h1 : 0 ≤ dist (w.A.restrictValue P y) (w.A.restrictValue P z) := dist_nonneg
    have h2 : dist (w.A.restrictValue P y) (w.A.restrictValue P z) ^ 2 ≤
        (dist (w.A.restrictValue P (J'.Y X)) reducedF + 2 * (sc.e + 2 * δ)) ^ 2 := pow_le_pow_left₀ h1 hReduceDistLe 2
    have hc0 : 0 ≤ dist (w.A.restrictValue P (J'.Y X)) reducedF + 2 * (sc.e + 2 * δ) := by linarith only [hD0, he, hδ]
    have hc : (dist (w.A.restrictValue P (J'.Y X)) reducedF + 2 * (sc.e + 2 * δ)) ^ 2 + sc.e ^ 2 ≤
        (dist (w.A.restrictValue P (J'.Y X)) reducedF + 2 * (sc.e + 2 * δ) + sc.e) ^ 2 := by
      nlinarith only [mul_nonneg hc0 he.le]
    have h3 : dist y z ^ 2 ≤ (dist (w.A.restrictValue P (J'.Y X)) reducedF + 2 * (sc.e + 2 * δ) + sc.e) ^ 2 := by
      linarith only [hd, h2, hc]
    nlinarith only [h3, h0, hc0, he]
  have hdx : dist (J'.Y X) f ≤ dist (w.A.restrictValue P (J'.Y X)) reducedF + 6 * sc.e := by
    have h1 := dist_triangle4 (J'.Y X) y z f
    rw [dist_comm (J'.Y X) y] at h1
    rw [hDeltaDef] at hy hz hyz
    linarith only [h1, hy, hz, hyz, he]
  have hDistReductionLe : dist (w.A.restrictValue P (J'.Y X)) reducedF ≤ dist (J'.Y X) f := by
    rw [← hrf]; exact w.reduceFiltration_dist_le P _ _
  have hdn : dist (J'.Y X) f ≤ 3 * √sc.T := by
    have h1 := dist_triangle (J'.Y X) 0 f
    have h2 : norm2 (J'.Y X) = dist (J'.Y X) 0 := rfl
    have h3 : norm2 f = dist f 0 := rfl
    rw [dist_comm 0 f] at h1
    linarith only [h1, h2, h3, hNormYLe, hNormLeSqrtT]
  have hI1 : 2 * pairing2 (w.A.restrictValue P (J'.Y X)) reducedF =
      norm2 (J'.Y X) ^ 2 + norm2 f ^ 2 - dist (w.A.restrictValue P (J'.Y X)) reducedF ^ 2 := by
    have h1 := dist_sq_eq_norm_sq_sub_inner (w.A.restrictValue P (J'.Y X)) reducedF
    rw [ArithmeticModel.norm_reduce, hReducedFNormEq] at h1
    linarith
  have hI2 : 2 * pairing2 (J'.Y X) f = norm2 (J'.Y X) ^ 2 + norm2 f ^ 2 - dist (J'.Y X) f ^ 2 := by
    have h1 := dist_sq_eq_norm_sq_sub_inner (J'.Y X) f
    linarith
  have hDistLossProduct : (dist (J'.Y X) f - dist (w.A.restrictValue P (J'.Y X)) reducedF) *
      (dist (J'.Y X) f + dist (w.A.restrictValue P (J'.Y X)) reducedF) ≤ 6 * sc.e * (6 * √sc.T) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have hDistLossProduct2 : (dist (J'.Y X) f - dist (w.A.restrictValue P (J'.Y X)) reducedF) *
      (dist (J'.Y X) f + dist (w.A.restrictValue P (J'.Y X)) reducedF) =
        dist (J'.Y X) f ^ 2 - dist (w.A.restrictValue P (J'.Y X)) reducedF ^ 2 := by ring
  have hReducedGramLe : pairing2 (w.A.restrictValue P (J'.Y X)) reducedF ≤ pairing2 (J'.Y X) f + 18 * sc.e * √sc.T := by
    linarith only [hI1, hI2, hDistLossProduct, hDistLossProduct2]
  have hfe : norm2 reducedF * sc.e ≤ √sc.T * sc.e := by rw [hReducedFNormEq]; exact mul_le_mul_of_nonneg_right hNormLeSqrtT he.le
  have hSqrtTMulELe : √sc.T * sc.e ≤ sc.T * sc.e := mul_le_mul_of_nonneg_right hsq he.le
  have hTMulENonneg : 0 ≤ sc.T * sc.e := mul_nonneg (by linarith) he.le
  linarith only [s1, s2, hBoundedStepComparison, hGramLeReduced, hReducedGramLe, hfe, hSqrtTMulELe, hTMulENonneg]

end ZetaTheory.SelectedCoordinatePairs
