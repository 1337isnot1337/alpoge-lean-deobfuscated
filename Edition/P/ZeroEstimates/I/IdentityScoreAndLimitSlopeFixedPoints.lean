/- Reading edition
Computes the limiting score of the identity pair, relates positive limit density to
fixed-point weights, and bounds fixed-point counts and uniform limit densities.
-/

module
public import P.ZeroEstimates.P.ProjectiveFixedPointsAndFrobeniusScores

@[expose] public section

open Polynomial Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.WeightSum
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

variable {p : ℕ} [Fact p.Prime]

def identityScore (N : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0) : ℝ :=
  ∑ v ∈ N, (2 * min (ω v : ℝ) 1 - ω v) - 2

theorem pairDegree_one_X : pairDegree (1 : (ZMod p)[X]) X = 1 := by
  simp [pairDegree]

theorem identity_target_vanishing_order (v : OnePoint (ZMod p)) : projectiveVanishingOrder v 1 (targetPolynomial v (1 : (ZMod p)[X]) X) = 1 := by
  induction v using OnePoint.rec with
  | infty => simp
  | coe c => simp [rootMultiplicity_X_sub_C_self]

theorem diagonal_score_identity_prime_pow (a : OnePoint (ZMod p) → ℕ) (N : Finset (OnePoint (ZMod p))) (e : ℕ) :
    diagonalPairScore a N (1 ^ p ^ e) (X ^ p ^ e) = ∑ v ∈ N, min (a v : ℤ) (2 * p ^ e - a v) - 2 * p ^ e := by
  have hc : IsCoprime (1 : (ZMod p)[X]) X := isCoprime_one_left
  have hD : pairDegree (1 : (ZMod p)[X]) X ≠ 0 := by rw [pairDegree_one_X]; exact one_ne_zero
  have hPairDegreeEqPow : pairDegree ((1 : (ZMod p)[X]) ^ p ^ e) (X ^ p ^ e) = p ^ e := by
    rw [Congruence3.pairDegree_pow, pairDegree_one_X, mul_one]
  have hl : ∀ v : OnePoint (ZMod p), targetPolynomial v ((1 : (ZMod p)[X]) ^ p ^ e) (X ^ p ^ e) ≠ 0 := by
    intro v h0
    have := Congruence3.pairDegree_zero_of_target_zero (hc.pow (m := p ^ e) (n := p ^ e)) h0
    rw [hPairDegreeEqPow] at this
    exact pow_ne_zero e (Fact.out : p.Prime).ne_zero this
  have hLocalValueEqPow : ∀ v : OnePoint (ZMod p),
      projectiveVanishingOrder v (p ^ e) (targetPolynomial v ((1 : (ZMod p)[X]) ^ p ^ e) (X ^ p ^ e)) = p ^ e := by
    intro v
    have h := Congruence3.target_order_frobenius hc hD e v
    rw [hPairDegreeEqPow, pairDegree_one_X, identity_target_vanishing_order, mul_one] at h
    exact h
  simp only [diagonalPairScore, pairScore, id]
  rw [Finset.sum_congr rfl fun v _ => Congruence3.localPairScore_of_target_ne_zero (a v) v v (hl v)]
  rw [hPairDegreeEqPow]
  simp only [hLocalValueEqPow]
  push_cast
  ring

theorem min_reflection_eq_twice_min_sub (w : ℝ) : min w (2 - w) = 2 * min w 1 - w := by
  rcases le_total w 1 with h | h
  · rw [min_eq_left (by linarith), min_eq_left h]; ring
  · rw [min_eq_right (by linarith), min_eq_right h]; ring

variable (N : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0)

theorem tendsto_normalized_identity_score :
    Tendsto (fun e => (diagonalPairScore (wt p ω e) N (expand _ (p ^ e) 1) (expand _ (p ^ e) X) : ℝ) / p ^ e) atTop
      (𝓝 (identityScore N ω)) := by
  have hNormalizedScoreEq : (fun e => (diagonalPairScore (wt p ω e) N (expand _ (p ^ e) 1) (expand _ (p ^ e) X) : ℝ) / p ^ e) =
      fun e => ∑ v ∈ N, min ((wt p ω e v : ℝ) / p ^ e) (2 - (wt p ω e v : ℝ) / p ^ e) - 2 := by
    funext e
    have hq : (0 : ℝ) < (p : ℝ) ^ e := FiberCount.prime_pow_real_pos e
    rw [map_one, expand_X, ← one_pow (p ^ e), diagonal_score_identity_prime_pow]
    push_cast
    rw [sub_div, Finset.sum_div, mul_div_cancel_right₀ _ hq.ne']
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← min_div_div_right hq.le, sub_div, mul_div_cancel_right₀ _ hq.ne']
  rw [hNormalizedScoreEq]
  have h : Tendsto (fun e => ∑ v ∈ N, min ((wt p ω e v : ℝ) / p ^ e) (2 - (wt p ω e v : ℝ) / p ^ e) - 2) atTop
      (𝓝 (∑ v ∈ N, min (ω v : ℝ) (2 - ω v) - 2)) :=
    (tendsto_finsetSum _ fun v _ =>
      (FiberCount.tendsto_normalized_wt ω v).min (tendsto_const_nhds.sub (FiberCount.tendsto_normalized_wt ω v))).sub_const 2
  simpa only [identityScore, min_reflection_eq_twice_min_sub] using h

theorem density_slope_of_identityScore_pos (h : 0 < identityScore N ω) : (limitDensity N ω : ℝ) = identityScore N ω ∧ limitSlopeMap N ω = id := by
  obtain ⟨h1, h2⟩ := limitDensity_of_coprime N ω (isCoprime_one_left : IsCoprime (1 : (ZMod p)[X]) X) h
    (tendsto_normalized_identity_score N ω)
  refine ⟨h1, ?_⟩
  rw [h2]
  simpa using (Congruence3.projectivePairEval_one_X_prime_pow (p := p) 0)

theorem identityScore_posPart_le_limitDensity : max (identityScore N ω) 0 ≤ limitDensity N ω := by
  by_cases h : 0 < identityScore N ω
  · rw [max_eq_left h.le]
    exact (density_slope_of_identityScore_pos N ω h).1.symm.le
  · exact max_le (le_trans (not_lt.1 h) (NNReal.coe_nonneg _)) (NNReal.coe_nonneg _)

open Classical in
theorem density_le_fixed_sub_nonfixed_weight (h : 0 < limitDensity N ω) :
    (limitDensity N ω : ℝ) ≤ ∑ v ∈ N with limitSlopeMap N ω v = v, (ω v : ℝ) - ∑ v ∈ N with limitSlopeMap N ω v ≠ v, (ω v : ℝ) := by
  obtain ⟨F, G, hFG⟩ := FiberCount.exists_maximizing_pair_seq ω N
  obtain ⟨hlim, hLimitBound2⟩ := limitDensity_spec N ω F G hFG
  have hR : Tendsto (fun e => ∑ v ∈ N with limitSlopeMap N ω v = v, (wt p ω e v : ℝ) / p ^ e -
      ∑ v ∈ N with limitSlopeMap N ω v ≠ v, (wt p ω e v : ℝ) / p ^ e) atTop
      (𝓝 (∑ v ∈ N with limitSlopeMap N ω v = v, (ω v : ℝ) - ∑ v ∈ N with limitSlopeMap N ω v ≠ v, (ω v : ℝ))) :=
    (tendsto_finsetSum _ fun v _ => FiberCount.tendsto_normalized_wt ω v).sub
      (tendsto_finsetSum _ fun v _ => FiberCount.tendsto_normalized_wt ω v)
  refine le_of_tendsto_of_tendsto hlim hR ?_
  filter_upwards [hLimitBound2 h] with e he
  have hq : (0 : ℝ) < (p : ℝ) ^ e := FiberCount.prime_pow_real_pos e
  have hle := diagonal_score_le_fixed_weight_diff (wt p ω e) N (hFG e).1
  rw [he] at hle
  have hScoreLeWeightDiff : diagonalPairScore (wt p ω e) N (F e) (G e) ≤
      ∑ v ∈ N with limitSlopeMap N ω v = v, (wt p ω e v : ℤ) - ∑ v ∈ N with limitSlopeMap N ω v ≠ v, (wt p ω e v : ℤ) := by
    have h0 : (0 : ℤ) ≤ 2 * pairDegree (F e) (G e) := by positivity
    linarith
  have hle' : (diagonalPairScore (wt p ω e) N (F e) (G e) : ℝ) ≤
      ∑ v ∈ N with limitSlopeMap N ω v = v, (wt p ω e v : ℝ) - ∑ v ∈ N with limitSlopeMap N ω v ≠ v, (wt p ω e v : ℝ) := by
    exact_mod_cast hScoreLeWeightDiff
  rw [← Finset.sum_div, ← Finset.sum_div, ← sub_div]
  exact div_le_div_of_nonneg_right hle' hq.le

open Classical in
theorem total_weight_le_twice_fixed_weight (h : 0 < limitDensity N ω) :
    ∑ v ∈ N, (ω v : ℝ) ≤ 2 * ∑ v ∈ N with limitSlopeMap N ω v = v, (ω v : ℝ) := by
  have h1 := density_le_fixed_sub_nonfixed_weight N ω h
  have h2 := Finset.sum_filter_add_sum_filter_not N (fun v => limitSlopeMap N ω v = v) fun v => (ω v : ℝ)
  have h3 : (0 : ℝ) < limitDensity N ω := h
  linarith

open Classical in
theorem density_slope_extend_by_zero :
    limitDensity Finset.univ (fun v => if v ∈ N then ω v else 0) = limitDensity N ω ∧
      (0 < limitDensity N ω → limitSlopeMap Finset.univ (fun v => if v ∈ N then ω v else 0) = limitSlopeMap N ω) := by
  set ω' : OnePoint (ZMod p) → ℝ≥0 := fun v => if v ∈ N then ω v else 0 with hEq15
  have hEval13 : ∀ e (f g : (ZMod p)[X]), diagonalPairScore (wt p ω' e) Finset.univ f g = diagonalPairScore (wt p ω e) N f g := by
    intro e f g
    simp only [diagonalPairScore, pairScore, id]
    congr 1
    rw [← Finset.sum_subset (Finset.subset_univ N)]
    · refine Finset.sum_congr rfl fun v hWitness => ?_
      simp [hEq15, wt, hWitness]
    · intro v _ hWitness
      have h0 : wt p ω' e v = 0 := by simp [hEq15, wt, hWitness]
      rw [h0, localPairScore]
      split_ifs
      · simp
      · simp only [Nat.cast_zero, sub_zero]
        exact min_eq_left (by positivity)
  have hMaximizingPairIff : ∀ e (f g : (ZMod p)[X]), IsMaximizingPair (wt p ω' e) Finset.univ f g ↔ IsMaximizingPair (wt p ω e) N f g := by
    intro e f g
    simp only [IsMaximizingPair, hEval13]
  obtain ⟨F, G, hFG⟩ := FiberCount.exists_maximizing_pair_seq ω N
  have hFGMaxUniv : ∀ e, IsMaximizingPair (wt p ω' e) Finset.univ (F e) (G e) := fun e => (hMaximizingPairIff e _ _).2 (hFG e)
  obtain ⟨hl, hWitness⟩ := limitDensity_spec N ω F G hFG
  obtain ⟨hl', hv'⟩ := limitDensity_spec Finset.univ ω' F G hFGMaxUniv
  simp only [hEval13] at hl'
  have heq : limitDensity Finset.univ ω' = limitDensity N ω := NNReal.coe_injective (tendsto_nhds_unique hl' hl)
  refine ⟨heq, fun h => ?_⟩
  obtain ⟨e, he, hOtherAtE⟩ := ((hWitness h).and (hv' (by rw [heq]; exact h))).exists
  exact hOtherAtE.symm.trans he

open Classical in
theorem card_fixedPoints_le_of_density_gt (hPos22 : ∑ v ∈ N, (ω v : ℝ) ≤ 2 * p) {x : ℝ} (hx : 0 < x)
    (hδ : max x (max ((N.card : ℝ) / p) (identityScore N ω)) < limitDensity N ω) :
    ((Finset.univ.filter fun v => limitSlopeMap N ω v = v).card : ℝ) ≤ (∑ v ∈ N, (ω v : ℝ)) * N.card / (2 * x) + 1 := by
  obtain ⟨F, G, hFG⟩ := FiberCount.exists_maximizing_pair_seq ω N
  obtain ⟨hlim, hLimitBound2⟩ := limitDensity_spec N ω F G hFG
  obtain ⟨hx', hInnerMaxLt⟩ := max_lt_iff.1 hδ
  obtain ⟨hk', hLastLt⟩ := max_lt_iff.1 hInnerMaxLt
  have hLimitDensityPos : 0 < limitDensity N ω := NNReal.coe_pos.1 (hx.trans hx')
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have e1 := hlim.eventually (lt_mem_nhds hx')
  have e2 := hlim.eventually (lt_mem_nhds hk')
  have hT : Tendsto (fun e : ℕ => identityScore N ω + 2 * (N.card : ℝ) / (p : ℝ) ^ e) atTop (𝓝 (identityScore N ω)) := by
    simpa using tendsto_const_nhds.add (FiberCount.tendsto_const_div_prime_pow (p := p) (2 * (N.card : ℝ)))
  have hEventuallySubPos := (hlim.sub hT).eventually (lt_mem_nhds (sub_pos.2 hLastLt))
  obtain ⟨e, h1, h2, h3, h4⟩ := (e1.and (e2.and (hEventuallySubPos.and (hLimitBound2 hLimitDensityPos)))).exists
  rw [← h4]
  have hLtOfSubPos := sub_pos.1 h3
  have hc := (hFG e).1
  have hq : (0 : ℝ) < (p : ℝ) ^ e := FiberCount.prime_pow_real_pos e
  have hEval13 : (0 : ℝ) < diagonalPairScore (wt p ω e) N (F e) (G e) := (div_pos_iff_of_pos_right hq).1 (hx.trans h1)
  have hWeightSumNonneg : 0 ≤ ∑ v ∈ N, (ω v : ℝ) := Finset.sum_nonneg fun v _ => NNReal.coe_nonneg _
  have hsum : ∑ v ∈ N, (wt p ω e v : ℝ) ≤ (p : ℝ) ^ e * ∑ v ∈ N, (ω v : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    have := FiberCount.weaken_factorial_parameter ω e v
    rw [div_le_iff₀ hq] at this
    linarith
  have hWeightRatioNonneg : 0 ≤ (∑ v ∈ N, (ω v : ℝ)) * N.card / (2 * x) := by positivity
  by_cases hD : pairDegree (F e) (G e) = 0
  · have hfix := card_fixedPoints_le_pairDegree_succ Finset.univ hc (ne_mul_X_of_pairDegree_zero hc hD)
    rw [hD] at hfix
    have : ((Finset.univ.filter fun v => projectivePairEval (F e) (G e) v = v).card : ℝ) ≤ 1 := by exact_mod_cast hfix
    linarith
  obtain ⟨r, f₀, g₀, hf, hg, hc₀, hW, hWeightBound22, -, hFactorAux, -⟩ := exists_frobenius_decomposition hc hD
  have c1 := frobenius_score_le_card_sub_two_mul (wt p ω e) N (r := r) hc₀ hW
  have c2 := frobenius_score_le_sum_sub_degree (wt p ω e) N r f₀ g₀
  rw [← hf, ← hg] at c1 c2
  have hScoreLe : (diagonalPairScore (wt p ω e) N (F e) (G e) : ℝ) ≤ ((N.card : ℝ) - 2) * (p : ℝ) ^ r := by exact_mod_cast c1
  have hDeltaPow : (diagonalPairScore (wt p ω e) N (F e) (G e) : ℝ) ≤
      ∑ v ∈ N, (wt p ω e v : ℝ) - 2 * (p : ℝ) ^ r * pairDegree f₀ g₀ := by exact_mod_cast c2
  have hpr : (0 : ℝ) < (p : ℝ) ^ r := pow_pos hp0 r
  rw [hFactorAux]
  by_cases hX : g₀ = f₀ * X
  · exfalso
    have hc1 : IsCoprime f₀ (f₀ * X ^ 1) := by rw [pow_one, ← hX]; exact hc₀
    have hD1 : pairDegree f₀ g₀ = 1 := by
      have := Congruence3.pairDegree_mul_X_pow hc1
      rw [pow_one, ← hX] at this
      exact this
    rw [hD1, Nat.cast_one, mul_one] at hDeltaPow
    have hmul : (p : ℝ) ^ e * ∑ v ∈ N, (ω v : ℝ) ≤ (p : ℝ) ^ e * (2 * p) := mul_le_mul_of_nonneg_left hPos22 hq.le
    have hr1 : (p : ℝ) ^ r < (p : ℝ) ^ (e + 1) := by rw [pow_succ]; linarith
    have hPowBound21 : p ^ r < p ^ (e + 1) := by exact_mod_cast hr1
    have hRLeE : r ≤ e := by
      by_contra hlt
      exact absurd hPowBound21 (not_lt.2 (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (show e + 1 ≤ r by omega)))
    have hCardPos8 : (0 : ℝ) < N.card := by
      by_contra hCardNe2
      have hCardNonpos : (N.card : ℝ) ≤ 0 := not_lt.1 hCardNe2
      nlinarith [hpr, hCardNonpos, hScoreLe, hEval13]
    have hA : (N.card : ℝ) / p * (p : ℝ) ^ e < diagonalPairScore (wt p ω e) N (F e) (G e) := (lt_div_iff₀ hq).1 h2
    have hB : (N.card : ℝ) * (p : ℝ) ^ e < (N.card : ℝ) * ((p : ℝ) ^ r * p) := by
      have h5 : (N.card : ℝ) / p * (p : ℝ) ^ e * p = (N.card : ℝ) * (p : ℝ) ^ e := by
        rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hp0.ne']
      have hMulStrictBound := mul_lt_mul_of_pos_right (hA.trans_le hScoreLe) hp0
      nlinarith [h5, hMulStrictBound, mul_pos hpr hp0]
    have hPowLtSuccReal : (p : ℝ) ^ e < (p : ℝ) ^ (r + 1) := by rw [pow_succ]; exact lt_of_mul_lt_mul_left hB hCardPos8.le
    have hPowLtSucc : p ^ e < p ^ (r + 1) := by exact_mod_cast hPowLtSuccReal
    have hELeR : e ≤ r := by
      by_contra hlt
      exact absurd hPowLtSucc (not_lt.2 (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (show r + 1 ≤ e by omega)))
    have hREqE : r = e := le_antisymm hRLeE hELeR
    have hScoreBound := frobenius_score_le_min_of_degree_one (wt p ω e) N r hc₀ hD1
    rw [← hf, ← hg, hREqE] at hScoreBound
    have hScoreLeMinSum : (diagonalPairScore (wt p ω e) N (F e) (G e) : ℝ) ≤
        ∑ v ∈ N, min (wt p ω e v : ℝ) (2 * (p : ℝ) ^ e - wt p ω e v) - 2 * (p : ℝ) ^ e := by exact_mod_cast hScoreBound
    have hlip : ∀ v ∈ N, min (wt p ω e v : ℝ) (2 * (p : ℝ) ^ e - wt p ω e v) ≤
        min ((p : ℝ) ^ e * ω v) (2 * (p : ℝ) ^ e - (p : ℝ) ^ e * ω v) + 2 := by
      intro v _
      have hu := FiberCount.weaken_factorial_parameter ω e v
      have hl := FiberCount.weight_sub_error_le_normalized_wt ω e v
      rw [div_le_iff₀ hq] at hu
      rw [le_div_iff₀ hq, sub_mul, div_mul_cancel₀ _ hq.ne'] at hl
      rw [← min_add_add_right]
      exact le_min (le_trans (min_le_left _ _) (by linarith)) (le_trans (min_le_right _ _) (by linarith))
    have hScaledMinSumEq : (p : ℝ) ^ e * identityScore N ω =
        ∑ v ∈ N, min ((p : ℝ) ^ e * ω v) (2 * (p : ℝ) ^ e - (p : ℝ) ^ e * ω v) - 2 * (p : ℝ) ^ e := by
      rw [identityScore, mul_sub, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun v _ => ?_
        rw [← min_reflection_eq_twice_min_sub, mul_min_of_nonneg _ _ hq.le]
        ring_nf
      · ring
    have hSumLipLe := Finset.sum_le_sum hlip
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hSumLipLe
    have hDiagonalScoreLower : (p : ℝ) ^ e * identityScore N ω + 2 * N.card < diagonalPairScore (wt p ω e) N (F e) (G e) := by
      have := (lt_div_iff₀ hq).1 hLtOfSubPos
      rw [add_mul, div_mul_cancel₀ _ hq.ne'] at this
      linarith
    linarith
  · have hfix := card_fixedPoints_le_pairDegree_succ Finset.univ hc₀ hX
    have hFixedCardLeDegreeAddOne : ((Finset.univ.filter fun v => projectivePairEval f₀ g₀ v = v).card : ℝ) ≤ pairDegree f₀ g₀ + 1 := by
      exact_mod_cast hfix
    have hA : 2 * (p : ℝ) ^ r * pairDegree f₀ g₀ < (p : ℝ) ^ e * ∑ v ∈ N, (ω v : ℝ) := by linarith
    have hB : x * (p : ℝ) ^ e < (N.card : ℝ) * (p : ℝ) ^ r := by
      have := (lt_div_iff₀ hq).1 h1
      nlinarith
    have hA' : x * (2 * (p : ℝ) ^ r * pairDegree f₀ g₀) < x * ((p : ℝ) ^ e * ∑ v ∈ N, (ω v : ℝ)) :=
      mul_lt_mul_of_pos_left hA hx
    have hB' : x * (p : ℝ) ^ e * ∑ v ∈ N, (ω v : ℝ) ≤ (N.card : ℝ) * (p : ℝ) ^ r * ∑ v ∈ N, (ω v : ℝ) :=
      mul_le_mul_of_nonneg_right hB.le hWeightSumNonneg
    have hC : (p : ℝ) ^ r * (2 * x * pairDegree f₀ g₀) < (p : ℝ) ^ r * ((∑ v ∈ N, (ω v : ℝ)) * N.card) := by
      nlinarith
    have hD' := lt_of_mul_lt_mul_left hC hpr.le
    have hle : (pairDegree f₀ g₀ : ℝ) ≤ (∑ v ∈ N, (ω v : ℝ)) * N.card / (2 * x) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    linarith

theorem uniformLimitDensity_le_max (hk : 2 ≤ N.card) (w : ℝ≥0) :
    (uniformLimitDensity N w : ℝ) ≤ max (N.card * (w : ℝ) - 2) (((N.card : ℝ) - 2) / p) := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hCardPos8 : (2 : ℝ) ≤ N.card := by exact_mod_cast hk
  refine Congruence3.asymptoticScore_le_of_pair_bound N w (c := 0) fun e f g hc => ?_
  rw [add_zero]
  have hq : (0 : ℝ) < (p : ℝ) ^ e := FiberCount.prime_pow_real_pos e
  have hm0 : 0 ≤ max (N.card * (w : ℝ) - 2) (((N.card : ℝ) - 2) / p) :=
    le_max_of_le_right (div_nonneg (by linarith) hp0.le)
  by_cases hD : pairDegree f g = 0
  · have h0 := Congruence3.diagonalScore_le_of_degree_zero (Congruence3.level2 p w e) N hc hD
    have hConstScoreLe : (diagonalPairScore (fun _ => Congruence3.level2 p w e) N f g : ℝ) ≤ ((2 : ℝ) - N.card) * Congruence3.level2 p w e := by exact_mod_cast h0
    have h1 : ((2 : ℝ) - N.card) * Congruence3.level2 p w e ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)
    nlinarith [mul_nonneg hm0 hq.le]
  obtain ⟨r, f₀, g₀, hf, hg, hc₀, hW, hWeightBound22, -, -, -⟩ := exists_frobenius_decomposition hc hD
  subst hf hg
  have hpr : (0 : ℝ) < (p : ℝ) ^ r := pow_pos hp0 r
  rcases le_or_gt e r with hERCase | hERCase
  · have c2 := frobenius_score_le_sum_sub_degree (fun _ => Congruence3.level2 p w e) N r f₀ g₀
    simp only [Finset.sum_const, nsmul_eq_mul] at c2
    have hDeltaPow : (diagonalPairScore (fun _ => Congruence3.level2 p w e) N (f₀ ^ p ^ r) (g₀ ^ p ^ r) : ℝ) ≤
        N.card * (Congruence3.level2 p w e : ℝ) - 2 * (p : ℝ) ^ r * pairDegree f₀ g₀ := by exact_mod_cast c2
    have hl := Congruence3.roundedWeight_le_scaled p w e
    have hA : (N.card : ℝ) * Congruence3.level2 p w e ≤ N.card * ((p : ℝ) ^ e * w) :=
      mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)
    have hB : (p : ℝ) ^ e ≤ (p : ℝ) ^ r * pairDegree f₀ g₀ := by
      calc (p : ℝ) ^ e ≤ (p : ℝ) ^ r := pow_le_pow_right₀ hp1 hERCase
        _ = (p : ℝ) ^ r * 1 := (mul_one _).symm
        _ ≤ (p : ℝ) ^ r * pairDegree f₀ g₀ := mul_le_mul_of_nonneg_left (by exact_mod_cast hWeightBound22) hpr.le
    have hC : (N.card * (w : ℝ) - 2) * (p : ℝ) ^ e ≤
        max (N.card * (w : ℝ) - 2) (((N.card : ℝ) - 2) / p) * (p : ℝ) ^ e :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hq.le
    nlinarith
  · have c1 := frobenius_score_le_card_sub_two_mul (fun _ => Congruence3.level2 p w e) N (r := r) hc₀ hW
    have hScoreLe : (diagonalPairScore (fun _ => Congruence3.level2 p w e) N (f₀ ^ p ^ r) (g₀ ^ p ^ r) : ℝ) ≤ ((N.card : ℝ) - 2) * (p : ℝ) ^ r := by
      exact_mod_cast c1
    have hpe : (p : ℝ) ^ r * p ≤ (p : ℝ) ^ e := by
      rw [← pow_succ]; exact pow_le_pow_right₀ hp1 hERCase
    have hE : ((N.card : ℝ) - 2) * (p : ℝ) ^ r = ((N.card : ℝ) - 2) / p * ((p : ℝ) ^ r * p) := by
      rw [div_mul_eq_mul_div, eq_div_iff hp0.ne']; ring
    have hF : ((N.card : ℝ) - 2) / p * ((p : ℝ) ^ r * p) ≤ ((N.card : ℝ) - 2) / p * (p : ℝ) ^ e :=
      mul_le_mul_of_nonneg_left hpe (div_nonneg (by linarith) hp0.le)
    have hG : ((N.card : ℝ) - 2) / p * (p : ℝ) ^ e ≤
        max (N.card * (w : ℝ) - 2) (((N.card : ℝ) - 2) / p) * (p : ℝ) ^ e :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hq.le
    linarith

theorem uniformLimitDensity_le_card_div_prime (hk : 3 ≤ N.card) {w : ℝ≥0} (hw : N.card * (w : ℝ) ≤ 2) :
    (uniformLimitDensity N w : ℝ) ≤ N.card / p := by
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  refine (uniformLimitDensity_le_max N (by omega) w).trans (max_le ?_ ?_)
  · have : (0 : ℝ) ≤ N.card / p := div_nonneg (Nat.cast_nonneg _) hp0
    linarith
  · exact div_le_div_of_nonneg_right (by linarith) hp0

end ZeroEstimates.WeightSum
