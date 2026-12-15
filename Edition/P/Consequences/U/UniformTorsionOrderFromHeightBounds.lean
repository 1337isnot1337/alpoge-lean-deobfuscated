/- Reading edition
Combines separate torsion order estimates for large and small coefficient heights using
local reduction hypotheses, height comparisons and point counts.
-/

module
public import P.Consequences.H.HeightLowerBoundRoadmap

namespace ArithmeticResults

open WeierstrassCurve

private lemma nsmul_avoids_singular_reduction (hReductionSub : NonsingularReductionClosedUnderSub) {A B : ℤ}
    (hd : shortDiscriminantFactor A B ≠ 0) {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) {Q : ShortCurvePoint A B}
    (hQ : ¬ hasSingularReduction p Q) (m : ℕ) : ¬ hasSingularReduction p (m • Q) := by
  have h0 : ¬ hasSingularReduction p (0 : ShortCurvePoint A B) := fun h => h
  have hneg : ¬ hasSingularReduction p (-Q) := by
    simpa using hReductionSub A B hd p hp h5 0 Q h0 hQ
  induction m with
  | zero => simpa using h0
  | succ m ih =>
    rw [succ_nsmul, ← sub_neg_eq_add]
    exact hReductionSub A B hd p hp h5 _ _ ih hneg

private lemma factorial_smul_avoids_singular (hReductionSub : NonsingularReductionClosedUnderSub)
    (hOneLe69 : FactorialMultipleNonsingular) (hL2 : TwelveMultipleNonsingular) {A B : ℤ} (hd : shortDiscriminantFactor A B ≠ 0)
    (hr : IsFourthSixthPrimitive A B) {p : ℕ} (hp : p ∈ boundedValuationBadPrimes A B) (P : ShortCurvePoint A B)
    (m : ℕ) : ¬ hasSingularReduction p (m • (58).factorial • P) := by
  simp only [boundedValuationBadPrimes, Finset.mem_filter, Nat.mem_primeFactors] at hp
  obtain ⟨⟨hpp, hdvd, -⟩, h5, hpSpec⟩ := hp
  have hpDvdDisc : (p : ℤ) ∣ shortDiscriminantFactor A B := Int.natCast_dvd.mpr hdvd
  by_cases hA : (p : ℤ) ∣ A
  · have h12 := hL2 A B hd p hpp h5 hpDvdDisc hA (hr p hpp) P
    obtain ⟨c, hc⟩ : 12 ∣ (58).factorial := Nat.dvd_factorial (by norm_num) (by norm_num)
    have he : m • (58).factorial • P = (m * c) • (12 • P) := by
      rw [smul_smul, smul_smul, hc]
      congr 1
      ring
    rw [he]
    exact nsmul_avoids_singular_reduction hReductionSub hd hpp h5 h12 _
  · have hmul := hOneLe69 A B hd p hpp h5 hpDvdDisc hA P
    obtain ⟨c, hc⟩ : (padicValInt p (shortDiscriminantFactor A B) + 2).factorial ∣ (58).factorial :=
      Nat.factorial_dvd_factorial (by omega)
    have he : m • (58).factorial • P =
        (m * c) • ((padicValInt p (shortDiscriminantFactor A B) + 2).factorial • P) := by
      rw [smul_smul, smul_smul, hc]
      congr 1
      ring
    rw [he]
    exact nsmul_avoids_singular_reduction hReductionSub hd hpp h5 hmul _

private lemma depth_square_le_four_pow (c : ℕ) :
    (160 * c + 2) * (160 * c + 2) ≤ 4 ^ (160 * c + 1) := by
  have h := Nat.lt_two_pow_self (n := 160 * c + 1)
  have h4 : (4 : ℕ) ^ (160 * c + 1) = 2 ^ (160 * c + 1) * 2 ^ (160 * c + 1) := by
    rw [← mul_pow]
    norm_num
  rw [h4]
  exact Nat.mul_le_mul h h

private lemma depth_product_le_square (c : ℕ) :
    160 * c * (160 * c + 2) + 2 ≤ (160 * c + 2) * (160 * c + 2) := by
  nlinarith

private lemma height_bound_of_pairwise_sum {N c j J errorTerm25 sizeConst5 S : ℝ} (hN : 160 * c * j + 2 ≤ N) (hc : 0 ≤ c)
    (hj : 0 ≤ j) (hIndexJ : 0 ≤ J) (hCf : sizeConst5 ≤ c) (hSLower5 : J / 20 - errorTerm25 ≤ S)
    (hPairSum3 : N * (N - 1) / 2 * S ≤ sizeConst5 * (4 * N) * j * J) : J ≤ 20 * N * |errorTerm25| := by
  have hcj : 0 ≤ c * j := mul_nonneg hc hj
  have hN1 : 1 ≤ N - 1 := by nlinarith
  have ha : 0 ≤ N * (N - 1) / 2 := by nlinarith
  have hNPos : 0 < N := by linarith
  have h1 : N * (N - 1) / 2 * (J / 20 - errorTerm25) ≤ c * (4 * N) * j * J := by
    calc N * (N - 1) / 2 * (J / 20 - errorTerm25) ≤ N * (N - 1) / 2 * S :=
          mul_le_mul_of_nonneg_left hSLower5 ha
      _ ≤ sizeConst5 * (4 * N) * j * J := hPairSum3
      _ ≤ c * (4 * N) * j * J := by
        have : 0 ≤ (4 * N) * j * J := by positivity
        nlinarith
  have h2 : (N - 1) / 2 * (J / 20 - errorTerm25) ≤ c * 4 * j * J := by
    have : N * ((N - 1) / 2 * (J / 20 - errorTerm25)) ≤ N * (c * 4 * j * J) := by nlinarith
    exact le_of_mul_le_mul_left this hNPos
  have hCs : (N - 1) / 2 * errorTerm25 ≤ (N - 1) / 2 * |errorTerm25| :=
    mul_le_mul_of_nonneg_left (le_abs_self errorTerm25) (by linarith)
  have hcjJNonneg : 0 ≤ c * j * J := mul_nonneg hcj hIndexJ
  have h3 : J / 40 ≤ (N - 1) / 2 * |errorTerm25| := by nlinarith
  nlinarith [abs_nonneg errorTerm25]

private lemma torsion_depth_eq : torsionDepth = 160 * baseExponent2 + 2 := rfl

private lemma torsion_scale_cast_eq (K : ℕ) :
    (torsionScale K : ℝ) =
      20 * ((4 ^ (torsionDepth - 1) : ℕ) : ℝ) * (radicalScaledConstant K : ℝ) := by
  rw [torsionScale]
  generalize torsionDepth - 1 = m
  push_cast
  ring

private lemma torsion_order_le_of_large_height {K : ℕ} (hDataZ : CanonicalHeightZeroIffTorsion)
    (hEstimate50 : BadPrimeSumBound baseExponent2) (hReductionSub : NonsingularReductionClosedUnderSub) (hOneLe69 : FactorialMultipleNonsingular)
    (hL2 : TwelveMultipleNonsingular) (hFinite63 : BadPrimeLogLowerBound (radicalScaledConstant K)) {A B : ℤ}
    (hd : shortDiscriminantFactor A B ≠ 0) (hr : IsFourthSixthPrimitive A B)
    (hIndexJ : (torsionScale K : ℝ) < shortCurveHeight A B) {P : ShortCurvePoint A B}
    (hP : IsOfFinAddOrder P) :
    addOrderOf P ≤ (58).factorial * (2 * 4 ^ torsionDepth) := by
  have hJ' := torsion_scale_cast_eq K
  set c : ℕ := baseExponent2 with hcDef
  set j : ℕ := torsionDepth with hjDef3
  have hjc : j = 160 * c + 2 := torsion_depth_eq
  set n : ℕ := 4 ^ (j - 1) with hnEq3
  have hj1 : j - 1 = 160 * c + 1 := by omega
  have hnj : j * j ≤ n := by rw [hnEq3, hj1, hjc]; exact depth_square_le_four_pow c
  set Q : ShortCurvePoint A B := (58).factorial • P with hQEq2
  have hQ : IsOfFinAddOrder Q := hP.nsmul
  have hOrderPos : 0 < addOrderOf Q := hQ.addOrderOf_pos
  have hOrderLe : addOrderOf Q ≤ 2 * 4 ^ j := by
    by_contra hlt
    replace hlt := not_le.mp hlt
    let e := Fintype.equivFin (Fin j → Fin 4)
    have hcard : Fintype.card (Fin j → Fin 4) = 4 ^ j := by simp
    have hidx : ∀ b, (e b : ℕ) + 1 ≤ 4 ^ j := fun b => by
      have := (e b).isLt
      omega
    let periodPoints : (Fin j → Fin 4) → ShortCurvePoint A B := fun b => ((e b : ℕ) + 1) • Q
    have hPointNe : ∀ b, periodPoints b ≠ 0 := fun b =>
      nsmul_ne_zero_of_lt_addOrderOf (by omega) (by have := hidx b; omega)
    have hinj : Function.Injective (fun b => (periodPoints b).xRep) := by
      intro b b' hxy
      rcases Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep hxy with h | h
      · have h' : (e b : ℕ) + 1 = (e b' : ℕ) + 1 :=
          nsmul_injOn_Iio_addOrderOf (by have := hidx b; simp only [Set.mem_Iio]; omega)
            (by have := hidx b'; simp only [Set.mem_Iio]; omega) h
        exact e.injective (Fin.ext (by omega))
      · have h0 : ((e b : ℕ) + 1 + ((e b' : ℕ) + 1)) • Q = 0 := by
          rw [add_nsmul]
          exact eq_neg_iff_add_eq_zero.mp h
        have := Nat.le_of_dvd (by omega) (addOrderOf_dvd_of_nsmul_eq_zero h0)
        have := hidx b
        have := hidx b'
        omega
    have hT : ∀ p ∈ boundedValuationBadPrimes A B, p.Prime ∧ 5 ≤ p ∧ (p : ℤ) ∣ shortDiscriminantFactor A B ∧
        ∀ b (i : ℕ), ¬ hasSingularReduction p ((2 ^ i) • periodPoints b) := by
      intro p hp
      have hp' := hp
      simp only [boundedValuationBadPrimes, Finset.mem_filter, Nat.mem_primeFactors] at hp'
      refine ⟨hp'.1.1, hp'.2.1, Int.natCast_dvd.mpr hp'.1.2.1, fun b i => ?_⟩
      have he : (2 ^ i) • periodPoints b = (2 ^ i * ((e b : ℕ) + 1)) • (58).factorial • P := by
        simp only [periodPoints, hQEq2, smul_smul]
        rw [mul_assoc]
      rw [he]
      exact factorial_smul_avoids_singular hReductionSub hOneLe69 hL2 hd hr hp P _
    have hPairSum3 := hEstimate50 A B hd j (by omega) periodPoints hPointNe hinj (boundedValuationBadPrimes A B) hT
    have hSumZero : ∑ b, canonicalHeight4 (periodPoints b) = 0 :=
      Finset.sum_eq_zero fun b _ => (hDataZ A B hd (periodPoints b)).2 hQ.nsmul
    rw [hSumZero, mul_zero, zero_add] at hPairSum3
    have h4 : (4 : ℝ) ^ j = 4 * (n : ℝ) := by
      rw [hnEq3]
      push_cast
      rw [← pow_succ', show j - 1 + 1 = j by omega]
    have hPowEq : (4 : ℝ) ^ (j - 1) = (n : ℝ) := by rw [hnEq3]; push_cast; rfl
    rw [h4, hPowEq] at hPairSum3
    have hnLower : 160 * c * j + 2 ≤ n := by
      have := depth_product_le_square c
      rw [← hjc] at this
      exact le_trans this hnj
    have hnLowerReal : 160 * (c : ℝ) * (j : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hnLower
    have hLogNonneg : 0 ≤ shortCurveHeight A B :=
      Real.log_nonneg (le_trans (by norm_num) (le_max_right _ _))
    have hBound := height_bound_of_pairwise_sum hnLowerReal (Nat.cast_nonneg c) (Nat.cast_nonneg j) hLogNonneg le_rfl
      (hFinite63 A B hd hr) hPairSum3
    rw [abs_of_nonneg (Nat.cast_nonneg _)] at hBound
    linarith
  have hdvd : addOrderOf P ∣ (58).factorial * addOrderOf Q := by
    apply addOrderOf_dvd_of_nsmul_eq_zero
    rw [mul_comm, ← smul_smul, ← hQEq2, addOrderOf_nsmul_eq_zero]
  exact (Nat.le_of_dvd (Nat.mul_pos (Nat.factorial_pos _) hOrderPos) hdvd).trans
    (Nat.mul_le_mul_left _ hOrderLe)

private lemma torsion_order_le_of_bounded_height (hDataZ : CanonicalHeightZeroIffTorsion)
    (hComparison13 : HeightDifferenceBound heightDiffConstant) (hBridge7 : BoundedHeightPointCount) {A B : ℤ}
    (hd : shortDiscriminantFactor A B ≠ 0) {H : ℕ} (hIndexJ : shortCurveHeight A B ≤ H) {P : ShortCurvePoint A B}
    (hP : IsOfFinAddOrder P) : addOrderOf P ≤ sevenNinePow (heightDiffConstant * H) := by
  set s : Finset (ShortCurvePoint A B) := (Finset.range (addOrderOf P)).image (fun k => k • P)
    with hsDef2
  have hcard : s.card = addOrderOf P := by
    rw [hsDef2, Finset.card_image_of_injOn, Finset.card_range]
    intro k hk k' hk' hEq
    exact nsmul_injOn_Iio_addOrderOf (by simpa using hk) (by simpa using hk') hEq
  have hHeightLe : ∀ Q ∈ s, Q.naiveHeight ≤ ((heightDiffConstant * H : ℕ) : ℝ) := by
    intro Q hQ
    rw [hsDef2, Finset.mem_image] at hQ
    obtain ⟨k, -, rfl⟩ := hQ
    have h0 : canonicalHeight4 (k • P) = 0 := (hDataZ A B hd (k • P)).2 hP.nsmul
    have hc := hComparison13 A B hd (k • P)
    rw [h0, zero_sub, abs_neg] at hc
    have hConstEq : (heightDiffConstant : ℝ) = 8 := by norm_num [heightDiffConstant]
    rw [hConstEq] at hc
    rw [Nat.cast_mul, hConstEq]
    have := le_abs_self (k • P).naiveHeight
    nlinarith
  rw [← hcard]
  exact hBridge7 A B hd _ s hHeightLe

public theorem uniform_torsion_order_bound : TorsionOrderStep := by
  intro K hDataZ hComparison13 hEstimate50 hReductionSub hOneLe69 hL2 hFinite63 hBridge7 A B hd hr P hP
  rw [torsionOrderConstant]
  by_cases hIndexJ : shortCurveHeight A B ≤ (torsionScale K : ℝ)
  · exact (torsion_order_le_of_bounded_height hDataZ hComparison13 hBridge7 hd hIndexJ hP).trans (le_max_right _ _)
  · exact (torsion_order_le_of_large_height hDataZ hEstimate50 hReductionSub hOneLe69 hL2 hFinite63 hd hr (not_le.mp hIndexJ) hP).trans
      (le_max_left _ _)

end ArithmeticResults
