/- Reading edition
Combines hypotheses on torsion, nonsingular reduction and height comparison with estimates
for multiples of points to constrain short curve heights.
-/

module
public import P.Consequences.E.EllipticHeightAndTorsionReductions

namespace ArithmeticResults

open WeierstrassCurve

private lemma short_weierstrass_is_elliptic_of_discr_ne {A B : ℤ} (h : shortDiscriminantFactor A B ≠ 0) :
    (shortWeierstrassCurve A B).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
  have hΔ : (shortWeierstrassCurve A B).Δ = -16 * (shortDiscriminantFactor A B : ℚ) := by
    simp [shortWeierstrassCurve, shortDiscriminantFactor, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  rw [hΔ]
  exact mul_ne_zero (by norm_num) (by exact_mod_cast h)

private lemma add_order_le_torsion_card {A B : ℤ} (h : shortDiscriminantFactor A B ≠ 0) {P : ShortCurvePoint A B}
    (hP : IsOfFinAddOrder P) :
    addOrderOf P ≤ Nat.card (AddCommGroup.torsion (ShortCurvePoint A B)) := by
  have := short_weierstrass_is_elliptic_of_discr_ne h
  have : Finite (AddCommGroup.torsion (ShortCurvePoint A B)) := Affine.finite_torsion
  rw [← AddSubgroup.addOrderOf_mk P (show P ∈ AddCommGroup.torsion (ShortCurvePoint A B) from hP)]
  exact addOrderOf_le_card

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

private lemma height_bound_of_pairwise_sum {N c j J errorTerm25 constF S : ℝ} (hN : 160 * c * j + 2 ≤ N) (hc : 0 ≤ c)
    (hj : 0 ≤ j) (hIndexJ : 0 ≤ J) (hCf : constF ≤ c) (hSLower5 : J / 20 - errorTerm25 ≤ S)
    (hSumBound49 : N * (N - 1) / 2 * S ≤ constF * (4 * N) * j * J) : J ≤ 20 * N * |errorTerm25| := by
  have hcj : 0 ≤ c * j := mul_nonneg hc hj
  have hN1 : 1 ≤ N - 1 := by nlinarith
  have ha : 0 ≤ N * (N - 1) / 2 := by nlinarith
  have hNPos : 0 < N := by linarith
  have h1 : N * (N - 1) / 2 * (J / 20 - errorTerm25) ≤ c * (4 * N) * j * J := by
    calc N * (N - 1) / 2 * (J / 20 - errorTerm25) ≤ N * (N - 1) / 2 * S :=
          mul_le_mul_of_nonneg_left hSLower5 ha
      _ ≤ constF * (4 * N) * j * J := hSumBound49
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

public theorem height_estimate_of_multiple_bounds : PrimitiveTorsionOrderReduction := by
  intro hInterp hEstimate50 hReductionSub hOneLe69 hL2 hAuxRest hFinal22
  obtain ⟨constF, hCf⟩ := hEstimate50
  obtain ⟨errorTerm25, hCs⟩ := hAuxRest
  set c : ℕ := ⌈|constF|⌉₊ with hcDef
  set j : ℕ := 160 * c + 2 with hjDef3
  set n : ℕ := 4 ^ (j - 1) with hnPow
  have hj1 : j - 1 = 160 * c + 1 := by omega
  have hnj : j * j ≤ n := by rw [hnPow, hj1]; exact depth_square_le_four_pow c
  set J₀ : ℝ := 20 * n * |errorTerm25| with hJ0Def
  set R : ℕ := ⌈Real.exp J₀⌉₊ with hRDef2
  let box : Finset (ℤ × ℤ) := Finset.Icc (-(R : ℤ)) R ×ˢ Finset.Icc (-(R : ℤ)) R
  let f : ℤ × ℤ → ℕ := fun q => Nat.card (AddCommGroup.torsion (ShortCurvePoint q.1 q.2))
  refine ⟨max ((58).factorial * (2 * 4 ^ j)) (box.sup f), ?_⟩
  intro A B hd hr P hP
  by_cases hIndexJ : shortCurveHeight A B ≤ J₀
  ·
    refine le_trans ?_ (le_max_right _ _)
    refine le_trans (add_order_le_torsion_card hd hP) ?_
    refine Finset.le_sup (f := f) (b := (A, B)) ?_
    have hmax : max (max ((|A| : ℝ) ^ 3) ((B : ℝ) ^ 2)) 2 ≤ Real.exp J₀ := by
      rw [← Real.log_le_iff_le_exp (by positivity)]
      exact hIndexJ
    have hExpLe : Real.exp J₀ ≤ R := Nat.le_ceil _
    have hAbsLeCube : (|(A : ℝ)|) ≤ |(A : ℝ)| ^ 3 := by
      rcases eq_or_ne A 0 with h0 | h0
      · simp [h0]
      · have : (1 : ℝ) ≤ |(A : ℝ)| := by exact_mod_cast Int.one_le_abs h0
        exact le_self_pow₀ this (by norm_num)
    have hAbsLeSq : |(B : ℝ)| ≤ (B : ℝ) ^ 2 := by
      have := Int.le_self_sq (|B|)
      rw [sq_abs] at this
      exact_mod_cast this
    have hALe : |A| ≤ (R : ℤ) := by
      have : |(A : ℝ)| ≤ ((R : ℤ) : ℝ) := by
        push_cast
        linarith [le_max_left ((|(A : ℝ)|) ^ 3) ((B : ℝ) ^ 2),
          le_max_left (max ((|(A : ℝ)|) ^ 3) ((B : ℝ) ^ 2)) 2]
      exact_mod_cast this
    have hBLe : |B| ≤ (R : ℤ) := by
      have : |(B : ℝ)| ≤ ((R : ℤ) : ℝ) := by
        push_cast
        linarith [le_max_right ((|(A : ℝ)|) ^ 3) ((B : ℝ) ^ 2),
          le_max_left (max ((|(A : ℝ)|) ^ 3) ((B : ℝ) ^ 2)) 2]
      exact_mod_cast this
    simp only [box, Finset.mem_product, Finset.mem_Icc]
    exact ⟨abs_le.mp hALe, abs_le.mp hBLe⟩
  ·
    replace hIndexJ := not_le.mp hIndexJ
    refine le_trans ?_ (le_max_left _ _)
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
      have hSumBound49 := hCf A B hd j (by omega) periodPoints hPointNe hinj (boundedValuationBadPrimes A B) hT
      have hSumZero : ∑ b, canonicalHeight4 (periodPoints b) = 0 :=
        Finset.sum_eq_zero fun b _ => (hInterp A B hd (periodPoints b)).2 hQ.nsmul
      rw [hSumZero, mul_zero, zero_add] at hSumBound49
      have h4 : (4 : ℝ) ^ j = 4 * (n : ℝ) := by
        rw [hnPow]
        push_cast
        rw [← pow_succ', show j - 1 + 1 = j by omega]
      have hPowEq : (4 : ℝ) ^ (j - 1) = (n : ℝ) := by rw [hnPow]; push_cast; rfl
      rw [h4, hPowEq] at hSumBound49
      have hNLarge : 160 * c * j + 2 ≤ n := le_trans (depth_product_le_square c) hnj
      have hnLowerReal : 160 * (c : ℝ) * (j : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hNLarge
      have hSiteLe : constF ≤ (c : ℝ) := (le_abs_self constF).trans (Nat.le_ceil _)
      have hLogNonneg : 0 ≤ shortCurveHeight A B :=
        Real.log_nonneg (le_trans (by norm_num) (le_max_right _ _))
      have := height_bound_of_pairwise_sum hnLowerReal (Nat.cast_nonneg c) (Nat.cast_nonneg j) hLogNonneg hSiteLe
        (hCs A B hd hr) hSumBound49
      linarith
    have hdvd : addOrderOf P ∣ (58).factorial * addOrderOf Q := by
      apply addOrderOf_dvd_of_nsmul_eq_zero
      rw [mul_comm, ← smul_smul, ← hQEq2, addOrderOf_nsmul_eq_zero]
    exact (Nat.le_of_dvd (by positivity) hdvd).trans (Nat.mul_le_mul_left _ hOrderLe)

end ArithmeticResults
