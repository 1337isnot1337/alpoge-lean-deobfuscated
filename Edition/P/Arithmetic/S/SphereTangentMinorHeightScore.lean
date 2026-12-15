/- Reading edition
Proves a lower height score bound log m/2 − 2 log ρ − 1 for sphere points via 2×2 tangent
minors, combining an archimedean minor estimate with p-adic unit minors and the product
formula.
-/

module

public import P.Arithmetic.S.SphereCapCountingSetup

@[expose] public section

noncomputable section
namespace ArithmeticCore.IntegralPointCounting2.SphereCaps
open MvPolynomial ArithmeticCore.V.Vojta ArithmeticResults.RelativeHeightBounds ArithmeticCore.IntegralPointCounting2.Frames2

namespace HeightScoreLowerBound


def plusOneVar (i : Fin 3) : Fin 2 ⊕ Fin 10 := .inr (![4, 5, 6] i)

def diffVar (i : Fin 3) : Fin 2 ⊕ Fin 10 := .inr (![1, 2, 3] i)

def diffPlusOneVar (i : Fin 3) : Fin 2 ⊕ Fin 10 := .inr (![7, 8, 9] i)

def twoByTwoMinor (d : Fin 2 → Fin 3 → ℚ) (i j : Fin 3) : ℚ := d 0 i * d 1 j - d 0 j * d 1 i

theorem pairVar_complement_eq_inl (c : Fin 3) (t : Fin 2) : chartCoordinateIndex c (complementaryIndices c t) = .inl t := by
  fin_cases c <;> fin_cases t <;> rfl

theorem coords_pairVar (c i : Fin 3) (x x₀ : Fin 3 → ℤ) : liftedCoords4 c x x₀ (chartCoordinateIndex c i) = x i := by
  fin_cases c <;> fin_cases i <;> simp [liftedCoords4, chartCoordinateIndex, complementaryIndices]

theorem coords_plusOneVar (c i : Fin 3) (x x₀ : Fin 3 → ℤ) : liftedCoords4 c x x₀ (plusOneVar i) = x i + 1 := by
  fin_cases i <;> simp [liftedCoords4, plusOneVar]

theorem coords_diffVar (c i : Fin 3) (x x₀ : Fin 3 → ℤ) : liftedCoords4 c x x₀ (diffVar i) = x i - x₀ i := by
  fin_cases i <;> simp [liftedCoords4, diffVar]

theorem coords_diffPlusOneVar (c i : Fin 3) (x x₀ : Fin 3 → ℤ) :
    liftedCoords4 c x x₀ (diffPlusOneVar i) = x i - x₀ i + 1 := by
  fin_cases i <;> simp [liftedCoords4, diffPlusOneVar]

section Tangent
variable {c : Fin 3} {z : Fin 4 → ℚ} {X : Fin 2 ⊕ Fin 10 → ℚ} {v : Fin 2 → Fin 2 ⊕ Fin 10 → ℚ}

theorem tangent_columns_agree (h : IsRegularPointWithTangentBasis (sphereSystem c) z X v) (s : Fin 2) (i : Fin 3) :
    v s (plusOneVar i) = v s (chartCoordinateIndex c i) ∧ v s (diffVar i) = v s (chartCoordinateIndex c i) ∧
      v s (diffPlusOneVar i) = v s (chartCoordinateIndex c i) := by
  have e1 := h.2.2.2 s 1; have e2 := h.2.2.2 s 2; have hAtThree := h.2.2.2 s 3
  have hAtFour := h.2.2.2 s 4; have hAtFive := h.2.2.2 s 5; have hAtSix := h.2.2.2 s 6
  have hAtSeven := h.2.2.2 s 7; have hAtEight := h.2.2.2 s 8; have hAtNine := h.2.2.2 s 9
  simp [sphereSystem, pderiv_X, Pi.single_apply, mul_sub, Finset.sum_sub_distrib] at e1 e2 hAtThree hAtFour hAtFive hAtSix hAtSeven hAtEight hAtNine
  fin_cases i <;> simp [plusOneVar, diffVar, diffPlusOneVar] <;> refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem chart_coordinate_dot_tangent_eq_zero (h : IsRegularPointWithTangentBasis (sphereSystem c) z X v) (s : Fin 2) :
    ∑ i, X (chartCoordinateIndex c i) * v s (chartCoordinateIndex c i) = 0 := by
  have := h.2.2.2 s 0
  fin_cases c <;> simp [sphereSystem, chartCoordinateIndex, pderiv_X, Pi.single_apply, Fintype.sum_sum_type,
    Fin.sum_univ_succ] at this ⊢ <;> linarith

end Tangent

theorem minor_mul_coord_eq_pm (c : Fin 3) (y : Fin 3 → ℚ) (d : Fin 2 → Fin 3 → ℚ)
    (hDiagonal4 : ∀ s t, d s (complementaryIndices c t) = if s = t then 1 else 0) (hsum : ∀ s, ∑ i, y i * d s i = 0) (k : Fin 3) :
    twoByTwoMinor d (complementaryIndices k 0) (complementaryIndices k 1) * y c = y k ∨ twoByTwoMinor d (complementaryIndices k 0) (complementaryIndices k 1) * y c = -y k := by
  have h0 := hsum 0
  have h1 := hsum 1
  have hVanishZeroZero := hDiagonal4 0 0
  have hVanishZeroOne := hDiagonal4 0 1
  have hVanishOneZero := hDiagonal4 1 0
  have hVanishOneOne := hDiagonal4 1 1
  simp only [Fin.sum_univ_three] at h0 h1
  fin_cases c <;> fin_cases k <;> simp [complementaryIndices] at hVanishZeroZero hVanishZeroOne hVanishOneZero hVanishOneOne ⊢ <;>
    simp only [twoByTwoMinor, hVanishZeroZero, hVanishZeroOne, hVanishOneZero, hVanishOneOne] at h0 h1 ⊢ <;>
    first
    | (left; linear_combination h0) | (left; linear_combination -h0) | (left; linear_combination h1)
    | (left; linear_combination -h1) | (right; linear_combination h0) | (right; linear_combination -h0)
    | (right; linear_combination h1) | (right; linear_combination -h1) | (left; ring)

theorem ratio_det_two_columns (X : Fin 2 ⊕ Fin 10 → ℚ) (v : Fin 2 → Fin 2 ⊕ Fin 10 → ℚ) (p q : Fin 2 ⊕ Fin 10)
    (d : Fin 2 → Fin 3 → ℚ) (i j : Fin 3) (hp : ∀ s, v s p = d s i) (hq : ∀ s, v s q = d s j) :
    tangentLogMinor X v ![p, q] = twoByTwoMinor d i j / (X p * X q) := by
  simp [tangentLogMinor, Matrix.det_fin_two, hp, hq, twoByTwoMinor]
  ring



theorem neg_log_padicNorm_int {n : ℤ} (hn : n ≠ 0) (q : Nat.Primes) :
    -Real.log ((padicNorm q (n : ℚ) : ℚ) : ℝ) = (n.natAbs.factorization q : ℝ) * Real.log q := by
  have : Fact (q : ℕ).Prime := ⟨q.2⟩
  rw [padicNorm.eq_zpow_of_nonzero (by exact_mod_cast hn), Rat.cast_zpow, Rat.cast_natCast, Real.log_zpow,
    padicValRat.of_int, padicValInt, Nat.factorization_def _ q.2]
  push_cast
  simp only [padicValRat.of_nat, Int.cast_natCast]
  ring

theorem sum_neg_log_padicNorm_eq_log_abs {n : ℤ} (hn : n ≠ 0) :
    ∑ᶠ q : Nat.Primes, -Real.log ((padicNorm q (n : ℚ) : ℚ) : ℝ) = Real.log |(n : ℝ)| := by
  rw [finsum_congr (neg_log_padicNorm_int hn)]
  set F : ℕ → ℝ := fun p => (n.natAbs.factorization p : ℝ) * Real.log p with hF
  have hprimes : ∑ᶠ q : Nat.Primes, F q = ∑ᶠ p : ℕ, F p := by
    rw [show (∑ᶠ q : Nat.Primes, F q) = ∑ᶠ q : {p : ℕ | p.Prime}, F q from rfl, finsum_subtype_eq_finsum_cond]
    refine finsum_congr fun p => ?_
    by_cases hp : p.Prime
    · simp [hp]
    · simp [hp, hF, Nat.factorization_eq_zero_of_not_prime _ hp]
  have hLogBound28 : Real.log (n.natAbs : ℝ) = ∑ᶠ p : ℕ, F p := by
    rw [Real.log_nat_eq_sum_factorization, Finsupp.sum,
      finsum_eq_sum_of_support_subset _ (s := n.natAbs.factorization.support)]
    intro p hp
    simp only [Function.mem_support, ne_eq, hF] at hp
    simp only [Finset.mem_coe, Finsupp.mem_support_iff]
    intro h
    exact hp (by simp [h])
  rw [hprimes, ← hLogBound28, Nat.cast_natAbs, Int.cast_abs]

theorem log_max_coord_lower (x : Fin 3 → ℤ) (c : Fin 3) (m : ℕ) (hm : 0 < m) (hnorm : normSq4 x = m)
    (hmax : ∀ i, |x i| ≤ |x c|) (hc : x c ≠ 0) : Real.log m / 2 - 1 ≤ Real.log |(x c : ℝ)| := by
  have hsq : (m : ℤ) ≤ 3 * x c ^ 2 := by
    have h0 := sq_le_sq.mpr (hmax 0)
    have h1 := sq_le_sq.mpr (hmax 1)
    have h2 := sq_le_sq.mpr (hmax 2)
    simp only [normSq4, dotProduct, Fin.sum_univ_three] at hnorm
    nlinarith
  have hMLeThreeAbsSq : (m : ℝ) ≤ 3 * |(x c : ℝ)| ^ 2 := by
    rw [sq_abs]
    exact_mod_cast hsq
  have habs : 0 < |(x c : ℝ)| := abs_pos.mpr (by exact_mod_cast hc)
  have hLogBound28 := Real.log_le_log (by exact_mod_cast hm) hMLeThreeAbsSq
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hLogBound28
  have h3 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    linarith
  push_cast at hLogBound28
  linarith


theorem exists_minor_archimedean_lower {c : Fin 3} {x x₀ : Fin 3 → ℤ} {ρ : ℝ} (hρ : 1 ≤ ρ)
    (hDiffLe6 : ∀ i, |((x i - x₀ i : ℤ) : ℝ)| ≤ ρ) {v : Fin 2 → Fin 2 ⊕ Fin 10 → ℚ} {d : Fin 2 → Fin 3 → ℚ}
    (hcols : ∀ s i, v s (diffVar i) = d s i ∧ v s (diffPlusOneVar i) = d s i) {i j : Fin 3}
    (hD : twoByTwoMinor d i j = 1 ∨ twoByTwoMinor d i j = -1) :
    ∃ I, tangentLogMinor (fun l => (liftedCoords4 c x x₀ l : ℚ)) v I ≠ 0 ∧
      -(2 * Real.log ρ) ≤ Real.log |((tangentLogMinor (fun l => (liftedCoords4 c x x₀ l : ℚ)) v I : ℚ) : ℝ)| := by
  have entry : ∀ i, ∃ p : Fin 2 ⊕ Fin 10, (∀ s, v s p = d s i) ∧ (liftedCoords4 c x x₀ p : ℚ) ≠ 0 ∧
      |((liftedCoords4 c x x₀ p : ℚ) : ℝ)| ≤ ρ := by
    intro i
    by_cases h : x i - x₀ i = 0
    · refine ⟨diffPlusOneVar i, fun s => (hcols s i).2, ?_, ?_⟩
      · rw [coords_diffPlusOneVar, h]; norm_num
      · rw [coords_diffPlusOneVar, h]; norm_num; exact hρ
    · refine ⟨diffVar i, fun s => (hcols s i).1, ?_, ?_⟩
      · rw [coords_diffVar]; exact_mod_cast h
      · rw [coords_diffVar, Rat.cast_intCast]; exact hDiffLe6 i
  obtain ⟨p, hp, hp0, hPSpec⟩ := entry i
  obtain ⟨p', hp', hPPrimeNeZero, hPPrimeSpec4⟩ := entry j
  refine ⟨![p, p'], ?_, ?_⟩
  · rw [ratio_det_two_columns _ _ p p' d i j hp hp']
    refine div_ne_zero ?_ (mul_ne_zero hp0 hPPrimeNeZero)
    rcases hD with h | h <;> rw [h] <;> norm_num
  · rw [ratio_det_two_columns _ _ p p' d i j hp hp', Rat.cast_div, Rat.cast_mul, abs_div, abs_mul]
    have hm : |((twoByTwoMinor d i j : ℚ) : ℝ)| = 1 := by rcases hD with h | h <;> rw [h] <;> norm_num
    have ha : 0 < |((liftedCoords4 c x x₀ p : ℚ) : ℝ)| := abs_pos.mpr (by exact_mod_cast hp0)
    have hb : 0 < |((liftedCoords4 c x x₀ p' : ℚ) : ℝ)| := abs_pos.mpr (by exact_mod_cast hPPrimeNeZero)
    rw [hm, one_div, Real.log_inv, neg_le_neg_iff]
    calc Real.log (|((liftedCoords4 c x x₀ p : ℚ) : ℝ)| * |((liftedCoords4 c x x₀ p' : ℚ) : ℝ)|)
        ≤ Real.log (ρ * ρ) := Real.log_le_log (mul_pos ha hb) (mul_le_mul hPSpec hPPrimeSpec4 hb.le (by linarith))
      _ = 2 * Real.log ρ := by rw [Real.log_mul (by positivity) (by positivity)]; ring

theorem exists_minor_padic_unit {c : Fin 3} {x x₀ : Fin 3 → ℤ} {v : Fin 2 → Fin 2 ⊕ Fin 10 → ℚ} {d : Fin 2 → Fin 3 → ℚ}
    (q : Nat.Primes) (hcols : ∀ s i, v s (chartCoordinateIndex c i) = d s i ∧ v s (plusOneVar i) = d s i) {i j k : Fin 3}
    (hk : ¬ (q : ℤ) ∣ x k) (hD : twoByTwoMinor d i j * x c = x k ∨ twoByTwoMinor d i j * x c = -x k) :
    ∃ J, tangentLogMinor (fun l => (liftedCoords4 c x x₀ l : ℚ)) v J ≠ 0 ∧
      (∀ s, padicNorm q (liftedCoords4 c x x₀ (J s) : ℚ) = 1) ∧
      padicNorm q (tangentLogMinor (fun l => (liftedCoords4 c x x₀ l : ℚ)) v J) * padicNorm q (x c : ℚ) = 1 := by
  have : Fact (q : ℕ).Prime := ⟨q.2⟩
  have entry : ∀ i, ∃ p : Fin 2 ⊕ Fin 10, (∀ s, v s p = d s i) ∧ padicNorm q (liftedCoords4 c x x₀ p : ℚ) = 1 := by
    intro i
    by_cases h : (q : ℤ) ∣ x i
    · refine ⟨plusOneVar i, fun s => (hcols s i).2, ?_⟩
      rw [coords_plusOneVar, padicNorm.int_eq_one_iff]
      intro h1
      have h2 : (q : ℤ) = 1 := Int.eq_one_of_dvd_one (by positivity) ((Int.dvd_add_right h).mp h1)
      exact q.2.one_lt.ne' (by exact_mod_cast h2)
    · exact ⟨chartCoordinateIndex c i, fun s => (hcols s i).1, by rw [coords_pairVar, padicNorm.int_eq_one_iff]; exact h⟩
  have hNeZeroOfNormOne : ∀ r : ℚ, padicNorm q r = 1 → r ≠ 0 := fun r hr h0 => by simp [h0] at hr
  have hPadicNormXkOne : padicNorm q (x k : ℚ) = 1 := (padicNorm.int_eq_one_iff _).mpr hk
  have hPadicNormProductOne : padicNorm q (twoByTwoMinor d i j) * padicNorm q (x c : ℚ) = 1 := by
    rw [← padicNorm.mul]
    rcases hD with h | h <;> rw [h]
    · exact hPadicNormXkOne
    · rw [padicNorm.neg]; exact hPadicNormXkOne
  have hm0 : twoByTwoMinor d i j ≠ 0 := fun h0 => by simp [h0] at hPadicNormProductOne
  obtain ⟨p, hp, hp1⟩ := entry i
  obtain ⟨p', hp', hPPrimeSpec⟩ := entry j
  refine ⟨![p, p'], ?_, ?_, ?_⟩
  · rw [ratio_det_two_columns _ _ p p' d i j hp hp']
    exact div_ne_zero hm0 (mul_ne_zero (hNeZeroOfNormOne _ hp1) (hNeZeroOfNormOne _ hPPrimeSpec))
  · intro s
    fin_cases s
    · exact hp1
    · exact hPPrimeSpec
  · rw [ratio_det_two_columns _ _ p p' d i j hp hp', padicNorm.div, padicNorm.mul, hp1, hPPrimeSpec, mul_one, div_one]
    exact hPadicNormProductOne

theorem log_padicNorm_eq_neg_of_mul_one (q : Nat.Primes) {a b : ℚ} (hb : b ≠ 0) (h : padicNorm q a * padicNorm q b = 1) :
    Real.log ((padicNorm q a : ℚ) : ℝ) = -Real.log ((padicNorm q b : ℚ) : ℝ) := by
  have : Fact (q : ℕ).Prime := ⟨q.2⟩
  have ha : ((padicNorm q a : ℚ) : ℝ) ≠ 0 := by
    intro h0
    have : padicNorm q a = 0 := by exact_mod_cast h0
    simp [this] at h
  have hb' : ((padicNorm q b : ℚ) : ℝ) ≠ 0 := by
    have : padicNorm q b ≠ 0 := fun h0 => hb (padicNorm.zero_of_padicNorm_eq_zero h0)
    exact_mod_cast this
  rw [eq_neg_iff_add_eq_zero, ← Real.log_mul ha hb', ← Rat.cast_mul, h, Rat.cast_one, Real.log_one]

end HeightScoreLowerBound

open HeightScoreLowerBound in
theorem height_score_lower_holds : HeightScoreLowerBound := by
  intro c m x x₀ ρ hm hρ hnorm hcont hmax hDiffLe6 v hV
  set d : Fin 2 → Fin 3 → ℚ := fun s i => v s (chartCoordinateIndex c i) with hd
  have hDiagonal4 : ∀ s t, d s (complementaryIndices c t) = if s = t then 1 else 0 := fun s t => by
    simp only [hd, pairVar_complement_eq_inl]
    exact hV.2.2.1 s t
  have hsum : ∀ s, ∑ i, (x i : ℚ) * d s i = 0 := fun s => by
    simpa [hd, coords_pairVar] using chart_coordinate_dot_tangent_eq_zero hV s
  have hc : x c ≠ 0 := by
    intro h0
    have hz : ∀ i, x i = 0 := fun i => abs_nonpos_iff.mp (by simpa [h0] using hmax i)
    simp [normSq4, dotProduct, hz] at hnorm
    omega
  have hcols : ∀ s i, v s (chartCoordinateIndex c i) = d s i ∧ v s (plusOneVar i) = d s i ∧ v s (diffVar i) = d s i ∧
      v s (diffPlusOneVar i) = d s i := fun s i => by
    obtain ⟨h1, h2, h3⟩ := tangent_columns_agree hV s i
    exact ⟨rfl, h1, h2, h3⟩
  have hAtC := minor_mul_coord_eq_pm c (fun i => (x i : ℚ)) d hDiagonal4 hsum c
  have hc' : (x c : ℚ) ≠ 0 := by exact_mod_cast hc
  have hD1 : twoByTwoMinor d (complementaryIndices c 0) (complementaryIndices c 1) = 1 ∨ twoByTwoMinor d (complementaryIndices c 0) (complementaryIndices c 1) = -1 := by
    rcases hAtC with h | h
    · exact Or.inl ((mul_eq_right₀ hc').mp h)
    · exact Or.inr (mul_right_cancel₀ hc' (by rw [h]; ring))
  obtain ⟨I, hI0, hI⟩ := exists_minor_archimedean_lower hρ hDiffLe6 (fun s i => ⟨(hcols s i).2.2.1, (hcols s i).2.2.2⟩) hD1
  have hprime : ∀ q : Nat.Primes, ∃ J, tangentLogMinor (fun l => (liftedCoords4 c x x₀ l : ℚ)) v J ≠ 0 ∧
      (∀ s, padicNorm q (liftedCoords4 c x x₀ (J s) : ℚ) = 1) ∧
      padicNorm q (tangentLogMinor (fun l => (liftedCoords4 c x x₀ l : ℚ)) v J) * padicNorm q (x c : ℚ) = 1 := by
    intro q
    obtain ⟨k, hk⟩ : ∃ k, ¬ (q : ℤ) ∣ x k := by
      by_contra imported_bound_spec
      push Not at imported_bound_spec
      have h1 : (q : ℤ) ∣ content2 x := Finset.dvd_gcd fun k _ => imported_bound_spec k
      rw [hcont] at h1
      have h2 : (q : ℤ) = 1 := Int.eq_one_of_dvd_one (by positivity) h1
      exact q.2.one_lt.ne' (by exact_mod_cast h2)
    have hD := minor_mul_coord_eq_pm c (fun i => (x i : ℚ)) d hDiagonal4 hsum k
    exact exists_minor_padic_unit q (fun s i => ⟨(hcols s i).1, (hcols s i).2.1⟩) hk hD
  choose b hNonneg6 hbProp3 hEmbeddingBound using hprime
  refine ⟨I, b, hI0, hNonneg6, ?_⟩
  have hnot : ∀ q : Nat.Primes, ¬ ∃ s, padicNorm q (liftedCoords4 c x x₀ (b q s) : ℚ) ≠ 1 :=
    fun q ⟨s, hs⟩ => hs (hbProp3 q s)
  have hPadicLogBound : ∀ q : Nat.Primes, Real.log ((padicNorm q (tangentLogMinor (fun l => (liftedCoords4 c x x₀ l : ℚ)) v (b q))
      : ℚ) : ℝ) = -Real.log ((padicNorm q (x c : ℚ) : ℚ) : ℝ) := fun q => log_padicNorm_eq_neg_of_mul_one q hc' (hEmbeddingBound q)
  simp only [determinantHeightFunctional, hnot, and_false, ite_false, sub_zero, hPadicLogBound]
  rw [sum_neg_log_padicNorm_eq_log_abs hc]
  have := log_max_coord_lower x c m hm hnorm hmax hc
  linarith

end ArithmeticCore.IntegralPointCounting2.SphereCaps
