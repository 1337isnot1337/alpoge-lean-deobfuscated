import Mathlib.Algebra.BigOperators.Field
import RationalAbc.WeightedPoint.Basic

/-!
# An integer point and two weighted inequalities for a small radical

Reading edition of Alpöge–Anonymous–Claude, project 11, P.M53227.

Assume the ordered coprime triple a + b = c violates the strict logarithmic
bound. For each entry xᵥ, assume the factorization provides a remainder Wᵥ and
pairwise coprime bases Uᵥₑ with xᵥ = Wᵥ ∏ₑ Uᵥₑ^(e+1). Together with a and b
these coordinates make all three relation polynomials vanish.

Normalize logarithmic heights by 4 log c. The first stage uses the Uᵥₑ and
the small radical hypothesis. The second uses just b and c and the inequality
c ≤ b². In each case the weighted sum clears the required threshold by 1/k.
-/

open MvPolynomial

namespace RationalAbcReading.WeightedPoint

-- Project 11 · P.M53227 · lines 9–24
private lemma radical_mul_of_coprime {x y : ℕ} (h : x.Coprime y) :
    naturalRadical (x * y) = naturalRadical x * naturalRadical y := by
  unfold naturalRadical
  rw [h.primeFactors_mul, Finset.prod_union h.disjoint_primeFactors]

private lemma radical_pos (x : ℕ) : 0 < naturalRadical x :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

private lemma integerLogHeight_of_pos {x : ℕ} (hx : 0 < x) : integerLogHeight (x : ℤ) = Real.log x := by
  have : (1 : ℝ) ≤ x := by exact_mod_cast hx
  simp [integerLogHeight, max_eq_right this]

private lemma log_bounds {x c : ℕ} (hx : 0 < x) (hxc : x ≤ c) :
    0 ≤ Real.log x ∧ Real.log x ≤ Real.log c := by
  have h1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  exact ⟨Real.log_nonneg h1, Real.log_le_log (by linarith) (by exact_mod_cast hxc)⟩

-- Project 11 · P.M53227 · lines 26–41
-- Dropping the nonnegative logarithm of the remainder bounds the sum with weights e + 1.
private lemma factor_log_sum_le {r x w : ℕ} {u : Fin r → ℕ} (hx : 0 < x)
    (h : x = w * ∏ e, u e ^ ((e : ℕ) + 1)) :
    ∑ e : Fin r, (((e : ℕ) : ℝ) + 1) * Real.log (u e) ≤ Real.log x := by
  have hw : 0 < w := Nat.pos_of_ne_zero fun h0 => by simp [h0] at h; omega
  have hu : ∀ e, 0 < u e := fun e => Nat.pos_of_ne_zero fun h0 => by
    have : ∏ e, u e ^ ((e : ℕ) + 1) = 0 := Finset.prod_eq_zero (Finset.mem_univ e) (by simp [h0])
    rw [this, mul_zero] at h; omega
  have hx' : (x : ℝ) = w * ∏ e, (u e : ℝ) ^ ((e : ℕ) + 1) := by exact_mod_cast h
  have hu' : ∀ e, (u e : ℝ) ^ ((e : ℕ) + 1) ≠ 0 := fun e => pow_ne_zero _
      (by exact_mod_cast (hu e).ne')
  rw [hx', Real.log_mul (by exact_mod_cast hw.ne') (Finset.prod_ne_zero_iff.mpr fun e _ => hu' e),
    Real.log_prod fun e _ => hu' e]
  simp only [Real.log_pow]
  push_cast
  have : 0 ≤ Real.log w := Real.log_nonneg (by exact_mod_cast hw)
  linarith

-- Project 11 · P.M53227 · lines 43–271
theorem point_and_weights_of_factorization : PointAndWeightsReduction := by
  intro hFactorization j r m D N κ k a b c hj hr hDN hBalance hk ha hab hcop habc hc hSmallRad
  let x : Fin 3 → ℕ := ![a, b, c]
  have hx0 : x 0 = a := rfl
  have hx1 : x 1 = b := rfl
  have hx2 : x 2 = c := rfl
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hxpos : ∀ v, 0 < x v := by
    intro v; fin_cases v <;> simp [x] <;> omega
  have hxc : ∀ v, x v ≤ c := by
    intro v; fin_cases v <;> simp [x] <;> omega
  -- A common prime between different entries would also divide a and b.
  have hac : a.Coprime c := by rw [← habc]; exact Nat.coprime_self_add_right.mpr hcop
  have hbc : b.Coprime c := by rw [← habc]; exact Nat.coprime_add_self_right.mpr hcop.symm
  have hTripleCoprime : Pairwise fun v v' => (x v).Coprime (x v') := by
    intro v v' hvv'
    fin_cases v <;> fin_cases v' <;> simp [x] at hvv' ⊢ <;>
      first | exact hcop | exact hcop.symm | exact hac | exact hac.symm | exact hbc | exact hbc.symm
  -- Factor each entry separately. The bases and the remainder all divide that entry.
  choose W U hWU hBasesCoprime hFactorGain using fun v => hFactorization (x v) r (hxpos v) hr
  have hBaseDvd : ∀ v e, U v e ∣ x v := fun v e => by
    rw [hWU v]
    exact Dvd.dvd.mul_left ((dvd_pow_self (U v e) (Nat.succ_ne_zero _)).trans
      (Finset.dvd_prod_of_mem (fun e : Fin r => U v e ^ ((e : ℕ) + 1)) (Finset.mem_univ e))) _
  have hRemainderDvd : ∀ v, W v ∣ x v := fun v => by rw [hWU v]; exact dvd_mul_right _ _
  -- The three coordinate blocks store (a, b), the remainders and the bases.
  let point : VariableIndex r → ℕ := Sum.elim ![a, b] (Sum.elim W fun p => U p.1 p.2)
  have hPointBounds : ∀ l, 0 < point l ∧ point l ≤ c := by
    rintro (i | v | ⟨v, e⟩)
    · fin_cases i
      · exact ⟨ha, show a ≤ c by omega⟩
      · exact ⟨hb, show b ≤ c by omega⟩
    · exact ⟨Nat.pos_of_dvd_of_pos (hRemainderDvd v) (hxpos v),
        (Nat.le_of_dvd (hxpos v) (hRemainderDvd v)).trans (hxc v)⟩
    · exact ⟨Nat.pos_of_dvd_of_pos (hBaseDvd v e) (hxpos v),
        (Nat.le_of_dvd (hxpos v) (hBaseDvd v e)).trans (hxc v)⟩
  have hPointHeight : ∀ l, integerLogHeight (point l : ℤ) = Real.log (point l) := fun l => integerLogHeight_of_pos (hPointBounds l).1
  have hPointLog : ∀ l, 0 ≤ Real.log (point l) ∧ Real.log (point l) ≤ Real.log c :=
    fun l => log_bounds (hPointBounds l).1 (hPointBounds l).2
  have hBasePos : ∀ v e, 0 < U v e := fun v e => (hPointBounds (.inr (.inr (v, e)))).1
  have hBaseLog : ∀ v e, 0 ≤ Real.log (U v e) ∧ Real.log (U v e) ≤ Real.log c :=
    fun v e => hPointLog (.inr (.inr (v, e)))
  have hLogPos : 0 < Real.log c := Real.log_pos (by exact_mod_cast (by omega : 1 < c))
  have hDenPos : 0 < 4 * Real.log c := by linarith
  have hMinSize : 8 ≤ (r + 2) ^ 3 * (N + 1) := calc
    8 = 2 ^ 3 := by norm_num
    _ ≤ (r + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    _ ≤ _ := Nat.le_mul_of_pos_right _ (Nat.succ_pos N)
  have hFourLeSize : (4 : ℝ) ≤ k := by unfold requiredSize at hk; exact_mod_cast (by omega : 4 ≤ k)
  -- Use the actual normalized heights of a and b. All other coordinates are at most c.
  let τ : VariableIndex r → ℝ := Sum.elim (fun i => Real.log (point (.inl i)) / (4 * Real.log c))
      fun _ => 1 / 4
  have hτ : ∀ l, 0 ≤ τ l ∧ integerLogHeight (point l : ℤ) ≤ τ l * (4 * Real.log c) ∧ τ l ≤ 1 / 4 := by
    intro l
    rw [hPointHeight]
    rcases l with i | l
    · simp only [τ, Sum.elim_inl]
      refine ⟨div_nonneg (hPointLog _).1 hDenPos.le, (div_mul_cancel₀ _ hDenPos.ne').ge, ?_⟩
      rw [div_le_iff₀ hDenPos]; linarith [(hPointLog (.inl i)).2]
    · simp only [τ, Sum.elim_inr]
      exact ⟨by norm_num, by linarith [(hPointLog (.inr l)).2], le_rfl⟩
  -- Evaluating the three linear forms gives a, b and a + b respectively.
  have hEvalTriple : ∀ v, eval (fun l => (point l : ℤ)) (tripleForm r v) = x v := by
    intro v; fin_cases v <;> simp [tripleForm, point, x, ← habc]
  refine ⟨fun l => (point l : ℤ), τ, rfl, rfl, hτ, ?_, ?_⟩
  · intro v
    rw [relationPoly, map_sub, hEvalTriple v, hWU v]
    simp [point]
  intro s hs
  obtain rfl | rfl : s = 0 ∨ s = 1 := by omega
  -- Stage 0. Only the factor bases have potentially nonzero exponents.
  ·
    have hFirstEval : ∀ (v : Fin 3) (e : Fin r),
        eval (fun l => (point l : ℤ)) (stageFactor r 0 (.inl (v, e))) = (U v e : ℤ) := by
      intro v e; simp [stageFactor, point]
    have hFirstUnit : ∀ i : Fin 2, eval (fun l => (point l : ℤ)) (stageFactor r 0 (.inr i)) = 1 := by
      intro i; rw [show stageFactor r 0 (.inr i) = 1 from rfl]; simp
    have hFirstZero : ∀ i : Fin 2, stageExponent r m D κ 0 (.inr i) = 0 := fun _ => rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro (⟨v, e⟩ | i)
      · rw [hFirstEval, integerLogHeight_of_pos (hBasePos v e)]
        refine ⟨?_, by exact_mod_cast hBasePos v e, (hBaseLog v e).2⟩
        show (e : ℕ) * D - 4 * (m + 1) ^ 2 * ((e : ℕ) + 1) ≤ k
        have h1 : (e : ℕ) * D ≤ r * (N + 1) := Nat.mul_le_mul e.2.le (by omega)
        have h2 : r ≤ (r + 2) ^ 3 := le_trans (by omega) (Nat.le_self_pow (by norm_num) _)
        have h3 := Nat.mul_le_mul_right (N + 1) h2
        unfold requiredSize at hk
        omega
      · rw [hFirstUnit, hFirstZero]
        exact ⟨Nat.zero_le _, one_pos, by simpa [integerLogHeight] using hLogPos.le⟩
    -- Within an entry use the factorization. Across entries use divisibility and coprimality.
    · rintro (⟨v, e⟩ | i) (⟨v', e'⟩ | i') hff'
      · rw [hFirstEval, hFirstEval, Nat.isCoprime_iff_coprime]
        by_cases hSameEntry : v = v'
        · subst hSameEntry
          exact hBasesCoprime v fun h => hff' (by rw [h])
        · exact Nat.Coprime.coprime_dvd_right (hBaseDvd v' e')
            (Nat.Coprime.coprime_dvd_left (hBaseDvd v e) (hTripleCoprime hSameEntry))
      · rw [hFirstUnit]; exact isCoprime_one_right
      · rw [hFirstUnit]; exact isCoprime_one_left
      · rw [hFirstUnit]; exact isCoprime_one_left
    · show 0 ≤ (τ (.inl 0) + τ (.inl 1)) * D + ((N : ℝ) - 2 * D) / 4
      have hDegreeLe : (2 * D : ℝ) ≤ N := by exact_mod_cast hDN
      exact add_nonneg (mul_nonneg (add_nonneg (hτ _).1 (hτ _).1) (Nat.cast_nonneg _))
        (div_nonneg (by linarith) (by norm_num))
    · show (Real.log (a : ℕ) / (4 * Real.log c) + Real.log (b : ℕ) / (4 * Real.log c)) * D
          + ((N : ℝ) - 2 * D) / 4 + 1 / k ≤ _
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
      simp only [hFirstZero, Nat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
      -- Subtraction in ℕ truncates at zero. Replacing it by real subtraction gives a lower bound.
      have hExponentContribution : ∀ (v : Fin 3) (e : Fin r),
          (((e : ℕ) : ℝ) * D - 4 * ((m : ℝ) + 1) ^ 2 * (((e : ℕ) : ℝ) + 1)) * Real.log (U v e) /
              (4 * Real.log c)
            ≤ (stageExponent r m D κ 0 (.inl (v, e)) : ℝ) *
              (integerLogHeight (eval (fun l => (point l : ℤ)) (stageFactor r 0 (.inl (v, e)))) /
                  (4 * Real.log c)) := by
        intro v e
        rw [hFirstEval, integerLogHeight_of_pos (hBasePos v e)]
        have h' : (e : ℕ) * D ≤ ((e : ℕ) * D - 4 * (m + 1) ^ 2 * ((e : ℕ) + 1)) + 4 * (m + 1) ^ 2 *
            ((e : ℕ) + 1) :=
          le_tsub_add
        have h'' : ((e : ℕ) : ℝ) * D ≤ (((e : ℕ) * D - 4 * (m + 1) ^ 2 * ((e : ℕ) + 1) : ℕ) : ℝ)
            + 4 * ((m : ℝ) + 1) ^ 2 * (((e : ℕ) : ℝ) + 1) := by exact_mod_cast h'
        have hE : ((e : ℕ) : ℝ) * D - 4 * ((m : ℝ) + 1) ^ 2 * (((e : ℕ) : ℝ) + 1)
            ≤ (stageExponent r m D κ 0 (.inl (v, e)) : ℝ) := by
          show _ ≤ (((e : ℕ) * D - 4 * (m + 1) ^ 2 * ((e : ℕ) + 1) : ℕ) : ℝ)
          linarith
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_right hE (div_nonneg (hBaseLog v e).1 hDenPos.le)
      refine le_trans ?_ (Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun e _ => hExponentContribution v e)
      -- Split the sum into a gain with weights e and a loss with weights e + 1.
      have hSumIdentity : ∑ v, ∑ e : Fin r, (((e : ℕ) : ℝ) * D - 4 * ((m : ℝ) + 1) ^ 2 *
          (((e : ℕ) : ℝ) + 1))
            * Real.log (U v e) / (4 * Real.log c)
          = (D * ∑ v, ∑ e : Fin r, ((e : ℕ) : ℝ) * Real.log (U v e)
            - 4 * ((m : ℝ) + 1) ^ 2 * ∑ v, ∑ e : Fin r, (((e : ℕ) : ℝ) + 1) * Real.log (U v e))
            / (4 * Real.log c) := by
        simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun e _ => by ring
      rw [hSumIdentity, le_div_iff₀ hDenPos]
      -- Coprimality lets the logarithms of the three radicals recombine.
      have hLogRadical : Real.log (naturalRadical (a * b * c)) = Real.log (naturalRadical a) + Real.log
          (naturalRadical b)
          + Real.log (naturalRadical c) := by
        have h := fun y => (Nat.cast_pos.mpr (radical_pos y) : (0 : ℝ) < naturalRadical y)
        rw [radical_mul_of_coprime (Nat.Coprime.mul_right hac.symm hbc.symm).symm,
            radical_mul_of_coprime hcop]
        push_cast
        rw [Real.log_mul (mul_pos (h a) (h b)).ne' (h c).ne', Real.log_mul (h a).ne' (h b).ne']
      have hGainSum : (1 - 2 / (r : ℝ)) * (Real.log a + Real.log b + Real.log c) - Real.log
          (naturalRadical (a * b * c))
          ≤ ∑ v, ∑ e : Fin r, ((e : ℕ) : ℝ) * Real.log (U v e) := by
        have := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hFactorGain v
        rw [hLogRadical]
        simp only [Fin.sum_univ_three, hx0, hx1, hx2] at this ⊢
        linarith
      have hLossSum : ∑ v, ∑ e : Fin r, (((e : ℕ) : ℝ) + 1) * Real.log (U v e)
          ≤ Real.log a + Real.log b + Real.log c := by
        have := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => factor_log_sum_le (hxpos v) (hWU v)
        simp only [Fin.sum_univ_three, hx0, hx1, hx2] at this ⊢
        linarith
      have hla := log_bounds ha (by omega : a ≤ c)
      have hlb := log_bounds hb (by omega : b ≤ c)
      have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
      have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
      -- Divide the degree balance by jr. This bounds the loss in terms of D/j and 2D.
      have hRealBalance : ((N : ℝ) + 12 * ((m : ℝ) + 1) ^ 2 + 1) *
          (j * r) + 6 * j * D ≤ r * D + 2 * D * (j * r) := by
        exact_mod_cast hBalance
      have e1 : ((N : ℝ) + 12 * ((m : ℝ) + 1) ^ 2 + 1 + 6 * D / r) * (j * r)
          = ((N : ℝ) + 12 * ((m : ℝ) + 1) ^ 2 + 1) * (j * r) + 6 * j * D := by
        field_simp
      have e2 : ((D : ℝ) / j + 2 * D) * (j * r) = r * D + 2 * D * (j * r) := by
        field_simp
      have hNormalizedBalance : (N : ℝ) + 12 * ((m : ℝ) + 1) ^ 2 + 1 + 6 * D / r ≤ D / j + 2 * D :=
        le_of_mul_le_mul_right (by rw [e1, e2]; exact hRealBalance) (mul_pos hj0 hr0)
      have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
      have hSquareNonneg : (0 : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by positivity
      have hScaledGain := mul_le_mul_of_nonneg_left hGainSum hD0
      have hScaledRadical := mul_le_mul_of_nonneg_left hSmallRad hD0
      have hScaledLoss := mul_le_mul_of_nonneg_left hLossSum hSquareNonneg
      have hSquareLogBound := mul_le_mul_of_nonneg_left (add_le_add hla.2 hlb.2) hSquareNonneg
      have hRankLogBound := mul_le_mul_of_nonneg_left (add_le_add hla.2 hlb.2) (div_nonneg hD0 hr0.le)
      have hBalanceLog := mul_le_mul_of_nonneg_left hNormalizedBalance hLogPos.le
      -- The size bound k ≥ 4 pays for the extra 1/k after clearing the denominator.
      have hSlack : 4 * (Real.log c * (k : ℝ)⁻¹) ≤ Real.log c := calc
        4 * (Real.log c * (k : ℝ)⁻¹) ≤ k * (Real.log c * (k : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_right hFourLeSize (mul_nonneg hLogPos.le (inv_nonneg.mpr (Nat.cast_nonneg _)))
        _ = Real.log c := by field_simp
      have eL : ((Real.log (a : ℕ) / (4 * Real.log c) + Real.log (b : ℕ) / (4 * Real.log c)) * D
          + ((N : ℝ) - 2 * D) / 4 + 1 / k) * (4 * Real.log c)
          = (Real.log a + Real.log b) * D + ((N : ℝ) - 2 * D) * Real.log c + 4 *
              (Real.log c * (k : ℝ)⁻¹) := by
        field_simp
      rw [eL]
      simp only [div_eq_mul_inv] at hScaledGain hScaledRadical hRankLogBound hBalanceLog
      linarith [hScaledGain, hScaledRadical, hScaledLoss, hSquareLogBound, hRankLogBound, hBalanceLog, hSlack]
  -- Stage 1. Only the two factors evaluating to b and c have positive exponents.
  ·
    have hSecondEval : ∀ i : Fin 2, eval (fun l => (point l : ℤ)) (stageFactor r 1 (.inr i)) = (x i.succ : ℤ) := by
      intro i; exact hEvalTriple _
    have hSecondUnit : ∀ p : Fin 3 × Fin r, eval (fun l => (point l : ℤ)) (stageFactor r 1 (.inl p)) = 1 := by
      intro p; rw [show stageFactor r 1 (.inl p) = 1 from rfl]; simp
    have hSecondZero : ∀ p : Fin 3 × Fin r, stageExponent r m D κ 1 (.inl p) = 0 := fun _ => rfl
    have hSecondExponent : ∀ i : Fin 2, stageExponent r m D κ 1 (.inr i) = 3 * κ + 2 := fun _ => rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro (p | i)
      · rw [hSecondUnit, hSecondZero]
        exact ⟨Nat.zero_le _, one_pos, by simpa [integerLogHeight] using hLogPos.le⟩
      · rw [hSecondEval, hSecondExponent, integerLogHeight_of_pos (hxpos _)]
        refine ⟨?_, by exact_mod_cast hxpos _, (log_bounds (hxpos _) (hxc _)).2⟩
        unfold requiredSize at hk; omega
    · rintro (p | i) (p' | i') hff'
      · rw [hSecondUnit]; exact isCoprime_one_left
      · rw [hSecondUnit]; exact isCoprime_one_left
      · rw [hSecondUnit]; exact isCoprime_one_right
      · rw [hSecondEval, hSecondEval, Nat.isCoprime_iff_coprime]
        exact hTripleCoprime fun h => hff' (by rw [Fin.succ_injective _ h])
    · show (0 : ℝ) ≤ (2 * κ + 1) / 2
      positivity
    · show ((2 : ℝ) * κ + 1) / 2 + 1 / k ≤ _
      rw [Fintype.sum_sum_type, Fin.sum_univ_two]
      simp only [hSecondZero, hSecondExponent, hSecondEval, Nat.cast_zero, zero_mul, Finset.sum_const_zero, zero_add]
      rw [integerLogHeight_of_pos (hxpos _), integerLogHeight_of_pos (hxpos _)]
      simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, hx1, hx2]
      -- Since c ≥ 4 and a ≤ b, we have b ≥ 2 and c ≤ 2b ≤ b².
      have hSquareBound : c ≤ b * b := by nlinarith
      have hLogSquareBound : Real.log c ≤ 2 * Real.log b := by
        have : Real.log c ≤ Real.log ((b : ℝ) * b) :=
          Real.log_le_log (by exact_mod_cast (by omega : 0 < c)) (by exact_mod_cast hSquareBound)
        rw [Real.log_mul (by exact_mod_cast hb.ne') (by exact_mod_cast hb.ne')] at this
        linarith
      have hSecondSum : ((3 * κ + 2 : ℕ) : ℝ) * (Real.log b / (4 * Real.log c))
          + ((3 * κ + 2 : ℕ) : ℝ) * (Real.log c / (4 * Real.log c))
          = ((3 : ℝ) * κ + 2) * (Real.log b + Real.log c) / (4 * Real.log c) := by
        push_cast; ring
      rw [hSecondSum, le_div_iff₀ hDenPos]
      have hWeightedLogGap : 0 ≤ ((3 : ℝ) * κ + 2) * (2 * Real.log b - Real.log c) := mul_nonneg
          (by positivity) (by linarith)
      have hSlackCost : Real.log c * (1 / k) ≤ Real.log c * (1 / 4) :=
        mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by norm_num) hFourLeSize) hLogPos.le
      have hKappaLog : 0 ≤ (κ : ℝ) * Real.log c := mul_nonneg (Nat.cast_nonneg _) hLogPos.le
      nlinarith [hWeightedLogGap, hSlackCost, hKappaLog]

-- Project 11 · P.M51623 · line 28 · adapted
-- Apply the proved factorization result, removing the premise of P.M53227.
theorem point_and_weights : PointAndWeights :=
  point_and_weights_of_factorization factorization_data

end RationalAbcReading.WeightedPoint
