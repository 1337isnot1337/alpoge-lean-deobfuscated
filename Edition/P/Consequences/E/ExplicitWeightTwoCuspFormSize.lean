/- Reading edition
Combines exponential sums of squared divisor counts, totient estimates and strip integrals
to bound the specified cusp form size by 10M(1 + log M)⁴.
-/

module
public import P.Consequences.E.ExplicitModularAndEllipticHeightBounds
import P.Consequences.F.FourierExpansionStripIntegral
import P.Consequences.E.ExponentialErrorAbsorption
import P.Consequences.F.FundamentalDomainAreaUnfolding
import P.Consequences.W.WeightTwoSlashIntegralChange
import P.Consequences.S.ShortCongruentUpperHalfPlaneVectors
import P.Consequences.M.ModularDomainIntegralStripReduction

@[expose] public section

namespace ArithmeticResults

open StatementData Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal

private lemma tsum_exp_neg_mul_le {s : ℝ} (hs : 0 < s) :
    ∑' m : ℕ, ENNReal.ofReal (exp (-(s * ((m : ℝ) + 1)))) ≤
      ENNReal.ofReal (exp (-(s / 2)) / s) := by
  set r := exp (-s) with hr
  have hr0 : 0 ≤ r := (exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hPointwise : (fun m : ℕ => ENNReal.ofReal (exp (-(s * ((m : ℝ) + 1))))) =
      fun m : ℕ => ENNReal.ofReal (r * r ^ m) := by
    funext m
    rw [hr, ← exp_nat_mul, ← exp_add]
    congr 2
    ring
  have hsum : Summable fun m : ℕ => r * r ^ m :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left r
  rw [hPointwise, ← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) hsum]
  apply ENNReal.ofReal_le_ofReal
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
  set u := exp (-(s / 2)) with hu
  have hu0 : 0 < u := exp_pos _
  have hRelation5 : r = u ^ 2 := by
    rw [hr, hu, ← exp_nat_mul]
    congr 1
    push_cast
    ring
  have hSinhLower : s ≤ exp (s / 2) - u := by
    have h := Real.self_le_sinh_iff.2 (by linarith : (0 : ℝ) ≤ s / 2)
    rw [Real.sinh_eq] at h
    rw [hu]
    linarith
  have hinv : exp (s / 2) * u = 1 := by rw [hu, ← exp_add]; simp
  have h1 : u * s ≤ 1 - u ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hSinhLower hu0.le]
  rw [← div_eq_mul_inv, div_le_div_iff₀ (by linarith) hs, hRelation5]
  nlinarith [mul_le_mul_of_nonneg_left h1 hu0.le]

private lemma tsum_exp_div_succ_le_log {u : ℝ} (hu : 0 < u) :
    ∑' a : ℕ, ENNReal.ofReal (exp (-(u * ((a : ℝ) + 1))) / ((a : ℝ) + 1)) ≤
      ENNReal.ofReal (log (1 + 1 / u)) := by
  set x := exp (-u) with hx
  have hx0 : 0 ≤ x := (exp_pos _).le
  have hx1 : x < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h := Real.hasSum_pow_div_log_of_abs_lt_one (show |x| < 1 by rwa [abs_of_nonneg hx0])
  have hPointwise : (fun a : ℕ => ENNReal.ofReal (exp (-(u * ((a : ℝ) + 1))) / ((a : ℝ) + 1))) =
      fun a : ℕ => ENNReal.ofReal (x ^ (a + 1) / ((a : ℝ) + 1)) := by
    funext a
    rw [hx, ← exp_nat_mul]
    congr 3
    push_cast
    ring
  rw [hPointwise, ← ENNReal.ofReal_tsum_of_nonneg (fun a => by positivity) h.summable, h.tsum_eq]
  apply ENNReal.ofReal_le_ofReal
  rw [← Real.log_inv]
  apply Real.log_le_log (inv_pos.mpr (by linarith))
  have hxu : x * exp u = 1 := by rw [hx, ← exp_add]; simp
  have key : x * u ≤ 1 - x := by nlinarith [add_one_le_exp u]
  have hk : x ≤ (1 - x) / u := by rw [le_div_iff₀ hu]; exact key
  rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
  have : (1 + 1 / u) * (1 - x) = (1 - x) + (1 - x) / u := by ring
  rw [this]
  linarith

private lemma divisor_sq_le_triple_divisor_sum (t : ℝ) (n : ℕ) :
    ENNReal.ofReal ((n.divisors.card : ℝ) ^ 2 * exp (-(t * n))) ≤
      ∑' p : ℕ × ℕ × ℕ, if n ≠ 0 ∧ (p.1 + 1) * (p.2.1 + 1) * (p.2.2 + 1) ∣ n then
        ENNReal.ofReal (exp (-(t * n))) else 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  set F : ℕ × ℕ × ℕ → ℝ≥0∞ := fun p => if n ≠ 0 ∧ (p.1 + 1) * (p.2.1 + 1) * (p.2.2 + 1) ∣ n then
    ENNReal.ofReal (exp (-(t * n))) else 0 with hF
  set φ : ℕ × ℕ → ℕ × ℕ × ℕ := fun q =>
    (Nat.gcd q.1 q.2 - 1, q.1 / Nat.gcd q.1 q.2 - 1, q.2 / Nat.gcd q.1 q.2 - 1) with hφ
  set s := n.divisors ×ˢ n.divisors with hs
  have key : ∀ q ∈ s, 1 ≤ Nat.gcd q.1 q.2 ∧ 1 ≤ q.1 / Nat.gcd q.1 q.2 ∧
      1 ≤ q.2 / Nat.gcd q.1 q.2 ∧ Nat.gcd q.1 q.2 * (q.1 / Nat.gcd q.1 q.2) = q.1 ∧
      Nat.gcd q.1 q.2 * (q.2 / Nat.gcd q.1 q.2) = q.2 := by
    intro q hq
    rw [hs, Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors] at hq
    have h1 : 0 < q.1 := Nat.pos_of_dvd_of_pos hq.1.1 (Nat.pos_of_ne_zero hn)
    have h2 : 0 < q.2 := Nat.pos_of_dvd_of_pos hq.2.1 (Nat.pos_of_ne_zero hn)
    have hg : 0 < Nat.gcd q.1 q.2 := Nat.gcd_pos_of_pos_left _ h1
    refine ⟨hg, Nat.div_pos (Nat.le_of_dvd h1 (Nat.gcd_dvd_left _ _)) hg,
      Nat.div_pos (Nat.le_of_dvd h2 (Nat.gcd_dvd_right _ _)) hg,
      Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _), Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)⟩
  have hmem : ∀ q ∈ s, n ≠ 0 ∧ ((φ q).1 + 1) * ((φ q).2.1 + 1) * ((φ q).2.2 + 1) ∣ n := by
    intro q hq
    obtain ⟨k1_2, k2, hLower8, hFirstTerm, -⟩ := key q hq
    have hq' := hq
    rw [hs, Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors] at hq'
    refine ⟨hn, ?_⟩
    simp only [hφ]
    rw [Nat.sub_add_cancel k1_2, Nat.sub_add_cancel k2, Nat.sub_add_cancel hLower8, hFirstTerm]
    have hl : q.1 * (q.2 / Nat.gcd q.1 q.2) = Nat.lcm q.1 q.2 := by
      rw [Nat.lcm, Nat.mul_div_assoc _ (Nat.gcd_dvd_right _ _)]
    rw [hl]
    exact Nat.lcm_dvd hq'.1.1 hq'.2.1
  have hinj : Set.InjOn φ s := by
    intro q hq q' hq' h
    obtain ⟨k1_2, k2, hLower8, hFirstTerm, hMulLe18⟩ := key q hq
    obtain ⟨k1', hSizeLower2, remainderTerm2, hKProdBound, hMulLe6⟩ := key q' hq'
    simp only [hφ, Prod.mk.injEq] at h
    obtain ⟨e1, e2, e3⟩ := h
    have g1 : Nat.gcd q.1 q.2 = Nat.gcd q'.1 q'.2 := by omega
    have g2 : q.1 / Nat.gcd q.1 q.2 = q'.1 / Nat.gcd q'.1 q'.2 := by omega
    have hComp10 : q.2 / Nat.gcd q.1 q.2 = q'.2 / Nat.gcd q'.1 q'.2 := by omega
    refine Prod.ext ?_ ?_
    · rw [← hFirstTerm, ← hKProdBound, g2, g1]
    · rw [← hMulLe18, ← hMulLe6, hComp10, g1]
  calc ENNReal.ofReal ((n.divisors.card : ℝ) ^ 2 * exp (-(t * n)))
      = ∑ q ∈ s, ENNReal.ofReal (exp (-(t * n))) := by
        rw [Finset.sum_const, hs, Finset.card_product, nsmul_eq_mul,
          ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [← ENNReal.ofReal_natCast]
        congr 1
        push_cast
        ring
    _ = ∑ q ∈ s, F (φ q) := Finset.sum_congr rfl fun q hq => by
      simp only [hF]
      split_ifs with h
      · rfl
      · exact absurd (hmem q hq) h
    _ = ∑ p ∈ s.image φ, F p := (Finset.sum_image hinj).symm
    _ ≤ ∑' p, F p := ENNReal.sum_le_tsum _

private lemma ennreal_tsum_prod_separable {α β : Type*} (f : α → ℝ≥0∞) (g : β → ℝ≥0∞) :
    ∑' p : α × β, f p.1 * g p.2 = (∑' a, f a) * ∑' b, g b := by
  rw [ENNReal.tsum_prod (f := fun a b => f a * g b), ← ENNReal.tsum_mul_right]
  congr 1
  funext a
  rw [ENNReal.tsum_mul_left]

private lemma tsum_exp_multiples_triple_le {t : ℝ} (ht : 0 < t) (p : ℕ × ℕ × ℕ) :
    ∑' n : ℕ, (if n ≠ 0 ∧ (p.1 + 1) * (p.2.1 + 1) * (p.2.2 + 1) ∣ n then
        ENNReal.ofReal (exp (-(t * n))) else 0) ≤
      ENNReal.ofReal (1 / t) *
        (ENNReal.ofReal (exp (-(t / 6 * ((p.1 : ℝ) + 1))) / ((p.1 : ℝ) + 1)) *
          (ENNReal.ofReal (exp (-(t / 6 * ((p.2.1 : ℝ) + 1))) / ((p.2.1 : ℝ) + 1)) *
            ENNReal.ofReal (exp (-(t / 6 * ((p.2.2 : ℝ) + 1))) / ((p.2.2 : ℝ) + 1)))) := by
  set q := (p.1 + 1) * (p.2.1 + 1) * (p.2.2 + 1) with hq
  have hqPos2 : 0 < q := by positivity
  set F : ℕ → ℝ≥0∞ := fun n => if n ≠ 0 ∧ q ∣ n then ENNReal.ofReal (exp (-(t * n))) else 0
    with hF
  have hinj : Function.Injective fun m : ℕ => q * (m + 1) := by
    intro m m' h
    have := Nat.eq_of_mul_eq_mul_left hqPos2 h
    omega
  have hsupp : Function.support F ⊆ Set.range fun m : ℕ => q * (m + 1) := by
    intro n hn
    rw [Function.mem_support, hF] at hn
    by_cases h : n ≠ 0 ∧ q ∣ n
    · obtain ⟨k, hk⟩ := h.2
      have hkReal : k ≠ 0 := by rintro rfl; exact h.1 (by simpa using hk)
      refine ⟨k - 1, ?_⟩
      change q * (k - 1 + 1) = n
      rw [hk, Nat.sub_add_cancel (Nat.pos_of_ne_zero hkReal)]
    · simp [h] at hn
  have hA : (0 : ℝ) < (p.1 : ℝ) + 1 := by positivity
  have hB : (0 : ℝ) < (p.2.1 : ℝ) + 1 := by positivity
  have hC : (0 : ℝ) < (p.2.2 : ℝ) + 1 := by positivity
  set A : ℝ := (p.1 : ℝ) + 1
  set B : ℝ := (p.2.1 : ℝ) + 1
  set C : ℝ := (p.2.2 : ℝ) + 1
  have hQPos3 : (q : ℝ) = A * B * C := by rw [hq]; push_cast; ring
  have hs : 0 < t * (A * B * C) := by positivity
  calc ∑' n : ℕ, F n = ∑' m : ℕ, F (q * (m + 1)) := (hinj.tsum_eq hsupp).symm
    _ = ∑' m : ℕ, ENNReal.ofReal (exp (-(t * (A * B * C) * ((m : ℝ) + 1)))) := by
        congr 1
        funext m
        have hc : q * (m + 1) ≠ 0 ∧ q ∣ q * (m + 1) := ⟨by positivity, dvd_mul_right _ _⟩
        simp only [hF]
        split_ifs
        congr 3
        push_cast
        rw [hQPos3]
        ring
    _ ≤ ENNReal.ofReal (exp (-(t * (A * B * C) / 2)) / (t * (A * B * C))) := tsum_exp_neg_mul_le hs
    _ ≤ ENNReal.ofReal (1 / t * (exp (-(t / 6 * A)) / A *
          (exp (-(t / 6 * B)) / B * (exp (-(t / 6 * C)) / C)))) := by
        apply ENNReal.ofReal_le_ofReal
        have hR : 1 / t * (exp (-(t / 6 * A)) / A * (exp (-(t / 6 * B)) / B *
            (exp (-(t / 6 * C)) / C))) = exp (-(t / 6 * (A + B + C))) / (t * (A * B * C)) := by
          rw [show -(t / 6 * (A + B + C)) = -(t / 6 * A) + (-(t / 6 * B) + -(t / 6 * C)) by ring,
            exp_add, exp_add]
          field_simp
        rw [hR]
        apply div_le_div_of_nonneg_right _ hs.le
        apply exp_le_exp.2
        have hA1 : 1 ≤ A := by simp only [A]; linarith [(p.1.cast_nonneg : (0 : ℝ) ≤ p.1)]
        have hB1 : 1 ≤ B := by simp only [B]; linarith [(p.2.1.cast_nonneg : (0 : ℝ) ≤ p.2.1)]
        have hOneLe2 : 1 ≤ C := by simp only [C]; linarith [(p.2.2.cast_nonneg : (0 : ℝ) ≤ p.2.2)]
        have hBC : 1 ≤ B * C := by nlinarith
        have hAC : 1 ≤ A * C := by nlinarith
        have hAB : 1 ≤ A * B := by nlinarith
        have h1 : A ≤ A * B * C := by nlinarith [mul_le_mul_of_nonneg_left hBC hA.le]
        have h2 : B ≤ A * B * C := by nlinarith [mul_le_mul_of_nonneg_left hAC hB.le]
        have h3 : C ≤ A * B * C := by nlinarith [mul_le_mul_of_nonneg_left hAB hC.le]
        nlinarith
    _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (by positivity)]

private lemma tsum_divisor_sq_exp_le {t : ℝ} (ht : 0 < t) :
    ∑' n : ℕ, ENNReal.ofReal ((n.divisors.card : ℝ) ^ 2 * exp (-(t * n))) ≤
      ENNReal.ofReal (log (1 + 6 / t) ^ 3 / t) := by
  set g : ℕ → ℝ≥0∞ := fun a => ENNReal.ofReal (exp (-(t / 6 * ((a : ℝ) + 1))) / ((a : ℝ) + 1))
    with hg
  have hL : ∑' a, g a ≤ ENNReal.ofReal (log (1 + 6 / t)) := by
    have h := tsum_exp_div_succ_le_log (u := t / 6) (by positivity)
    rwa [show 1 / (t / 6) = 6 / t by field_simp] at h
  have hlog : 0 ≤ log (1 + 6 / t) := Real.log_nonneg (by linarith [show 0 < 6 / t by positivity])
  calc ∑' n : ℕ, ENNReal.ofReal ((n.divisors.card : ℝ) ^ 2 * exp (-(t * n)))
      ≤ ∑' n : ℕ, ∑' p : ℕ × ℕ × ℕ,
          (if n ≠ 0 ∧ (p.1 + 1) * (p.2.1 + 1) * (p.2.2 + 1) ∣ n then
            ENNReal.ofReal (exp (-(t * n))) else 0) :=
        ENNReal.tsum_le_tsum fun n => divisor_sq_le_triple_divisor_sum t n
    _ = ∑' p : ℕ × ℕ × ℕ, ∑' n : ℕ,
          (if n ≠ 0 ∧ (p.1 + 1) * (p.2.1 + 1) * (p.2.2 + 1) ∣ n then
            ENNReal.ofReal (exp (-(t * n))) else 0) := ENNReal.tsum_comm
    _ ≤ ∑' p : ℕ × ℕ × ℕ, ENNReal.ofReal (1 / t) * (g p.1 * (g p.2.1 * g p.2.2)) :=
        ENNReal.tsum_le_tsum fun p => tsum_exp_multiples_triple_le ht p
    _ = ENNReal.ofReal (1 / t) * ((∑' a, g a) * ((∑' a, g a) * ∑' a, g a)) := by
        have h := ennreal_tsum_prod_separable g (fun q : ℕ × ℕ => g q.1 * g q.2)
        rw [ENNReal.tsum_mul_left, h, ennreal_tsum_prod_separable]
    _ ≤ ENNReal.ofReal (1 / t) * (ENNReal.ofReal (log (1 + 6 / t)) *
          (ENNReal.ofReal (log (1 + 6 / t)) * ENNReal.ofReal (log (1 + 6 / t)))) := by
        gcongr
    _ = ENNReal.ofReal (log (1 + 6 / t) ^ 3 / t) := by
        rw [← ENNReal.ofReal_mul hlog, ← ENNReal.ofReal_mul hlog,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring

section Totient

open Finset

private lemma prod_le_card_succ_mul_prod_pred (S : Finset ℕ) (hS : ∀ p ∈ S, 2 ≤ p) :
    ∏ p ∈ S, p ≤ (S.card + 1) * ∏ p ∈ S, (p - 1) := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert p S hlt ih =>
    have hpS : p ∉ S := fun h => lt_irrefl p (hlt p h)
    have hp2 : 2 ≤ p := hS p (mem_insert_self p S)
    have ih' := ih fun q hq => hS q (mem_insert_of_mem hq)
    have hsub : S ⊆ Icc 2 (p - 1) := fun q hq => by
      have := hS q (mem_insert_of_mem hq)
      have := hlt q hq
      rw [mem_Icc]
      omega
    have hcard : S.card + 2 ≤ p := by
      have := card_le_card hsub
      rw [Nat.card_Icc] at this
      omega
    rw [prod_insert hpS, prod_insert hpS, card_insert_of_notMem hpS]
    calc p * ∏ q ∈ S, q ≤ p * ((S.card + 1) * ∏ q ∈ S, (q - 1)) := Nat.mul_le_mul_left p ih'
      _ = (p * (S.card + 1)) * ∏ q ∈ S, (q - 1) := by ring
      _ ≤ ((S.card + 1 + 1) * (p - 1)) * ∏ q ∈ S, (q - 1) := by
          apply Nat.mul_le_mul_right
          obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
          simp only [Nat.add_sub_cancel]
          nlinarith
      _ = (S.card + 1 + 1) * ((p - 1) * ∏ q ∈ S, (q - 1)) := by ring

private lemma le_totient_mul_prime_count_succ (M : ℕ) :
    M ≤ M.totient * (M.primeFactors.card + 1) := by
  have h2 : ∀ p ∈ M.primeFactors, 2 ≤ p := fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  have hpos : 0 < ∏ p ∈ M.primeFactors, (p - 1) :=
    prod_pos fun p hp => by have := h2 p hp; omega
  have key := Nat.totient_mul_prod_primeFactors M
  have hle := prod_le_card_succ_mul_prod_pred M.primeFactors h2
  refine le_of_mul_le_mul_right ?_ hpos
  calc M * ∏ p ∈ M.primeFactors, (p - 1) = M.totient * ∏ p ∈ M.primeFactors, p := key.symm
    _ ≤ M.totient * ((M.primeFactors.card + 1) * ∏ p ∈ M.primeFactors, (p - 1)) :=
        Nat.mul_le_mul_left _ hle
    _ = M.totient * (M.primeFactors.card + 1) * ∏ p ∈ M.primeFactors, (p - 1) := by ring

private lemma two_pow_prime_count_le {M : ℕ} (hM : 1 ≤ M) : 2 ^ M.primeFactors.card ≤ M :=
  (pow_card_le_prod _ _ _ fun _ hp => (Nat.prime_of_mem_primeFactors hp).two_le).trans
    (Nat.le_of_dvd hM (Nat.prod_primeFactors_dvd M))

private lemma le_totient_mul_log_bound {M : ℕ} (hM : 1 ≤ M) :
    (M : ℝ) ≤ M.totient * (1 + log M / log 2) := by
  have hLogTwo : 0 < log 2 := log_pos one_lt_two
  have hω : (M.primeFactors.card : ℝ) ≤ log M / log 2 := by
    rw [le_div_iff₀ hLogTwo, ← log_pow]
    apply log_le_log (by positivity)
    exact_mod_cast two_pow_prime_count_le hM
  have h := le_totient_mul_prime_count_succ M
  calc (M : ℝ) ≤ M.totient * (M.primeFactors.card + 1) := by exact_mod_cast h
    _ ≤ M.totient * (1 + log M / log 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

end Totient

private lemma summable_inv_succ_sq : Summable (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2) := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
  simpa [Nat.cast_add, Nat.cast_one] using h

private lemma tsum_inv_succ_sq_le_two : ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 2 ≤ 2 := by
  have h : HasSum (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2) (π ^ 2 / 6) := by
    have h' := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
    simpa [Nat.cast_add, Nat.cast_one] using h'
  rw [h.tsum_eq]
  nlinarith [Real.pi_lt_d2, Real.pi_pos]

private lemma fourier_term_le_divisor_sq_exp {Y : ℝ} {k : ℕ} {a : ℤ}
    (hR : |(a : ℝ)| ≤ k.divisors.card * √k) :
    (1 : ℝ) ^ 2 * ‖(a : ℂ)‖ ^ 2 * exp (-4 * π * k * Y / 1) / (4 * π * k) ≤
      1 / (4 * π) * ((k.divisors.card : ℝ) ^ 2 * exp (-(4 * π * Y * k))) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have hkReal : (0 : ℝ) < k := by exact_mod_cast hk
  have ha : ‖(a : ℂ)‖ ^ 2 ≤ (k.divisors.card : ℝ) ^ 2 * k := by
    have hnorm : ‖(a : ℂ)‖ = |(a : ℝ)| := by simp
    rw [hnorm]
    calc |(a : ℝ)| ^ 2 ≤ ((k.divisors.card : ℝ) * √k) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hR 2
      _ = (k.divisors.card : ℝ) ^ 2 * k := by rw [mul_pow, sq_sqrt hkReal.le]
  have he : exp (-4 * π * k * Y / 1) = exp (-(4 * π * Y * k)) := by congr 1; ring
  rw [he, one_pow, one_mul, div_le_iff₀ (by positivity)]
  have hE : 0 ≤ exp (-(4 * π * Y * k)) := (exp_pos _).le
  calc ‖(a : ℂ)‖ ^ 2 * exp (-(4 * π * Y * k))
      ≤ (k.divisors.card : ℝ) ^ 2 * k * exp (-(4 * π * Y * k)) :=
        mul_le_mul_of_nonneg_right ha hE
    _ = 1 / (4 * π) * ((k.divisors.card : ℝ) ^ 2 * exp (-(4 * π * Y * k))) * (4 * π * k) := by
        field_simp

private lemma cusp_form_strip_integral_le {M : ℕ} {f : CuspForm (Gamma0 M) 2} {a : ℕ → ℤ}
    (hf : hasIntegralQCoefficients f a) (hR : satisfiesDivisorSqrtBound a) {Y : ℝ} (hY : 0 < Y) :
    squareNormIntegral f (truncatedVerticalStrip 1 Y) ≤
      ENNReal.ofReal (1 / (4 * π) * (log (1 + 6 / (4 * π * Y)) ^ 3 / (4 * π * Y))) := by
  have hΓ : (1 : ℝ) ∈ (Gamma0 M : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    rw [Subgroup.strictPeriods_eq_zmultiples_one_of_T_mem]
    · exact AddSubgroup.mem_zmultiples 1
    · rw [Gamma0_mem]
      simp [ModularGroup.T]
  have hNonneg6 : ((a 0 : ℤ) : ℂ) = 0 := by
    rw [← hf 0]
    exact CuspFormClass.qExpansion_coeff_zero f one_pos hΓ
  have : Fact (IsCusp OnePoint.infty (Gamma0 M : Subgroup (GL (Fin 2) ℝ))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos hΓ⟩
  have hsum : ∀ τ : ℍ, HasSum (fun k : ℕ => ((a k : ℤ) : ℂ) * Function.Periodic.qParam 1 τ ^ k)
      (f τ) := by
    intro τ
    convert ModularForm.hasSum_qExpansion f one_pos hΓ τ using 3 with k
    exact (hf k).symm
  obtain ⟨hMass, -⟩ := qexp_strip_integral_eq_tsum f 1 Y (fun k => (a k : ℂ)) one_pos hY hNonneg6 hsum
  rw [hMass]
  have ht : 0 < 4 * π * Y := by positivity
  calc ∑' k : ℕ, ENNReal.ofReal ((1 : ℝ) ^ 2 * ‖((a k : ℤ) : ℂ)‖ ^ 2 *
        exp (-4 * π * k * Y / 1) / (4 * π * k))
      ≤ ∑' k : ℕ, ENNReal.ofReal (1 / (4 * π)) *
          ENNReal.ofReal ((k.divisors.card : ℝ) ^ 2 * exp (-(4 * π * Y * k))) := by
        refine ENNReal.tsum_le_tsum fun k => ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (fourier_term_le_divisor_sq_exp (Y := Y) (hR k))
    _ = ENNReal.ofReal (1 / (4 * π)) *
          ∑' k : ℕ, ENNReal.ofReal ((k.divisors.card : ℝ) ^ 2 * exp (-(4 * π * Y * k))) :=
        ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal (1 / (4 * π)) *
          ENNReal.ofReal (log (1 + 6 / (4 * π * Y)) ^ 3 / (4 * π * Y)) := by
        gcongr
        exact tsum_divisor_sq_exp_le ht
    _ = _ := (ENNReal.ofReal_mul (by positivity)).symm

private lemma strip_bound_le_inv_succ_sq {M : ℕ} (hM : 1 ≤ M) (k : ℕ) :
    1 / (4 * π) * (log (1 + 6 / (4 * π * (((k : ℝ) + 1) ^ 2 / (8 * (M : ℝ) ^ 3)))) ^ 3 /
      (4 * π * (((k : ℝ) + 1) ^ 2 / (8 * (M : ℝ) ^ 3))))
      ≤ 27 * (M : ℝ) ^ 3 * (1 + log M) ^ 3 / (2 * π ^ 2) * (1 / ((k : ℝ) + 1) ^ 2) := by
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hMBound : (0 : ℝ) < M := by linarith
  have hpi := pi_gt_three
  set u : ℝ := ((k : ℝ) + 1) ^ 2 with hu
  have hu1 : 1 ≤ u := one_le_pow₀ (by linarith [k.cast_nonneg (α := ℝ)])
  set t : ℝ := 4 * π * (u / (8 * (M : ℝ) ^ 3)) with ht
  have hPos12 : 0 < t := by positivity
  have hM3 : (1 : ℝ) ≤ (M : ℝ) ^ 3 := one_le_pow₀ hMr
  have h6 : 6 / t ≤ 4 * (M : ℝ) ^ 3 := by
    rw [div_le_iff₀ hPos12, ht]
    have : 3 ≤ π * u := by nlinarith
    have e : 4 * (M : ℝ) ^ 3 * (4 * π * (u / (8 * (M : ℝ) ^ 3))) = 2 * (π * u) := by
      field_simp
      ring
    rw [e]
    linarith
  have hScaleSixty : 0 < 6 / t := div_pos (by norm_num) hPos12
  have hLBound : 0 ≤ log (1 + 6 / t) := log_nonneg (by linarith)
  have hL : log (1 + 6 / t) ≤ 3 * (1 + log M) := by
    calc log (1 + 6 / t) ≤ log (1 + 4 * (M : ℝ) ^ 3) := log_le_log (by linarith) (by linarith)
      _ ≤ 3 * (1 + log M) := by
          rw [log_le_iff_le_exp (by positivity),
            show (3 : ℝ) * (1 + log M) = ((3 : ℕ) : ℝ) * (1 + log M) by norm_num,
            Real.exp_nat_mul, Real.exp_add, Real.exp_log hMBound]
          have he : 5 ≤ exp 1 ^ 3 :=
            calc (5 : ℝ) ≤ 2.7182818283 ^ 3 := by norm_num
              _ ≤ exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 3
          have e : (exp 1 * (M : ℝ)) ^ 3 = exp 1 ^ 3 * (M : ℝ) ^ 3 := by ring
          rw [e]
          nlinarith
  have hCubeLower : log (1 + 6 / t) ^ 3 ≤ (3 * (1 + log M)) ^ 3 := pow_le_pow_left₀ hLBound hL 3
  have hinv : 1 / (4 * π) * (1 / t) = (M : ℝ) ^ 3 / (2 * π ^ 2) * (1 / u) := by
    rw [ht]
    field_simp
    ring
  calc 1 / (4 * π) * (log (1 + 6 / t) ^ 3 / t) = log (1 + 6 / t) ^ 3 * (1 / (4 * π) * (1 / t)) := by
        ring
    _ ≤ (3 * (1 + log M)) ^ 3 * (1 / (4 * π) * (1 / t)) := by gcongr
    _ = 27 * (M : ℝ) ^ 3 * (1 + log M) ^ 3 / (2 * π ^ 2) * (1 / u) := by rw [hinv]; ring

theorem cusp_form_size_bound : CuspFormSizeBound := by
  intro M f a hM hf hR
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hMBound : (0 : ℝ) < M := by linarith
  have hpi := pi_gt_three
  have hLogM2 : 0 ≤ log M := log_nonneg hMr
  set c : ℝ := 27 * (M : ℝ) ^ 3 * (1 + log M) ^ 3 / (2 * π ^ 2) with hc
  have hc0 : 0 ≤ c := by positivity
  set Z : ℝ := ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 2 with hDataZ
  have hZ2 : Z ≤ 2 := tsum_inv_succ_sq_le_two
  set T := ∑' k : ℕ, squareNormIntegral f (truncatedVerticalStrip 1 (((k : ℝ) + 1) ^ 2 / (8 * (M : ℝ) ^ 3))) with hT
  have hTLe3 : T ≤ ENNReal.ofReal (c * 2) := by
    calc T ≤ ∑' k : ℕ, ENNReal.ofReal (c * (1 / ((k : ℝ) + 1) ^ 2)) := by
          refine ENNReal.tsum_le_tsum fun k => ?_
          refine (cusp_form_strip_integral_le hf hR (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
          exact strip_bound_le_inv_succ_sq hM k
      _ = ENNReal.ofReal (c * Z) := by
          rw [hDataZ, ← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
            (summable_inv_succ_sq.mul_left _)]
      _ ≤ ENNReal.ofReal (c * 2) := ENNReal.ofReal_le_ofReal (by gcongr)
  set p := peterssonNormSquared f with hp
  rcases le_or_gt p 0 with hp0 | hp0
  · exact hp0.trans (by positivity)
  have hTailContraction := (integral_bound_of_error_absorption qexp_strip_integral_eq_tsum weight_two_slash_integral_image M f hM).2
  have hUnfoldBound := fundamental_domain_unfolding exists_many_short_congruent_vectors (strip_integral_comparison weight_two_slash_integral_image) M f hM
  have h3 : ((M.totient * (2 * M) : ℕ) : ℝ≥0∞) * ENNReal.ofReal p ≤
      4 * ENNReal.ofReal (c * 2) := by
    calc ((M.totient * (2 * M) : ℕ) : ℝ≥0∞) * ENNReal.ofReal p
        ≤ ((M.totient * (2 * M) : ℕ) : ℝ≥0∞) * (2 * ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
            squareNormIntegral ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹)
              (ModularGroup.fd ∩ {τ | τ.im ≤ 2 * M})) := by gcongr
      _ = 2 * ((M.totient * (2 * M) : ℝ≥0∞) * ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
            squareNormIntegral ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹)
              (ModularGroup.fd ∩ {τ | τ.im ≤ 2 * M})) := by
          push_cast; ring
      _ ≤ 2 * (2 * T) := by gcongr
      _ ≤ 2 * (2 * ENNReal.ofReal (c * 2)) := by gcongr
      _ = _ := by ring
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp, ← ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
  push_cast at h3
  have hφ : (M.totient : ℝ) * p ≤ 54 * (M : ℝ) ^ 2 * (1 + log M) ^ 3 / π ^ 2 := by
    have e : (M.totient : ℝ) * (2 * M) * p = 2 * M * ((M.totient : ℝ) * p) := by ring
    have e2 : 4 * (c * 2) = 2 * M * (54 * (M : ℝ) ^ 2 * (1 + log M) ^ 3 / π ^ 2) := by
      rw [hc]; field_simp; ring
    rw [e, e2] at h3
    exact le_of_mul_le_mul_left h3 (by positivity)
  have hLogTwo := Real.log_two_gt_d9
  have hLogTwo3 : 0 < log 2 := by linarith
  have hq : 1 + log M / log 2 ≤ (1 + log M) * (1443 / 1000) := by
    have : log M / log 2 ≤ log M * (1443 / 1000) := by
      rw [div_le_iff₀ hLogTwo3]; nlinarith
    nlinarith
  have hUpperBound := le_totient_mul_log_bound hM
  have key : (M : ℝ) * p ≤ (M : ℝ) * (10 * M * (1 + log M) ^ 4) := by
    calc (M : ℝ) * p ≤ (M.totient * (1 + log M / log 2)) * p :=
          mul_le_mul_of_nonneg_right hUpperBound hp0.le
      _ = (1 + log M / log 2) * ((M.totient : ℝ) * p) := by ring
      _ ≤ ((1 + log M) * (1443 / 1000)) * (54 * (M : ℝ) ^ 2 * (1 + log M) ^ 3 / π ^ 2) := by
          gcongr
      _ ≤ (M : ℝ) * (10 * M * (1 + log M) ^ 4) := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          have h1 : 0 ≤ (M : ℝ) ^ 2 * (1 + log M) ^ 4 := by positivity
          have hPiSq2 : 9 ≤ π ^ 2 := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_left hPiSq2 h1]
  exact le_of_mul_le_mul_left key hMBound

end ArithmeticResults
