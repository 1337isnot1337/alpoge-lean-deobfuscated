/- Reading edition
P.M29662 · The case m > 10 log₂ n: too few factors 2

Let P = n(n − 1)⋯(n − m + 1) with 2m < n and m > 10 log₂ n. Let l be a list of numbers between 2
and b that contains b, with b + m ≤ n. The theorem (source lines 151–155) says that the product
of a! over l is not P once n ≥ 2(B + 4)² + 4⁵⁰, where B = 2¹¹⁰⁰⁰. No radical bound is needed.

Suppose the product is P. Put L = log n, v = v₂(P), the exponent of 2 in P, and
c = max(b, B + 4).

Upper bound for P. P.M78044 gives log a! ≤ v₂(a!)(log c − 9/10) for each a in l. Adding these
inequalities (lines 10–23) gives log P ≤ v(log c − 9/10) (lines 77–80), and v ≤ m + log₂ n by
P.M30681 (lines 61–65).
Lower bound for P. Each of the m factors exceeds n/2, so log P ≥ m(L − log 2) (lines 81–90).
Together (lines 91–92)
  m(L − log 2) ≤ (m + log₂ n)(log c − 9/10).

Two consequences follow.
  Since c ≤ n, this gives m(9/10 − log 2) ≤ log₂ n · L, hence m ≤ 5 log₂ n · L (lines 94–97).
  The constant 9/10 in P.M78044 has to be larger than log 2 < 0.694 for this step.
  Since log₂ n < m/10, it also gives L − log 2 ≤ (11/10)(log c − 9/10) (lines 98–101). So c
  cannot be much smaller than n.

Both choices of c contradict the second consequence.
  If c = B + 4, then n ≥ 2c² gives L − log 2 ≥ 2 log c (lines 102–111).
  If c = b ≥ B + 4, then b! divides P. So b − ⌊log₂ b⌋ − 1 ≤ v₂(b!) ≤ v, which gives
  b ≤ m + 2⌊log₂ n⌋ + 1 ≤ 12L² by the first consequence (lines 113–129). Then log b is at most
  log 12 + 2 log L, which is too small because L ≥ 100 log 2 (lines 130–149). The summand 4⁵⁰ in
  the threshold is there to give this lower bound for L.

Here log₂ n is the real logarithm unless it is rounded down explicitly.
-/

module
public import P.Consequences.L.LogFactorialTwoAdicBound
public import P.Consequences.R.RadicalOfSmoothNumbers
public import P.Consequences.B.BinaryFactorialValuationBounds

@[expose] public section

namespace ArithmeticResults

private theorem log_factorial_prod_le_two_val_mul (t : ℝ) (c : ℕ)
    (hc : ∀ a, a ≤ c → Real.log (a.factorial : ℝ) ≤ (padicValNat 2 a.factorial : ℝ) * t) :
    ∀ l : List ℕ, (∀ a ∈ l, a ≤ c) →
      Real.log ((l.map Nat.factorial).prod : ℝ) ≤ (padicValNat 2 (l.map Nat.factorial).prod : ℝ) * t
  | [], _ => by simp
  | a :: l, hl => by
    have ih := log_factorial_prod_le_two_val_mul t c hc l fun x hx => hl x (List.mem_cons_of_mem a hx)
    have ha := hc a (hl a List.mem_cons_self)
    have hQ : (l.map Nat.factorial).prod ≠ 0 := by simp [Nat.factorial_ne_zero]
    have hQ' : ((l.map Nat.factorial).prod : ℝ) ≠ 0 := by exact_mod_cast hQ
    have hA : (a.factorial : ℝ) ≠ 0 := by positivity
    simp only [List.map_cons, List.prod_cons, Nat.cast_mul]
    rw [Real.log_mul hA hQ', padicValNat.mul (Nat.factorial_ne_zero a) hQ, Nat.cast_add]
    linarith

def factorialProductThreshold : ℕ := 2 * (2 ^ 11000 + 4) ^ 2 + 4 ^ 50

private theorem desc_factorial_contra_of_log_bound (B : ℕ) (hB : ∀ b : ℕ, B ≤ b → ∀ a : ℕ, a ≤ b →
      Real.log (a.factorial : ℝ) ≤ (padicValNat 2 a.factorial : ℝ) * (Real.log b - 9 / 10))
    (n m b : ℕ) (l : List ℕ) (hn : 2 * (B + 4) ^ 2 + 4 ^ 50 ≤ n) (hmLt4 : 2 * m < n)
    (hbmLe : b + m ≤ n) (hLogLt6 : 10 * Real.logb 2 n < m) (hl : ∀ a ∈ l, 2 ≤ a ∧ a ≤ b) (hbl : b ∈ l)
    (hFactorialProduct : (l.map Nat.factorial).prod = n.descFactorial m) : False := by
  have hLogTwoLower := Real.log_two_gt_d9
  have hLogTwoLt := Real.log_two_lt_d9
  have hLogFour : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hBAddFourLe : B + 4 ≤ n := by nlinarith [Nat.zero_le (4 ^ 50)]
  have hmn : m ≤ n := by lia
  have hNPos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by lia)
  set L := Real.log n with hLDef
  have hL : 100 * Real.log 2 ≤ L := by
    have h4 : ((4 : ℕ) : ℝ) ^ 50 ≤ (n : ℝ) := by exact_mod_cast (show 4 ^ 50 ≤ n by lia)
    have := Real.log_le_log (by positivity) h4
    rw [Real.log_pow] at this
    push_cast at this
    linarith
  set lam := L / Real.log 2 with hLamBound
  have hLogbEq : Real.logb 2 n = lam := rfl
  rw [hLogbEq] at hLogLt6
  have hLamNonneg : 0 ≤ lam := div_nonneg (by linarith) (by linarith)
  have hLamUpper : lam ≤ 3 / 2 * L := by
    rw [hLamBound, div_le_iff₀ (by linarith)]; nlinarith
  have hk : (Nat.log 2 n : ℝ) ≤ lam := by
    have h1 : ((2 ^ Nat.log 2 n : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 (by lia)
    have := Real.log_le_log (by positivity) h1
    push_cast at this
    rw [Real.log_pow] at this
    rw [hLamBound, le_div_iff₀ (by linarith)]; linarith
  have hm0 : (0 : ℝ) < m := by linarith
  set P := n.descFactorial m with hP
  have hP0 : P ≠ 0 := by rw [hP, Ne, Nat.descFactorial_eq_zero_iff_lt]; lia
  set K := padicValNat 2 P with hK
  have hKLe : K ≤ m + Nat.log 2 n := padic_val_two_desc_factorial_le hmn
  have hKLeReal : (K : ℝ) ≤ m + lam := by
    have : (K : ℝ) ≤ m + Nat.log 2 n := by exact_mod_cast hKLe
    linarith
  set c := max b (B + 4) with hc
  have hBLeC : B ≤ c := by omega
  have hFourLeC : (4 : ℝ) ≤ c := by exact_mod_cast (show 4 ≤ c by omega)
  have hCLeN : (c : ℝ) ≤ n := by exact_mod_cast (show c ≤ n by omega)
  set t := Real.log c - 9 / 10 with ht
  have hLogLe29 : 2 * Real.log 2 ≤ Real.log c := by
    rw [← hLogFour]; exact Real.log_le_log (by norm_num) hFourLeC
  have hTNonneg : 0 ≤ t := by linarith
  have hTUpper : t ≤ L - 9 / 10 := by
    have := Real.log_le_log (by linarith) hCLeN
    linarith
  have hLogPUpper : Real.log (P : ℝ) ≤ K * t := by
    have := log_factorial_prod_le_two_val_mul t c (fun a ha => hB c hBLeC a ha) l
      (fun a ha => le_trans (hl a ha).2 (le_max_left _ _))
    rwa [hFactorialProduct] at this
  have hLogPLower : m * (L - Real.log 2) ≤ Real.log (P : ℝ) := by
    have h1 : ((n + 1 - m) ^ m : ℕ) ≤ P := Nat.pow_sub_le_descFactorial n m
    have hPowLeP : ((n + 1 - m : ℕ) : ℝ) ^ m ≤ (P : ℝ) := by exact_mod_cast h1
    have h2 : (n : ℝ) / 2 ≤ ((n + 1 - m : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by lia)]; push_cast
      have : (2 * m : ℝ) < n := by exact_mod_cast hmLt4
      linarith
    have h3 : ((n : ℝ) / 2) ^ m ≤ (P : ℝ) := le_trans (pow_le_pow_left₀ (by positivity) h2 m) hPowLeP
    have := Real.log_le_log (by positivity) h3
    rwa [Real.log_pow, Real.log_div hNPos.ne' (by norm_num)] at this
  have hE : m * (L - Real.log 2) ≤ (m + lam) * t :=
    le_trans hLogPLower (le_trans hLogPUpper (mul_le_mul_of_nonneg_right hKLeReal hTNonneg))
  have hF : (m + lam) * t ≤ (m + lam) * (L - 9 / 10) := mul_le_mul_of_nonneg_left hTUpper (by linarith)
  have hMBound : (m : ℝ) ≤ 5 * lam * L := by
    have h1 : m * (9 / 10 - Real.log 2) ≤ lam * (L - 9 / 10) := by nlinarith
    have h2 : lam * (L - 9 / 10) ≤ lam * L := by nlinarith
    nlinarith
  have hG : L - Real.log 2 ≤ 11 / 10 * t := by
    have h1 : (m + lam) * t ≤ (11 / 10 * m) * t := mul_le_mul_of_nonneg_right (by linarith) hTNonneg
    have h2 : (m : ℝ) * (L - Real.log 2) ≤ m * (11 / 10 * t) := by nlinarith
    exact le_of_mul_le_mul_left h2 hm0
  rcases lt_or_ge b (B + 4) with hbLt | hbLt
  ·
    have hCEq : c = B + 4 := by omega
    have hnB : ((2 * (B + 4) ^ 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast (show 2 * (B + 4) ^ 2 ≤ n by lia)
    have := Real.log_le_log (by positivity) hnB
    push_cast at this
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at this
    rw [hCEq] at hLogLe29 ht
    push_cast at this hLogLe29 ht
    linarith
  ·
    have hcb : c = b := by omega
    rw [hcb] at ht hLogLe29
    have hbCastPos : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
    have hdvd : b.factorial ∣ P := by
      rw [← hFactorialProduct]; exact List.dvd_prod (List.mem_map.2 ⟨b, hbl, rfl⟩)
    have hvb : padicValNat 2 b.factorial ≤ K :=
      (padicValNat_dvd_iff_le hP0).1 (((padicValNat_dvd_iff_le (Nat.factorial_ne_zero b)).2 le_rfl).trans hdvd)
    have hlb : Nat.log 2 b ≤ Nat.log 2 n := Nat.log_mono_right (by lia)
    have hBLe : b ≤ m + 2 * Nat.log 2 n + 1 := by
      have := le_padic_val_two_factorial_add_log b
      lia
    have hBLeReal : (b : ℝ) ≤ m + 2 * Nat.log 2 n + 1 := by exact_mod_cast hBLe
    have hLGeOne : 1 ≤ L := by linarith
    have hLamLMul : lam * L ≤ 3 / 2 * L * L := mul_le_mul_of_nonneg_right hLamUpper (by linarith)
    have hMLeLamL : (m : ℝ) ≤ 5 * (lam * L) := by linarith
    have hLLeSq : L ≤ L * L := le_mul_of_one_le_right (by linarith) hLGeOne
    have hBLeSq : (b : ℝ) ≤ 12 * L ^ 2 := by rw [sq]; linarith
    obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt L := ⟨_, rfl⟩
    have hs0 : 0 ≤ s := hs ▸ Real.sqrt_nonneg L
    have hsL : s ^ 2 = L := hs ▸ Real.sq_sqrt (by linarith)
    have hSGeEight : 8 ≤ s := by
      by_contra hlt
      have hSSqLt : s * s < 8 * 8 := mul_self_lt_mul_self hs0 (lt_of_not_ge hlt)
      rw [sq] at hsL
      linarith
    have hLogBUpper : Real.log b ≤ Real.log 12 + 4 * Real.log s := by
      have h1 : (b : ℝ) ≤ 12 * s ^ 4 := by
        have : s ^ 4 = L ^ 2 := by rw [← hsL]; ring
        rw [this]; exact hBLeSq
      have := Real.log_le_log hbCastPos h1
      rwa [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at this
    have h12 : Real.log 12 ≤ 11 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 12 by norm_num); linarith
    have hls : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos (by linarith)
    have hss : 8 * s ≤ s * s := mul_le_mul_of_nonneg_right hSGeEight hs0
    have hSSqEq : s * s = L := by rw [← hsL, sq]
    linarith

theorem long_desc_factorial_prod_impossible (n m b : ℕ) (l : List ℕ) (hn : factorialProductThreshold ≤ n) (hmLt4 : 2 * m < n)
    (hbmLe : b + m ≤ n) (hLogLt6 : 10 * Real.logb 2 n < m) (hl : ∀ a ∈ l, 2 ≤ a ∧ a ≤ b) (hbl : b ∈ l)
    (hFactorialProduct : (l.map Nat.factorial).prod = n.descFactorial m) : False := by
  exact desc_factorial_contra_of_log_bound (2 ^ 11000) (fun _ hc _ ha => log_factorial_le_two_adic hc ha) n m b l hn hmLt4 hbmLe hLogLt6
    hl hbl hFactorialProduct

end ArithmeticResults
