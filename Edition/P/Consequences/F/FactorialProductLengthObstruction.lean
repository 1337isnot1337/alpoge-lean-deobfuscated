/- Reading edition
Uses logarithmic estimates and 2-adic valuations to exclude factorial product
representations of long descending factorials above an explicit threshold under the stated
size restrictions.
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
    (n m b : ℕ) (l : List ℕ) (hn : 2 * (B + 4) ^ 2 + 4 ^ 50 ≤ n) (hTwoM : 2 * m < n)
    (hSizeEq2 : b + m ≤ n) (hlog : 10 * Real.logb 2 n < m) (hl : ∀ a ∈ l, 2 ≤ a ∧ a ≤ b) (hbl : b ∈ l)
    (hProductSqBound : (l.map Nat.factorial).prod = n.descFactorial m) : False := by
  have hLogTwoLower := Real.log_two_gt_d9
  have hLogProdQPrime := Real.log_two_lt_d9
  have hLogFour : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hNonneg31 : B + 4 ≤ n := by nlinarith [Nat.zero_le (4 ^ 50)]
  have hmn : m ≤ n := by lia
  have hnNonneg : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by lia)
  set L := Real.log n with hLDef
  have hL : 100 * Real.log 2 ≤ L := by
    have h4 : ((4 : ℕ) : ℝ) ^ 50 ≤ (n : ℝ) := by exact_mod_cast (show 4 ^ 50 ≤ n by lia)
    have := Real.log_le_log (by positivity) h4
    rw [Real.log_pow] at this
    push_cast at this
    linarith
  set lam := L / Real.log 2 with hLamBound
  have hLamCoeffAux : Real.logb 2 n = lam := rfl
  rw [hLamCoeffAux] at hlog
  have hLamNonneg : 0 ≤ lam := div_nonneg (by linarith) (by linarith)
  have hLogUpper2 : lam ≤ 3 / 2 * L := by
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
  have hKUpper : K ≤ m + Nat.log 2 n := padic_val_two_desc_factorial_le hmn
  have hCastEq : (K : ℝ) ≤ m + lam := by
    have : (K : ℝ) ≤ m + Nat.log 2 n := by exact_mod_cast hKUpper
    linarith
  set c := max b (B + 4) with hc
  have hB3 : B ≤ c := by omega
  have hcFour : (4 : ℝ) ≤ c := by exact_mod_cast (show 4 ≤ c by omega)
  have hComparison5 : (c : ℝ) ≤ n := by exact_mod_cast (show c ≤ n by omega)
  set t := Real.log c - 9 / 10 with ht
  have hLogLe29 : 2 * Real.log 2 ≤ Real.log c := by
    rw [← hLogFour]; exact Real.log_le_log (by norm_num) hcFour
  have hPos12 : 0 ≤ t := by linarith
  have htBound4 : t ≤ L - 9 / 10 := by
    have := Real.log_le_log (by linarith) hComparison5
    linarith
  have hInd2 : Real.log (P : ℝ) ≤ K * t := by
    have := log_factorial_prod_le_two_val_mul t c (fun a ha => hB c hB3 a ha) l
      (fun a ha => le_trans (hl a ha).2 (le_max_left _ _))
    rwa [hProductSqBound] at this
  have hLow4 : m * (L - Real.log 2) ≤ Real.log (P : ℝ) := by
    have h1 : ((n + 1 - m) ^ m : ℕ) ≤ P := Nat.pow_sub_le_descFactorial n m
    have hFirst : ((n + 1 - m : ℕ) : ℝ) ^ m ≤ (P : ℝ) := by exact_mod_cast h1
    have h2 : (n : ℝ) / 2 ≤ ((n + 1 - m : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by lia)]; push_cast
      have : (2 * m : ℝ) < n := by exact_mod_cast hTwoM
      linarith
    have h3 : ((n : ℝ) / 2) ^ m ≤ (P : ℝ) := le_trans (pow_le_pow_left₀ (by positivity) h2 m) hFirst
    have := Real.log_le_log (by positivity) h3
    rwa [Real.log_pow, Real.log_div hnNonneg.ne' (by norm_num)] at this
  have hE : m * (L - Real.log 2) ≤ (m + lam) * t :=
    le_trans hLow4 (le_trans hInd2 (mul_le_mul_of_nonneg_right hCastEq hPos12))
  have hF : (m + lam) * t ≤ (m + lam) * (L - 9 / 10) := mul_le_mul_of_nonneg_left htBound4 (by linarith)
  have hMulBound10 : (m : ℝ) ≤ 5 * lam * L := by
    have h1 : m * (9 / 10 - Real.log 2) ≤ lam * (L - 9 / 10) := by nlinarith
    have h2 : lam * (L - 9 / 10) ≤ lam * L := by nlinarith
    nlinarith
  have hG : L - Real.log 2 ≤ 11 / 10 * t := by
    have h1 : (m + lam) * t ≤ (11 / 10 * m) * t := mul_le_mul_of_nonneg_right (by linarith) hPos12
    have h2 : (m : ℝ) * (L - Real.log 2) ≤ m * (11 / 10 * t) := by nlinarith
    exact le_of_mul_le_mul_left h2 hm0
  rcases lt_or_ge b (B + 4) with hbBound | hbBound
  ·
    have hBounded2_2 : c = B + 4 := by omega
    have hnB : ((2 * (B + 4) ^ 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast (show 2 * (B + 4) ^ 2 ≤ n by lia)
    have := Real.log_le_log (by positivity) hnB
    push_cast at this
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at this
    rw [hBounded2_2] at hLogLe29 ht
    push_cast at this hLogLe29 ht
    linarith
  ·
    have hcb : c = b := by omega
    rw [hcb] at ht hLogLe29
    have hbCastPos : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
    have hdvd : b.factorial ∣ P := by
      rw [← hProductSqBound]; exact List.dvd_prod (List.mem_map.2 ⟨b, hbl, rfl⟩)
    have hvb : padicValNat 2 b.factorial ≤ K :=
      (padicValNat_dvd_iff_le hP0).1 (((padicValNat_dvd_iff_le (Nat.factorial_ne_zero b)).2 le_rfl).trans hdvd)
    have hlb : Nat.log 2 b ≤ Nat.log 2 n := Nat.log_mono_right (by lia)
    have hbAux : b ≤ m + 2 * Nat.log 2 n + 1 := by
      have := le_padic_val_two_factorial_add_log b
      lia
    have hbAux2 : (b : ℝ) ≤ m + 2 * Nat.log 2 n + 1 := by exact_mod_cast hbAux
    have hLBound2 : 1 ≤ L := by linarith
    have hlLeL : lam * L ≤ 3 / 2 * L * L := mul_le_mul_of_nonneg_right hLogUpper2 (by linarith)
    have hLogQLe : (m : ℝ) ≤ 5 * (lam * L) := by linarith
    have hPairNondeg : L ≤ L * L := le_mul_of_one_le_right (by linarith) hLBound2
    have hb12 : (b : ℝ) ≤ 12 * L ^ 2 := by rw [sq]; linarith
    obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt L := ⟨_, rfl⟩
    have hs0 : 0 ≤ s := hs ▸ Real.sqrt_nonneg L
    have hsL : s ^ 2 = L := hs ▸ Real.sq_sqrt (by linarith)
    have hEightLe4 : 8 ≤ s := by
      by_contra hlt
      have hAuxBound : s * s < 8 * 8 := mul_self_lt_mul_self hs0 (lt_of_not_ge hlt)
      rw [sq] at hsL
      linarith
    have hLogLe2 : Real.log b ≤ Real.log 12 + 4 * Real.log s := by
      have h1 : (b : ℝ) ≤ 12 * s ^ 4 := by
        have : s ^ 4 = L ^ 2 := by rw [← hsL]; ring
        rw [this]; exact hb12
      have := Real.log_le_log hbCastPos h1
      rwa [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at this
    have h12 : Real.log 12 ≤ 11 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 12 by norm_num); linarith
    have hls : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos (by linarith)
    have hss : 8 * s ≤ s * s := mul_le_mul_of_nonneg_right hEightLe4 hs0
    have hSqEq2 : s * s = L := by rw [← hsL, sq]
    linarith

theorem long_desc_factorial_prod_impossible (n m b : ℕ) (l : List ℕ) (hn : factorialProductThreshold ≤ n) (hTwoM : 2 * m < n)
    (hSizeEq2 : b + m ≤ n) (hlog : 10 * Real.logb 2 n < m) (hl : ∀ a ∈ l, 2 ≤ a ∧ a ≤ b) (hbl : b ∈ l)
    (hProductSqBound : (l.map Nat.factorial).prod = n.descFactorial m) : False := by
  exact desc_factorial_contra_of_log_bound (2 ^ 11000) (fun _ hc _ ha => log_factorial_le_two_adic hc ha) n m b l hn hTwoM hSizeEq2 hlog
    hl hbl hProductSqBound

end ArithmeticResults
