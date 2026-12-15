/- Reading edition
P.M82597 · Squares of large primes among the values f(m + i l), under a radical bound

Let f and l = 2H + 3 be as in P.M37807, let d = deg f, and let P ≥ 1 be real. Let m be any
integer, possibly zero or negative, and let J be a natural number. Suppose that none of the
values f(m), f(m + l), …, f(m + (J − 1) l) is zero. If exactly j of them are divisible by p²
for some prime p > P, where p may depend on the value, then

  P^j ≤ C (|m| + 1)².

Here j may be zero. The constant C depends on d, H, J and the function K below, but not on m or
P. The exponent 2 does not depend on J. This is what makes the bound useful for large J.

The hypothesis is a lower bound for radicals:

  |m|^(deg g − 1 − 1/(n + 1)) ≤ K(deg g, T, n) · rad(|g(m)|)

for every integer polynomial g that is separable over ℚ and has all coefficients at most T in
absolute value, for every natural number n, and for all integers m ≠ 0 with g(m) ≠ 0. The
radical is that of the positive integer |g(m)|, since g(m) may be negative. The bound is used
once (line 184), with n = 0, for the product g of the J translates. The degree of g is D = J d.

Upper bound for the radical. For i < J put N = |f(m + i l)|, a positive integer. The product of
these J numbers is |g(m)|. If p² ∣ N for a prime p, then p · rad(N) ∣ N (lines 15–28). Hence
N / rad(N) is greater than P for each of the j values with a prime p > P, and it is at least 1
for every value. Since the radical of a product of positive integers is at most the product of
the radicals, P^j · rad(|g(m)|) ≤ |g(m)| (lines 39–91 and 143–157).

Size of g(m). If T bounds the sum of the absolute values of the coefficients of g, then
|g(m)| ≤ T (|m| + 1)^D (lines 93–104 and 164). The explicit T comes from P.M96415.

For m ≠ 0 the two bounds combine (lines 178–216) to

  P^j rad(|g(m)|) ≤ T 2^D |m|^D = T 2^D |m|² |m|^(D − 2) ≤ T 2^D |m|² K(D, T, 0) rad(|g(m)|).

The exponent D − 2, which may be negative, is D − 1 − 1/(n + 1) with n = 0. So the degree
cancels and |m|² remains. For m = 0 the radical bound says nothing, but |g(0)| ≤ T already
gives P^j ≤ T (lines 167–177). This accounts for the summand T in C = T 2^D K(D, T, 0) + T.
-/

module
public import P.Consequences.P.ParametricPowerFreeCountingStatements

@[expose] public section

noncomputable section

namespace ArithmeticResults.PolynomialSieveBounds

open Polynomial Finset StatementData

private theorem naturalRadical_pos (n : ℕ) : 0 < abcRadical n :=
  prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

private theorem prime_mul_radical_dvd_of_sq_dvd {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (h : p ^ 2 ∣ n) :
    p * abcRadical n ∣ n := by
  have hmem : p ∈ n.primeFactors :=
    Nat.mem_primeFactors.2 ⟨hp, (dvd_pow_self p two_ne_zero).trans h, hn⟩
  unfold abcRadical
  rw [← mul_prod_erase _ _ hmem, ← mul_assoc, ← pow_two]
  apply Nat.Coprime.mul_dvd_of_dvd_of_dvd
  · apply Nat.Coprime.pow_left
    apply Nat.Coprime.prod_right
    intro q hq
    have hq' := mem_erase.1 hq
    exact (Nat.coprime_primes hp (Nat.prime_of_mem_primeFactors hq'.2)).2 (Ne.symm hq'.1)
  · exact h
  · exact (prod_dvd_prod_of_subset _ _ _ (erase_subset _ _)).trans (Nat.prod_primeFactors_dvd n)

private theorem natural_radical_mul_le7 {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    abcRadical (a * b) ≤ abcRadical a * abcRadical b := by
  have hpos := Nat.mul_pos (naturalRadical_pos a) (naturalRadical_pos b)
  unfold abcRadical at hpos ⊢
  rw [Nat.primeFactors_mul ha hb]
  apply Nat.le_of_dvd hpos
  rw [← prod_union_inter]
  exact dvd_mul_right _ _

private theorem naturalRadical_prod_le (N : ℕ → ℕ) (J : ℕ) (h : ∀ i < J, N i ≠ 0) :
    abcRadical (∏ i ∈ range J, N i) ≤ ∏ i ∈ range J, abcRadical (N i) := by
  induction J with
  | zero => simp [abcRadical]
  | succ J ih =>
    rw [prod_range_succ, prod_range_succ]
    have h1 : ∏ i ∈ range J, N i ≠ 0 :=
      prod_ne_zero_iff.2 fun i hi => h i (by rw [mem_range] at hi; omega)
    calc _ ≤ abcRadical (∏ i ∈ range J, N i) * abcRadical (N J) := natural_radical_mul_le7 h1 (h J (by omega))
      _ ≤ _ := Nat.mul_le_mul_right _ (ih fun i hi => h i (by omega))

open scoped Classical in
private theorem pow_large_square_count_mul_radical_le (N : ℕ → ℕ) (J : ℕ) (hN : ∀ i < J, N i ≠ 0) (P : ℝ)
    (hP : 1 ≤ P) :
    P ^ #{i ∈ range J | ∃ p : ℕ, p.Prime ∧ P < p ∧ p ^ 2 ∣ N i} *
        (abcRadical (∏ i ∈ range J, N i) : ℝ) ≤ ∏ i ∈ range J, (N i : ℝ) := by
  set B := {i ∈ range J | ∃ p : ℕ, p.Prime ∧ P < p ∧ p ^ 2 ∣ N i}
  have hOneLeRatio : ∀ i ∈ range J, 1 ≤ (N i : ℝ) / abcRadical (N i) := by
    intro i hi
    have hpos := naturalRadical_pos (N i)
    rw [le_div_iff₀ (by exact_mod_cast hpos), one_mul]
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (hN i (mem_range.1 hi)))
      (Nat.prod_primeFactors_dvd _)
  have hPLeRatio : ∀ i ∈ B, P ≤ (N i : ℝ) / abcRadical (N i) := by
    intro i hi
    obtain ⟨hi, p, hp, hPp, hdvd⟩ := mem_filter.1 hi
    have hNi := hN i (mem_range.1 hi)
    have hpos := naturalRadical_pos (N i)
    rw [le_div_iff₀ (by exact_mod_cast hpos)]
    have hle : p * abcRadical (N i) ≤ N i :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hNi) (prime_mul_radical_dvd_of_sq_dvd hNi hp hdvd)
    calc P * abcRadical (N i) ≤ p * abcRadical (N i) :=
          mul_le_mul_of_nonneg_right hPp.le (Nat.cast_nonneg _)
      _ ≤ N i := by exact_mod_cast hle
  have hsplit := prod_filter_mul_prod_filter_not (range J)
    (fun i => ∃ p : ℕ, p.Prime ∧ P < p ∧ p ^ 2 ∣ N i) (fun i => (N i : ℝ) / abcRadical (N i))
  have hOneLeProd : 1 ≤ ∏ i ∈ range J with ¬ ∃ p : ℕ, p.Prime ∧ P < p ∧ p ^ 2 ∣ N i,
      (N i : ℝ) / abcRadical (N i) :=
    one_le_prod₀ fun i hi => hOneLeRatio i (mem_filter.1 hi).1
  have h1 : P ^ #B ≤ ∏ i ∈ range J, (N i : ℝ) / abcRadical (N i) := by
    rw [← hsplit]
    calc P ^ #B = ∏ i ∈ B, P := (prod_const P).symm
      _ ≤ ∏ i ∈ B, (N i : ℝ) / abcRadical (N i) := prod_le_prod₀ (fun _ _ => by linarith) hPLeRatio
      _ ≤ _ := le_mul_of_one_le_right
          (prod_nonneg fun i hi => le_trans zero_le_one (hOneLeRatio i (mem_filter.1 hi).1)) hOneLeProd
  have hR : (0 : ℝ) < ∏ i ∈ range J, (abcRadical (N i) : ℝ) :=
    prod_pos fun i _ => by exact_mod_cast naturalRadical_pos _
  have h2 : (∏ i ∈ range J, (N i : ℝ) / abcRadical (N i)) * (abcRadical (∏ i ∈ range J, N i) : ℝ) ≤
      ∏ i ∈ range J, (N i : ℝ) := by
    rw [prod_div_distrib, div_mul_eq_mul_div, div_le_iff₀ hR]
    apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun i _ => Nat.cast_nonneg _)
    exact_mod_cast naturalRadical_prod_le N J hN
  exact (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)).trans h2

private theorem abs_eval_le_sum_abs_coeff_mul_pow6 (g : ℤ[X]) (x : ℤ) :
    |((g.eval x : ℤ) : ℝ)| ≤
      (∑ i ∈ range (g.natDegree + 1), |(g.coeff i : ℝ)|) * (|(x : ℝ)| + 1) ^ g.natDegree := by
  rw [eval_eq_sum_range, sum_mul]
  push_cast
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  rw [abs_mul, abs_pow]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have h0 := abs_nonneg (x : ℝ)
  calc |(x : ℝ)| ^ i ≤ (|(x : ℝ)| + 1) ^ i := pow_le_pow_left₀ h0 (by linarith) i
    _ ≤ (|(x : ℝ)| + 1) ^ g.natDegree :=
      pow_le_pow_right₀ (by linarith) (by rw [mem_range] at hi; omega)

private theorem abs_coeff_le_of_coeff_sum_le (g : ℤ[X]) (S : ℕ)
    (hS : ∑ i ∈ range (g.natDegree + 1), |(g.coeff i : ℝ)| ≤ S) (i : ℕ) :
    |g.coeff i| ≤ (S : ℤ) := by
  by_cases hi : i ≤ g.natDegree
  · have h1 : |(g.coeff i : ℝ)| ≤ ∑ i ∈ range (g.natDegree + 1), |(g.coeff i : ℝ)| :=
      single_le_sum (f := fun i => |(g.coeff i : ℝ)|) (fun _ _ => abs_nonneg _)
        (mem_range.2 (Nat.lt_succ_of_le hi))
    have h2 : ((|g.coeff i| : ℤ) : ℝ) ≤ ((S : ℤ) : ℝ) := by
      push_cast; exact h1.trans hS
    exact_mod_cast h2
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), abs_zero]
    exact Int.natCast_nonneg S

theorem shift_square_bound_of_product_bounds : ShiftedSquareBoundFromProductBounds := by
  intro hbounds separable_map_rat K hKSpec f hf H hH J m P hP hnz
  classical
  have hfNe : f ≠ 0 := by
    rintro rfl
    exact hf.ne_zero (Polynomial.map_zero _)
  set l := translationStep H with hlEq2
  set g : ℤ[X] := translatedPolynomialProduct f J l with hgDef2
  have hg : (g.map (Int.castRingHom ℚ)).Separable := separable_map_rat f H J hf hH
  obtain ⟨hDegreeEq, hsum⟩ := hbounds f H J l hfNe hH
  set coeffSumBound : ℕ := translatedProductHeight f.natDegree H J l with hParamEq8
  set D := g.natDegree with hDDef2
  set S := ∑ i ∈ range (D + 1), |(g.coeff i : ℝ)| with hSDef
  have hSLe : S ≤ coeffSumBound := by
    have e : g.natDegree = J * f.natDegree := hDegreeEq
    change ∑ i ∈ range (g.natDegree + 1), |(g.coeff i : ℝ)| ≤ coeffSumBound
    rw [e]
    exact hsum
  have hcoeff : ∀ i, |g.coeff i| ≤ (coeffSumBound : ℤ) := abs_coeff_le_of_coeff_sum_le g coeffSumBound hSLe
  set c : ℕ := K (J * f.natDegree) coeffSumBound 0 with hcDef
  have hconst :
      (translatedProductRadicalConstant K f.natDegree H J : ℝ) = coeffSumBound * 2 ^ (J * f.natDegree) * c + coeffSumBound := by
    simp only [translatedProductRadicalConstant, hcDef, hParamEq8, hlEq2]; push_cast; ring
  rw [hconst, ← hDegreeEq]
  set N : ℕ → ℕ := fun i => (f.eval (m + ((i * l : ℕ) : ℤ))).natAbs with hNDef5
  have hN : ∀ i < J, N i ≠ 0 := fun i hi => Int.natAbs_ne_zero.2 (hnz i hi)
  have hgm : g.eval m = ∏ i ∈ range J, f.eval (m + ((i * l : ℕ) : ℤ)) := by
    simp [g, translatedPolynomialProduct, eval_prod, eval_comp]
  have hEvalAbs : (g.eval m).natAbs = ∏ i ∈ range J, N i := by
    rw [hgm]; exact map_prod Int.natAbsHom _ _
  have hEvalAbsReal : |((g.eval m : ℤ) : ℝ)| = ∏ i ∈ range J, (N i : ℝ) := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs, hEvalAbs]; push_cast; rfl
  have hPrimeSet : {i ∈ range J | ∃ p : ℕ, p.Prime ∧ P < p ∧
      (p : ℤ) ^ 2 ∣ f.eval (m + (i * l : ℕ))} =
      {i ∈ range J | ∃ p : ℕ, p.Prime ∧ P < p ∧ p ^ 2 ∣ N i} := by
    apply filter_congr
    intro i _
    simp only [N, ← Int.natCast_dvd, Nat.cast_pow]
  have hProdBound := pow_large_square_count_mul_radical_le N J hN P hP
  rw [← hEvalAbsReal, ← hEvalAbs] at hProdBound
  rw [hPrimeSet]
  set j := #{i ∈ range J | ∃ p : ℕ, p.Prime ∧ P < p ∧ p ^ 2 ∣ N i}
  set R := (abcRadical (g.eval m).natAbs : ℝ) with hRDef2
  have hR1 : 1 ≤ R := Nat.one_le_cast.2 (naturalRadical_pos _)
  have hPowNonneg : 0 ≤ P ^ j := pow_nonneg (by linarith) _
  have hEvalBound : |((g.eval m : ℤ) : ℝ)| ≤ S * (|(m : ℝ)| + 1) ^ D := abs_eval_le_sum_abs_coeff_mul_pow6 g m
  have hS0 : (0 : ℝ) ≤ coeffSumBound := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  by_cases hm : m = 0
  · subst hm
    have h0 : P ^ j ≤ coeffSumBound :=
      calc P ^ j ≤ P ^ j * R := le_mul_of_one_le_right hPowNonneg hR1
        _ ≤ |((g.eval 0 : ℤ) : ℝ)| := hProdBound
        _ ≤ S * (|((0 : ℤ) : ℝ)| + 1) ^ D := hEvalBound
        _ = S := by simp
        _ ≤ coeffSumBound := hSLe
    have h1 : (0 : ℝ) ≤ coeffSumBound * 2 ^ D * c := by positivity
    simp only [Int.cast_zero, abs_zero, zero_add, one_pow, mul_one]
    linarith
  · set t := |(m : ℝ)| with htDef
    have ht : 1 ≤ t := by
      rw [htDef, ← Int.cast_abs]; exact_mod_cast Int.one_le_abs hm
    have hgne : g.eval m ≠ 0 := by
      rw [hgm]; exact prod_ne_zero_iff.2 fun i hi => hnz i (mem_range.1 hi)
    have hc' : t ^ ((D : ℝ) - 1 - 1 / ((0 : ℕ) + 1 : ℝ)) ≤ (c : ℝ) * R := by
      have := hKSpec g hg coeffSumBound 0 hcoeff m hm hgne
      have e : g.natDegree = J * f.natDegree := hDegreeEq
      rw [e] at this
      rw [hDegreeEq]
      exact this
    set u := t ^ ((D : ℝ) - 1 - 1) with huDef
    have hu' : t ^ ((D : ℝ) - 1 - 1 / ((0 : ℕ) + 1 : ℝ)) = u := by
      rw [huDef]; norm_num
    rw [hu'] at hc'
    have hu : 0 < u := Real.rpow_pos_of_pos (by linarith) _
    have htPowEq : t ^ D = u * t ^ 2 := by
      rw [huDef, ← Real.rpow_natCast, ← Real.rpow_natCast t 2, ← Real.rpow_add (by linarith)]
      congr 1; ring
    have h2t : (t + 1) ^ D ≤ 2 ^ D * t ^ D := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by linarith) D
    have hA : 0 ≤ (coeffSumBound : ℝ) * 2 ^ D * t ^ 2 := by positivity
    have main : P ^ j * R ≤ coeffSumBound * 2 ^ D * c * t ^ 2 * R :=
      calc P ^ j * R ≤ |((g.eval m : ℤ) : ℝ)| := hProdBound
        _ ≤ S * (t + 1) ^ D := hEvalBound
        _ ≤ coeffSumBound * (t + 1) ^ D := mul_le_mul_of_nonneg_right hSLe (by positivity)
        _ ≤ coeffSumBound * (2 ^ D * t ^ D) := mul_le_mul_of_nonneg_left h2t hS0
        _ = coeffSumBound * 2 ^ D * t ^ 2 * u := by rw [htPowEq]; ring
        _ ≤ coeffSumBound * 2 ^ D * t ^ 2 * (c * R) := mul_le_mul_of_nonneg_left hc' hA
        _ = coeffSumBound * 2 ^ D * c * t ^ 2 * R := by ring
    have hPowLe : P ^ j ≤ coeffSumBound * 2 ^ D * c * t ^ 2 :=
      le_of_mul_le_mul_right main (by linarith)
    have htSq : t ^ 2 ≤ (t + 1) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have hB : (0 : ℝ) ≤ coeffSumBound * 2 ^ D * c := by positivity
    calc P ^ j ≤ coeffSumBound * 2 ^ D * c * t ^ 2 := hPowLe
      _ ≤ coeffSumBound * 2 ^ D * c * (t + 1) ^ 2 := mul_le_mul_of_nonneg_left htSq hB
      _ ≤ (coeffSumBound * 2 ^ D * c + coeffSumBound) * (t + 1) ^ 2 := by nlinarith

end ArithmeticResults.PolynomialSieveBounds
