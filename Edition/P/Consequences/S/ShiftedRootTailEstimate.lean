/- Reading edition
P.M50122 · Values divisible by the square of a prime above a cutoff, under a radical bound

Let f be an integer polynomial that is separable over ℚ, of degree d, with all coefficients at
most H in absolute value. Assume the radical bound of P.M82597 with a function K. For natural
numbers a and b, which may be zero, let

  z = B(d, H) + 18 (d + 1)(b + 1),

where B(d, H) is the bound for the nonzero integer D in u f + v f' = D from P.M17062. Let N be
at least an explicit threshold, which depends on d, H, a, b and K. If L ≤ N ≤ L^(a + 1), then
at most L / (3(b + 1)) integers m with N < m ≤ N + L have p² ∣ f(m) for some prime p > z. The
cutoff z does not depend on N or L.

Primes with p z ≤ L (lines 122 and 141–148). Since p > z ≥ |D|, such a prime does not divide D.
P.M18087 gives at most 3 d L / z integers m, and z ≥ 18 (d + 1)(b + 1) makes this at most
L / (6(b + 1)).

Primes with p > P = L / z (lines 124 and 149–179). Let S be the set of m in the
interval with p² ∣ f(m) for such a prime, and put

  j = 4(a + 1),   J = 12 (j + 1)(b + 1),   l = 2H + 3.

  Let N − J l < m ≤ N + L, and suppose that more than j of the numbers m + i l with i < J lie
  in S. If no f(m + i l) with i < J were zero, P.M82597 would give

    (L/z)^(4a + 5) ≤ C (|m| + 1)² ≤ 9 C N².

  Here C is the constant of P.M82597 for this J. The last step uses L ≤ N and J l ≤ N, where
  the second inequality is part of the threshold.
  But L^(4a + 5) ≥ L^(4(a + 1)) ≥ N⁴, so N⁴ ≤ 9 C z^(4a + 5) N². This contradicts
  N > 9 C z^(4a + 5), which follows from the threshold (lines 48–79, 91–93 and 157–172). The
  exponent 4a + 5 is j + 1. With j = 4(a + 1) the power of L is at least N⁴, against the N² that
  comes from P.M82597.

  So some f(m + i l) is zero. As f is nonzero and has at most d integer roots, this leaves at
  most d J values of m (lines 13–29 and 150–153).

  P.M90788 now gives J |S| ≤ j (L + J l) + J · d J. With J = 12 (j + 1)(b + 1) the term j L
  costs less than L / (12(b + 1)) after division by J. By the threshold, j l + d J is at most
  L / (12(b + 1)) as well. Hence |S| ≤ L / (6(b + 1)) (lines 31–46).

The two parts add up to L / (3(b + 1)) (lines 180–183). P.M15945 uses this as one of three
errors.
-/

module

public import P.Consequences.P.ParametricPowerFreeCountingStatements

@[expose] public section

noncomputable section

namespace ArithmeticResults.PolynomialSieveBounds

open Polynomial Finset

private theorem card_shifted_root_hits_le (f : ℤ[X]) (hf : f ≠ 0) (s : Finset ℤ) (l J : ℕ)
    [DecidablePred fun m : ℤ => ∃ i < J, f.eval (m + ((i * l : ℕ) : ℤ)) = 0] :
    #{m ∈ s | ∃ i < J, f.eval (m + ((i * l : ℕ) : ℤ)) = 0} ≤ f.natDegree * J := by
  classical
  calc _ ≤ #((f.roots.toFinset ×ˢ range J).image
          (fun x : ℤ × ℕ => x.1 - ((x.2 * l : ℕ) : ℤ))) := by
        apply card_le_card
        intro m hm
        obtain ⟨-, i, hi, h0⟩ := mem_filter.mp hm
        rw [mem_image]
        refine ⟨(m + ((i * l : ℕ) : ℤ), i), ?_, by simp⟩
        rw [mem_product, Multiset.mem_toFinset, mem_roots hf, mem_range]
        exact ⟨by simpa using h0, hi⟩
    _ ≤ #(f.roots.toFinset ×ˢ range J) := card_image_le
    _ = #f.roots.toFinset * J := by rw [card_product, card_range]
    _ ≤ f.natDegree * J :=
        Nat.mul_le_mul_right _ ((Multiset.toFinset_card_le _).trans (card_roots' f))

private theorem six_mul_card_le_of_window_bound {s L J j l d b : ℕ}
    (hIndexJ : J = 12 * (j + 1) * (b + 1)) (hL : 12 * (b + 1) * (j * l + d * J) ≤ L)
    (hs : J * s ≤ j * (L + J * l) + J * (d * J)) : 6 * (b + 1) * s ≤ L := by
  have hJPos : 0 < J := by rw [hIndexJ]; positivity
  have h2 : J * (12 * (b + 1) * s) ≤ J * (2 * L) := by
    calc J * (12 * (b + 1) * s) = 12 * (b + 1) * (J * s) := by ring
      _ ≤ 12 * (b + 1) * (j * (L + J * l) + J * (d * J)) := Nat.mul_le_mul_left _ hs
      _ = 12 * (b + 1) * j * L + J * (12 * (b + 1) * (j * l + d * J)) := by ring
      _ ≤ 12 * (b + 1) * j * L + J * L := Nat.add_le_add_left (Nat.mul_le_mul_left _ hL) _
      _ ≤ J * (2 * L) := by
          have : 12 * (b + 1) * j * L ≤ J * L := by
            rw [hIndexJ]
            exact Nat.mul_le_mul_right _ (by nlinarith)
          linarith
  have h3 := Nat.le_of_mul_le_mul_left h2 hJPos
  linarith

private theorem sq_abs_add_one_le_nine_sq {m : ℤ} {N L leftWidth : ℕ} (hJLeN : leftWidth ≤ N) (hLLeN : L ≤ N)
    (hN : 1 ≤ N) (hm1 : (N : ℤ) - (leftWidth : ℤ) < m) (hmUpper3 : m ≤ (N : ℤ) + L) :
    (|(m : ℝ)| + 1) ^ 2 ≤ 9 * (N : ℝ) ^ 2 := by
  have hJLeNInt : (leftWidth : ℤ) ≤ N := by exact_mod_cast hJLeN
  have hLLeN2 : (L : ℤ) ≤ N := by exact_mod_cast hLLeN
  have hm0 : (0 : ℝ) ≤ m := by exact_mod_cast (by omega : (0 : ℤ) ≤ m)
  have hm : (m : ℝ) ≤ 2 * N := by exact_mod_cast (by omega : m ≤ 2 * (N : ℤ))
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rw [abs_of_nonneg hm0]
  nlinarith

private theorem false_of_power_ratio_bound {L N z C a : ℕ} (hz : 0 < z) (hL : 1 ≤ L)
    (hNLeLPow : N ≤ L ^ (a + 1)) (hThresholdLtN : 9 * C * z ^ (4 * a + 5) < N)
    (h : ((L : ℝ) / z) ^ (4 * a + 5) ≤ C * (9 * (N : ℝ) ^ 2)) : False := by
  have hzr : (0 : ℝ) < z := by exact_mod_cast hz
  have h1 : (L : ℝ) ^ (4 * a + 5) ≤ C * (9 * (N : ℝ) ^ 2) * (z : ℝ) ^ (4 * a + 5) := by
    have := mul_le_mul_of_nonneg_right h (pow_nonneg hzr.le (4 * a + 5))
    rwa [← mul_pow, div_mul_cancel₀ _ hzr.ne'] at this
  have h2 : L ^ (4 * a + 5) ≤ C * (9 * N ^ 2) * z ^ (4 * a + 5) := by exact_mod_cast h1
  have h3 : N ^ 4 ≤ L ^ (4 * a + 5) :=
    calc N ^ 4 ≤ (L ^ (a + 1)) ^ 4 := Nat.pow_le_pow_left hNLeLPow 4
      _ = L ^ (4 * a + 4) := by rw [← pow_mul]; ring_nf
      _ ≤ L ^ (4 * a + 5) := Nat.pow_le_pow_right hL (by omega)
  have hN1 : 1 ≤ N := by omega
  have h4 : 9 * C * z ^ (4 * a + 5) * N ^ 2 < N * N ^ 2 :=
    Nat.mul_lt_mul_of_pos_right hThresholdLtN (by positivity)
  have h5 : N * N ^ 2 ≤ N ^ 4 := by
    calc N * N ^ 2 = N ^ 3 := by ring
      _ ≤ N ^ 4 := Nat.pow_le_pow_right hN1 (by omega)
  have hRearrange : C * (9 * N ^ 2) * z ^ (4 * a + 5) = 9 * C * z ^ (4 * a + 5) * N ^ 2 := by ring
  omega

open scoped Classical in
theorem tail_count_bound : LargeSquareBoundFromShiftEstimates := by
  intro hBezoutAux hMid hDoubleCount hPrimeBound K hK f hf H hH a b N L hN hNLeLPow hLLeN
  obtain ⟨u, v, D, hD, hBezoutEq, huv⟩ := hBezoutAux f hf H hH
  have hfNe : f ≠ 0 := by
    rintro rfl
    exact not_separable_zero (by simpa using hf)
  have hT : univariateIntervalScale f.natDegree H a b ^ (a + 1) ≤ N :=
    le_trans (by unfold univariateSquareTailThreshold; omega) hN
  have hTransLe : translationCount a b * translationStep H ≤ N :=
    le_trans (by unfold univariateSquareTailThreshold; omega) hN
  have hThresholdLtN : 9 * translatedProductRadicalConstant K f.natDegree H (translationCount a b) *
      univariatePrimeCutoff f.natDegree H b ^ (4 * a + 5) < N :=
    lt_of_lt_of_le (by unfold univariateSquareTailThreshold; omega) hN
  have hTLe : univariateIntervalScale f.natDegree H a b ≤ L :=
    (Nat.pow_le_pow_iff_left (by omega)).mp (hT.trans hNLeLPow)
  have hCutoffLe : univariatePrimeCutoff f.natDegree H b ≤ L := le_trans (by unfold univariateIntervalScale; omega) hTLe
  have hWindowLe : 12 * (b + 1) * (shiftMultiplicityBound a * translationStep H +
      f.natDegree * translationCount a b) ≤ L := le_trans (by unfold univariateIntervalScale; omega) hTLe
  have hCutoffLower : 18 * (f.natDegree + 1) * (b + 1) ≤ univariatePrimeCutoff f.natDegree H b := by
    unfold univariatePrimeCutoff; omega
  have hDLeCutoff : D.natAbs ≤ univariatePrimeCutoff f.natDegree H b := by
    have h1 : ((D.natAbs : ℕ) : ℤ) ≤ univariateBezoutBound f.natDegree H := by
      rw [Int.natCast_natAbs]; exact hBezoutEq
    have h2 : D.natAbs ≤ univariateBezoutBound f.natDegree H := by exact_mod_cast h1
    unfold univariatePrimeCutoff; omega
  have hj1 : shiftMultiplicityBound a + 1 = 4 * a + 5 := by unfold shiftMultiplicityBound; ring
  set d := f.natDegree with hd
  set z := univariatePrimeCutoff d H b with hz
  set l := translationStep H with hl
  set j := shiftMultiplicityBound a with hj
  set J := translationCount a b with hIndexJ
  set C := translatedProductRadicalConstant K d H J with hC
  have hLPos : 0 < l := by rw [hl]; unfold translationStep; omega
  have hJEq : J = 12 * (j + 1) * (b + 1) := by rw [hIndexJ, hj]; rfl
  have hOneLeZ : 1 ≤ z := le_trans (Nat.succ_le_of_lt (by positivity)) hCutoffLower
  have hN1 : 1 ≤ N := by omega
  have hzpos : (0 : ℝ) < z := by exact_mod_cast hOneLeZ
  set P : ℝ := (L : ℝ) / z with hP
  have hP1 : 1 ≤ P := by
    rw [hP, le_div_iff₀ hzpos, one_mul]
    exact_mod_cast hCutoffLe
  set mediumPrimeValues := {m ∈ Ioc (N : ℤ) (N + L) | ∃ p : ℕ, p.Prime ∧ z < p ∧ p * z ≤ L ∧
      ¬ (p : ℤ) ∣ D ∧ (p : ℤ) ^ 2 ∣ f.eval m} with hB1
  set S := {m ∈ Ioc (N : ℤ) (N + L) | ∃ p : ℕ, p.Prime ∧ P < p ∧ (p : ℤ) ^ 2 ∣ f.eval m}
    with hS
  have hsplit : #{m ∈ Ioc (N : ℤ) (N + L) | ∃ p : ℕ, p.Prime ∧ z < p ∧
      (p : ℤ) ^ 2 ∣ f.eval m} ≤ #mediumPrimeValues + #S := by
    refine (card_le_card ?_).trans (card_union_le _ _)
    intro m hm
    obtain ⟨hm, p, hp, hZLtP, hdvd⟩ := mem_filter.mp hm
    rw [mem_union]
    by_cases hpz : p * z ≤ L
    · left
      refine mem_filter.mpr ⟨hm, p, hp, hZLtP, hpz, fun hD' => ?_, hdvd⟩
      have h := Nat.le_of_dvd (Int.natAbs_pos.mpr hD) (Int.natCast_dvd.mp hD')
      omega
    · right
      refine mem_filter.mpr ⟨hm, p, hp, ?_, hdvd⟩
      rw [hP, div_lt_iff₀ hzpos]
      exact_mod_cast not_le.mp hpz
  have hMediumCardLe : (#mediumPrimeValues : ℝ) ≤ L / (6 * ((b : ℝ) + 1)) := by
    refine (hMid f u v D huv N L z hOneLeZ).trans ?_
    rw [div_le_div_iff₀ hzpos (by positivity)]
    have hZLower : (18 * ((d : ℝ) + 1) * ((b : ℝ) + 1)) ≤ z := by exact_mod_cast hCutoffLower
    have hLNonneg : (0 : ℝ) ≤ L := by positivity
    have hBNonneg : (0 : ℝ) ≤ b := by positivity
    have hDNonneg : (0 : ℝ) ≤ d := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hZLower hLNonneg, mul_nonneg hBNonneg hLNonneg]
  have hE := hDoubleCount S N L l J j hLPos (filter_subset _ _)
  have hCountBound : #{m ∈ Ioc ((N : ℤ) - ((J * l : ℕ) : ℤ)) ((N : ℤ) + (L : ℤ)) |
      j < #{i ∈ range J | m + ((i * l : ℕ) : ℤ) ∈ S}} ≤ d * J := by
    refine le_trans (card_le_card fun m hm => ?_) (card_shifted_root_hits_le f hfNe
      (Ioc ((N : ℤ) - ((J * l : ℕ) : ℤ)) ((N : ℤ) + (L : ℤ))) l J)
    obtain ⟨hMemIoc, hMemProp⟩ := mem_filter.mp hm
    refine mem_filter.mpr ⟨hMemIoc, ?_⟩
    by_contra hZeroTerm
    push Not at hZeroTerm
    obtain ⟨hm1, hmUpper3⟩ := mem_Ioc.mp hMemIoc
    have hk := hPrimeBound K hK f hf H hH J m P hP1 hZeroTerm
    have hsub : #{i ∈ range J | m + ((i * l : ℕ) : ℤ) ∈ S} ≤
        #{i ∈ range J | ∃ p : ℕ, p.Prime ∧ P < p ∧
          (p : ℤ) ^ 2 ∣ f.eval (m + ((i * l : ℕ) : ℤ))} := by
      refine card_le_card fun i hi => ?_
      obtain ⟨hi, hiS⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hi, (mem_filter.mp hiS).2⟩
    have hPowLeCard : P ^ (4 * a + 5) ≤ P ^ #{i ∈ range J | ∃ p : ℕ, p.Prime ∧ P < p ∧
        (p : ℤ) ^ 2 ∣ f.eval (m + ((i * l : ℕ) : ℤ))} :=
      pow_le_pow_right₀ hP1 (by omega)
    have hsq := sq_abs_add_one_le_nine_sq hTransLe hLLeN hN1 hm1 hmUpper3
    have hCNonneg : (0 : ℝ) ≤ C := by positivity
    exact false_of_power_ratio_bound (by omega) (by omega) hNLeLPow hThresholdLtN
      (hPowLeCard.trans (hk.trans (mul_le_mul_of_nonneg_left hsq hCNonneg)))
  have hSCardLe : (#S : ℝ) ≤ L / (6 * ((b : ℝ) + 1)) := by
    have h := six_mul_card_le_of_window_bound hJEq hWindowLe
      (hE.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hCountBound) _))
    rw [le_div_iff₀ (by positivity)]
    have h' : ((6 * (b + 1) * #S : ℕ) : ℝ) ≤ L := by exact_mod_cast h
    push_cast at h'
    linarith
  calc (#{m ∈ Ioc (N : ℤ) (N + L) | ∃ p : ℕ, p.Prime ∧ z < p ∧ (p : ℤ) ^ 2 ∣ f.eval m} : ℝ)
      ≤ #mediumPrimeValues + #S := by exact_mod_cast hsplit
    _ ≤ L / (6 * ((b : ℝ) + 1)) + L / (6 * ((b : ℝ) + 1)) := add_le_add hMediumCardLe hSCardLe
    _ = L / (3 * ((b : ℝ) + 1)) := by field_simp; ring

end ArithmeticResults.PolynomialSieveBounds
