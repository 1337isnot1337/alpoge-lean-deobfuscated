/- Reading edition
Combines local estimates with a strict comparison criterion to identify the total radius
as a seventh power of two pair factors when both initial coordinates are small and index
zero attains the radius.
-/

import P.Arithmetic.C.CrossPairToCoordinateBounds

namespace ArithmeticCore.DiophantineExamples
open ArithmeticCore.ValuationComplexes Classical

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem valuation_scaled_quadratic_symbol_neg_le {w : Valuation F Γ} {δ q : F → F} (ap : IsApproximateDerivation2 2 w δ) (fr : QuadraticCorrectionBounds w δ q) (hFirstBound4 : (2 : F) ≠ 0) {g h c : F}
    (hg : g ≠ 0) (hh : h ≠ 0) {Y : Γ} (h1 : w (c * halfSymbol D δ g h) ≤ Y) (h2 : w (c * logDeriv2 D g) ≤ Y) (h3 : w (c * logDeriv2 D h) ≤ Y) :
    w (c ^ 2 * quadraticSymbol D δ q (-g) h) ≤ Y ^ 2 := by
  have d0 : δ 0 = 0 := by simpa using ap.add 0 0
  have r : w ((δ g + δ (-g)) / (2 * g)) ≤ 1 := by
    have := ap.add g (-g)
    rw [add_neg_cancel, d0, zero_sub, ← neg_add', w.map_neg, w.map_neg, max_self] at this
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 (by simp [hFirstBound4, hg])), map_mul]; simpa using this
  have b : ∀ a, a ≠ 0 → w (q a / a ^ 2) ≤ 1 := fun a ha => by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 (by simp [ha])), map_pow]; exact fr.bound a
  have e : c ^ 2 * quadraticSymbol D δ q (-g) h = (c * halfSymbol D δ g h - (δ g + δ (-g)) / (2 * g) * (c * logDeriv2 D h)) ^ 2 +
      q (-g) / (-g) ^ 2 * (c * logDeriv2 D h) ^ 2 + q h / h ^ 2 * (c * logDeriv2 D g) ^ 2 + c * logDeriv2 D g * (c * logDeriv2 D h) := by
    simp only [quadraticSymbol, halfSymbol, symbol, logDeriv2, map_neg]; field_simp; ring
  have p : ∀ a, w a ≤ Y → w (a ^ 2) ≤ Y ^ 2 := fun a ha => by rw [map_pow]; exact pow_le_pow_left₀ zero_le' ha 2
  rw [e]
  refine w.map_add_le (w.map_add_le (w.map_add_le (p _ (w.map_sub_le h1 ?_)) ?_) ?_) ?_ <;> rw [map_mul]
  · exact (mul_le_of_le_one_left' r).trans h3
  · exact (mul_le_of_le_one_left' (b _ (neg_ne_zero.2 hg))).trans (p _ h3)
  · exact (mul_le_of_le_one_left' (b _ hh)).trans (p _ h2)
  · rw [sq]; exact mul_le_mul' h2 h3

theorem radius_eq_pair_product_of_two_small (hD : CrossPairBounds) : LowPairAttainment := by
  rintro ⟨-, hS, -, hN, -⟩ K F _ _ _ _ _ D u s w δ q h2 ap fr relativeMass l1 ⟨σ, E, hSigmaNonneg, algE, hEvenRename⟩
  have hyPolar := hS K F D u s w δ q h2 ap fr
  have hFirstBound4 : (2 : F) ≠ 0 := by
    have := (algebraMap K F).injective.ne (two_ne_zero (α := K)); simpa [map_ofNat] using this
  obtain ⟨-, -, hLeMul3, hLeU⟩ := (maximal_pairs_of_pair_sum_lt_sup s (w.map_add_lt relativeMass l1)).resolve_left fun c => relativeMass.ne c.1
  have v0 := s.ne 0; have v1 := s.ne 1; have v2 := s.ne 2; have v3 := s.ne 3
  have P : ∏ i, u i = u 0 * u 1 * u 2 * u 3 := Fin.prod_univ_four u
  have pos : ∀ {a : F}, a ≠ 0 → 0 < w a := fun h => zero_lt_iff.2 (by simpa)
  have lt : ∀ {a b : F}, b ≠ 0 → w a < w b → w (a / b) < 1 := fun h c => by rwa [map_div₀, div_lt_one₀ (pos h)]
  have hURatio : w (u 3 / u 2) = 1 := by rw [map_div₀, hLeU.trans hLeMul3.symm, div_self (pos v2).ne']
  have hSucc02 := lt v2 (hLeMul3 ▸ relativeMass)
  have hundred_le_lam : ∀ {a b : F}, w a < n746359 w u → w b = n746359 w u → w (a + b) = n746359 w u := fun ha hb =>
    (w.map_add_eq_of_lt_right (hb ▸ ha)).trans hb
  have small : ∀ {G f k : F}, (∏ i, u i) ^ 2 * G ^ 7 / u 0 = f * k → w f < 1 → w k ^ 7 ≤ pairingGrowth D w δ u → nu2 w u G < pairingGrowth D w δ u :=
    fun e hf hk => by
      rw [nu2, e, map_mul, mul_pow]
      exact (mul_le_mul_right hk _).trans_lt
        (mul_lt_of_lt_one_left (zero_lt_iff.2 hyPolar.1) (pow_lt_one₀ zero_le' hf (by norm_num)))
  have hNormLeR : ∀ G, nu2 w u G = (w ((∏ i, u i) ^ 2 / u 0) * w G ^ 7) ^ 7 := nu_comp_perm_eq w u 1
  have R : (f670928 D w u * o153732 D w u) ^ 7 ≤ pairingGrowth D w δ u := by
    by_cases z : o153732 D w u < f670928 D w u
    · rw [hyPolar.2.2 z]; exact le_max_of_le_left (le_max_left _ _)
    have nz : ¬ HasSubmaximalPairing D w u := by
      rintro ⟨i, hi⟩
      have := (hD K F D _ (s.comp_perm (Equiv.swap 1 i.succ)) w (by rw [derivative_bound_comp_perm]; exact hi)).1
      rw [max_valuation_comp_perm] at this
      fin_cases i
      · exact z (by rw [permutePairing, o153732, pp_perm, pp_perm] at hi; exact hi)
      · exact this.ne (hundred_le_lam relativeMass hLeMul3)
      · exact this.ne (hundred_le_lam relativeMass hLeU)
    have : o153732 D w u ≤ f670928 D w u := max_le (pp_le_pair_max _ _ _ _) (pp_le_pair_max _ _ _ _)
    calc _ ≤ (f670928 D w u * f670928 D w u) ^ 7 := by gcongr
      _ = f670928 D w u ^ 14 := by rw [← sq, ← pow_mul]
      _ ≤ pairingGrowth D w δ u := by rw [pairingGrowth, dif_neg nz]; exact pow_le_pow_left₀ zero_le' (le_max_left _ _) _
  have R' : ∀ i j k l, pp D w u k l ≤ o153732 D w u → w (weightedLogDerivSeventhPower D u i j 3 * weightedLogDerivSeventhPower D u k l 3) ^ 7 ≤ pairingGrowth D w δ u := fun i j k l h =>
    le_trans (by rw [map_mul, ← pp_eq_valuation_of_maximal_coord hLeU, ← pp_eq_valuation_of_maximal_coord hLeU]; gcongr; exact pp_le_pair_max _ _ _ _) R
  suffices h : ∃ E' M, IsAdmissibleAuxiliaryValue D w δ q u E' ∧ nu2 w u (E' - M) < pairingGrowth D w δ u ∧
      w M = w (logDeriv2 D (u 1 / u 3) * logDeriv2 D (u 0 / u 1) / u 2) by
    obtain ⟨E', M, i', c, m⟩ := h
    have a := (((hN K F D u s w δ q h2 ap fr).2 E' i').2 σ E hSigmaNonneg algE).trans_lt
      (mul_lt_of_lt_one_left (zero_lt_iff.2 hyPolar.1) (pow_lt_one₀ zero_le' h2 (by norm_num)))
    rw [nu_comp_perm_eq, hSigmaNonneg] at hEvenRename
    rw [hNormLeR] at a c
    rw [← w.map_eq_of_sub_lt (lt_of_mul_seventh_pow_seventh_lt (a.trans_eq hEvenRename.symm))] at hEvenRename
    rw [Valuation.map_sub_swap] at c
    rw [← w.map_eq_of_sub_lt (lt_of_mul_seventh_pow_seventh_lt (c.trans_eq hEvenRename.symm)), m, ← hNormLeR, nu2,
      show (∏ i, u i) ^ 2 * (logDeriv2 D (u 1 / u 3) * logDeriv2 D (u 0 / u 1) / u 2) ^ 7 / u 0 =
        (u 3 / u 2) ^ 5 * (weightedLogDerivSeventhPower D u 0 1 3 * weightedLogDerivSeventhPower D u 1 3 3) by
          rw [P]; unfold weightedLogDerivSeventhPower; generalize logDeriv2 D (u 1 / u 3) = x; generalize logDeriv2 D (u 0 / u 1) = y; field_simp,
      map_mul, map_pow, hURatio, one_pow, one_mul, map_mul] at hEvenRename
    rwa [pp_eq_valuation_of_maximal_coord hLeU, pp_eq_valuation_of_maximal_coord hLeU]
  obtain ⟨one_le_I_one, three_le_two_pow_I_one⟩ := s.log_deriv_ratio_sub_and_weighted_sum
  by_cases N : LocalConfiguration D w u
  · have hBetaPos := s.off 0 1 (by decide)
    have hEntry01 : w (u 0) = w (u 1) := valuation_eq_of_add_lt2 (by rw [add_comm]; exact N.2.1)
    have gamma_one_le_two_pow_I_one : w (u 1 / u 0) = 1 := by rw [map_div₀, hEntry01, div_self (pos v1).ne']
    have hbMem : (u 0 + u 1) / u 3 * logDeriv2 D ((u 0 + u 1) / u 3) =
        (u 0 + u 1) / u 3 * logDeriv2 D (u 1 / u 3) + u 0 * logDeriv2 D (u 0 / u 1) / u 3 := by
      rw [log_deriv_div10 hBetaPos v3, log_deriv_div10 v1 v3, log_deriv_div10 v0 v1, map_add]; field_simp; ring
    have b1 : 1 + (u 0 + u 1) / u 3 = -(u 2 / u 3) := by field_simp; linear_combination s.sum_four_eq_zero
    have on : logDeriv2 D (-(u 1 / u 3)) = logDeriv2 D (u 1 / u 3) := by simp [logDeriv2, neg_div_neg_eq]
    refine ⟨_, u 3 / u 2 * (logDeriv2 D (u 1 / u 3) * logDeriv2 D (u 0 / u 1) / u 2), .inl ⟨N, rfl⟩, ?_, by rw [map_mul, hURatio, one_mul]⟩
    have e : hAConditions D δ q u / u 0 - u 3 / u 2 * (logDeriv2 D (u 1 / u 3) * logDeriv2 D (u 0 / u 1) / u 2) =
        ((u 0 + u 1) / u 3) ^ 2 * quadraticSymbol D δ q (-(u 1 / u 3)) ((u 0 + u 1) / u 3) * (u 3 ^ 2 / (u 0 * u 2 ^ 2)) := by
      simp only [hAConditions, neg_div, b1, on]
      rw [show ∀ b x y : F, b * x * (y - x) = x * (b * y - b * x) from fun _ _ _ => by ring, hbMem]
      generalize quadraticSymbol D δ q _ _ = f; generalize logDeriv2 D (u 1 / u 3) = x; generalize logDeriv2 D (u 0 / u 1) = y
      field_simp; ring
    have Z := hyPolar.2.2 N.1
    have key : ∀ y : F, nu2 w u (y ^ 2 * (u 3 ^ 2 / (u 0 * u 2 ^ 2))) < pairingGrowth D w δ u → w (u 1 * scaledPairSumHalfSymbol D δ u) ≤ w y →
        w ((u 0 + u 1) / u 3 * logDeriv2 D (u 1 / u 3)) ≤ w y → w (u 0 * logDeriv2 D (u 0 / u 1) / u 3) ≤ w y →
        nu2 w u (hAConditions D δ q u / u 0 - u 3 / u 2 * (logDeriv2 D (u 1 / u 3) * logDeriv2 D (u 0 / u 1) / u 2)) < pairingGrowth D w δ u := fun y h a b c => by
      have := valuation_scaled_quadratic_symbol_neg_le (D := D) ap fr hFirstBound4 (div_ne_zero v1 v3) (div_ne_zero hBetaPos v3) (c := (u 0 + u 1) / u 3)
        (by convert a using 2; unfold scaledPairSumHalfSymbol; generalize halfSymbol D δ _ _ = j; field_simp) b (hbMem ▸ w.map_add_le b c)
      refine lt_of_le_of_lt ?_ h
      rw [e, hNormLeR, hNormLeR, map_mul, map_mul w (y ^ 2), map_pow w y]; gcongr
    have k1_2 := key (u 1 * scaledPairSumHalfSymbol D δ u) (small (f := (u 0 / u 2) ^ 6 * ((u 1 / u 0) ^ 14 * (u 3 / u 2) ^ 8))
      (k := ((∏ i, u i) * scaledPairSumHalfSymbol D δ u ^ 7 * u 3 ^ 3) ^ 2) (by generalize scaledPairSumHalfSymbol D δ u = j; field_simp)
      (by simp only [map_mul, map_pow, gamma_one_le_two_pow_I_one, hURatio, one_pow, mul_one]; exact pow_lt_one₀ zero_le' hSucc02 (by norm_num))
      (by rw [Z, map_pow, ← pow_mul, map_mul, map_pow w (u 3), hLeU]
          refine le_max_of_le_right (le_max_of_le_right ?_)
          rw [symbolOrMinorSize, if_pos N])) le_rfl
    have k2 := key ((u 0 + u 1) / u 3 * logDeriv2 D (u 1 / u 3))
      (small (f := (u 0 + u 1) / u 1 * ((u 0 + u 1) / u 3) ^ 6 * ((u 1 / u 0) ^ 6 * (u 3 / u 2) ^ 12))
      (k := ((u 0 + u 1) / u 3) ^ 7 * weightedLogDerivSeventhPower D u 1 3 3 ^ 2 / (u 1 / u 3) ^ 5)
      (by rw [P]; unfold weightedLogDerivSeventhPower; generalize logDeriv2 D (u 1 / u 3) = x; generalize u 0 + u 1 = β; field_simp)
      (by simp only [map_mul, map_pow, gamma_one_le_two_pow_I_one, hURatio, one_pow, mul_one]
          exact (mul_le_of_le_one_right' (pow_le_one₀ zero_le' (lt v3 N.2.2).le)).trans_lt (lt v1 N.2.1))
      (by rw [Z]
          refine le_max_of_le_left (le_max_of_le_right ?_)
          rw [pairMaxRatio, hEntry01, hLeMul3, hLeU, max_self, max_self, min_eq_left l1.le, map_div₀, map_mul, map_pow, map_pow, map_pow,
            map_div₀, map_div₀, hLeU, ← pp_eq_valuation_of_maximal_coord hLeU]
          have := pp_le_pair_max (D := D) w u 1 3
          refine pow_le_pow_left₀ zero_le' ?_ 7
          rw [div_eq_mul_inv, div_eq_mul_inv (_ * f670928 D w u ^ 2)]
          exact mul_le_mul_left (mul_le_mul_right (pow_le_pow_left₀ zero_le' this 2) _) _))
    have hLower8 := key (u 0 * logDeriv2 D (u 0 / u 1) / u 3) (small (f := (u 0 / u 2) ^ 6 * (u 3 / u 2) ^ 6)
      (k := weightedLogDerivSeventhPower D u 0 1 3 * weightedLogDerivSeventhPower D u 0 1 3) (by rw [P]; unfold weightedLogDerivSeventhPower; generalize logDeriv2 D (u 0 / u 1) = x; field_simp)
      (by simp only [map_mul, map_pow, hURatio, one_pow, mul_one]; exact pow_lt_one₀ zero_le' hSucc02 (by norm_num))
      (R' 0 1 0 1 (le_max_left _ _)))
    by_contra c
    have c1 := fun a b => c (k1_2 a b); have c2 := fun a b => c (k2 a le_rfl b); have finiteness_branch_of_auxiliary_results := fun a b => c (hLower8 a b le_rfl)
    generalize w (u 1 * scaledPairSumHalfSymbol D δ u) = x at c1 c2 finiteness_branch_of_auxiliary_results
    generalize w ((u 0 + u 1) / u 3 * logDeriv2 D (u 1 / u 3)) = y at c1 c2 finiteness_branch_of_auxiliary_results
    generalize w (u 0 * logDeriv2 D (u 0 / u 1) / u 3) = z at c1 c2 finiteness_branch_of_auxiliary_results
    rcases le_total x y with a | a
    · exact (le_total z y).elim (c2 a) fun b => finiteness_branch_of_auxiliary_results (a.trans b) b
    · exact (le_total z x).elim (c1 a) fun b => finiteness_branch_of_auxiliary_results b (a.trans b)
  · have t0 : permutePairing 0 u = u := by ext i; simp [permutePairing]
    have alpha_add_three_le_two_pow_I_two : IsAdmissibleAuxiliaryValue D w δ q (u ∘ Equiv.swap 0 2) (auxiliaryExpression D δ q (u ∘ Equiv.swap 0 2) / u 2) := by
      refine .inr ⟨fun i c => ?_,    .inl ⟨by rw [max_valuation_comp_perm]; exact hLeMul3, rfl⟩⟩
      fin_cases i
      · exact absurd (show w (u 2    + u 1) < w (u 1) from c.2.1) (by rw [add_comm, hundred_le_lam l1 hLeMul3]; exact l1.not_gt)
      · exact absurd (show w (u 2    + u 0) < w (u 0) from c.2.1) (by rw [add_comm, hundred_le_lam relativeMass hLeMul3]; exact relativeMass.not_gt)
      · obtain ⟨a, b, c⟩ := c
        have e : w (u 0 + u 1) = w   (u 2 + u 3) := by
          rw [show u 0 + u 1 = -(u   2 + u 3) by linear_combination s.sum_four_eq_zero, w.map_neg]
        rw [permutePairing, derivative_bound_comp_perm, derivative_bound_comp_perm, o153732, pp_perm, pp_perm, pp_perm, pp_perm, max_comm] at a
        exact N ⟨a, e.trans_lt c,    e.trans_lt b⟩
    have b2 := ((hN K F D _ (s.comp_perm _) w δ q h2 ap fr).2 _ alpha_add_three_le_two_pow_I_two).1
    rw [hyPolar.2.1, nu2, show ∏ i, (u ∘ Equiv.swap 0 2) i = ∏ i, u i from Equiv.prod_comp _ u] at b2
    refine ⟨_, _, .inr ⟨fun i c =>   ?_, .inr ⟨relativeMass, hLeMul3, hLeU, rfl⟩⟩, ?_, rfl⟩
    · fin_cases i
      · exact N (t0 ▸ c)
      · exact (show w (u 0 + u 2)    < w (u 2) from c.2.1).ne ((hundred_le_lam relativeMass hLeMul3).trans hLeMul3.symm)
      · exact (show w (u 0 + u 3)    < w (u 3) from c.2.1).ne ((hundred_le_lam relativeMass hLeU).trans hLeU.symm)
    refine (nu_le_max_sub w u 1 _ (logDeriv2 D (u 1 / u 3) * logDeriv2 D (u 2 / u 3) / u 2)).trans_lt (max_lt ?_ ?_)
    · refine small (f := (u 0 / u    2) ^ 6) ?_ (by rw [map_pow]; exact pow_lt_one₀ zero_le' hSucc02 (by norm_num)) b2
      rw [sumLogDerivRatios, show (u ∘ Equiv.swap 0 2) 0 = u 2 from rfl]
      generalize auxiliaryExpression D δ q _ = H
      rw [show ∀ x y z : F, u 0 *    H / u 2 ^ 2 + x * (y + z) / u 2 - x * y / u 2 - x * z / u 2 = u 0 * H / u 2 ^ 2 from
        fun _ _ _ => by ring]
      field_simp
    · refine small (f := u 0 / u 2   * (u 1 / u 2) * (u 3 / u 2) ^ 4) ?_ ?_ (R' 1 3 2 3 (le_max_right _ _))
      · rw [P]; unfold weightedLogDerivSeventhPower; generalize logDeriv2 D (u 1 / u 3) = x; generalize logDeriv2 D (u 2 / u 3) = y; field_simp
      · rw [map_mul, map_pow, hURatio, one_pow, mul_one, map_mul]
        exact (mul_le_of_le_one_right' (lt v2 (hLeMul3 ▸ l1)).le).trans_lt hSucc02

end ArithmeticCore.DiophantineExamples
