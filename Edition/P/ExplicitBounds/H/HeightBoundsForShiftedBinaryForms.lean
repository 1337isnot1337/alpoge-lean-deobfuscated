/- Reading edition
Bounds heights in a number field, giving denominators controlled by height, height changes
under integer shifts, and logarithmic house estimates for coefficients of binary forms
after a scaled linear substitution.
-/

import P.ExplicitBounds.S.ScaledShearOfCurveCoordinates
import P.ExplicitBounds.B.BivariatePolynomialHouseNorms
import P.ExplicitBounds.H.HouseAndEmbeddingNormEstimates
import P.ExplicitBounds.Q.QuadraticTransformHeightComparison
import P.ExplicitBounds.F.FractionHeightByIdealNorms
import P.ExplicitBounds.L.LogHouseAndAbsoluteNormArithmetic

noncomputable section

namespace ArithBounds.Curves2

open NumberField Module AuxiliaryTheory ArithmeticCore.D

section
variable {F : Type} [Field F] [NumberField F]

theorem exists_denominator_height_bound (x : F) :
    ∃ n : ℕ, 0 < n ∧ (∃ y : 𝓞 F, (y : F) = n * x) ∧ Real.log n ≤ finrank ℚ F * StatementData.ht x ∧
      Real.log (max 1 (house x)) ≤ finrank ℚ F * StatementData.ht x := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 F) x
  have hbNeZero : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hbF : (b : F) ≠ 0 := by exact_mod_cast hbNeZero
  change ∃ n : ℕ, _ ∧ (∃ y : 𝓞 F, (y : F) = n * ((a : F) / b)) ∧ _ ∧ _
  have hF := NumberFieldReduction2.fraction_height_identity F a b hbNeZero
  set I : Ideal (𝓞 F) := Ideal.span {a, b}
  have hbMemI : b ∈ I := Ideal.subset_span (by simp)
  obtain ⟨B, hB⟩ := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem I).2 hbMemI)
  have hB0 : Ideal.absNorm B ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    rintro rfl
    rw [Ideal.mul_bot, Ideal.span_singleton_eq_bot] at hB
    exact hbNeZero hB
  have hI0 : Ideal.absNorm I ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    intro h
    rw [h, Ideal.mem_bot] at hbMemI
    exact hbNeZero hbMemI
  have hLogNormFactor : NumberFieldReduction2.logNorm2 b =
      Real.log (Ideal.absNorm I : ℝ) + Real.log (Ideal.absNorm B : ℝ) := by
    rw [NumberFieldReduction2.logNorm2, ← Real.log_mul (by exact_mod_cast hI0) (by exact_mod_cast hB0),
      ← Nat.cast_mul, ← map_mul, ← hB, Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs]
  set t := (a : F) / b
  have hValLe7 : ∀ w : InfinitePlace F, 0 ≤ (w.mult : ℝ) * Real.log (max 1 (w t)) :=
    fun w ↦ mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (le_max_left _ _))
  have hsum : 0 ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w t)) :=
    Finset.sum_nonneg fun w _ ↦ hValLe7 w
  have hbound (w : InfinitePlace F) : Real.log (max 1 (w t)) ≤ finrank ℚ F * StatementData.ht t := by
    have h1 := Finset.single_le_sum (fun v _ ↦ hValLe7 v) (Finset.mem_univ w)
    have h2 : Real.log (max 1 (w t)) ≤ (w.mult : ℝ) * Real.log (max 1 (w t)) :=
      le_mul_of_one_le_left (Real.log_nonneg (le_max_left _ _)) (by exact_mod_cast w.mult_pos)
    have := Real.log_natCast_nonneg (Ideal.absNorm B)
    linarith
  have hd : 0 ≤ finrank ℚ F * StatementData.ht t := mul_nonneg (Nat.cast_nonneg _) (ht_nonneg t)
  refine ⟨Ideal.absNorm B, Nat.pos_of_ne_zero hB0, ?_, by linarith, ?_⟩
  · have hmem : (Ideal.absNorm B : 𝓞 F) * a ∈ Ideal.span {b} := by
      rw [hB, mul_comm I B]
      exact Ideal.mul_mem_mul (Ideal.absNorm_mem B) (Ideal.subset_span (by simp))
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 hmem
    refine ⟨y, ?_⟩
    have e := congrArg (algebraMap (𝓞 F) F) hy
    rw [map_mul, map_mul, map_natCast] at e
    change (y : F) * (b : F) = (Ideal.absNorm B : F) * (a : F) at e
    change (y : F) = _ * ((a : F) / b)
    rw [mul_div_assoc', eq_div_iff hbF, e]
  · refine logHouse_le_of_le_exp hd
      (NumberFieldBounds.house_le_of_embedding_bounds _ (Real.exp_pos _).le fun φ ↦ ?_)
    have hw := hbound (InfinitePlace.mk φ)
    rw [InfinitePlace.apply] at hw
    exact le_exp_of_log_max_le hw

theorem exists_common_denominator2 {ι : Type} (s : Finset ι) (x : ι → F) :
    ∃ n : ℕ, 0 < n ∧ (∀ i ∈ s, ∃ y : 𝓞 F, (y : F) = n * x i) ∧
      Real.log n ≤ ∑ i ∈ s, finrank ℚ F * StatementData.ht (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨n, hn, hy, hl⟩ := ih
    obtain ⟨k, hk, ⟨z, hz⟩, hlk, -⟩ := exists_denominator_height_bound (x i)
    refine ⟨k * n, Nat.mul_pos hk hn, fun l hl' ↦ ?_, ?_⟩
    · rcases Finset.mem_insert.1 hl' with rfl | hl'
      · exact ⟨z * n, by push_cast; linear_combination (n : F) * hz⟩
      · obtain ⟨y, hy'⟩ := hy l hl'
        exact ⟨k * y, by push_cast; linear_combination (k : F) * hy'⟩
    · rw [Finset.sum_insert hi, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
      linarith

theorem height_add_nat_le (y : F) (n : ℕ) :
    StatementData.ht (y + n) ≤ StatementData.ht y + n * Real.log 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := (NumberFieldReduction2.elementary_height_bounds F (y + n)).1
    push_cast
    rw [← add_assoc]
    linarith

theorem height_sub_nat_le (y : F) (n : ℕ) :
    StatementData.ht (y - n) ≤ StatementData.ht y + n * Real.log 2 := by
  have h1 := (NumberFieldReduction2.elementary_height_bounds F (y - n)).2.2.2.2
  have h2 := height_add_nat_le (-y) n
  have h3 := (NumberFieldReduction2.elementary_height_bounds F y).2.2.2.2
  rw [show -(y - n) = -y + n by ring] at h1
  linarith

theorem height_le_logHouse_add_log_two {c y : 𝓞 F} (hc : c ≠ 0) {t : F} (hy : (y : F) = c * t)
    (hPlaceLe : ∀ w : InfinitePlace F, w t ≤ 2) : StatementData.ht t ≤ ArithmeticCore.HeightElimination.logHouse c + Real.log 2 := by
  have hcF : (c : F) ≠ 0 := by exact_mod_cast hc
  have hF := NumberFieldReduction2.fraction_height_identity F y c hc
  rw [show (y : F) / c = t by rw [hy]; field_simp] at hF
  have hsum : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w t)) ≤
      finrank ℚ F * Real.log 2 := by
    calc ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w t))
        ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log 2 :=
          Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left
            (Real.log_le_log (by positivity) (max_le one_le_two (hPlaceLe w))) (Nat.cast_nonneg _)
      _ = finrank ℚ F * Real.log 2 := by
          rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  have hI := Real.log_natCast_nonneg (Ideal.absNorm (Ideal.span {y, c}))
  have hN := (NumberFieldReduction2.logAbsNorm_bounds c hc).2
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
  refine le_of_mul_le_mul_left ?_ hd
  rw [mul_add]
  linarith

omit [NumberField F] in
private theorem C_pow_mul_substitution_eq_sum (p : BinaryPolynomial F) (m j : F) (c : ℕ) :
    MvPolynomial.C (m ^ c) * linearChangeVar m j p = ∑ e ∈ p.support,
      MvPolynomial.C (p.coeff e * m ^ (e 0 + e 1 + c)) *
        ((MvPolynomial.X 0 - MvPolynomial.C j * MvPolynomial.X 1) ^ e 0 *
          MvPolynomial.X 1 ^ e 1) := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp only [map_mul, map_pow, changeVar_C, changeVar_X_zero, changeVar_X_one, mul_pow, pow_add]
  ring

omit [NumberField F] in
theorem C_pow_mul_substitution_integral (p : BinaryPolynomial F) (m j c : ℕ)
    (hint : ∀ e ∈ p.support, ∃ y : 𝓞 F, (y : F) = p.coeff e * (m : F) ^ (e 0 + e 1 + c)) :
    MvPolynomial.C ((m : F) ^ c) * linearChangeVar (m : F) (j : F) p ∈
      (MvPolynomial.map (algebraMap (𝓞 F) F)).range := by
  rw [C_pow_mul_substitution_eq_sum]
  refine Subring.sum_mem _ fun e he ↦ Subring.mul_mem _ ?_
    (Subring.mul_mem _ (Subring.pow_mem _ ?_ _) (Subring.pow_mem _ ?_ _))
  · obtain ⟨y, hy⟩ := hint e he
    exact ⟨MvPolynomial.C y, by rw [MvPolynomial.map_C, ← hy]⟩
  · exact ⟨MvPolynomial.X 0 - MvPolynomial.C (j : 𝓞 F) * MvPolynomial.X 1, by simp⟩
  · exact ⟨MvPolynomial.X 1, by simp⟩

private theorem house_norm_substitution_le (p : BinaryPolynomial F) (m j c : ℕ) :
    houseLength (MvPolynomial.C ((m : F) ^ c) * linearChangeVar (m : F) (j : F) p) ≤
      ∑ e ∈ p.support, house (p.coeff e * (m : F) ^ (e 0 + e 1 + c)) * (1 + j) ^ e 0 := by
  rw [C_pow_mul_substitution_eq_sum]
  refine (houseLength_sum_le _ _).trans (Finset.sum_le_sum fun e _ ↦ ?_)
  refine (houseLength_mul_le _ _).trans ?_
  rw [MvPolynomial.C_apply, houseLength_monomial]
  refine mul_le_mul_of_nonneg_left ((houseLength_mul_le _ _).trans ?_) (house_nonneg _)
  have h1 := (houseLength_pow_le _ (e 0)).trans (pow_le_pow_left₀ (houseLength_nonneg _)
    (house_norm_X_sub_nat_mul_X_le (F := F) j) _)
  have h2 : houseLength ((MvPolynomial.X 1 : BinaryPolynomial F) ^ e 1) ≤ 1 :=
    (houseLength_pow_le _ _).trans (by rw [bivariate_house_norm_X, one_pow])
  simpa using mul_le_mul h1 h2 (houseLength_nonneg _) (by positivity)

theorem log_house_coeff_substitution_le {p : BinaryPolynomial F} {n : ℕ} (hp : p.IsHomogeneous n)
    (m j c : ℕ) (hm : 1 ≤ m) {L : ℝ} (hL : 0 ≤ L)
    (hpL : ∀ e, Real.log (max 1 (house (p.coeff e))) ≤ L)
    (hLogLe24 : Real.log m ≤ L) (e' : Fin 2 →₀ ℕ) :
    Real.log (max 1
        (house ((MvPolynomial.C ((m : F) ^ c) * linearChangeVar (m : F) (j : F) p).coeff e'))) ≤
      n + (1 + n + c) * L + n * j := by
  have hmLeExp : (m : ℝ) ≤ Real.exp L := (Real.log_le_iff_le_exp (by exact_mod_cast hm)).1 hLogLe24
  set B := (1 + n + c) * L + n * j
  have hValLe7 : ∀ e ∈ p.support,
      house (p.coeff e * (m : F) ^ (e 0 + e 1 + c)) * (1 + (j : ℝ)) ^ e 0 ≤ Real.exp B := by
    intro e he
    have hw := hp (MvPolynomial.mem_support_iff.1 he)
    simp only [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two, Pi.one_apply,
      smul_eq_mul, mul_one, implies_true] at hw
    rw [hw]
    have h2 : house ((m : F) ^ (n + c)) ≤ Real.exp L ^ (n + c) := by
      rw [← Nat.cast_pow, house_natCast, Nat.cast_pow]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hmLeExp _
    have h3 : (1 + (j : ℝ)) ^ e 0 ≤ Real.exp j ^ n :=
      (pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (j : ℝ)]) _).trans
        (pow_le_pow_right₀ (Real.one_le_exp (Nat.cast_nonneg _)) (by omega))
    calc house (p.coeff e * (m : F) ^ (n + c)) * (1 + (j : ℝ)) ^ e 0
        ≤ (Real.exp L * Real.exp L ^ (n + c)) * Real.exp j ^ n :=
          mul_le_mul ((house_mul_le _ _).trans (mul_le_mul (le_exp_of_log_max_le (hpL e)) h2
            (house_nonneg _) (Real.exp_pos _).le)) h3 (by positivity) (by positivity)
      _ = Real.exp B := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
          congr 1
          push_cast
          ring
  have hcard : (p.support.card : ℝ) ≤ Real.exp n :=
    (Nat.cast_le.2 (card_support_le_degree_add_one hp)).trans (by
      push_cast
      linarith [Real.add_one_le_exp (n : ℝ)])
  refine logHouse_le_of_le_exp (by positivity) ((house_coeff_le_houseLength _ _).trans
    ((house_norm_substitution_le p m j c).trans ?_))
  calc ∑ e ∈ p.support, house (p.coeff e * (m : F) ^ (e 0 + e 1 + c)) * (1 + (j : ℝ)) ^ e 0
      ≤ p.support.card * Real.exp B := by
        simpa using Finset.sum_le_sum hValLe7
    _ ≤ Real.exp n * Real.exp B := mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
    _ = Real.exp (n + (1 + n + c) * L + n * j) := by rw [← Real.exp_add, add_assoc]

end

end ArithBounds.Curves2
