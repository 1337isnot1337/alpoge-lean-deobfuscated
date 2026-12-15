/- Reading edition
Defines Artin–Hasse coefficients by a recurrence from truncated ghost logarithm series
over ℚₚ and proves, through a congruence for p-th powers, that every coefficient is
p-adically integral.
-/

module
public import P.CoordinateModels.L.LogarithmicDerivativeCongruencesPart2

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials.PadicLift
open Polynomial

variable {p : ℕ} [hp : Fact p.Prime]

variable (p) in
def shiftOverlap (m : ℕ) : ℚ_[p] := (ghostLogSeries p (fun _ => (1 : ℚ_[p])) m).coeff m

variable (p) in
def artinHasseCoeff : ℕ → ℚ_[p]
  | 0 => 1
  | n + 1 => (∑ i : Fin (n + 1), artinHasseCoeff i * shiftOverlap p (n + 1 - i)) / (n + 1)
decreasing_by exact i.2

theorem artinHasseCoeff_zero : artinHasseCoeff p 0 = 1 := by simp [artinHasseCoeff]

theorem shiftOverlap_zero : shiftOverlap p 0 = 0 := by rw [shiftOverlap, ghostLogSeries_coeff_zero hp.out.ne_zero]

theorem shiftOverlap_one : shiftOverlap p 1 = 1 := by
  rw [shiftOverlap, ghostLogSeries, Finset.sum_range_one]
  simp

theorem ghostLogSeries_coeff_eq {m J : ℕ} (h : m < p ^ J) :
    (ghostLogSeries p (fun _ => (1 : ℚ_[p])) J).coeff m = shiftOverlap p m := by
  obtain ⟨q, hq⟩ := ghostLogSeries_sub_dvd (N := m + 1) hp.out.ne_zero (fun _ => (1 : ℚ_[p])) h
    (Nat.lt_pow_self hp.out.one_lt)
  rw [shiftOverlap, ← sub_eq_zero, ← coeff_sub, hq, coeff_X_pow_mul']
  simp

theorem artinHasseCoeff_recurrence (m : ℕ) : m * artinHasseCoeff p m = ∑ i ∈ Finset.range (m + 1), artinHasseCoeff p i * shiftOverlap p (m - i) := by
  rcases m with _ | n
  · simp [shiftOverlap_zero]
  have hn : (n : ℚ_[p]) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
  rw [Finset.sum_range_succ, Nat.sub_self, shiftOverlap_zero, mul_zero, add_zero, Finset.sum_range, artinHasseCoeff]
  push_cast
  exact mul_div_cancel₀ _ hn

theorem artinHasseCoeff_one : artinHasseCoeff p 1 = 1 := by
  simpa [Finset.sum_range_succ, artinHasseCoeff_zero, shiftOverlap_zero, shiftOverlap_one] using artinHasseCoeff_recurrence (p := p) 1

theorem artinHasse_isLogDerivMod {N J : ℕ} (h : N ≤ p ^ J) : IsLogDerivMod N (cut2 (artinHasseCoeff p) N) (ghostLogSeries p (fun _ => 1) J) :=
  isLogDerivMod_of_recurrence fun m hm => by
    rw [artinHasseCoeff_recurrence, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    exact Finset.sum_congr rfl fun i _ => by rw [ghostLogSeries_coeff_eq (by omega)]

theorem expPX_isLogDerivMod (N : ℕ) :
    IsLogDerivMod N (cut2 (fun i => (p : ℚ_[p]) ^ i / i.factorial) N) ((p : ℚ_[p][X]) * X) := by
  refine isLogDerivMod_of_recurrence fun m _ => ?_
  rcases m with _ | m
  · simp
  rw [Finset.sum_eq_single_of_mem (m, 1) (by simp)]
  · have hf : (m.factorial : ℚ_[p]) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
    rw [coeff_natCast_mul, coeff_X_one, Nat.factorial_succ]
    push_cast
    field_simp
    ring
  · rintro ⟨i, j⟩ hij hTerm
    simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    rw [coeff_natCast_mul, coeff_X, if_neg, mul_zero, mul_zero]
    rintro rfl
    exact hTerm (by simp only [Prod.mk.injEq, and_true]; omega)

theorem exists_padicInt_pow_div_factorial (n : ℕ) :
    ∃ e : ℤ_[p], (e : ℚ_[p]) = (p : ℚ_[p]) ^ n / (n + 1).factorial := by
  have hf : ((n + 1).factorial : ℚ_[p]) ≠ 0 := by exact_mod_cast (n + 1).factorial_ne_zero
  have hp0 : (p : ℚ_[p]) ^ n ≠ 0 := pow_ne_zero n (by exact_mod_cast hp.out.ne_zero)
  have hFactorialValLt : padicValNat p (n + 1).factorial < n + 1 :=
    padicValNat_factorial_lt_of_ne_zero p n.succ_ne_zero
  refine ⟨⟨(p : ℚ_[p]) ^ n / (n + 1).factorial, ?_⟩, rfl⟩
  rw [Padic.norm_le_one_iff_val_nonneg, div_eq_mul_inv, Padic.valuation_mul hp0 (inv_ne_zero hf),
    Padic.valuation_inv, Padic.valuation_pow, Padic.valuation_p, Padic.valuation_natCast]
  omega

theorem expPX_trunc_eq_one_add_p_mul (N : ℕ) : ∃ E : ℤ_[p][X],
    cut2 (fun i => (p : ℚ_[p]) ^ i / i.factorial) (N + 1) =
      1 + p * E.map (algebraMap ℤ_[p] ℚ_[p]) := by
  choose e he using exists_padicInt_pow_div_factorial (p := p)
  refine ⟨∑ i ∈ Finset.range N, C (e i) * X ^ (i + 1), ?_⟩
  rw [cut2, Finset.sum_range_succ', Polynomial.map_sum, Finset.mul_sum, add_comm]
  congr 1
  · simp
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.map_mul, map_C, Polynomial.map_pow, map_X, PadicInt.algebraMap_apply, he,
    ← C_eq_natCast, ← mul_assoc, ← C_mul, ← mul_div_assoc, ← pow_succ']

theorem artinHasse_pow_p_dvd (N : ℕ) : X ^ (N + 1) ∣ cut2 (artinHasseCoeff p) (N + 1) ^ p -
    expand ℚ_[p] p (cut2 (artinHasseCoeff p) (N + 1)) * cut2 (fun i => (p : ℚ_[p]) ^ i / i.factorial) (N + 1) := by
  have h0 : N + 1 ≤ p ^ N := Nat.lt_pow_self hp.out.one_lt
  have h1 : N + 1 ≤ p ^ (N + 1) := (Nat.lt_pow_self hp.out.one_lt).le
  have hS : (p : ℚ_[p][X]) * (ghostLogSeries p (fun _ => (1 : ℚ_[p])) N).comp (C 1 * X ^ p) +
      (p : ℚ_[p][X]) * X = (p : ℚ_[p][X]) * ghostLogSeries p (fun _ => (1 : ℚ_[p])) (N + 1) := by
    simp only [ghostLogSeries, Finset.sum_range_succ', sum_comp, map_one, one_mul, pow_comp, X_comp,
      ← pow_mul, ← pow_succ', pow_zero, pow_one, mul_add]
  have hR := ((artinHasse_isLogDerivMod h0).comp 1 hp.out.ne_zero).mul (expPX_isLogDerivMod (p := p) (N + 1))
  rw [hS, map_one, one_mul, ← expand_eq_comp_X_pow] at hR
  refine ((artinHasse_isLogDerivMod h1).pow p).X_pow_dvd_sub hR ?_ ?_
  · simp only [coeff_zero_eq_eval_zero, eval_pow, eval_mul, expand_eval, zero_pow hp.out.ne_zero]
    simp [← coeff_zero_eq_eval_zero, coeff_truncSeries _ (by omega : 0 < N + 1), artinHasseCoeff_zero]
  · simp [ghostLogSeries_coeff_zero hp.out.ne_zero]

theorem pow_p_eq_expand_add_p_mul (B : ℤ_[p][X]) :
    ∃ D : ℤ_[p][X], B ^ p = expand ℤ_[p] p B + p * D := by
  obtain ⟨D, hD⟩ : C (p : ℤ_[p]) ∣ B ^ p - expand ℤ_[p] p B := by
    refine (C_dvd_iff_dvd_coeff _ _).2 fun i => ?_
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod,
      RingHom.mem_ker, ← coeff_map, Polynomial.map_sub, Polynomial.map_pow, map_expand,
      ZMod.expand_card, sub_self, coeff_zero]
  refine ⟨D, ?_⟩
  rw [← C_eq_natCast, ← hD]
  ring

theorem artinHasseCoeff_succ_integral (n : ℕ) (b : ℕ → ℤ_[p]) (hb : ∀ i < n + 1, (b i : ℚ_[p]) = artinHasseCoeff p i) :
    ∃ c : ℤ_[p], (c : ℚ_[p]) = artinHasseCoeff p (n + 1) := by
  obtain ⟨E, hE⟩ := expPX_trunc_eq_one_add_p_mul (p := p) (n + 1)
  obtain ⟨D, hD⟩ := pow_p_eq_expand_add_p_mul (cut2 b (n + 1))
  set a := artinHasseCoeff p (n + 1)
  set B : ℚ_[p][X] := cut2 (artinHasseCoeff p) (n + 1) with hB
  have hMapEqB : (cut2 b (n + 1)).map (algebraMap ℤ_[p] ℚ_[p]) = B := by
    rw [map_truncSeries]
    exact Finset.sum_congr rfl fun i hi => by
      beta_reduce
      rw [PadicInt.algebraMap_apply, hb i (Finset.mem_range.1 hi)]
  have hF : B ^ p = expand ℚ_[p] p B + p * D.map (algebraMap ℤ_[p] ℚ_[p]) := by
    simpa only [Polynomial.map_pow, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_natCast, map_expand, hMapEqB] using
      congrArg (Polynomial.map (algebraMap ℤ_[p] ℚ_[p])) hD
  have hT : X ^ (n + 2) ∣
      (B + C a * X ^ (n + 1)) ^ p - (B ^ p + (p : ℚ_[p][X]) * (C a * X ^ (n + 1))) := by
    obtain ⟨k, hk⟩ := powAddExpansion B (C a * X ^ (n + 1)) p
    obtain ⟨B', hB'⟩ : X ∣ B ^ (p - 1) - 1 := by
      rw [X_dvd_iff, coeff_zero_eq_eval_zero, eval_sub, eval_pow, ← coeff_zero_eq_eval_zero, hB,
        coeff_truncSeries _ n.succ_pos, artinHasseCoeff_zero]
      simp
    refine ⟨(p : ℚ_[p][X]) * C a * B' + k * C a ^ 2 * X ^ n, ?_⟩
    rw [hk]
    linear_combination ((p : ℚ_[p][X]) * C a * X ^ (n + 1)) * hB'
  have hX : X ^ (n + 2) ∣ expand ℚ_[p] p (C a * X ^ (n + 1)) := by
    rw [map_mul, expand_C, map_pow, expand_X, ← pow_mul]
    exact (pow_dvd_pow X (by nlinarith [hp.out.two_le])).mul_left _
  have hA := artinHasse_pow_p_dvd (p := p) (n + 1)
  rw [hE, truncSeries_succ, map_add, ← hB] at hA
  have hP : X ^ (n + 2) ∣ (p : ℚ_[p][X]) * (C a * X ^ (n + 1) -
      (expand ℤ_[p] p (cut2 b (n + 1)) * E - D).map (algebraMap ℤ_[p] ℚ_[p])) := by
    convert (dvd_sub hA hT).add (hX.mul_right (1 + (p : ℚ_[p][X]) * E.map (algebraMap _ _)))
      using 1
    rw [Polynomial.map_sub, Polynomial.map_mul, map_expand, hMapEqB, hF]
    ring
  have hc := X_pow_dvd_iff.1 hP (n + 1) (by omega)
  rw [coeff_natCast_mul, coeff_sub, coeff_map, coeff_C_mul, coeff_X_pow_self, mul_one,
    mul_eq_zero] at hc
  exact ⟨_, (sub_eq_zero.1 (hc.resolve_left (by exact_mod_cast hp.out.ne_zero))).symm⟩

theorem artinHasseCoeff_integral (n : ℕ) : ∃ c : ℤ_[p], (c : ℚ_[p]) = artinHasseCoeff p n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | n
    · exact ⟨1, by rw [artinHasseCoeff_zero, PadicInt.coe_one]⟩
    choose! b hb using ih
    exact artinHasseCoeff_succ_integral n b hb

variable (p) in
theorem exists_integral_artinHasse_coeffs : ∃ b : ℕ → ℤ_[p], b 0 = 1 ∧ b 1 = 1 ∧
    ∀ J : ℕ, IsLogDerivMod (p ^ J) (cut2 b (p ^ J)) (ghostLogSeries p (fun _ => 1) J) := by
  choose b hb using artinHasseCoeff_integral (p := p)
  refine ⟨b, Subtype.ext ((hb 0).trans artinHasseCoeff_zero), Subtype.ext ((hb 1).trans artinHasseCoeff_one), fun J => ?_⟩
  refine IsLogDerivMod.of_map_injective (algebraMap ℤ_[p] ℚ_[p]) Subtype.val_injective ?_
  simpa only [map_truncSeries, map_ghostLogSeries, map_one, PadicInt.algebraMap_apply, hb] using
    artinHasse_isLogDerivMod (le_refl (p ^ J))

end AuxiliaryTheory.CoordinateModels.WittPolynomials.PadicLift
