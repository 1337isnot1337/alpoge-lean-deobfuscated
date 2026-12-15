/- Reading edition
Transfers a height gap inequality from a nonzero rational polynomial to a divisor with a
monotone primitive recursive increase in the additive constant.
-/

module
public import P.Consequences.R.RationalPolynomialRootHeightBound
public import P.Consequences.P.PrimitiveRecursivePolynomialQuotientBound
public import P.Consequences.F.FinitePlaceSupportsAndRootHeights
import P.Consequences.F.FinitePrimeSupportHeightBound

@[expose] public section

noncomputable section

namespace ArithmeticResults

open NumberField IsDedekindDomain Real Module Polynomial StatementData

def degreeHeightBound (e H : ℕ) : ℕ := rationalHeightErrorBound e (polynomialQuotientSizeBound e H + 1) * (e + 2) + 1

theorem divisor_gap_cost_mono {e e' H H' : ℕ} (he : e ≤ e') (hH : H ≤ H') :
    degreeHeightBound e H ≤ degreeHeightBound e' H' := by
  unfold degreeHeightBound
  gcongr
  exact rational_height_error_bound_mono he (Nat.add_le_add_right (polynomial_quotient_bound_mono he hH) 1)

theorem divisor_gap_cost_primrec : Primrec₂ degreeHeightBound := by
  have hq : Primrec fun p : ℕ × ℕ => polynomialQuotientSizeBound p.1 p.2 := primrec_polynomial_quotient_bound
  have hr : Primrec fun p : ℕ × ℕ => rationalHeightErrorBound p.1 (polynomialQuotientSizeBound p.1 p.2 + 1) :=
    primrec_rational_height_error_bound.comp Primrec.fst (Primrec.nat_add.comp hq (Primrec.const 1))
  exact Primrec.nat_add.comp
    (Primrec.nat_mul.comp hr (Primrec.nat_add.comp Primrec.fst (Primrec.const 2))) (Primrec.const 1)

private lemma trunc_count_nonneg2 {F : Type} [Field F] [NumberField F] (f : ℚ[X]) (x : F) :
    0 ≤ truncCount2 f x :=
  div_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

private lemma ht_nonneg4 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private lemma trunc_count_mul_le_add_num_support {F : Type} [Field F] [NumberField F] (g q : ℚ[X]) (x : F)
    (hgx : aeval x g ≠ 0) (hqEvalNe2 : aeval x q ≠ 0) :
    truncCount2 (g * q) x ≤ truncCount2 g x + logNumeratorSupport (aeval x q) := by
  unfold truncCount2 logNumeratorSupport
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine log_norm_sum_le_of_cover
    (P := fun v => 1 < v.valuation F x ∨ v.valuation F (aeval x (g * q)) < 1)
    (Q := fun v => 1 < v.valuation F x ∨ v.valuation F (aeval x g) < 1)
    (R := fun v => v.valuation F (aeval x q) < 1)
    (((finite_valuation_gt_one x).union (finite_valuation_lt_one hgx)).subset fun _ hMemUnion => hMemUnion)
    (finite_valuation_lt_one hqEvalNe2) ?_
  rintro v (hMemUnion | hMemUnion)
  · exact Or.inl (Or.inl hMemUnion)
  · by_cases hg : v.valuation F (aeval x g) < 1
    · exact Or.inl (Or.inr hg)
    · refine Or.inr (not_le.1 fun hq => ?_)
      rw [map_mul, map_mul] at hMemUnion
      exact (not_lt.2 (one_le_mul (not_lt.1 hg) hq)) hMemUnion

private lemma nat_degree_le_of_bounded_polynomial {P : ℚ[X]} {e H : ℕ} (h : RationalPolynomialSize P e H) : P.natDegree ≤ e := by
  obtain ⟨m, hm0, -, hd, -⟩ := h
  rwa [natDegree_C_mul (by exact_mod_cast hm0.ne')] at hd

private lemma one_of_one_le_bound {e K : ℕ} (hK : 1 ≤ K) : RationalPolynomialSize 1 e K := by
  refine ⟨1, one_pos, hK, by simp, fun i => ?_⟩
  by_cases hi : i = 0
  · exact ⟨1, by simpa using hK, by simp [hi]⟩
  · exact ⟨0, by simp, by simp [coeff_one, hi]⟩

theorem gap_principle_of_dvd {f g : ℚ[X]} {e H : ℕ} (hfNe38 : f ≠ 0) (hgf : g ∣ f) (hf : RationalPolynomialSize f e H)
    (hg : RationalPolynomialSize g e H) {ε : ℝ} (hε0 : 0 ≤ ε) (hEpsLeOne9 : ε ≤ 1) (F : Type) [Field F] [NumberField F] (B : ℝ)
    (hB : -log 2 ≤ B) (h : PolynomialHeightBound2 F f ε B) : PolynomialHeightBound2 F g ε (B + degreeHeightBound e H) := by
  obtain ⟨q, rfl⟩ := hgf
  have hg0 : g ≠ 0 := left_ne_zero_of_mul hfNe38
  have hQNeZero : q ≠ 0 := right_ne_zero_of_mul hfNe38
  have hq : RationalPolynomialSize q e (polynomialQuotientSizeBound e H + 1) :=
    (rational_polynomial_size_quotient hfNe38 hg hf rfl).mono le_rfl (Nat.le_succ _)
  set R := rationalHeightErrorBound e (polynomialQuotientSizeBound e H + 1) with hR
  have hC : (degreeHeightBound e H : ℝ) = R * (e + 2) + 1 := by
    simp [degreeHeightBound, hR]
  have hRNonneg : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hDegreeGLeE : (g.natDegree : ℝ) ≤ e := by exact_mod_cast nat_degree_le_of_bounded_polynomial hg
  have hLogTwoLeOne : log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  intro x hgx
  have hT := trunc_count_nonneg2 g x
  have h0 := ht_nonneg4 x
  rw [hC]
  by_cases hqEvalNe2 : aeval x q = 0
  · have hx : ht x ≤ R := height_root_le_rational_size_bound hQNeZero hq F x hqEvalNe2
    have h1 : ((g.natDegree : ℝ) - 1 - ε) * ht x ≤ (e + 2) * R := by
      calc ((g.natDegree : ℝ) - 1 - ε) * ht x ≤ |(g.natDegree : ℝ) - 1 - ε| * ht x :=
            mul_le_mul_of_nonneg_right (le_abs_self _) h0
        _ ≤ (e + 2) * R := by
          refine mul_le_mul ?_ hx h0 (by positivity)
          rw [abs_le]
          constructor <;> nlinarith [(Nat.cast_nonneg g.natDegree : (0 : ℝ) ≤ _)]
    nlinarith
  · have hfx : aeval x (g * q) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hgx hqEvalNe2
    have h1 := h x hfx
    have h2 := trunc_count_mul_le_add_num_support g q x hgx          hqEvalNe2
    have h3 := finite_prime_contribution_le_height F (aeval           x q) hqEvalNe2
    have h4 := rational_function_height_error (isCoprime_one_right (x := q)) hq (one_of_one_le_bound (Nat.le_add_left _ _)) F x
    simp only [map_one, div_one, natDegree_one, Nat.zero_le, max_eq_left] at h4
    have h5 := (abs_le.1 h4).2
    rw [natDegree_mul hg0 hQNeZero, Nat.cast_add] at h1
    nlinarith

end ArithmeticResults
