/- Reading edition
Proves rec_bound_of_power_sum_estimates from six hypothesis packages:
VanishingSumRatioHeightBound, NonTorsionHeightLowerBound, IntegerEvalHeightBound,
CoordinateFormHeightBound, LogarithmicInequalityBound, and
FormHeightAndSupNormLowerBounds. The conclusion is
ExponentialPolynomialZeroBounds (exponentialZeroBoundConstant A discBound).
hLProdLower, hcBound3, hOneLe2, and hCTwoLe are definitional equations, not
lower-bound, bound, or inequality statements.
-/

module
public import P.Roth.E.ExponentialZeroHeightBoundParameters

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField

theorem rec_bound_of_power_sum_estimates {A : ℕ → ℕ → ℕ → ℕ} {discBound : ℕ → ℕ} (hVanishingSum : VanishingSumRatioHeightBound A) (hNonTorsion : NonTorsionHeightLowerBound discBound)
    (hIntegerEval : IntegerEvalHeightBound) (hCoordHeight : CoordinateFormHeightBound) (hLogIneq : LogarithmicInequalityBound) (hB : FormHeightAndSupNormLowerBounds) :
    ExponentialPolynomialZeroBounds (exponentialZeroBoundConstant A discBound) := by
  intro n e d K _ _ hd α P hnd hPDeg k hsum hsome
  obtain ⟨hα0, hRatioNonTorsion⟩ := hnd
  have hc : (fun l => (P l).eval (k : K)) ≠ 0 := by
    obtain ⟨i, hi⟩ := hsome; intro h; exact hi (congrFun h i)
  obtain ⟨i, j, hij, _, _, hVanishingSumBound⟩ := hVanishingSum K d hd n (fun l => (P l).eval (k : K)) α k hα0 hc hsum
  have hRatioNe : α i / α j ≠ 0 := div_ne_zero (hα0 i) (hα0 j)
  have hHeightBound := hNonTorsion K d hd (α i / α j) hRatioNe (hRatioNonTorsion i j hij)
  have hAbsKNonneg : (0 : ℝ) ≤ |(k : ℝ)| := abs_nonneg _
  have hAbsKLe : |(k : ℝ)| ≤ (discBound d : ℝ) * (|(k : ℝ)| * formHeight2 ![α i / α j]) := by
    have := mul_le_mul_of_nonneg_left hHeightBound hAbsKNonneg
    linarith
  obtain ⟨hAlphaFormHeightNonneg, hAD⟩ := hB.1 K n α
  have hD0 : 0 ≤ Real.log |(discr K : ℝ)| := by simp only [formHeightWithDiscriminant] at hAD; linarith
  have hP0 : ∀ l, 0 ≤ formHeight2 (fun j : Fin (e + 1) => (P l).coeff j) := fun l => (hB.1 K _ _).1
  set logK : ℝ := Real.log (|(k : ℝ)| + 1) with hLProdLower
  have hLogKNonneg : 0 ≤ logK := Real.log_nonneg (by linarith)
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have hNNonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hLogELe : Real.log ((e : ℝ) + 1) ≤ e := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (e : ℝ) + 1 by positivity); linarith
  have hPerIndexHeightLe : ∀ l, formHeight2 ![(P l).eval (k : K)] + formHeight2 ![α l] ≤
      formHeight2 (fun j : Fin (e + 1) => (P l).coeff j) + formHeight2 α + e * logK + e := by
    intro l
    have h1 := hIntegerEval K e (P l) (hPDeg l) k
    have h2 := hCoordHeight K n α l
    linarith
  have hSummedHeightLe : ∑ l, (formHeight2 ![(P l).eval (k : K)] + formHeight2 ![α l]) ≤
      exponentialPolynomialHeight e α P + n * formHeight2 α + n * e * logK + n * e := by
    calc ∑ l, (formHeight2 ![(P l).eval (k : K)] + formHeight2 ![α l])
        ≤ ∑ l : Fin n, (formHeight2 (fun j : Fin (e + 1) => (P l).coeff j) + formHeight2 α + e * logK + e) :=
          Finset.sum_le_sum fun l _ => hPerIndexHeightLe l
      _ = (∑ l : Fin n, formHeight2 (fun j : Fin (e + 1) => (P l).coeff j)) + n * (formHeight2 α + e * logK + e) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ exponentialPolynomialHeight e α P + n * formHeight2 α + n * e * logK + n * e := by simp only [exponentialPolynomialHeight]; nlinarith
  set X : ℝ := 1 + exponentialPolynomialHeight e α P + Real.log |(discr K : ℝ)| with hX
  have hTotalHeightNonneg : 0 ≤ exponentialPolynomialHeight e α P := by
    simp only [exponentialPolynomialHeight]; exact add_nonneg hAlphaFormHeightNonneg (Finset.sum_nonneg fun l _ => hP0 l)
  have hX1 : 1 ≤ X := by linarith
  set c2 : ℝ := 2 * ((n : ℝ) ^ 2 + 2) with hcBound3
  have hC2Nonneg : 0 ≤ c2 := by positivity
  set am : ℝ := (maxConstantUpTo A n d : ℝ) with ham
  have hamNonneg : 0 ≤ am := Nat.cast_nonneg _
  set C1 : ℝ := c2 * (n + 1 + n * e) + am with hOneLe2
  set c2_n_e : ℝ := c2 * n * e with hCTwoLe
  have hC2_n_eNonneg : 0 ≤ c2_n_e := by positivity
  have hFormHeightLe : formHeight2 α ≤ exponentialPolynomialHeight e α P := by
    simp only [exponentialPolynomialHeight]; have := Finset.sum_nonneg fun l (_ : l ∈ Finset.univ) => hP0 l; linarith
  have hbound : |(k : ℝ)| * formHeight2 ![α i / α j] ≤ C1 * X + c2_n_e * logK := by
    refine hVanishingSumBound.trans ?_
    have h1 : c2 * ∑ l, (formHeight2 ![(P l).eval (k : K)] + formHeight2 ![α l]) ≤
        c2 * (exponentialPolynomialHeight e α P + n * formHeight2 α + n * e * logK + n * e) := mul_le_mul_of_nonneg_left hSummedHeightLe hC2Nonneg
    have h2 : (n : ℝ) * formHeight2 α ≤ n * X := mul_le_mul_of_nonneg_left (by linarith) hNNonneg
    have h3 : (n : ℝ) * e ≤ n * e * X := le_mul_of_one_le_right (by positivity) hX1
    have h4 : exponentialPolynomialHeight e α P + n * formHeight2 α + n * e ≤ (1 + n + n * e) * X := by linarith
    have h5 : c2 * (exponentialPolynomialHeight e α P + n * formHeight2 α + n * e) ≤ c2 * ((1 + n + n * e) * X) :=
      mul_le_mul_of_nonneg_left h4 hC2Nonneg
    have hAmLe : am * (1 + Real.log |(discr K : ℝ)|) ≤ am * X := mul_le_mul_of_nonneg_left (by linarith) hamNonneg
    have e1 : c2 * (exponentialPolynomialHeight e α P + n * formHeight2 α + n * e * logK + n * e) =
        c2 * (exponentialPolynomialHeight e α P + n * formHeight2 α + n * e) + c2 * n * e * logK := by ring
    have e2 : C1 * X + c2_n_e * logK = c2 * ((1 + n + n * e) * X) + am * X + c2 * n * e * logK := by
      rw [hOneLe2, hCTwoLe]; ring
    rw [e2]
    linarith
  have hDiscBoundNonneg : (0 : ℝ) ≤ discBound d := Nat.cast_nonneg _
  have hfin : |(k : ℝ)| ≤ (discBound d : ℝ) * C1 * X + ((discBound d : ℝ) * c2_n_e) * logK := by
    have := mul_le_mul_of_nonneg_left hbound hDiscBoundNonneg
    have hDistrib : (discBound d : ℝ) * (C1 * X + c2_n_e * logK) = (discBound d : ℝ) * C1 * X + ((discBound d : ℝ) * c2_n_e) * logK := by ring
    linarith
  have habs := hLogIneq |(k : ℝ)| ((discBound d : ℝ) * C1 * X) ((discBound d : ℝ) * c2_n_e) hAbsKNonneg (by positivity) hfin
  have hcast : (exponentialZeroBoundConstant A discBound n e d : ℝ) = 2 * (discBound d : ℝ) * C1 + ((discBound d : ℝ) * c2_n_e) ^ 2 := by
    simp only [exponentialZeroBoundConstant, hOneLe2, hCTwoLe, hcBound3, ham]; push_cast; ring
  rw [hcast]
  have hsq : ((discBound d : ℝ) * c2_n_e) ^ 2 ≤ ((discBound d : ℝ) * c2_n_e) ^ 2 * X := le_mul_of_one_le_right (by positivity) hX1
  have hCoeffEq : (2 * (discBound d : ℝ) * C1 + ((discBound d : ℝ) * c2_n_e) ^ 2) * X =
      2 * ((discBound d : ℝ) * C1 * X) + ((discBound d : ℝ) * c2_n_e) ^ 2 * X := by ring
  rw [hCoeffEq]
  linarith

end ArithmeticCore.Roth2.Subspace2
