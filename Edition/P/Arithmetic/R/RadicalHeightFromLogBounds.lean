/- Reading edition
Converts logarithmic radical height bounds with reciprocal integer errors into
multiplicative height bounds for every positive error, treating degrees below two
separately.
-/

module
public import P.Arithmetic.P.PolynomialValueReductionStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.PolynomialValues2
open Polynomial

private lemma one_le_cast_naturalRadical (m : ℕ) : (1 : ℝ) ≤ (StatementData.abcRadical m : ℝ) := by
  have h : 0 < StatementData.abcRadical m := by
    unfold StatementData.abcRadical
    exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  exact_mod_cast h

private lemma one_le_max_abs_of_ne_zero (a b : ℤ) (hb : b ≠ 0) : (1 : ℝ) ≤ max |(a : ℝ)| |(b : ℝ)| := by
  have h : (1 : ℝ) ≤ |(b : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hb
  exact le_max_of_le_right h

private lemma one_div_ceil_inv_add_one_le (ε : ℝ) (hε : 0 < ε) : 1 / ((⌈1 / ε⌉₊ : ℝ) + 1) ≤ ε := by
  have ht : 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil _
  have h1 : 1 ≤ (⌈1 / ε⌉₊ : ℝ) * ε := (div_le_iff₀ hε).mp ht
  rw [div_le_iff₀ (by positivity)]
  nlinarith

private lemma one_add_log_le_mul_log (H : ℝ) (hH : 2 ≤ H) : 1 + Real.log H ≤ (1 + 1 / Real.log 2) * Real.log H := by
  have hLogTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hle : Real.log 2 ≤ Real.log H := Real.log_le_log (by norm_num) hH
  have h : 1 ≤ Real.log H / Real.log 2 := (one_le_div hLogTwo).mpr hle
  have e : (1 + 1 / Real.log 2) * Real.log H = Real.log H + Real.log H / Real.log 2 := by ring
  rw [e]
  linarith

theorem radical_height_of_log_bounds : RadicalHeightOfLogBounds := by
  intro imported_bound_spec q ε hε
  rcases lt_or_ge q 2 with hq | hq
  · refine ⟨0, ?_⟩
    intro f _ _ H _ _ a b _ hNonzero
    have hb : b ≠ 0 := left_ne_zero_of_mul hNonzero
    have hExp : (q : ℝ) - 1 - ε ≤ 0 := by
      have : (q : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp hq
      linarith
    calc max |(a : ℝ)| |(b : ℝ)| ^ ((q : ℝ) - 1 - ε) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (one_le_max_abs_of_ne_zero a b hb) hExp
      _ ≤ H ^ (0 : ℝ) * (StatementData.abcRadical (b * ArithmeticResults.homogenizedEval2 f a b).natAbs : ℝ) := by
          rw [Real.rpow_zero, one_mul]
          exact one_le_cast_naturalRadical _
  · obtain ⟨A', hA', hSAux⟩ := imported_bound_spec q ⌈1 / ε⌉₊ hq
    refine ⟨q * A' * (1 + 1 / Real.log 2), ?_⟩
    intro f hsep hdeg H hH hcoeff a b hab hNonzero
    have hb : b ≠ 0 := left_ne_zero_of_mul hNonzero
    have hM := one_le_max_abs_of_ne_zero a b hb
    have hMemRadical := one_le_cast_naturalRadical (b * ArithmeticResults.homogenizedEval2 f a b).natAbs
    have hDeltaEps := one_div_ceil_inv_add_one_le ε hε
    set M := max |(a : ℝ)| |(b : ℝ)|
    set δ := 1 / ((⌈1 / ε⌉₊ : ℝ) + 1)
    set A := (q : ℝ) * A' * (1 + 1 / Real.log 2) with hADef
    set R := (StatementData.abcRadical (b * ArithmeticResults.homogenizedEval2 f a b).natAbs : ℝ)
    have hDeltaNonneg : 0 ≤ δ := by positivity
    have hLogM2 : 0 ≤ Real.log M := Real.log_nonneg hM
    have hLogTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hLogHLe : 0 ≤ Real.log H := (Real.log_pos (by linarith)).le
    have hLogBound3 : 0 ≤ Real.log R := Real.log_nonneg hMemRadical
    have hNonneg : 0 ≤ A := by positivity
    have hB : ∀ i, Real.log (max 1 |(f.coeff i : ℝ)|) ≤ Real.log H := fun i =>
      Real.log_le_log (lt_max_of_lt_left one_pos) (max_le (by linarith) (hcoeff i))
    have key : ((q : ℝ) - 1 - ε) * Real.log M ≤ A * Real.log H + Real.log R := by
      have hs : ((q : ℝ) - 1 - ε) * Real.log M ≤ ((q : ℝ) - 1 - δ) * Real.log M :=
        mul_le_mul_of_nonneg_right (by linarith) hLogM2
      have hLogNonneg3 : 0 ≤ A * Real.log H := mul_nonneg hNonneg hLogHLe
      rcases le_or_gt (A' * (1 + Real.log H)) (Real.log M) with hPowLe | hUpper
      · have h := hSAux f hdeg hsep (Real.log H) hB a b hab hNonzero hPowLe
        linarith
      · have h1 : ((q : ℝ) - 1 - δ) * Real.log M ≤ q * Real.log M :=
          mul_le_mul_of_nonneg_right (by linarith) hLogM2
        have h2 : (q : ℝ) * Real.log M ≤ q * (A' * (1 + Real.log H)) :=
          mul_le_mul_of_nonneg_left hUpper.le (Nat.cast_nonneg q)
        have h3 : (q : ℝ) * A' * (1 + Real.log H) ≤ (q : ℝ) * A' * ((1 + 1 / Real.log 2) * Real.log H) :=
          mul_le_mul_of_nonneg_left (one_add_log_le_mul_log H hH) (mul_nonneg (Nat.cast_nonneg q) hA')
        have e1 : (q : ℝ) * (A' * (1 + Real.log H)) = (q : ℝ) * A' * (1 + Real.log H) := by ring
        have e2 : (q : ℝ) * A' * ((1 + 1 / Real.log 2) * Real.log H) = A * Real.log H := by
          rw [hADef]; ring
        linarith
    have hMPos : 0 < M := by linarith
    have hPositive : 0 < H := by linarith
    have hPos2 : 0 < R := by linarith
    rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos hMPos _) (mul_pos (Real.rpow_pos_of_pos hPositive _) hPos2),
      Real.log_rpow hMPos, Real.log_mul (Real.rpow_pos_of_pos hPositive _).ne' hPos2.ne', Real.log_rpow hPositive]
    exact key

end ArithmeticCore.PolynomialValues2
