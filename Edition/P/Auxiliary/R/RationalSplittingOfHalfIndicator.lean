/- Reading edition
Splits a counting tensor into three rational pieces using an approximation and integer
rounding, bounds absolute sums by card powers, and verifies the resulting split satisfies
the required size bounds.
-/

module

public import P.Auxiliary.G.GridTensorContractionsAndDiagonalCosts

@[expose] public section

open Finset

namespace AuxiliaryTheory

open TensorWordExpansion

namespace ThreeStepRestriction

variable {Q : Type} [Fintype Q] [DecidableEq Q]

def indeterminateValues2 (D : (CellSide → Q) → ℚ) (Z : (CellSide → Q) → ℤ) : Fin 3 → (CellSide → Q) → ℚ :=
  ![(2 : ℚ) • D, fun z => oppositeSideDelta Q z - 2 * D z - 2 * Z z, fun z => 2 * Z z]

omit [DecidableEq Q] in
theorem sum_abs_le_card_pow {T : (CellSide → Q) → ℚ} {t : ℝ} (h : ∀ z, |(T z : ℝ)| ≤ t) :
    ∑ z, |(T z : ℝ)| ≤ (Fintype.card Q : ℝ) ^ 4 * t := by
  simpa using sum_le_card_nsmul univ _ t fun z _ => h z

theorem split_satisfies_bounds (hQ : 2 ≤ Fintype.card Q) {K : ℕ} {D : (CellSide → Q) → ℚ} {Z : (CellSide → Q) → ℤ}
    (hE : ∀ z, |(oppositeSideDelta Q z : ℝ) / 2 - D z - Z z| ≤ 1 / (Fintype.card Q : ℝ) ^ 6)
    (hD : ∀ z, |(D z : ℝ)| ≤ (Fintype.card Q : ℝ) ^ K) :
    Split2 (indeterminateValues2 D Z) (1 / Fintype.card Q) ((Fintype.card Q : ℝ) ^ (K + 7)) := by
  have hc : (2 : ℝ) ≤ Fintype.card Q := by exact_mod_cast hQ
  generalize hBoundEq3 : (Fintype.card Q : ℝ) = c at *
  have hc1 : 1 ≤ c := by linarith
  have hK : 1 ≤ c ^ K := one_le_pow₀ hc1
  have hPowLe : c ^ 4 * (8 * c ^ K) ≤ c ^ (K + 7) := by
    have : 8 ≤ c ^ 3 := le_trans (by norm_num) (pow_le_pow_left₀ zero_le_two hc 3)
    calc c ^ 4 * (8 * c ^ K) ≤ c ^ 4 * (c ^ 3 * c ^ K) := by gcongr
      _ = _ := by ring
  have hW : ∀ z, |(oppositeSideDelta Q z : ℝ)| ≤ 1 := fun z => by
    unfold oppositeSideDelta
    split_ifs <;> simp
  refine ⟨funext fun z => ?_, fun z => ⟨Z z, rfl⟩, ?_, ?_, one_le_pow₀ hc1, ?_, ?_⟩
  · simp only [indeterminateValues2, Matrix.cons_val, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · refine (sum_abs_le_card_pow (t := 2 * (1 / c ^ 6)) fun z => ?_).trans ?_
    · have := abs_le.1 (hE z)
      simp only [indeterminateValues2, Matrix.cons_val]
      push_cast
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · rw [hBoundEq3]
      field_simp
      exact hc
  · exact (div_le_one (by linarith)).2 hc1
  · refine (sum_abs_le_card_pow (t := 8 * c ^ K) fun z => ?_).trans (hBoundEq3 ▸ hPowLe)
    have := abs_le.1 (hD z)
    simp only [indeterminateValues2, Matrix.cons_val, Pi.smul_apply, smul_eq_mul]
    push_cast
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · refine (sum_abs_le_card_pow (t := 8 * c ^ K) fun z => ?_).trans (hBoundEq3 ▸ hPowLe)
    have h1 := abs_le.1 (hD z)
    have h2 := abs_le.1 (hW z)
    have h3 := abs_le.1 ((hE z).trans ((div_le_one (by positivity)).2 (one_le_pow₀ hc1)))
    simp only [indeterminateValues2, Matrix.cons_val]
    push_cast
    exact abs_le.2 ⟨by linarith, by linarith⟩

theorem power_constant_le_half {c : ℝ} {K : ℕ} (hc : 2 * 3 ^ (2 * K + 1 + 2) ≤ c) :
    3 ^ (2 * K + 1 + 2) * (1 / c) ^ (2 * K + 1) * (c ^ K) ^ 2 ≤ 1 / 2 := by
  have h0 : 0 < c := lt_of_lt_of_le (by positivity) hc
  have : (1 / c) ^ (2 * K + 1) * (c ^ K) ^ 2 = 1 / c := by
    rw [one_div_pow, ← pow_mul, mul_comm K, pow_succ]
    field_simp
  rw [mul_assoc, this, mul_one_div, div_le_iff₀ h0]
  linarith

end ThreeStepRestriction

end AuxiliaryTheory
