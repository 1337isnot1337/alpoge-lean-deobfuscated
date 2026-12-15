/- Reading edition
Extracts a lower bound on the system size, two bounds on the scaled rounding margin and a
logarithmic grid estimate from the size conditions.
-/

import P.ExplicitBounds.D.DiscreteRuleProofObligations

open scoped NNReal BigOperators
noncomputable section
namespace ArithBounds.DiscreteRules
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

variable [Size2]

theorem size_and_rounding_margin_bounds {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}
    (hL : SizeConditions ι κ φ n s k) (hk : 1 ≤ k) :
    (24 : ℝ) ≤ Size2.sz k ∧ 2 / (Size2.sz k : ℝ) ≤ PrimeDefectBounds.errorScale k / k ∧ PrimeDefectBounds.errorScale k /
        k ≤ 1 / 12 ∧
    (k + 1 : ℝ) * Real.log ((PrimeDefectBounds.gridBound (Fintype.card ι) n k s + 2) *
        (k + 1)) + 2 ≤ PrimeDefectBounds.errorScale k / k * Size2.sz k := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hOneLeKCube : (1:ℝ) ≤ (k:ℝ) ^ 3 := one_le_pow₀ hk'
  have he : PrimeDefectBounds.errorScale k / k = 1 / (12 * (k:ℝ) ^ 3) := by unfold PrimeDefectBounds.errorScale; ring
  have hpos : (0:ℝ) < 12 * (k:ℝ) ^ 3 := by positivity
  have hCubeLeSize : 24 * (k:ℝ) ^ 3 ≤ Size2.sz k :=
      by exact_mod_cast (show 24 * k ^ 3 ≤ Size2.sz k by have := Size2.hundred_le_lam k; omega)
  refine ⟨by nlinarith, ?_, ?_, hL.log⟩
  · rw [he, div_le_div_iff₀ (by linarith) hpos]; nlinarith
  · rw [he, div_le_div_iff₀ hpos (by norm_num)]; nlinarith










end ArithBounds.DiscreteRules
