/- Reading edition
Proves that a strict valuation bound holding on a generating set persists for elements of
the budgeted span, then applies it to prove a bound under weight normalization.
-/

import P.SurfaceInequalities.F.FrameReductionStatements

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame

open Module ValuedFunctionFields NumberField Coordinates4 Polynomial Val
open scoped NNReal Classical

private theorem valuation_lt_of_mem_span {K : Type} [Field K] [Algebra Qbar K] {β : Valuation Qbar ℝ≥0} {μ : Valuation K ℝ≥0}
    (h : ∀ a, μ (algebraMap Qbar K a) = β a) {A : Set K} {y : ℝ≥0} (hy : y ≠ 0) (z : K) (hA : ∀ a ∈ A, μ (z * a) < y)
    {φ : K} (hφ : φ ∈ linearCombinations (valuationReal β) A) : μ (z * φ) < y := by
  obtain ⟨n, c, q, h1, rfl⟩ := hφ
  rw [Finset.mul_sum]
  refine μ.map_sum_lt hy fun i _ => ?_
  rw [mul_smul_comm, Algebra.smul_def, map_mul, h]
  exact (mul_le_of_le_one_left' (mod_cast (h1 i).2)).trans_lt (hA _ (h1 i).1)

theorem weight_normalized_restriction_bound : ObstructionRadiiReduction := by
  rintro T hF K _ _ _ X s b hb β g ν n₀ _ G q hn ⟨m, rfl⟩ hq hG η ⟨h1, h2⟩
  have cs : ∀ {c ρ μ}, 0 < ρ → IsGaussValuationAt β X.x c ρ μ → ∀ a, μ (algebraMap Qbar K a) = β a := fun {c ρ μ} hρ hμ a => by
    have := hμ (C a)
    rw [aeval_C, (T.poly Qbar β c ρ hρ).const] at this
    exact_mod_cast this
  have hIndexEq : 2 * n₀ + (2 * m + 1) - 1 = 2 * (n₀ + m) := by omega
  have hIndexMem : 2 * n₀ + (2 * m + 1) - 1 ∈ auxiliaryWeights n₀ (2 * m + 1) := by
    simp only [auxiliaryWeights, Finset.mem_insert, true_or, or_true]
  have r2 : η ∈ X.R 2 0 := by
    obtain ⟨n, c, e, h, rfl⟩ := h1
    exact (hG.controlled_approx_of_same_point 2 (by simp [auxiliaryWeights])).1.le (sum_mem fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span (h i).1))
  have lo : ∀ c, ∀ ρ > 0, ∀ μ, IsGaussValuationAt β X.x c ρ μ → μ η * ρ ^ 2 ≤ 1 := fun c ρ hρ μ hμ => by
    lift ρ to ℝ≥0 using hρ.le
    have p : 0 < ρ ^ 2 := pow_pos hρ 2
    have : μ η ≤ 1 / ρ ^ 2 := le_of_forall_gt fun y hy => one_mul η ▸ valuation_lt_of_mem_span (cs hρ hμ) (zero_le.trans_lt hy).ne' 1 (by
      rintro _ ⟨j, rfl⟩
      rw [one_mul]
      exact lt_of_le_of_lt ((le_div_iff₀ p).mpr (mod_cast hG.low 2 (by simp [auxiliaryWeights]) j c ρ hρ μ hμ)) hy) h1
    exact_mod_cast (le_div_iff₀ p).mp this
  have hEtaPowMem : η ^ (n₀ + m) ∈ X.R (2 * n₀ + (2 * m + 1) - 1 : ℕ) 0 := hIndexEq ▸ (hF K X).2.1 2 _ η r2
  obtain ⟨n1, hn1Spec⟩ := hG.controlled_approx_of_same_point _ hIndexMem
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun Qbar).mp (n1.ge hEtaPowMem)
  have t1 : maxPairwiseEqualityExponent (valuationReal β) X b (2 * n₀ + (2 * m + 1) - 1) (η ^ (n₀ + m)) ≤ 1 := Real.iSup_le (fun π => by
    rcases (β (b π.1 - b π.2)).coe_nonneg.eq_or_lt with h | h
    · rw [auxiliaryImage, show valuationReal β (b π.1 - b π.2) = 0 from h.symm, zero_div, zero_pow (by omega), mul_zero]
      exact zero_le_one
    · obtain ⟨μ, m1, hMuSpec14⟩ := T.above2 Qbar K X s b hb β _ _ hEtaPowMem (b π.1) _ h
      refine hMuSpec14.trans ?_
      rw [hIndexEq, map_pow, NNReal.coe_pow, pow_mul, ← mul_pow]
      exact pow_le_one₀ (by positivity) (lo _ _ h μ m1)) zero_le_one
  have c1 : η ^ (n₀ + m) ∈ linearCombinations (valuationReal β) (.range (G (2 * n₀ + (2 * m + 1) - 1))) := ⟨_, a, _, fun i => ⟨⟨i, rfl⟩, by
    have := (le_ciSup (Finite.bddAbove_range fun i => valuationReal β (a i)) i).trans (hn1Spec a).1
    rw [ha, Real.exp_zero, one_mul] at this
    exact this.trans t1⟩, ha.symm⟩
  refine ⟨r2, fun i => ?_⟩
  obtain ⟨Z, hZSpec⟩ := hG.thin i
  refine Z.finite_toSet.subset fun ρ ⟨hρ, h⟩ => by_contra fun hz => h.not_gt ?_
  obtain ⟨μ, m1, hMuSpec14⟩ := T.above2 Qbar K X s b hb β 2 η r2 (b i) ρ hρ
  obtain ⟨hFibreFirst, hFibreSecond⟩ := hZSpec ρ hρ hz μ m1
  have l1 := fun w hw j => hG.low w hw j _ ρ hρ μ m1
  lift ρ to ℝ≥0 using hρ.le
  have p : 0 < ρ ^ (2 * (n₀ + m + 1)) := pow_pos hρ _
  have hInvNe := (one_div_pos.mpr p).ne'
  have k := valuation_lt_of_mem_span (cs hρ m1) hInvNe η (by
    rintro _ ⟨j, rfl⟩
    refine one_mul (η * _) ▸ valuation_lt_of_mem_span (cs hρ m1) hInvNe 1 ?_ (h2 j)
    rintro _ ((⟨i, i', l, rfl⟩ | ⟨i, l, hi, rfl⟩) | ⟨i, rfl⟩) <;>
      simp only [one_mul, lt_div_iff₀ p, Algebra.smul_def, map_mul, cs hρ m1, ← NNReal.coe_lt_coe] <;> push_cast
    · exact lt_of_eq_of_lt (by ring) (mul_lt_one_of_nonneg_of_lt_one_left (by positivity)
        (hFibreFirst n₀ (by simp [auxiliaryWeights]) i i') (l1 (2 * m + 1) (by simp [auxiliaryWeights]) l))
    · refine lt_of_eq_of_lt ?_ (mul_lt_one_of_nonneg_of_lt_one_left (by positivity) (hFibreSecond i hi)
        (l1 _ hIndexMem l))
      rw [show (ρ : ℝ) ^ (2 * n₀ + (2 * m + 1) - 1) = ρ ^ (2 * (n₀ + m)) by rw [hIndexEq]]
      ring
    · exact lt_of_eq_of_lt (by ring) (mul_lt_one_of_nonneg_of_lt_one_left (β q).coe_nonneg hq
        (l1 (2 * n₀ + (2 * m + 1) + 1) (by simp [auxiliaryWeights]) i))) c1
  rw [lt_div_iff₀ p, ← pow_succ', map_pow, pow_mul, ← mul_pow, pow_lt_one_iff (by omega)] at k
  exact hMuSpec14.trans_lt (mod_cast k)

end ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame
