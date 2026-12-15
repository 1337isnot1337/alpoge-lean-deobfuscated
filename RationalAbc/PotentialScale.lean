import RationalAbc.RankEvaluation

/-!
# Dividing the potential estimates by the common scale

Write σ = √κ′. At Q = 100m³ the allowance εσJ absorbs both the
constant error 4 in the lattice inequality and the cost 3λJ/Q²
of a single congruence. Subtracting the upper and lower bounds
on the same defect gives the normalized balance inequality.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open scoped NNReal Real
open RationalAbcReading.LocalEstimate RationalAbcReading.UniformTransfer
open RationalAbcReading.WeightedCount.Support

noncomputable section

namespace RationalAbcReading.Preliminary

namespace Selection

namespace IntegerFrame

-- Project 11 · P.M98938 · lines 13–19
theorem height_eq_log (x : ℤ) : integerLogHeight x = Real.log (x.natAbs : ℝ) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [integerLogHeight]
  · have h1 : (1 : ℝ) ≤ |(x : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hx
    rw [integerLogHeight, max_eq_right h1, Nat.cast_natAbs, Int.cast_abs]

-- Project 11 · P.M98938 · lines 21–27
theorem sum_by_index {α : Type} (F : α → ℝ) :
    ∀ l : List α, ∑ i : Fin l.length, F l[i] = (l.map F).sum
  | [] => by simp
  | a :: l => by
    change ∑ i : Fin (l.length + 1), F (a :: l)[(i : ℕ)] = _
    rw [Fin.sum_univ_succ, List.map_cons, List.sum_cons, ← sum_by_index F l]
    simp

-- Project 11 · P.M98938 · lines 29–55
theorem potential_budget {A : ArithmeticData} {n b C m Q : ℕ} {S : SizeWitness A n} {J t : ℝ}
    (pre : Preconditions S b C J t Q) (hQ : Q = 100 * m ^ 3) :
    3 * ((S.lam : ℝ) / (Q : ℝ) ^ 2 * J) ≤ 1 / (1200 * (m : ℝ) ^ 6) * (√S.κ' * J) ∧
      4 ≤ 1 / (1200 * (m : ℝ) ^ 6) * (√S.κ' * J) := by
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · have := pre.large
      simp [hQ] at this
    · exact h
  have h100 : (100 : ℝ) ≤ Q := by exact_mod_cast pre.large
  have hJ : 0 < J := by linarith [pre.ranges.1]
  have hlam : 1 ≤ (S.lam : ℝ) := by linarith [pre.ranges.2.1]
  have hσ : 57 / 100 * (S.lam : ℝ) ≤ √S.κ' :=
    Real.le_sqrt_of_sq_le (by nlinarith [pre.num.mass.1, pre.num.mass.2.1])
  have scale : 57 / 100 * ((S.lam : ℝ) * J) ≤ √S.κ' * J := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hσ hJ.le
  have hJ₂ : (Q : ℝ) ^ 2 ≤ J := pre.power_le_J (by norm_num)
  have hQ₂ : (Q : ℝ) ^ 2 = 10000 * (m : ℝ) ^ 6 := by
    rw [show (Q : ℝ) = 100 * (m : ℝ) ^ 3 by exact_mod_cast hQ]
    ring
  rw [hQ₂] at hJ₂
  rw [hQ₂, one_div_mul_eq_div, le_div_iff₀ (by positivity), le_div_iff₀ (by positivity)]
  refine ⟨?_, by nlinarith⟩
  calc 3 * ((S.lam : ℝ) / (10000 * (m : ℝ) ^ 6) * J) * (1200 * (m : ℝ) ^ 6)
      = 9 / 25 * ((S.lam : ℝ) * J) := by field_simp; ring
    _ ≤ _ := by nlinarith

-- Project 11 · P.M98938 · lines 57–69
theorem normalize_balance {κ : Type} [Fintype κ] (height cost g : κ → ℝ)
    {σ J γ R I Ψ₁ Ψ₂ E ε : ℝ} (hσ : 0 < σ) (hJ : 0 < J)
    (lower : ∑ i, (height i * (g i * σ) * R - cost i) ≤ I)
    (upper : I ≤ γ * σ * J * R - Ψ₁ - Ψ₂ + E) (hE : E ≤ ε * (σ * J)) :
    ((∑ i, height i / J * g i) - γ) * R ≤
      ∑ i, cost i / (σ * J) - Ψ₁ / (σ * J) - Ψ₂ / (σ * J) + ε := by
  have hc : 0 < σ * J := mul_pos hσ hJ
  have eA : ∑ i, height i * (g i * σ) * R = σ * J * ((∑ i, height i / J * g i) * R) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  rw [Finset.sum_sub_distrib, eA] at lower
  rw [← Finset.sum_div, ← sub_div, ← sub_div, ← sub_le_iff_le_add, le_div_iff₀ hc]
  linarith

end IntegerFrame

end Selection

end RationalAbcReading.Preliminary
