/- Reading edition
Bounds the positive weight excess over a finite place set by the plain sum of profile
values and by a factor two smaller than the cardinality, plus a telescoping comparison
between successive layers.
-/

module
public import P.AuxiliaryBounds.P.ProjectiveFiltrationWeightProfiles

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone.PiecewiseExcess

variable {p : ℕ} [Fact p.Prime] (N : Finset (OnePoint (ZMod p)))

theorem card_mul_excess_le (d : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (m : ℕ) {μ : ℝ} (hμ : 0 < μ)
    (hk : 3 ≤ N.card) :
    (N.card : ℝ) * positiveWeightExcess N d m μ ≤ (N.card - 2) * ∑ v ∈ N, (d v m μ : ℝ) := by
  have hk' : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
  have hD : 0 ≤ ∑ v ∈ N, (d v m μ : ℝ) := Finset.sum_nonneg fun v _ => NNReal.coe_nonneg _
  set X : ℝ := (∑ v ∈ N, (2 * min (d v m μ : ℝ) μ - d v m μ)) - 2 * μ with hX
  have hg : (positiveWeightExcess N d m μ : ℝ) = max X 0 := by
    simp only [positiveWeightExcess, Real.coe_toNNReal', hX]
  rw [hg]
  rcases le_total X 0 with h | h
  · rw [max_eq_right h]
    nlinarith
  · rw [max_eq_left h]
    have h1 : X ≤ (∑ v ∈ N, (d v m μ : ℝ)) - 2 * μ := by
      have : ∑ v ∈ N, (2 * min (d v m μ : ℝ) μ - d v m μ) ≤ ∑ v ∈ N, (d v m μ : ℝ) :=
        Finset.sum_le_sum fun v _ => by
          have := min_le_left (d v m μ : ℝ) μ
          linarith
      linarith
    have h2 : X ≤ (N.card - 2) * μ := by
      have : ∑ v ∈ N, (2 * min (d v m μ : ℝ) μ - d v m μ) ≤ ∑ _v ∈ N, μ :=
        Finset.sum_le_sum fun v _ => by
          rcases le_total (d v m μ : ℝ) μ with h' | h'
          · rw [min_eq_left h']
            linarith
          · rw [min_eq_right h']
            linarith
      rw [Finset.sum_const, nsmul_eq_mul] at this
      linarith
    have h3 : (N.card - 2 : ℝ) * X ≤ (N.card - 2) * ((∑ v ∈ N, (d v m μ : ℝ)) - 2 * μ) :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    nlinarith

theorem excess_le_sum (d : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (m : ℕ) {μ : ℝ} (hμ : 0 < μ) (hk : 3 ≤ N.card) :
    (positiveWeightExcess N d m μ : ℝ) ≤ ∑ v ∈ N, (d v m μ : ℝ) := by
  have h := card_mul_excess_le N d m hμ hk
  have hk' : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
  have hD : 0 ≤ ∑ v ∈ N, (d v m μ : ℝ) := Finset.sum_nonneg fun v _ => NNReal.coe_nonneg _
  have hg : 0 ≤ (positiveWeightExcess N d m μ : ℝ) := NNReal.coe_nonneg _
  nlinarith

theorem sum_gaps_le_sum_sums_diff {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {μ : ℝ}
    (hac : ∀ v j, c v j μ ≤ a v j μ ∧ a v (j + 1) μ ≤ c v j μ) (j : ℕ) :
    (∑ v ∈ N, ((a v j μ : ℝ) - c v j μ)) + ∑ v ∈ N, ((a v (j + 1) μ : ℝ) - c v (j + 1) μ) ≤
      (∑ v ∈ N, ((a v j μ : ℝ) + c v j μ)) - ∑ v ∈ N, ((a v (j + 1) μ : ℝ) + c v (j + 1) μ) := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  have h := (hac v j).2
  have h' : (a v (j + 1) μ : ℝ) ≤ c v j μ := by exact_mod_cast h
  linarith

end ZeroEstimates.Cone.PiecewiseExcess
