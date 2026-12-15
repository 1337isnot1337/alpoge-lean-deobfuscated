import RationalAbc.LocalEstimate.WindowCoefficients
import RationalAbc.IntegralMoment

/-!
# Finding a column with small loss

A window of side W inside the triangle s + d ≤ 4R has W² entries.
If all losses are nonnegative and their sum is at most E, at least
one window entry is at most E/W². The lost length here measures how
far attainable values at one fall short of a prescribed subspace.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open scoped NNReal
open RationalAbcReading.LocalGeometry.LinearSystems
open SubmoduleModel Coordinates.GaussianGrid ValuedSpace LatticeFiltration
noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation
open WeightWindow
variable {K : Type} [Field K] {M : ValuedSpace.{0} K}

-- Project 11 · P.M17080 · lines 16–43
theorem small_entry {c : ℕ → ℕ → ℝ} (hc : ∀ s d, 0 ≤ c s d) {T s₀ W : ℕ} (hW : 0 < W) (hT : s₀ + 2 * W ≤ T)
    {S : ℝ} (hS : ∑ t ∈ Finset.range T, ∑ s ∈ Finset.range (t + 1), c s (t + 1 - s) ≤ S) :
    ∃ a < W, ∃ u < W, (W : ℝ) ^ 2 * c (s₀ + a) (u + 1) ≤ S := by
  by_contra hcon
  push Not at hcon
  have ne : (Finset.range W).Nonempty := Finset.nonempty_range_iff.2 hW.ne'
  have h₁ : ∑ _a ∈ Finset.range W, ∑ _u ∈ Finset.range W, S <
      ∑ a ∈ Finset.range W, ∑ u ∈ Finset.range W, (W : ℝ) ^ 2 * c (s₀ + a) (u + 1) :=
    Finset.sum_lt_sum_of_nonempty ne fun a ha => Finset.sum_lt_sum_of_nonempty ne fun u hu =>
      hcon a (Finset.mem_range.1 ha) u (Finset.mem_range.1 hu)
  have h₂ : ∑ a ∈ Finset.range W, ∑ u ∈ Finset.range W, c (s₀ + a) (u + 1) ≤ S := by
    refine le_trans ?_ hS
    simp only [Finset.range_eq_Ico]
    rw [← Finset.sum_Ico_Ico_comm]
    calc ∑ a ∈ Finset.Ico 0 W, ∑ u ∈ Finset.Ico 0 W, c (s₀ + a) (u + 1)
        = ∑ s ∈ Finset.Ico s₀ (W + s₀), ∑ u ∈ Finset.range W, c s (u + 1) := by
          rw [← Finset.range_eq_Ico, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
      _ ≤ ∑ s ∈ Finset.Ico s₀ (W + s₀), ∑ t ∈ Finset.Ico s T, c s (t + 1 - s) := by
          refine Finset.sum_le_sum fun s hs => ?_
          have hs := Finset.mem_Ico.1 hs
          rw [Finset.sum_Ico_eq_sum_range]
          refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega : W ≤ T - s))
            fun u _ _ => hc _ _).trans_eq (Finset.sum_congr rfl fun u _ => ?_)
          rw [show s + u + 1 - s = u + 1 by omega]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico (by omega) (by omega))
          fun s _ _ => Finset.sum_nonneg fun t _ => hc _ _
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum] at h₁
  nlinarith [sq_nonneg (W : ℝ)]

-- Project 11 · P.M17080 · lines 45–56
-- The reflected level is 1 − m because each integral step uses a closed lower endpoint.
structure IntegralTriple (M : ValuedSpace.{0} K) where
  x₀ : M.UnitFiltration
  x' : M.UnitFiltration
  x₁ : M.UnitFiltration
  R : ℕ
  int₀ : IntegralLevels x₀ R
  intInf : IntegralLevels x' R
  int₁ : IntegralLevels x₁ R
  compl : ∀ m : ℤ, IsCompl (x₀.step m) (x'.step (1 - m))

namespace IntegralTriple
variable (T : IntegralTriple M)

-- Project 11 · P.M17080 · lines 71–76, 79–85
def A (i : ℕ) : M.Sub Unit := T.x₀.step (T.R - i)
def A' (i : ℕ) : M.Sub Unit := T.x'.step (T.R - i)
def P (l : ℤ) : M.Sub Unit := T.x₁.step l

theorem mono_A : Monotone T.A := fun i j h => T.x₀.anti (by gcongr)
theorem mono_A' : Monotone T.A' := fun i j h => T.x'.anti (by gcongr)

theorem entry_eq_bot {e i : ℕ} (he : e ≤ 2 * T.R) (hi : i < e) : T.A i ⊓ T.A' (e - 1 - i) = ⊥ := by
  have h := (T.compl (T.R - i)).inf_eq_bot
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at h
  refine le_bot_iff.1 ((inf_le_inf_left _ (T.x'.anti ?_)).trans h.le)
  have : e - 1 - i + i + 1 ≤ 2 * T.R := by omega
  have : ((e - 1 - i : ℕ) : ℝ) + i + 1 ≤ 2 * T.R := by exact_mod_cast this
  linarith

-- Project 11 · P.M17080 · lines 141–143
def columnLoss (s d : ℕ) : ℝ := subspaceLength (T.P (T.R - s)) - subspaceLength (values T.A T.A' T.P (2 * T.R + d) (T.R - s))

theorem columnLoss_nonneg (s d : ℕ) : 0 ≤ T.columnLoss s d := sub_nonneg.2 (length_mono (values_le _ _))

/-- The triangular sum used in the first line of P.M17080 lines 186–191. -/
def lossSum : ℝ :=
  ∑ t ∈ Finset.range (4 * T.R), ∑ s ∈ Finset.range (t + 1), T.columnLoss s (t + 1 - s)

theorem small_column {E : ℝ} (bound : T.lossSum ≤ E) {s₀ W : ℕ}
    (hW : 0 < W) (hT : s₀ + 2 * W ≤ 4 * T.R) :
    ∃ a < W, ∃ u < W, (W : ℝ) ^ 2 * T.columnLoss (s₀ + a) (u + 1) ≤ E :=
  small_entry T.columnLoss_nonneg hW hT bound

end IntegralTriple

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation
