import Mathlib.Analysis.Real.Pi.Bounds
import RationalAbc.FirstPrimeBounds
import RationalAbc.RankAtoms

/-!
# Controlling a Gaussian cut

One active weight of size at least 1/2 supplies a diagonal Gram
term of size κ′/4. Consequently the standard deviation is large
enough to control both the smoothing error and the price of moving
the cut. All estimates in this file are numerical.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open scoped NNReal Real
open RationalAbcReading.LocalEstimate RationalAbcReading.UniformTransfer
open RationalAbcReading.WeightedCount.Support

noncomputable section

namespace RationalAbcReading.Preliminary

namespace Selection

variable {A : ArithmeticData} {T : RuleSystem} {S : SizeWitness A T.n}
  {b C Q : ℕ} {J t : ℝ}

-- Project 11 · P.M88351 · lines 135–143
def gramVariance {σ : Type} [Fintype σ] [DecidableEq σ] {n : ℕ}
    (κ : ℝ) (a : σ × Fin n → ℝ≥0) : ℝ :=
  ∑ x, ∑ y, (a x : ℝ) * Exchange.gramKernel σ n κ x y * a y

-- Project 11 · P.M60317 · lines 233–242, 263–270
theorem weight_sum (bounds : FrameBounds T Q) {s t : WittCoordIdx T.dep → ℝ≥0}
    (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1) :
    ∑ x, (weights (n := T.n) T.dep s t x : ℝ) ≤ 2 * Q := by
  have hc : (Fintype.card (WittCoordIdx T.dep) : ℝ) ≤ Q := by exact_mod_cast bounds.count
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ _α : Label T.dep, (1 : ℝ) := by
      apply Finset.sum_le_sum
      rintro ⟨β, b⟩ _
      let i : Fin T.n := ⟨depthOf β, lt_of_lt_of_le β.2 (bounds.depth _).2⟩
      have eq : ∀ j : Fin T.n, (j : ℕ) = depthOf β ↔ j = i :=
        fun j => ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
      rw [Finset.sum_eq_single i]
      · cases b
        · simpa [weights, eq] using (hst β).1
        · simpa [weights, eq] using (hst β).2
      · intro j _ hji
        simp [weights, eq, hji]
      · simp
    _ = 2 * Fintype.card (WittCoordIdx T.dep) := by simp [Label, Fintype.card_prod]; ring
    _ ≤ 2 * Q := by linarith

-- Project 11 · P.M17587 · line 35
-- Project 11 · P.M88351 · lines 45–65
theorem weight_variance (bounds : FrameBounds T Q) {κ : ℝ} (hκ : 0 ≤ κ)
    {s t : WittCoordIdx T.dep → ℝ≥0} (hw : ∃ β, 1 / 2 ≤ s β ∨ 1 / 2 ≤ t β) :
    κ / 4 ≤ gramVariance κ (weights (n := T.n) T.dep s t) := by
  let a := weights (n := T.n) T.dep s t
  have hnn : ∀ x y, 0 ≤ (a x : ℝ) * Exchange.gramKernel (Label T.dep) T.n κ x y * a y :=
    fun x y => by
      have : 0 ≤ Exchange.gramKernel (Label T.dep) T.n κ x y := by
        unfold Exchange.gramKernel
        split_ifs <;> positivity
      positivity
  obtain ⟨β, hβ⟩ := hw
  have hj : depthOf β < T.n := lt_of_lt_of_le β.2 (bounds.depth _).2
  obtain ⟨x₀, hx₀, hg⟩ : ∃ x₀ : Label T.dep × Fin T.n, 1 / 2 ≤ a x₀ ∧
      κ ≤ Exchange.gramKernel (Label T.dep) T.n κ x₀ x₀ := by
    have hdiag : ∀ b, κ ≤ Exchange.gramKernel (Label T.dep) T.n κ
        ((β, b), ⟨_, hj⟩) ((β, b), ⟨_, hj⟩) := fun b => by
      simp [Exchange.gramKernel]
      nlinarith
    rcases hβ with hβ | hβ
    exacts [⟨((β, false), ⟨_, hj⟩), by simpa [a, weights] using hβ, hdiag _⟩,
      ⟨((β, true), ⟨_, hj⟩), by simpa [a, weights] using hβ, hdiag _⟩]
  have hterm := (Finset.single_le_sum (fun y _ => hnn x₀ y) (Finset.mem_univ x₀)).trans
    (Finset.single_le_sum (f := fun x => ∑ y, _) (fun x _ => Finset.sum_nonneg fun y _ => hnn x y)
      (Finset.mem_univ x₀))
  have hx : (1 / 2 : ℝ) ≤ a x₀ := by exact_mod_cast hx₀
  refine le_trans ?_ hterm
  calc
    _ = (1 / 2 : ℝ) * κ * (1 / 2) := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul hx hg hκ (by positivity)) hx (by norm_num) (mul_nonneg (by positivity) (hκ.trans hg))

-- Project 11 · P.M20073 · lines 136–150
-- Project 11 · P.M88351 · lines 166–173
theorem comparison_error (pre : Preconditions S b C J t Q) {u : ℝ}
    (hu : u ≤ 2 * Q) : S.comparisonError * u ≤ (S.lam : ℝ) / (Q : ℝ) ^ 52 := by
  obtain ⟨e0, e1⟩ := pre.num.comparisonError
  have hQ : (100 : ℝ) ≤ Q := by exact_mod_cast pre.large
  have hp : 0 < (Q : ℝ) := by linarith
  have ht : 1 ≤ t := by linarith [pre.t_large]
  have hn : (T.n : ℝ) ≤ Q := by exact_mod_cast pre.depth
  have hs : √(2 * (T.n : ℝ)) ≤ 2 * Q :=
    Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  have hlarge : 4 * (Q : ℝ) ^ 54 ≤ t ^ 2 := by
    calc
      _ ≤ (Q : ℝ) * (Q : ℝ) ^ 54 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (Q : ℝ) ^ 55 := by ring
      _ ≤ (Q : ℝ) ^ 200 := pow_le_pow_right₀ (by linarith) (by norm_num)
      _ ≤ t ^ 2 := pre.power.trans (le_self_pow₀ ht two_ne_zero)
  calc
    _ ≤ S.comparisonError * (2 * Q) := mul_le_mul_of_nonneg_left hu e0
    _ ≤ (2 * Q * S.lam / t ^ 2) * (2 * Q) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact e1.trans (by gcongr)
    _ ≤ _ := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      calc
        _ = S.lam * (4 * (Q : ℝ) ^ 54) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hlarge S.lam.coe_nonneg

-- Project 11 · P.M88351 · lines 31–39, 144–150, 157–194
theorem cut_error {Q lam v : ℝ} (hQ : 100 ≤ Q) (hl : 0 < lam) (hv : lam ^ 2 / 12 ≤ v) :
    2 * (2 * (lam / Q ^ 52) / (lam / Q ^ 35)) ^ 2 +
      2 * (lam / Q ^ 35) / √(2 * Real.pi * v) ≤ 1 / Q ^ 32 ∧
    lam / 2 ≤ √(2 * Real.pi * v) := by
  have hp : 0 < Q := by linarith
  have hv0 : 0 < v := by nlinarith
  have hroot : lam / 2 ≤ √(2 * Real.pi * v) :=
    Real.le_sqrt_of_sq_le (by nlinarith [Real.pi_gt_three])
  have hroot0 : 0 < √(2 * Real.pi * v) := by linarith
  have hratio : 2 * (lam / Q ^ 52) / (lam / Q ^ 35) = 2 / Q ^ 17 := by field_simp
  have hr : 2 * (lam / Q ^ 35) / √(2 * Real.pi * v) ≤ 4 / Q ^ 35 := by
    rw [div_le_div_iff₀ hroot0 (by positivity)]
    rw [mul_assoc, div_mul_cancel₀ _ (by positivity)]
    linarith
  have hsmall : 8 / Q ^ 34 + 4 / Q ^ 35 ≤ 1 / Q ^ 32 := by
    have h : 8 * Q + 4 ≤ Q ^ 3 := by nlinarith [mul_le_mul hQ hQ (by norm_num) hp.le]
    rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
      (by positivity)]
    calc (8 * Q ^ 35 + Q ^ 34 * 4) * Q ^ 32 = (8 * Q + 4) * Q ^ 66 := by ring
      _ ≤ Q ^ 3 * Q ^ 66 := by gcongr
      _ = 1 * (Q ^ 34 * Q ^ 35) := by ring
  refine ⟨?_, hroot⟩
  rw [hratio, show 2 * (2 / Q ^ 17) ^ 2 = 8 / Q ^ 34 by ring]
  exact (add_le_add le_rfl hr).trans hsmall

end Selection

end RationalAbcReading.Preliminary
