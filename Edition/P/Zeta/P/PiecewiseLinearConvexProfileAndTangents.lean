/- Reading edition
Defines a discrete convex piecewise-linear tail profile, its supporting tangent lines, and
threshold-dropped tangents from prefix sums and decreasing slopes, establishing
monotonicity, difference bounds, supporting inequalities, and exact sum identities.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith
public import P.Zeta.T.TruncatedLinearStepIdentities

@[expose] public section

noncomputable section
open scoped BigOperators

namespace ZetaTheory.Local2.LocalFiltration2

def prefixSum2 (f : ℕ → ℕ) (i : ℕ) : ℕ := ∑ k ∈ Finset.range i, f k

def sigma2 (h : ℕ) (f : ℕ → ℕ) (μ : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range h, μ i * ((prefixSum2 f (i + 1) - max j (prefixSum2 f i) : ℕ) : ℝ)

def tangentIntercept (h : ℕ) (f : ℕ → ℕ) (μ : ℕ → ℝ) (i : ℕ) : ℝ :=
  sigma2 h f μ (prefixSum2 f (i + 1)) + (prefixSum2 f (i + 1) : ℝ) * μ i

def positiveRemainder (h : ℕ) (f : ℕ → ℕ) (μ : ℕ → ℝ) (i j : ℕ) : ℝ :=
  max 0 (tangentIntercept h f μ i - (j : ℝ) * μ i)

variable {h : ℕ} {f : ℕ → ℕ} {μ : ℕ → ℝ}

theorem prefixSum_succ (i : ℕ) : prefixSum2 f (i + 1) = prefixSum2 f i + f i := Finset.sum_range_succ _ _

theorem prefixSum_monotone2 : Monotone (prefixSum2 f) :=
  monotone_nat_of_le_succ fun n => by rw [prefixSum_succ]; omega

theorem exists_block_of_lt_partial_sum {n k : ℕ} (hk : k < prefixSum2 f n) : ∃ i < n, prefixSum2 f i ≤ k ∧ k < prefixSum2 f (i + 1) := by
  induction n with
  | zero => simp [prefixSum2] at hk
  | succ n ih =>
    by_cases hk' : k < prefixSum2 f n
    · obtain ⟨i, hi, h1, h2⟩ := ih hk'
      exact ⟨i, by omega, h1, h2⟩
    · exact ⟨n, by omega, by omega, hk⟩

private theorem sub_max_succ_add_ite (a b j : ℕ) :
    b - max j a = b - max (j + 1) a + (if a ≤ j ∧ j < b then 1 else 0) := by
  simp only [Nat.max_def]
  split_ifs <;> omega

private theorem sigma_sub_succ (j : ℕ) :
    sigma2 h f μ j - sigma2 h f μ (j + 1) =
      ∑ k ∈ Finset.range h, μ k * (if prefixSum2 f k ≤ j ∧ j < prefixSum2 f (k + 1) then 1 else 0) := by
  unfold sigma2
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [sub_max_succ_add_ite (prefixSum2 f k) (prefixSum2 f (k + 1)) j]
  push_cast; ring

theorem sigma_sub_succ_eq {i j : ℕ} (hi : i < h) (hj : prefixSum2 f i ≤ j) (hj' : j < prefixSum2 f (i + 1)) :
    sigma2 h f μ j - sigma2 h f μ (j + 1) = μ i := by
  rw [sigma_sub_succ, Finset.sum_eq_single i]
  · rw [if_pos ⟨hj, hj'⟩, mul_one]
  · intro k _ hki
    rw [if_neg, mul_zero]
    rintro ⟨h1, h2⟩
    rcases lt_or_gt_of_ne hki with hlt | hgt
    · have := prefixSum_monotone2 (f := f) (show k + 1 ≤ i by omega); omega
    · have := prefixSum_monotone2 (f := f) (show i + 1 ≤ k by omega); omega
  · intro hi'; exact absurd (Finset.mem_range.2 hi) hi'

theorem sigma_eq_zero_of_ge {j : ℕ} (hj : prefixSum2 f h ≤ j) : sigma2 h f μ j = 0 := by
  unfold sigma2
  refine Finset.sum_eq_zero fun i hi => ?_
  have := prefixSum_monotone2 (f := f) (show i + 1 ≤ h from Finset.mem_range.1 hi)
  rw [Nat.sub_eq_zero_of_le (le_trans (le_trans this hj) (le_max_left _ _)), Nat.cast_zero, mul_zero]

theorem sigma_zero : sigma2 h f μ 0 = ∑ i ∈ Finset.range h, (f i : ℝ) * μ i := by
  unfold sigma2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [max_eq_right (Nat.zero_le _), prefixSum_succ, Nat.add_sub_cancel_left]
  ring

theorem sigma_nonneg (hμ : ∀ i < h, 0 ≤ μ i) (j : ℕ) : 0 ≤ sigma2 h f μ j := Finset.sum_nonneg fun i hi => mul_nonneg (hμ i (Finset.mem_range.1 hi)) (Nat.cast_nonneg _)

theorem sigma_antitone (hμ : ∀ i < h, 0 ≤ μ i) : Antitone (sigma2 h f μ) := by
  intro a b hab
  unfold sigma2
  refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hμ i (Finset.mem_range.1 hi))
  exact_mod_cast Nat.sub_le_sub_left (max_le_max hab le_rfl) _

theorem sigma_diff_antitone (hμ : ∀ i < h, 0 ≤ μ i) (hanti : ∀ i k, i ≤ k → k < h → μ k ≤ μ i)
    {j k : ℕ} (hjk : j ≤ k) :
    sigma2 h f μ k - sigma2 h f μ (k + 1) ≤ sigma2 h f μ j - sigma2 h f μ (j + 1) := by
  by_cases hk : prefixSum2 f h ≤ k
  · rw [sigma_eq_zero_of_ge hk, sigma_eq_zero_of_ge (show prefixSum2 f h ≤ k + 1 by omega), sub_zero]
    exact sub_nonneg.2 (sigma_antitone hμ (Nat.le_succ j))
  · push_neg at hk
    obtain ⟨b, hb, hb1, hb2⟩ := exists_block_of_lt_partial_sum hk
    obtain ⟨a, ha, hASpec, hALeTwo⟩ := exists_block_of_lt_partial_sum (lt_of_le_of_lt hjk hk)
    rw [sigma_sub_succ_eq hb hb1 hb2, sigma_sub_succ_eq ha hASpec hALeTwo]
    apply hanti a b _ hb
    by_contra hc
    have := prefixSum_monotone2 (f := f) (show b + 1 ≤ a by omega)
    omega

theorem sigma_le_prefixSum_mul_zero (hμ : ∀ i < h, 0 ≤ μ i) (hanti : ∀ i k, i ≤ k → k < h → μ k ≤ μ i) (j : ℕ) :
    sigma2 h f μ j ≤ (prefixSum2 f h : ℝ) * μ 0 := by
  calc sigma2 h f μ j ≤ sigma2 h f μ 0 := sigma_antitone hμ (Nat.zero_le j)
    _ = ∑ i ∈ Finset.range h, (f i : ℝ) * μ i := sigma_zero
    _ ≤ ∑ i ∈ Finset.range h, (f i : ℝ) * μ 0 :=
        Finset.sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_left (hanti 0 i (Nat.zero_le i) (Finset.mem_range.1 hi)) (Nat.cast_nonneg _)
    _ = (prefixSum2 f h : ℝ) * μ 0 := by unfold prefixSum2; rw [Nat.cast_sum, Finset.sum_mul]

theorem sigma_eq_tangent_line {i j : ℕ} (hi : i < h) (hj : prefixSum2 f i ≤ j) (hj' : j ≤ prefixSum2 f (i + 1)) :
    sigma2 h f μ j = tangentIntercept h f μ i - (j : ℝ) * μ i := by
  have key : ∀ d j, j + d = prefixSum2 f (i + 1) → prefixSum2 f i ≤ j →
      sigma2 h f μ j = sigma2 h f μ (prefixSum2 f (i + 1)) + (d : ℝ) * μ i := by
    intro d; induction d with
    | zero => intro j hj _; rw [← hj]; simp
    | succ d ih =>
      intro j hj hj0
      have hs := sigma_sub_succ_eq (μ := μ) hi hj0 (show j < prefixSum2 f (i + 1) by omega)
      have h1 := ih (j + 1) (by omega) (by omega)
      have h2 : sigma2 h f μ j = sigma2 h f μ (j + 1) + μ i := by linarith
      rw [h2, h1]
      push_cast
      ring
  rw [key (prefixSum2 f (i + 1) - j) j (by omega) hj]
  unfold tangentIntercept; rw [Nat.cast_sub hj']; ring

private theorem sigma_sub_succ_le_of_ge (hμ : ∀ i < h, 0 ≤ μ i) (hanti : ∀ i k, i ≤ k → k < h → μ k ≤ μ i)
    {i j : ℕ} (hi : i < h) (hj : prefixSum2 f (i + 1) ≤ j) :
    sigma2 h f μ j - sigma2 h f μ (j + 1) ≤ μ i := by
  by_cases hCutoffLeJ : prefixSum2 f h ≤ j
  · rw [sigma_eq_zero_of_ge hCutoffLeJ, sigma_eq_zero_of_ge (show prefixSum2 f h ≤ j + 1 by omega), sub_zero]
    exact hμ i hi
  · push_neg at hCutoffLeJ
    obtain ⟨k, hk, h1, h2⟩ := exists_block_of_lt_partial_sum hCutoffLeJ
    rw [sigma_sub_succ_eq hk h1 h2]
    apply hanti i k _ hk
    by_contra hc
    have := prefixSum_monotone2 (f := f) (show k + 1 ≤ i + 1 by omega)
    omega

private theorem le_sigma_sub_succ_of_lt (hanti : ∀ i k, i ≤ k → k < h → μ k ≤ μ i)
    {i j : ℕ} (hi : i < h) (hj : j < prefixSum2 f i) :
    μ i ≤ sigma2 h f μ j - sigma2 h f μ (j + 1) := by
  obtain ⟨k, hk, h1, h2⟩ := exists_block_of_lt_partial_sum (lt_of_lt_of_le hj (prefixSum_monotone2 (f := f) hi.le))
  rw [sigma_sub_succ_eq hk h1 h2]
  apply hanti k i _ hi
  by_contra hc
  have := prefixSum_monotone2 (f := f) (show i ≤ k by omega)
  omega

theorem tangent_line_le_sigma (hμ : ∀ i < h, 0 ≤ μ i) (hanti : ∀ i k, i ≤ k → k < h → μ k ≤ μ i)
    {i : ℕ} (hi : i < h) (j : ℕ) : tangentIntercept h f μ i - (j : ℝ) * μ i ≤ sigma2 h f μ j := by
  have hNextIndexAddBound : ∀ d, tangentIntercept h f μ i - ((prefixSum2 f (i + 1) + d : ℕ) : ℝ) * μ i ≤
      sigma2 h f μ (prefixSum2 f (i + 1) + d) := by
    intro d; induction d with
    | zero =>
      simp only [add_zero]; exact (sigma_eq_tangent_line hi (prefixSum_monotone2 (Nat.le_succ i)) le_rfl).ge
    | succ d ih =>
      have hs := sigma_sub_succ_le_of_ge hμ hanti hi (show prefixSum2 f (i + 1) ≤ prefixSum2 f (i + 1) + d by omega)
      rw [← add_assoc]
      push_cast at ih hs ⊢
      linarith
  have hCurrentIndexSubBound : ∀ d, d ≤ prefixSum2 f i → tangentIntercept h f μ i - ((prefixSum2 f i - d : ℕ) : ℝ) * μ i ≤
      sigma2 h f μ (prefixSum2 f i - d) := by
    intro d; induction d with
    | zero =>
      intro _
      simp only [Nat.sub_zero]; exact (sigma_eq_tangent_line hi le_rfl (prefixSum_monotone2 (Nat.le_succ i))).ge
    | succ d ih =>
      intro hd
      have ih' := ih (by omega)
      have hs := le_sigma_sub_succ_of_lt hanti hi (show prefixSum2 f i - (d + 1) < prefixSum2 f i by omega)
      rw [show prefixSum2 f i - (d + 1) + 1 = prefixSum2 f i - d by omega] at hs
      rw [Nat.cast_sub (by omega : d ≤ prefixSum2 f i)] at ih'
      rw [Nat.cast_sub hd]
      push_cast at ih' ⊢
      linarith
  rcases le_total j (prefixSum2 f i) with hj | hj
  · have := hCurrentIndexSubBound (prefixSum2 f i - j) (Nat.sub_le _ _)
    rwa [Nat.sub_sub_self hj] at this
  · by_cases hj2 : j ≤ prefixSum2 f (i + 1)
    · exact (sigma_eq_tangent_line hi hj hj2).ge
    · have := hNextIndexAddBound (j - prefixSum2 f (i + 1))
      rwa [show prefixSum2 f (i + 1) + (j - prefixSum2 f (i + 1)) = j by omega] at this

theorem tangent_le_sigma (hμ : ∀ i < h, 0 ≤ μ i) (hanti : ∀ i k, i ≤ k → k < h → μ k ≤ μ i)
    {i : ℕ} (hi : i < h) (j : ℕ) : positiveRemainder h f μ i j ≤ sigma2 h f μ j := by
  unfold positiveRemainder
  exact max_le (sigma_nonneg hμ j) (tangent_line_le_sigma hμ hanti hi j)

theorem tangent_nonneg (i j : ℕ) : 0 ≤ positiveRemainder h f μ i j := by unfold positiveRemainder; exact le_max_left _ _

theorem tangent_eq_sub_of_lt (hμ : ∀ i < h, 0 ≤ μ i) {i j : ℕ} (hi : i < h) (hj : j < f i) :
    positiveRemainder h f μ i j = tangentIntercept h f μ i - (j : ℝ) * μ i := by
  unfold positiveRemainder
  apply max_eq_right
  have h1 : (j : ℝ) ≤ prefixSum2 f (i + 1) := by exact_mod_cast (show j ≤ prefixSum2 f (i + 1) by rw [prefixSum_succ]; omega)
  have h2 := mul_le_mul_of_nonneg_right h1 (hμ i hi)
  have h3 := sigma_nonneg (f := f) hμ (prefixSum2 f (i + 1))
  unfold tangentIntercept
  linarith

theorem tangent_antitone {i : ℕ} (hMuNonneg3 : 0 ≤ μ i) : Antitone (positiveRemainder h f μ i) := by
  intro a b hab
  unfold positiveRemainder
  apply max_le_max le_rfl
  have h1 : (a : ℝ) ≤ b := by exact_mod_cast hab
  have h2 := mul_le_mul_of_nonneg_right h1 hMuNonneg3
  linarith

theorem tangent_sub_succ_bounds {i : ℕ} (hMuNonneg3 : 0 ≤ μ i) (j : ℕ) :
    0 ≤ positiveRemainder h f μ i j - positiveRemainder h f μ i (j + 1) ∧
      positiveRemainder h f μ i j - positiveRemainder h f μ i (j + 1) ≤ μ i := by
  have e : positiveRemainder h f μ i (j + 1) = max 0 ((tangentIntercept h f μ i - (j : ℝ) * μ i) - μ i) := by
    unfold positiveRemainder; congr 1; push_cast; ring
  rw [e]
  unfold positiveRemainder
  exact ZetaTheory.Local2.TruncatedLinearSteps.pos_part_sub_pos_part_bounds hMuNonneg3

theorem tangent_sub_succ_eq_or_zero {i : ℕ} (hMuNonneg3 : 0 ≤ μ i) (j : ℕ) :
    positiveRemainder h f μ i j - positiveRemainder h f μ i (j + 1) = μ i ∨ positiveRemainder h f μ i (j + 1) = 0 := by
  have e : positiveRemainder h f μ i (j + 1) = max 0 ((tangentIntercept h f μ i - (j : ℝ) * μ i) - μ i) := by
    unfold positiveRemainder; congr 1; push_cast; ring
  rw [e]
  unfold positiveRemainder
  exact ZetaTheory.Local2.TruncatedLinearSteps.max_zero_sub_eq_or_zero hMuNonneg3

theorem sum_tangent_range (hμ : ∀ i < h, 0 ≤ μ i) {i : ℕ} (hi : i < h) :
    ∑ j ∈ Finset.range (f i), positiveRemainder h f μ i j =
      (f i : ℝ) * tangentIntercept h f μ i - μ i * ((f i).choose 2 : ℝ) := by
  have e : ∀ j ∈ Finset.range (f i), positiveRemainder h f μ i j = tangentIntercept h f μ i - (j : ℝ) * μ i :=
    fun j hj => tangent_eq_sub_of_lt hμ hi (Finset.mem_range.1 hj)
  rw [Finset.sum_congr rfl e,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.sum_mul,
    ZetaTheory.Local2.TruncatedLinearSteps.sum_range_cast_eq_choose_two]
  ring

theorem sum_sigma_Ico {i : ℕ} (hi : i < h) :
    ∑ j ∈ Finset.Ico (prefixSum2 f i) (prefixSum2 f (i + 1)), sigma2 h f μ j =
      (f i : ℝ) * sigma2 h f μ (prefixSum2 f (i + 1)) + μ i * ((f i + 1).choose 2 : ℝ) := by
  have hc := prefixSum_succ (f := f) i
  rw [Finset.sum_Ico_eq_sum_range, show prefixSum2 f (i + 1) - prefixSum2 f i = f i by omega]
  have e : ∀ k ∈ Finset.range (f i), sigma2 h f μ (prefixSum2 f i + k) =
      sigma2 h f μ (prefixSum2 f (i + 1)) + ((f i : ℝ) * μ i - (k : ℝ) * μ i) := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [sigma_eq_tangent_line (j := prefixSum2 f i + k) hi (by omega) (by omega)]
    unfold tangentIntercept
    rw [hc]
    push_cast; ring
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, nsmul_eq_mul, ← Finset.sum_mul, ZetaTheory.Local2.TruncatedLinearSteps.sum_range_cast_eq_choose_two,
    Nat.cast_choose_two ℝ, Nat.cast_choose_two ℝ]
  push_cast; ring

theorem sum_sigma_eq_sum_blocks :
    ∑ j ∈ Finset.range (prefixSum2 f h), sigma2 h f μ j =
      ∑ i ∈ Finset.range h,
        ((f i : ℝ) * sigma2 h f μ (prefixSum2 f (i + 1)) + μ i * ((f i + 1).choose 2 : ℝ)) := by
  have key : ∀ n ≤ h, ∑ j ∈ Finset.range (prefixSum2 f n), sigma2 h f μ j =
      ∑ i ∈ Finset.range n,
        ((f i : ℝ) * sigma2 h f μ (prefixSum2 f (i + 1)) + μ i * ((f i + 1).choose 2 : ℝ)) := by
    intro n; induction n with
    | zero => intro _; simp [prefixSum2]
    | succ n ih =>
      intro hn
      rw [← Finset.sum_range_add_sum_Ico _ (prefixSum_monotone2 (f := f) (Nat.le_succ n)), ih (by omega),
        sum_sigma_Ico (i := n) (by omega), Finset.sum_range_succ]
  exact key h le_rfl

theorem sum_tangent_sub_sum_sigma (hμ : ∀ i < h, 0 ≤ μ i) :
    ∑ i ∈ Finset.range h, ∑ j ∈ Finset.range (f i), positiveRemainder h f μ i j -
        ∑ j ∈ Finset.range (prefixSum2 f h), sigma2 h f μ j =
      ∑ i ∈ Finset.range h, (f i : ℝ) * μ i * (prefixSum2 f i : ℝ) := by
  rw [sum_sigma_eq_sum_blocks, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [sum_tangent_range hμ (Finset.mem_range.1 hi)]
  unfold tangentIntercept
  rw [prefixSum_succ, Nat.cast_choose_two ℝ, Nat.cast_choose_two ℝ]
  push_cast; ring

open scoped Classical in
def drop (h : ℕ) (f : ℕ → ℕ) (μ : ℕ → ℝ) (t : ℝ) (i : ℕ) : ℝ :=
  if Int.fract (tangentIntercept h f μ i / μ i) * μ i < t then Int.fract (tangentIntercept h f μ i / μ i) * μ i else 0

def droppedTangent (h : ℕ) (f : ℕ → ℕ) (μ : ℕ → ℝ) (t : ℝ) (i j : ℕ) : ℝ :=
  max 0 (tangentIntercept h f μ i - (j : ℝ) * μ i - drop h f μ t i)

private theorem drop_nonneg {t : ℝ} {i : ℕ} (hMuNonneg3 : 0 ≤ μ i) : 0 ≤ drop h f μ t i := by
  unfold drop
  split_ifs
  · exact mul_nonneg (Int.fract_nonneg _) hMuNonneg3
  · exact le_rfl

private theorem drop_lt {t : ℝ} (ht : 0 < t) (i : ℕ) : drop h f μ t i < t := by
  unfold drop
  split_ifs with hc
  · exact hc
  · exact ht

theorem droppedTangent_le_tangent {t : ℝ} {i : ℕ} (hMuNonneg3 : 0 ≤ μ i) (j : ℕ) :
    droppedTangent h f μ t i j ≤ positiveRemainder h f μ i j := by
  unfold droppedTangent positiveRemainder
  have := drop_nonneg (h := h) (f := f) (t := t) hMuNonneg3
  exact max_le_max le_rfl (by linarith)

theorem tangent_sub_lt_droppedTangent {t : ℝ} (ht : 0 < t) {i : ℕ} (hMuNonneg3 : 0 ≤ μ i) (j : ℕ) :
    positiveRemainder h f μ i j - t < droppedTangent h f μ t i j := by
  unfold droppedTangent positiveRemainder
  have hd := drop_lt (h := h) (f := f) (μ := μ) ht i
  rcases le_total 0 (tangentIntercept h f μ i - (j : ℝ) * μ i) with hx | hx
  · rw [max_eq_right hx]
    have := le_max_right 0 (tangentIntercept h f μ i - (j : ℝ) * μ i - drop h f μ t i)
    linarith
  · rw [max_eq_left hx]
    have := le_max_left 0 (tangentIntercept h f μ i - (j : ℝ) * μ i - drop h f μ t i)
    linarith

theorem droppedTangent_sub_succ_cases (hμ : ∀ i < h, 0 ≤ μ i) {t : ℝ} (ht : 0 < t) {i : ℕ} (hi : i < h)
    (htμ : t ≤ μ i) (j : ℕ) :
    droppedTangent h f μ t i j - droppedTangent h f μ t i (j + 1) = 0 ∨
      (t ≤ droppedTangent h f μ t i j - droppedTangent h f μ t i (j + 1) ∧
        droppedTangent h f μ t i j - droppedTangent h f μ t i (j + 1) ≤ μ i) := by
  have hSuccEqMax : droppedTangent h f μ t i (j + 1) =
      max 0 (tangentIntercept h f μ i - (j : ℝ) * μ i - drop h f μ t i - μ i) := by
    unfold droppedTangent; congr 1; push_cast; ring
  rw [hSuccEqMax]
  exact ZetaTheory.Local2.TruncatedLinearSteps.dropped_linear_step_cases ht htμ j _ rfl

theorem sum_tangent_sub_le_sum_droppedTangent {t : ℝ} (ht : 0 < t) {i : ℕ} (hMuNonneg3 : 0 ≤ μ i) :
    ∑ j ∈ Finset.range (f i), positiveRemainder h f μ i j - (f i : ℝ) * t ≤
      ∑ j ∈ Finset.range (f i), droppedTangent h f μ t i j := by
  have := Finset.sum_le_sum fun j (_ : j ∈ Finset.range (f i)) =>
    (tangent_sub_lt_droppedTangent (h := h) (f := f) (μ := μ) ht hMuNonneg3 j).le
  rwa [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this

end ZetaTheory.Local2.LocalFiltration2
