/- Reading edition
Proves that parameters where no exponential term dominates lie within log L of finitely
many points, and that some shift among a bounded number achieves dominance for all
families simultaneously.
-/

import Mathlib
import P.AdditionalResults.T.TaylorDominanceStatements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.A.AnalyticFoundations

theorem growth_failure_near_points (I : Type) [Fintype I] [Nonempty I] (b : I → ℝ) (N : I → ℤ) (L : ℝ)
    (hb : ∀ i, 0 ≤ b i) (hN : Function.Injective N) (hL : 1 < L) :
    ∃ c : Fin (Fintype.card I ^ 2) → ℝ, ∀ s : ℝ, ¬ ModularUnlikelyIntersections.A.Good b N L s →
      ∃ j, |s - c j| < Real.log L := by
  classical
  have hcard : Fintype.card (I × I) = Fintype.card I ^ 2 := by rw [Fintype.card_prod, sq]
  let e := Fintype.equivFinOfCardEq hcard
  let cc : I × I → ℝ := fun p =>
    (Real.log L / 2 - (Real.log (b p.1) - Real.log (b p.2))) / ((N p.1 : ℝ) - N p.2)
  refine ⟨fun j => cc (e.symm j), ?_⟩
  intro s hs
  have hLogPos7 : 0 < Real.log L := Real.log_pos hL
  obtain ⟨k, hk⟩ := Finite.exists_max (fun i => b i * Real.exp ((N i : ℝ) * s))
  have hex : ∃ l, l ≠ k ∧
      b k * Real.exp ((N k : ℝ) * s) < L * b l * Real.exp ((N l : ℝ) * s) := by
    by_contra hcon
    push Not at hcon
    exact hs ⟨k, hcon⟩
  obtain ⟨l, hlk, hlt⟩ := hex
  refine ⟨e (k, l), ?_⟩
  simp only [Equiv.symm_apply_apply]
  show |s - cc (k, l)| < Real.log L
  have hExpKPos := Real.exp_pos ((N k : ℝ) * s)
  have hExpLPos := Real.exp_pos ((N l : ℝ) * s)
  have hKDominatesL := hk l
  have hbl : 0 < b l := by
    rcases (hb l).lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h] at hlt
      have : 0 ≤ b k * Real.exp ((N k : ℝ) * s) := mul_nonneg (hb k) hExpKPos.le
      nlinarith
  have hBkPos : 0 < b k := by
    by_contra hcon
    have h0 : b k = 0 := le_antisymm (not_lt.mp hcon) (hb k)
    rw [h0, zero_mul] at hKDominatesL
    have : 0 < b l * Real.exp ((N l : ℝ) * s) := mul_pos hbl hExpLPos
    linarith
  have hLogLLeLogK : Real.log (b l) + (N l : ℝ) * s ≤ Real.log (b k) + (N k : ℝ) * s := by
    have h := Real.log_le_log (mul_pos hbl hExpLPos) hKDominatesL
    rwa [Real.log_mul hbl.ne' hExpLPos.ne', Real.log_mul hBkPos.ne' hExpKPos.ne', Real.log_exp,
      Real.log_exp] at h
  have hX1 : Real.log (b k) + (N k : ℝ) * s < Real.log L + Real.log (b l) + (N l : ℝ) * s := by
    have hLPos : 0 < L := by linarith
    have h := Real.log_lt_log (mul_pos hBkPos hExpKPos) hlt
    rwa [Real.log_mul hBkPos.ne' hExpKPos.ne', Real.log_mul (mul_pos hLPos hbl).ne' hExpLPos.ne',
      Real.log_mul hLPos.ne' hbl.ne', Real.log_exp, Real.log_exp] at h
  have hSubNe : N k - N l ≠ 0 := sub_ne_zero.mpr (fun h => hlk (hN h).symm)
  have hOneLeAbsDiff : (1 : ℝ) ≤ |(N k : ℝ) - N l| := by
    have h := Int.one_le_abs hSubNe
    have h' : ((1 : ℤ) : ℝ) ≤ ((|N k - N l| : ℤ) : ℝ) := by exact_mod_cast h
    push_cast at h'
    exact h'
  have hDiffNeZero : (N k : ℝ) - N l ≠ 0 := by
    intro h
    rw [h, abs_zero] at hOneLeAbsDiff
    norm_num at hOneLeAbsDiff
  set d : ℝ := (N k : ℝ) - N l with hd
  set X : ℝ := Real.log (b k) + (N k : ℝ) * s - (Real.log (b l) + (N l : ℝ) * s) with hX
  have heq : s - cc (k, l) = (X - Real.log L / 2) / d := by
    simp only [cc]
    rw [eq_div_iff hDiffNeZero, sub_mul, div_mul_cancel₀ _ hDiffNeZero, hX, hd]
    ring
  rw [heq, abs_div, div_lt_iff₀ (abs_pos.mpr hDiffNeZero)]
  have habs : |X - Real.log L / 2| ≤ Real.log L / 2 := by
    rw [abs_le]
    constructor <;> linarith
  nlinarith

theorem exists_simultaneous_growth_shift (J : Type) [Fintype J] (I : J → Type) [∀ j, Fintype (I j)]
    [∀ j, Nonempty (I j)] (b : ∀ j, I j → ℝ) (N : ∀ j, I j → ℤ) (L : ℝ) (P : ℕ) (s0 : ℝ)
    (hb : ∀ j i, 0 ≤ b j i) (hN : ∀ j, Function.Injective (N j)) (hL : 1 < L)
    (hP : ∑ j, Fintype.card (I j) ^ 2 ≤ P) :
    ∃ i : ℕ, i ≤ P ∧ ∀ j, ModularUnlikelyIntersections.A.Good (b j) (N j) L (s0 + 3 * (i : ℝ) * Real.log L) := by
  classical
  have hLogPos7 : 0 < Real.log L := Real.log_pos hL
  have hA := fun j => growth_failure_near_points (I j) (b j) (N j) L (hb j) (hN j) hL
  choose c hc using hA
  by_contra hcon
  push Not at hcon
  have h' : ∀ i : Fin (P + 1), ∃ x : (Σ j, Fin (Fintype.card (I j) ^ 2)),
      |s0 + 3 * ((i : ℕ) : ℝ) * Real.log L - c x.1 x.2| < Real.log L := by
    intro i
    obtain ⟨j, hj⟩ := hcon i (Nat.lt_succ_iff.mp i.2)
    obtain ⟨m, hm⟩ := hc j _ hj
    exact ⟨⟨j, m⟩, hm⟩
  choose F hF using h'
  have hinj : Function.Injective F := by
    intro i i' hii'
    have h1 := hF i
    have h2 := hF i'
    rw [hii'] at h1
    rcases abs_lt.mp h1 with ⟨hFirstLower, h1b⟩
    rcases abs_lt.mp h2 with ⟨hSecondLower, h2b⟩
    by_contra hNonzero
    have hne' : (i : ℕ) ≠ (i' : ℕ) := fun h => hNonzero (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hne' with hlt | hlt
    · have hr : ((i : ℕ) : ℝ) + 1 ≤ ((i' : ℕ) : ℝ) := by exact_mod_cast hlt
      nlinarith
    · have hr : ((i' : ℕ) : ℝ) + 1 ≤ ((i : ℕ) : ℝ) := by exact_mod_cast hlt
      nlinarith
  have hle := Fintype.card_le_of_injective F hinj
  rw [Fintype.card_fin, Fintype.card_sigma] at hle
  simp only [Fintype.card_fin] at hle
  omega

end ModularUnlikelyIntersections.A.AnalyticFoundations

namespace ModularUnlikelyIntersections.A

theorem exceptionalSetCover : ModularUnlikelyIntersections.A.ExceptionalSetCover := fun I _ _ b N L hb hN hL =>
  AnalyticFoundations.growth_failure_near_points I b N L hb hN hL

theorem simultaneousGrowth : ModularUnlikelyIntersections.A.SimultaneousGrowth := fun J _ I _ _ b N L P s0 hb hN hL hP =>
  AnalyticFoundations.exists_simultaneous_growth_shift J I b N L P s0 hb hN hL hP

end ModularUnlikelyIntersections.A
