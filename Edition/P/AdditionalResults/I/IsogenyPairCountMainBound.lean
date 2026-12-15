/- Reading edition
Packs two integer matrices into eight coordinates, splits high and low imaginary-part
points, and proves the number of points with two bounded-determinant isogeny relations
grows at most like X^ε.
-/

import Mathlib
import P.AdditionalResults.S.StageHypothesesAndInductiveCount
import P.AdditionalResults.I.IsogenyMatrixEntryBounds
import P.AdditionalResults.H.HighImaginaryPartFiniteness

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.H.CountingArgument

open Metric Finset

noncomputable section

variable {n : ℕ}

def pairCoords2 (g g' : Matrix (Fin 2) (Fin 2) ℤ) : Fin 8 → ℤ :=
  ![g 0 0, g 0 1, g 1 0, g 1 1, g' 0 0, g' 0 1, g' 1 0, g' 1 1]

theorem blockMatrix_zero_pairCoords (g g' : Matrix (Fin 2) (Fin 2) ℤ) : blockMatrix2 0 (pairCoords2 g g') = g := by
  ext a b; fin_cases a <;> fin_cases b <;> rfl

theorem blockMatrix_one_pairCoords (g g' : Matrix (Fin 2) (Fin 2) ℤ) : blockMatrix2 1 (pairCoords2 g g') = g' := by
  ext a b; fin_cases a <;> fin_cases b <;> rfl

theorem exists_matrix_entry_eq (x : Fin 8 → ℤ) (j : Fin 8) : ∃ s a b : Fin 2, blockMatrix2 s x a b = x j := by
  have hj := j.isLt
  refine ⟨⟨j.val / 4, by omega⟩, ⟨j.val % 4 / 2, by omega⟩, ⟨j.val % 2, by omega⟩, ?_⟩
  simp only [blockMatrix2, Matrix.of_apply]
  exact congrArg x (Fin.ext (show 4 * (j.val / 4) + 2 * (j.val % 4 / 2) + j.val % 2 = j.val by omega))

theorem high_points_bounded_or_constant {P : UpperHalfPlaneParametrization n} {S : Finset (Fin n)} {i k i' k' v1 v2 : Fin n}
    (hs : PairCountingHypotheses P S i k i' k' v1 v2) :
    (∀ s ∈ LogarithmicSupports S i k i' k', P.e s = 0) ∨ ∃ tailBound4 : ℝ, ∀ X : ℝ, 1 ≤ X →
      {u | u ∈ isogenyPairSet P i k i' k' X ∧ tailBound4 * X < u.im}.Finite ∧
      ({u | u ∈ isogenyPairSet P i k i' k' X ∧ tailBound4 * X < u.im}.ncard : ℝ) ≤ tailBound4 := by
  by_cases h0 : ∀ s ∈ LogarithmicSupports S i k i' k', P.e s = 0
  · exact Or.inl h0
  right
  push Not at h0
  obtain ⟨s, hs0, hsMem⟩ := h0
  have hz : ∀ a ∈ ({i, k, i', k'} : Finset (Fin n)), a ∈ LogarithmicSupports S i k i' k' ∨ P.e a = 0 := by
    intro a ha
    by_cases haS : a ∈ S
    · exact Or.inl (Finset.mem_inter.2 ⟨haS, ha⟩)
    · exact Or.inr (exponent_eq_zero_of_constant P a (hs.1 a haS))
  have hpos : 0 < P.e s := Nat.pos_of_ne_zero hsMem
  have hsCases : s = i ∨ s = k ∨ s = i' ∨ s = k' := by
    have := (Finset.mem_inter.1 hs0).2
    simpa using this
  have hPos : (0 < P.e i ∨ 0 < P.e k) ∨ (0 < P.e i' ∨ 0 < P.e k') := by
    rcases hsCases with h | h | h | h
    · exact Or.inl (Or.inl (h ▸ hpos))
    · exact Or.inl (Or.inr (h ▸ hpos))
    · exact Or.inr (Or.inl (h ▸ hpos))
    · exact Or.inr (Or.inr (h ▸ hpos))
  rcases hPos with hp | hp
  · obtain ⟨C, hC⟩ := ModularUnlikelyIntersections.H.high_points_statement_holds n P (LogarithmicSupports S i k i' k') i k hs.2.1 (hz i (by simp))
      (hz k (by simp)) hp
    refine ⟨C, fun X hX => ?_⟩
    obtain ⟨hfin, hcard⟩ := hC X hX
    have hsub : {u | u ∈ isogenyPairSet P i k i' k' X ∧ C * X < u.im} ⊆
        {u | u ∈ R ∧ C * X < u.im ∧ ∃ g : Matrix (Fin 2) (Fin 2) ℤ,
          IsPosDetMobiusImage g (P.β u i) (P.β u k) ∧ (g.det : ℝ) ≤ X ∧ (i = k → nonScalar g)} := by
      rintro u ⟨⟨hR, g, g', hd, hd', hm, hm', hn, hn'⟩, hu⟩
      exact ⟨hR, hu, g, hm, hd, hn⟩
    exact ⟨hfin.subset hsub, le_trans (by exact_mod_cast Set.ncard_le_ncard hsub hfin) hcard⟩
  · obtain ⟨C, hC⟩ := ModularUnlikelyIntersections.H.high_points_statement_holds n P (LogarithmicSupports S i k i' k') i' k' hs.2.1 (hz i' (by simp))
      (hz k' (by simp)) hp
    refine ⟨C, fun X hX => ?_⟩
    obtain ⟨hfin, hcard⟩ := hC X hX
    have hsub : {u | u ∈ isogenyPairSet P i k i' k' X ∧ C * X < u.im} ⊆
        {u | u ∈ R ∧ C * X < u.im ∧ ∃ g : Matrix (Fin 2) (Fin 2) ℤ,
          IsPosDetMobiusImage g (P.β u i') (P.β u k') ∧ (g.det : ℝ) ≤ X ∧ (i' = k' → nonScalar g)} := by
      rintro u ⟨⟨hR, g, g', hd, hd', hm, hm', hn, hn'⟩, hu⟩
      exact ⟨hR, hu, g', hm', hd', hn'⟩
    exact ⟨hfin.subset hsub, le_trans (by exact_mod_cast Set.ncard_le_ncard hsub hfin) hcard⟩

theorem finite_and_ncard_le_rpow {P : UpperHalfPlaneParametrization n} {S : Finset (Fin n)} {i k i' k' v1 v2 : Fin n}
    (hs : PairCountingHypotheses P S i k i' k' v1 v2) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X →
      (isogenyPairSet P i k i' k' X).Finite ∧ ((isogenyPairSet P i k i' k' X).ncard : ℝ) ≤ C * X ^ ε := by
  classical
  obtain ⟨constC, T1, hClosed⟩ := card_le_of_homogeneous_relations hs (ε / 42) (by positivity) 6 le_rfl 1 le_rfl
  obtain ⟨constA, hConst⟩ := ModularUnlikelyIntersections.H.matrix_entry_statement_holds n P
  obtain ⟨tailBound4, hCF⟩ : ∃ tailBound4 : ℝ, (∀ s ∈ LogarithmicSupports S i k i' k', P.e s = 0) ∨ ∀ X : ℝ, 1 ≤ X →
      {u | u ∈ isogenyPairSet P i k i' k' X ∧ tailBound4 * X < u.im}.Finite ∧
      ({u | u ∈ isogenyPairSet P i k i' k' X ∧ tailBound4 * X < u.im}.ncard : ℝ) ≤ tailBound4 := by
    rcases high_points_bounded_or_constant hs with h | ⟨tailBound4, h⟩
    · exact ⟨0, Or.inl h⟩
    · exact ⟨tailBound4, Or.inr h⟩
  have hK0 : 0 ≤ |constA| + |tailBound4| + (T1 : ℝ) + 6 := by positivity
  refine ⟨|tailBound4| + |constC| * (|constA| + |tailBound4| + (T1 : ℝ) + 6) ^ (21 * (ε / 42)), fun X hX => ?_⟩
  have hXPos : 0 < X := by linarith
  have hX2 : 1 ≤ X ^ 2 := by nlinarith
  have hExistsSmall : ∀ u ∈ isogenyPairSet P i k i' k' X, ∃ x : Fin 8 → ℤ, ((blockMatrix2 0 x).det : ℝ) ≤ X ∧
      ((blockMatrix2 1 x).det : ℝ) ≤ X ∧ IsPosDetMobiusImage (blockMatrix2 0 x) (P.β u i) (P.β u k) ∧
      IsPosDetMobiusImage (blockMatrix2 1 x) (P.β u i') (P.β u k') ∧ (i = k → nonScalar (blockMatrix2 0 x)) ∧
      (i' = k' → nonScalar (blockMatrix2 1 x)) := by
    rintro u ⟨-, g, g', hd, hd', hm, hm', hn, hn'⟩
    refine ⟨pairCoords2 g g', ?_⟩
    rw [blockMatrix_zero_pairCoords, blockMatrix_one_pairCoords]
    exact ⟨hd, hd', hm, hm', hn, hn'⟩
  choose! coords6 hxf using hExistsSmall
  have hT1Le : T1 ≤ max (max ⌈(|constA| + 1) * X ^ 2⌉₊ ⌈(|tailBound4| + 1) * X⌉₊) (max T1 2) :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hSqLe14 : (|constA| + 1) * X ^ 2 ≤
      ((max (max ⌈(|constA| + 1) * X ^ 2⌉₊ ⌈(|tailBound4| + 1) * X⌉₊) (max T1 2) : ℕ) : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_left _ _) (le_max_left _ _))
  have hLinLe : (|tailBound4| + 1) * X ≤
      ((max (max ⌈(|constA| + 1) * X ^ 2⌉₊ ⌈(|tailBound4| + 1) * X⌉₊) (max T1 2) : ℕ) : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) (le_max_left _ _))
  have hMaxLe2 : ((max (max ⌈(|constA| + 1) * X ^ 2⌉₊ ⌈(|tailBound4| + 1) * X⌉₊) (max T1 2) : ℕ) : ℝ) ≤
      (|constA| + |tailBound4| + (T1 : ℝ) + 6) * X ^ 2 := by
    have a1 := Nat.ceil_lt_add_one (show 0 ≤ (|constA| + 1) * X ^ 2 by positivity)
    have a2 := Nat.ceil_lt_add_one (show 0 ≤ (|tailBound4| + 1) * X by positivity)
    have hAbsA := abs_nonneg constA
    have hAbsB := abs_nonneg tailBound4
    have hTNonneg : (0 : ℝ) ≤ T1 := Nat.cast_nonneg _
    push_cast
    apply max_le (max_le ?_ ?_) (max_le ?_ ?_) <;> nlinarith
  set bound : ℕ := max (max ⌈(|constA| + 1) * X ^ 2⌉₊ ⌈(|tailBound4| + 1) * X⌉₊) (max T1 2) with hTPow2
  have hPowLe : (bound : ℝ) ^ (3 * (ε / 42) * (((6 : ℕ) : ℝ) + 1)) ≤
      (|constA| + |tailBound4| + (T1 : ℝ) + 6) ^ (21 * (ε / 42)) * X ^ ε := by
    have e1 : 3 * (ε / 42) * (((6 : ℕ) : ℝ) + 1) = 21 * (ε / 42) := by push_cast; ring
    rw [e1]
    calc (bound : ℝ) ^ (21 * (ε / 42)) ≤ ((|constA| + |tailBound4| + (T1 : ℝ) + 6) * X ^ 2) ^ (21 * (ε / 42)) :=
          Real.rpow_le_rpow (by positivity) hMaxLe2 (by positivity)
      _ = (|constA| + |tailBound4| + (T1 : ℝ) + 6) ^ (21 * (ε / 42)) * (X ^ 2) ^ (21 * (ε / 42)) :=
          Real.mul_rpow hK0 (by positivity)
      _ = (|constA| + |tailBound4| + (T1 : ℝ) + 6) ^ (21 * (ε / 42)) * X ^ ε := by
          congr 1
          rw [← Real.rpow_natCast X 2, ← Real.rpow_mul hXPos.le]
          congr 1
          push_cast
          ring
  have hXe : 1 ≤ X ^ ε := Real.one_le_rpow hX hε.le
  have hSubBound3 : ∀ (Sub : Finset ℂ), (constC * (bound : ℝ) ^ (3 * (ε / 42) * (((6 : ℕ) : ℝ) + 1))) ≤
      |constC| * ((|constA| + |tailBound4| + (T1 : ℝ) + 6) ^ (21 * (ε / 42)) * X ^ ε) := by
    intro _
    exact (mul_le_mul_of_nonneg_right (le_abs_self constC) (by positivity)).trans
      (mul_le_mul_of_nonneg_left hPowLe (abs_nonneg _))
  have hsplit : (|tailBound4| + |constC| * (|constA| + |tailBound4| + (T1 : ℝ) + 6) ^ (21 * (ε / 42))) * X ^ ε =
      |tailBound4| * X ^ ε + |constC| * ((|constA| + |tailBound4| + (T1 : ℝ) + 6) ^ (21 * (ε / 42)) * X ^ ε) := by ring
  have hAbsLe5 : |tailBound4| ≤ |tailBound4| * X ^ ε := le_mul_of_one_le_right (abs_nonneg _) hXe
  apply finite_of_finset_card_le2
  intro cells hCells
  have hbound : ∀ u ∈ cells, ∀ j, |(coords6 u j : ℝ)| ≤ (bound : ℝ) := by
    intro u hu j
    have hu' := hCells hu
    obtain ⟨hd, hd', hm, hm', -, -⟩ := hxf u hu'
    obtain ⟨s, a, b, hab⟩ := exists_matrix_entry_eq (coords6 u) j
    rw [← hab]
    have hAbsBound : |(blockMatrix2 s (coords6 u) a b : ℝ)| ≤ constA * X ^ 2 := by
      fin_cases s
      · exact hConst X u (blockMatrix2 0 (coords6 u)) i k hX hu'.1 hm hd a b
      · exact hConst X u (blockMatrix2 1 (coords6 u)) i' k' hX hu'.1 hm' hd' a b
    have : constA * X ^ 2 ≤ (|constA| + 1) * X ^ 2 := by nlinarith [le_abs_self constA]
    linarith
  have mk : ∀ Sub : Finset ℂ, Sub ⊆ cells → ((∀ s ∈ LogarithmicSupports S i k i' k', P.e s = 0) ∨
      ∀ u ∈ Sub, u.im ≤ (bound : ℝ)) → BoundedMatrixWitnesses P S i k i' k' Sub coords6 bound := by
    intro Sub hsub hlast
    exact ⟨fun u hu => (hCells (hsub hu)).1, fun u hu => (hxf u (hCells (hsub hu))).2.2.1,
      fun u hu => (hxf u (hCells (hsub hu))).2.2.2.1,
      fun e u hu => (hxf u (hCells (hsub hu))).2.2.2.2.1 e,
      fun e u hu => (hxf u (hCells (hsub hu))).2.2.2.2.2 e,
      fun u hu => hbound u (hsub hu), hlast⟩
  by_cases hz : ∀ s ∈ LogarithmicSupports S i k i' k', P.e s = 0
  · have hc := hClosed bound cells coords6 hT1Le (mk cells (subset_refl _) (Or.inl hz)) (vanishing_of_eight_le _ _ (by norm_num) _ _)
    have := hSubBound3 cells
    have : 0 ≤ |tailBound4| * X ^ ε := by positivity
    linarith
  · have hF := hCF.resolve_left hz
    obtain ⟨hFX, hFBound⟩ := hF X hX
    have hl := hClosed bound (cells.filter (fun u => u.im ≤ (bound : ℝ))) coords6 hT1Le
      (mk _ (Finset.filter_subset _ _) (Or.inr fun u hu => (Finset.mem_filter.1 hu).2))
      (vanishing_of_eight_le _ _ (by norm_num) _ _)
    have hFilterSub : ((cells.filter (fun u => ¬ u.im ≤ (bound : ℝ)) : Finset ℂ) : Set ℂ) ⊆
        {u | u ∈ isogenyPairSet P i k i' k' X ∧ tailBound4 * X < u.im} := by
      intro u hu
      have hu' := Finset.mem_filter.1 (Finset.mem_coe.1 hu)
      refine ⟨hCells hu'.1, ?_⟩
      have h1 : tailBound4 * X ≤ (|tailBound4| + 1) * X := by nlinarith [le_abs_self tailBound4]
      push Not at hu'
      linarith [hu'.2]
    have hh : ((cells.filter (fun u => ¬ u.im ≤ (bound : ℝ))).card : ℝ) ≤ tailBound4 := by
      have := Set.ncard_le_ncard hFilterSub hFX
      rw [Set.ncard_coe_finset] at this
      exact le_trans (by exact_mod_cast this) hFBound
    have hu : cells ⊆ cells.filter (fun u => u.im ≤ (bound : ℝ)) ∪ cells.filter (fun u => ¬ u.im ≤ (bound : ℝ)) := by
      intro u hu
      by_cases h : u.im ≤ (bound : ℝ)
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hu, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hu, h⟩)
    have hcu := (Finset.card_le_card hu).trans (Finset.card_union_le _ _)
    have hCardLe : (cells.card : ℝ) ≤ ((cells.filter (fun u => u.im ≤ (bound : ℝ))).card : ℝ) +
        ((cells.filter (fun u => ¬ u.im ≤ (bound : ℝ))).card : ℝ) := by exact_mod_cast hcu
    have := hSubBound3 cells
    have := le_abs_self tailBound4
    linarith

end

end ModularUnlikelyIntersections.H.CountingArgument

namespace ModularUnlikelyIntersections.H

theorem automorphism_count_holds : SubpolynomialPairCount := by
  intro n P S i k i' k' v1 v2 hc hI hvOneMemS hv1 hVOneAux hVTwoAux hvTwoMemS hVSpec ε hε
  exact CountingArgument.finite_and_ncard_le_rpow ⟨hc, hI, hvOneMemS, hv1, hVOneAux, hVTwoAux, hvTwoMemS, hVSpec⟩ ε hε

end ModularUnlikelyIntersections.H
