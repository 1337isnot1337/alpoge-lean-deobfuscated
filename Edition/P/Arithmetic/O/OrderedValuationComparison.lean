/- Reading edition
Shows that under a matched quadruple with v(b0) below v(b1) and v(b3) and a kernel bound,
v(b1) < v(b3) and v(2)·v(b3)⁴ ≤ v(b1)⁴.
-/

import P.Arithmetic.T.TwistedPermutationInvariance

noncomputable section
namespace ArithmeticCore.GaussNorm
open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth

theorem ordered_valuation_comparison {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F] {D : Derivation K F F} {w : Valuation F Γ}
    {δ : F → F} {b : Fin 4 → F} {X : Γ} (h2 : w 2 < 1) (s : OcticBounds.NondegenerateSolution D b) (hZeroLtOne : w (b 0) < w (b 1))
    (hZeroLtThree2 : w (b 0) < w (b 3)) (hDataZ : OcticBounds.AdmissiblePairBounds D w δ b X) (hL : w 2 * OcticBounds.pairNormalizedMinorBound D w b ^ 2 ≤ X) :
    w (b 1) < w (b 3) ∧ w 2 * w (b 3) ^ 4 ≤ w (b 1) ^ 4 := by
  obtain ⟨σ, hR, hz, hn⟩ := hDataZ
  have hMaxPos : 0 < maxCoordValuation w b := zero_lt_iff.2 (maxValuation_ne_zero w s.ne)
  have hbe : w (b 0 ^ 8 - b 1 ^ 8) = w (b 1) ^ 8 := by
    rw [← map_pow]
    exact w.map_sub_eq_of_lt_right (by rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hZeroLtOne zero_le' (by norm_num))
  have e' : b 2 ^ 8 - b 3 ^ 8 = b 0 ^ 8 - b 1 ^ 8 := by linear_combination -s.eq
  have hem : OcticBounds.firstPairMaxRatio w b = w (b 1) / maxCoordValuation w b := by rw [OcticBounds.firstPairMaxRatio, max_eq_right hZeroLtOne.le]
  have hnb : OcticBounds.normalizedOcticDifference w b = OcticBounds.firstPairMaxRatio w b ^ 8 := by rw [OcticBounds.normalizedOcticDifference, OcticBounds.octicDifference, hbe, hem, div_pow]
  have top : ∀ {M : Γ}, w (b 1) < M → w (b 2) < M → w (b 3) < M → maxCoordValuation w b < M := fun a1 a2 a3 => by
    obtain ⟨k, hk⟩ := exists_coord_valuation_eq_max w b
    rw [← hk]
    fin_cases k
    exacts [hZeroLtOne.trans a1, a1, a2, a3]
  obtain ⟨rfl, hInvLtOne⟩ : σ = false ∧ OcticBounds.firstPairMaxRatio w b < 1 := by
    cases σ
    · refine ⟨rfl, by_contra fun z => ?_⟩
      have hR' : OcticBounds.IsAdmissibleBlock D w δ b := hR
      rw [OcticBounds.IsAdmissibleBlock, if_neg z, hnb] at hR'
      exact z ((pow_lt_one_iff_of_nonneg zero_le' (by norm_num)).1 hR'.2.1)
    · exfalso
      have hR' : OcticBounds.IsAdmissibleBlock D w δ (swapPairs3 b) := hR
      by_cases z : OcticBounds.firstPairMaxRatio w (swapPairs3 b) < 1
      · have z' : max (w (b 2)) (w (b 3)) / maxCoordValuation w (swapPairs3 b) < 1 := z
        rw [coord_max_swap_pairs, div_lt_one₀ hMaxPos, max_lt_iff] at z'
        have := octic_sum_sub_lt_of_all_lt w (hZeroLtThree2.trans z'.2) z'.2 z'.1
        rw [show b 0 ^ 8 + b 3 ^ 8 - b 2 ^ 8 = b 1 ^ 8 by linear_combination s.eq] at this
        exact (top (valuation_lt_of_pow_eight_lt w this) z'.1 z'.2).false
      · rw [OcticBounds.IsAdmissibleBlock, if_neg z] at hR'
        have a1 : max (w (b 0)) (w (b 1)) / maxCoordValuation w (swapPairs3 (swapPairs3 b)) = 1 := hR'.1
        have a2 : w (b 2 ^ 8 - b 3 ^ 8) / maxCoordValuation w (swapPairs3 b) ^ 8 < 1 := hR'.2.1
        rw [coord_max_swap_pairs, coord_max_swap_pairs, max_eq_right hZeroLtOne.le] at a1
        rw [coord_max_swap_pairs, e', hbe, ← div_pow, a1, one_pow] at a2
        exact a2.false
  replace hz : OcticBounds.primaryBoundSquared D w δ b = X ^ 2 := hz
  replace hn : OcticBounds.secondaryBound D w δ b ≤ w 2 * X := hn
  have hBOneLtMax : w (b 1) < maxCoordValuation w b := by rwa [hem, div_lt_one₀ hMaxPos] at hInvLtOne
  have hMaxLastPair : max (w (b 2)) (w (b 3)) = maxCoordValuation w b := le_antisymm (max_le (coord_valuation_le_max _ _ _) (coord_valuation_le_max _ _ _))
    (le_of_not_gt fun z => (top hBOneLtMax ((le_max_left _ _).trans_lt z) ((le_max_right _ _).trans_lt z)).false)
  obtain ⟨hResLeft, hResRight⟩ := both_eq_max_of_octic_diff_lt w hMaxPos.ne' hMaxLastPair (by rw [e', hbe]; exact pow_lt_pow_left₀ hBOneLtMax zero_le' (by norm_num))
  have M0 : 0 < OcticBounds.firstPairMaxRatio w b := by
    rw [hem]; exact zero_lt_iff.2 (div_ne_zero (w.ne_zero_iff.2 (s.ne 1)) hMaxPos.ne')
  have hHeightPos : 0 < normalizedBracketSup D w b := zero_lt_iff.2 (ratio_ne_zero w s)
  have hRatioEq : OcticBounds.pairNormalizedMinorBound D w b = normalizedBracketSup D w b / OcticBounds.firstPairMaxRatio w b := by
    rw [OcticBounds.pairNormalizedMinorBound, pairMaxRatio, hMaxLastPair, max_eq_right hZeroLtOne.le, min_eq_left hBOneLtMax.le, hem]
  have h23 : w (derivativeBracket D b 2 3) / maxCoordValuation w b ^ 2 ≤ OcticBounds.firstPairMaxRatio w b ^ 7 * normalizedBracketSup D w b := by
    have l : ∀ i, w (b i) ≤ w (b 1) → w (b i ^ 7 * derivativeBracket D b i 3) ≤
        w (b 1) ^ 7 * Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D b q.1 q.2) := fun i h => by
      rw [map_mul, map_pow]
      exact mul_le_mul' (pow_le_pow_left' h 7)
        (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D b q.1 q.2)) (Finset.mem_univ (i, 3)))
    have := w.map_sub_le (l 0 hZeroLtOne.le) (l 1 le_rfl)
    rw [← wronskPair_fermat_relation D b s.eq, map_mul, map_pow, hResLeft, ← le_div_iff₀' (pow_pos hMaxPos 7)] at this
    rw [hem, normalizedBracketSup, div_pow, ← mul_div_assoc, div_mul_eq_mul_div, div_eq_mul_inv _ (maxCoordValuation w b ^ 2),
      div_eq_mul_inv _ (maxCoordValuation w b ^ 2)]
    exact mul_le_mul' this le_rfl
  have hnn : ValuationComplexes.normalizedBracketPairMax D w b = max (OcticBounds.normalizedFirstMinor D w b) (w (derivativeBracket D b 2 3) / maxCoordValuation w b ^ 2) := by
    rw [ValuationComplexes.normalizedBracketPairMax, OcticBounds.normalizedFirstMinor, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, max_mul]
  have p0 := combinedGeneratorBound_holds K F D w δ b X h2 s hInvLtOne
  have hFourLeOne : w 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' h2.le h2.le
  rw [OcticBounds.secondaryBound, hz] at hn
  rw [OcticBounds.primaryBoundSquared, OcticBounds.octicPairingBoundTerm, hnb, if_neg (lt_irrefl _), max_eq_left zero_le',
    max_eq_left (mul_le_of_le_one_left' hFourLeOne)] at hz
  rw [hRatioEq] at hL
  rw [hResRight, ← le_div_iff₀ (pow_pos hMaxPos 4), ← div_pow, ← hem]
  refine ⟨hBOneLtMax, ?_⟩
  generalize OcticBounds.firstPairMaxRatio w b = M at *
  generalize normalizedBracketSup D w b = E at *
  have q0 : 0 < (M * E) ^ 2 := pow_pos (mul_pos M0 hHeightPos) 2
  rw [show E ^ 4 * (M ^ 8) ^ 2 / (M ^ 4 * M ^ 8) = ((M * E) ^ 2) ^ 2 by
    rw [div_eq_iff (mul_pos (pow_pos M0 4) (pow_pos M0 8)).ne']
    simp only [← pow_mul, mul_pow, ← pow_add]
    rw [mul_comm (M ^ _) (E ^ _), mul_assoc, ← pow_add]] at hz
  have sq : ∀ {x y : Γ}, x ^ 2 ≤ y ^ 2 ↔ x ≤ y := pow_le_pow_iff_left₀ zero_le' zero_le' two_ne_zero
  have c1 := sq.1 ((le_max_right _ _).trans hz.le)
  have hSqApplied := sq.1 ((le_max_left _ _).trans hz.le)
  rw [if_neg fun z => (c1.trans (sq.1 z)).not_gt (mul_lt_of_lt_one_left q0 h2)] at hn
  rw [hnn, max_mul, max_le_iff] at hSqApplied
  have hFinitenessBranch := (p0 c1 hSqApplied.1 (hn.trans_lt (mul_lt_of_lt_one_left (q0.trans_le c1) h2))).2
  have hTermLtX : w (derivativeBracket D b 2 3) / maxCoordValuation w b ^ 2 * E < X := ((mul_le_mul' h23 le_rfl).trans_lt (by
    rw [show M ^ 7 * E * E = M ^ 5 * (M * E) ^ 2 by
      rw [mul_pow, ← mul_assoc, ← pow_add, mul_assoc, ← pow_two]]
    exact mul_lt_of_lt_one_left q0 (pow_lt_one₀ zero_le' hInvLtOne (by norm_num)))).trans_le c1
  have hXLeSq : X ≤ (M * E) ^ 2 := by
    rcases le_max_iff.1 hz.ge with z | z
    · rw [sq, hnn, max_mul] at z; exact (z.not_gt (max_lt hFinitenessBranch hTermLtX)).elim
    · exact sq.1 z
  have hLTrans := hL.trans hXLeSq
  rw [div_pow, ← mul_div_assoc, div_le_iff₀ (pow_pos M0 2), mul_pow, mul_right_comm, ← pow_add] at hLTrans
  exact le_of_mul_le_mul_right hLTrans (pow_pos hHeightPos 2)

end ArithmeticCore.GaussNorm
