/- Reading edition
Shows that under a matched quadruple with v(b0) below v(b1) and v(b3) and a kernel bound,
v(b1) < v(b3) and v(2)·v(b3)⁴ ≤ v(b1)⁴.
-/

import P.Arithmetic.T.TwistedPermutationInvariance

noncomputable section
namespace ArithmeticCore.GaussNorm
open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth

theorem ordered_valuation_comparison {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F] {D : Derivation K F F} {w : Valuation F Γ}
    {δ : F → F} {b : Fin 4 → F} {X : Γ} (h2 : w 2 < 1) (s : ExistsOcticWithUniqueSingularRoot.NondegenerateSolution D b) (hPair2 : w (b 0) < w (b 1))
    (hLt03 : w (b 0) < w (b 3)) (hDataZ : ExistsOcticWithUniqueSingularRoot.AdmissiblePairBounds D w δ b X) (hL : w 2 * ExistsOcticWithUniqueSingularRoot.pairNormalizedMinorBound D w b ^ 2 ≤ X) :
    w (b 1) < w (b 3) ∧ w 2 * w (b 3) ^ 4 ≤ w (b 1) ^ 4 := by
  obtain ⟨σ, hR, hz, hn⟩ := hDataZ
  have hPos13 : 0 < n746359 w b := zero_lt_iff.2 (maxValuation_ne_zero w s.ne)
  have hbe : w (b 0 ^ 8 - b 1 ^ 8) = w (b 1) ^ 8 := by
    rw [← map_pow]
    exact w.map_sub_eq_of_lt_right (by rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hPair2 zero_le' (by norm_num))
  have e' : b 2 ^ 8 - b 3 ^ 8 = b 0 ^ 8 - b 1 ^ 8 := by linear_combination -s.eq
  have hem : ExistsOcticWithUniqueSingularRoot.e721402 w b = w (b 1) / n746359 w b := by rw [ExistsOcticWithUniqueSingularRoot.e721402, max_eq_right hPair2.le]
  have hnb : ExistsOcticWithUniqueSingularRoot.o097893 w b = ExistsOcticWithUniqueSingularRoot.e721402 w b ^ 8 := by rw [ExistsOcticWithUniqueSingularRoot.o097893, ExistsOcticWithUniqueSingularRoot.octicDifference, hbe, hem, div_pow]
  have top : ∀ {M : Γ}, w (b 1) < M → w (b 2) < M → w (b 3) < M → n746359 w b < M := fun a1 a2 a3 => by
    obtain ⟨k, hk⟩ := exists_coord_valuation_eq_max w b
    rw [← hk]
    fin_cases k
    exacts [hPair2.trans a1, a1, a2, a3]
  obtain ⟨rfl, hSqLeCube⟩ : σ = false ∧ ExistsOcticWithUniqueSingularRoot.e721402 w b < 1 := by
    cases σ
    · refine ⟨rfl, by_contra fun z => ?_⟩
      have hR' : ExistsOcticWithUniqueSingularRoot.IsAdmissibleBlock D w δ b := hR
      rw [ExistsOcticWithUniqueSingularRoot.IsAdmissibleBlock, if_neg z, hnb] at hR'
      exact z ((pow_lt_one_iff_of_nonneg zero_le' (by norm_num)).1 hR'.2.1)
    · exfalso
      have hR' : ExistsOcticWithUniqueSingularRoot.IsAdmissibleBlock D w δ (swapPairs3 b) := hR
      by_cases z : ExistsOcticWithUniqueSingularRoot.e721402 w (swapPairs3 b) < 1
      · have z' : max (w (b 2)) (w (b 3)) / n746359 w (swapPairs3 b) < 1 := z
        rw [coord_max_swap_pairs, div_lt_one₀ hPos13, max_lt_iff] at z'
        have := octic_sum_sub_lt_of_all_lt w (hLt03.trans z'.2) z'.2 z'.1
        rw [show b 0 ^ 8 + b 3 ^ 8 - b 2 ^ 8 = b 1 ^ 8 by linear_combination s.eq] at this
        exact (top (valuation_lt_of_pow_eight_lt w this) z'.1 z'.2).false
      · rw [ExistsOcticWithUniqueSingularRoot.IsAdmissibleBlock, if_neg z] at hR'
        have a1 : max (w (b 0)) (w (b 1)) / n746359 w (swapPairs3 (swapPairs3 b)) = 1 := hR'.1
        have a2 : w (b 2 ^ 8 - b 3 ^ 8) / n746359 w (swapPairs3 b) ^ 8 < 1 := hR'.2.1
        rw [coord_max_swap_pairs, coord_max_swap_pairs, max_eq_right hPair2.le] at a1
        rw [coord_max_swap_pairs, e', hbe, ← div_pow, a1, one_pow] at a2
        exact a2.false
  replace hz : ExistsOcticWithUniqueSingularRoot.primaryBoundSquared D w δ b = X ^ 2 := hz
  replace hn : ExistsOcticWithUniqueSingularRoot.secondaryBound D w δ b ≤ w 2 * X := hn
  have b1 : w (b 1) < n746359 w b := by rwa [hem, div_lt_one₀ hPos13] at hSqLeCube
  have bottomRightBlock : max (w (b 2)) (w (b 3)) = n746359 w b := le_antisymm (max_le (coord_valuation_le_max _ _ _) (coord_valuation_le_max _ _ _))
    (le_of_not_gt fun z => (top b1 ((le_max_left _ _).trans_lt z) ((le_max_right _ _).trans_lt z)).false)
  obtain ⟨b2, first_index_card_le_two_pow_T⟩ := both_eq_max_of_octic_diff_lt w hPos13.ne' bottomRightBlock (by rw [e', hbe]; exact pow_lt_pow_left₀ b1 zero_le' (by norm_num))
  have M0 : 0 < ExistsOcticWithUniqueSingularRoot.e721402 w b := by
    rw [hem]; exact zero_lt_iff.2 (div_ne_zero (w.ne_zero_iff.2 (s.ne 1)) hPos13.ne')
  have hCastNonneg2 : 0 < f670928 D w b := zero_lt_iff.2 (ratio_ne_zero w s)
  have homogeneous_eq_span_variable_pow : ExistsOcticWithUniqueSingularRoot.pairNormalizedMinorBound D w b = f670928 D w b / ExistsOcticWithUniqueSingularRoot.e721402 w b := by
    rw [ExistsOcticWithUniqueSingularRoot.pairNormalizedMinorBound, pairMaxRatio, bottomRightBlock, max_eq_right hPair2.le, min_eq_left b1.le, hem]
  have h23 : w (derivativeBracket D b 2 3) / n746359 w b ^ 2 ≤ ExistsOcticWithUniqueSingularRoot.e721402 w b ^ 7 * f670928 D w b := by
    have l : ∀ i, w (b i) ≤ w (b 1) → w (b i ^ 7 * derivativeBracket D b i 3) ≤
        w (b 1) ^ 7 * Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D b q.1 q.2) := fun i h => by
      rw [map_mul, map_pow]
      exact mul_le_mul' (pow_le_pow_left' h 7)
        (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D b q.1 q.2)) (Finset.mem_univ (i, 3)))
    have := w.map_sub_le (l 0 hPair2.le) (l 1 le_rfl)
    rw [← wronskPair_fermat_relation D b s.eq, map_mul, map_pow, b2, ← le_div_iff₀' (pow_pos hPos13 7)] at this
    rw [hem, f670928, div_pow, ← mul_div_assoc, div_mul_eq_mul_div, div_eq_mul_inv _ (n746359 w b ^ 2),
      div_eq_mul_inv _ (n746359 w b ^ 2)]
    exact mul_le_mul' this le_rfl
  have hnn : ValuationComplexes.o153732 D w b = max (ExistsOcticWithUniqueSingularRoot.normalizedFirstMinor D w b) (w (derivativeBracket D b 2 3) / n746359 w b ^ 2) := by
    rw [ValuationComplexes.o153732, ExistsOcticWithUniqueSingularRoot.normalizedFirstMinor, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, max_mul]
  have p0 := combinedGeneratorBound_holds K F D w δ b X h2 s hSqLeCube
  have hScaleLe4 : w 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' h2.le h2.le
  rw [ExistsOcticWithUniqueSingularRoot.secondaryBound, hz] at hn
  rw [ExistsOcticWithUniqueSingularRoot.primaryBoundSquared, ExistsOcticWithUniqueSingularRoot.p531163, hnb, if_neg (lt_irrefl _), max_eq_left zero_le',
    max_eq_left (mul_le_of_le_one_left' hScaleLe4)] at hz
  rw [homogeneous_eq_span_variable_pow] at hL
  rw [first_index_card_le_two_pow_T, ← le_div_iff₀ (pow_pos hPos13 4), ← div_pow, ← hem]
  refine ⟨b1, ?_⟩
  generalize ExistsOcticWithUniqueSingularRoot.e721402 w b = M at *
  generalize f670928 D w b = E at *
  have q0 : 0 < (M * E) ^ 2 := pow_pos (mul_pos M0 hCastNonneg2) 2
  rw [show E ^ 4 * (M ^ 8) ^ 2 / (M ^ 4 * M ^ 8) = ((M * E) ^ 2) ^ 2 by
    rw [div_eq_iff (mul_pos (pow_pos M0 4) (pow_pos M0 8)).ne']
    simp only [← pow_mul, mul_pow, ← pow_add]
    rw [mul_comm (M ^ _) (E ^ _), mul_assoc, ← pow_add]] at hz
  have sq : ∀ {x y : Γ}, x ^ 2 ≤ y ^ 2 ↔ x ≤ y := pow_le_pow_iff_left₀ zero_le' zero_le' two_ne_zero
  have c1 := sq.1 ((le_max_right _ _).trans hz.le)
  have finiteness_branch_of_auxiliary_results := sq.1 ((le_max_left _ _).trans hz.le)
  rw [if_neg fun z => (c1.trans (sq.1 z)).not_gt (mul_lt_of_lt_one_left q0 h2)] at hn
  rw [hnn, max_mul, max_le_iff] at finiteness_branch_of_auxiliary_results
  have slotLabels := (p0 c1 finiteness_branch_of_auxiliary_results.1 (hn.trans_lt (mul_lt_of_lt_one_left (q0.trans_le c1) h2))).2
  have widthFactor : w (derivativeBracket D b 2 3) / n746359 w b ^ 2 * E < X := ((mul_le_mul' h23 le_rfl).trans_lt (by
    rw [show M ^ 7 * E * E = M ^ 5 * (M * E) ^ 2 by
      rw [mul_pow, ← mul_assoc, ← pow_add, mul_assoc, ← pow_two]]
    exact mul_lt_of_lt_one_left q0 (pow_lt_one₀ zero_le' hSqLeCube (by norm_num)))).trans_le c1
  have hPowerLower2 : X ≤ (M * E) ^ 2 := by
    rcases le_max_iff.1 hz.ge with z | z
    · rw [sq, hnn, max_mul] at z; exact (z.not_gt (max_lt slotLabels widthFactor)).elim
    · exact sq.1 z
  have hLowerBound6 := hL.trans hPowerLower2
  rw [div_pow, ← mul_div_assoc, div_le_iff₀ (pow_pos M0 2), mul_pow, mul_right_comm, ← pow_add] at hLowerBound6
  exact le_of_mul_le_mul_right hLowerBound6 (pow_pos hCastNonneg2 2)

end ArithmeticCore.GaussNorm
