/- Reading edition
Combines valuation estimates and differentiated octic identities to establish uniqueness
of the admissible pairing and invariance of its two bounds under pair exchange.
-/

import P.Arithmetic.O.OcticFourTermFinitenessAssembly

noncomputable section

namespace ArithmeticCore.OcticBounds

open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth IntermediateField

namespace translation_gives_choice

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem coordinate_le_sup3 (w : Valuation F Γ) (b : Fin 4 → F) (i : Fin 4) : w (b i) ≤ maxCoordValuation w b :=
  Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)

theorem coordinate_sup_eq_pair_max (w : Valuation F Γ) (b : Fin 4 → F) :
    maxCoordValuation w b = max (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i <;> simp
  · simp only [max_le_iff]
    exact ⟨⟨coordinate_le_sup3 w b 0, coordinate_le_sup3 w b 1⟩, coordinate_le_sup3 w b 2, coordinate_le_sup3 w b 3⟩

theorem coordinate_sup_pos (w : Valuation F Γ) (b : Fin 4 → F) (h : ∀ i, b i ≠ 0) : 0 < maxCoordValuation w b :=
  lt_of_lt_of_le ((Valuation.pos_iff w).2 (h 0)) (coordinate_le_sup3 w b 0)

theorem both_eq_max_of_octic_diff_lt2 (w : Valuation F Γ) {x y : F} {N : Γ} (hm : max (w x) (w y) = N)
    (hs : w (x ^ 8 - y ^ 8) < N ^ 8) : w x = N ∧ w y = N := by
  have hx : w x ≤ N := hm ▸ le_max_left _ _
  have hy : w y ≤ N := hm ▸ le_max_right _ _
  by_contra hc
  rcases lt_or_eq_of_le hx with hx' | hx'
  · have hy' : w y = N := by
      rcases max_choice (w x) (w y) with h | h <;> rw [h] at hm
      · exact absurd hm (ne_of_lt hx')
      · exact hm
    have hMulLe33 : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow, hy']; exact pow_lt_pow_left₀ hx' zero_le (by norm_num)
    rw [Valuation.map_sub_swap, Valuation.map_sub_eq_of_lt_left _ hMulLe33, map_pow, hy'] at hs
    exact lt_irrefl _ hs
  · have hy' : w y < N := lt_of_le_of_ne hy fun h => hc ⟨hx', h⟩
    have hMulLe33 : w (y ^ 8) < w (x ^ 8) := by
      rw [map_pow, map_pow, hx']; exact pow_lt_pow_left₀ hy' zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left _ hMulLe33, map_pow, hx'] at hs
    exact lt_irrefl _ hs

end translation_gives_choice

namespace translation_gives_choice
variable {K F : Type} [Field K] [Field F] [Algebra K F]

def minorSup (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) : Γ :=
  Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D b q.1 q.2)

theorem coordinate_sup_swap_pairs (w : Valuation F Γ) (b : Fin 4 → F) : maxCoordValuation w (swapPairs3 b) = maxCoordValuation w b := by
  rw [coordinate_sup_eq_pair_max, coordinate_sup_eq_pair_max]; simp [swapPairs3, max_comm]

theorem admissible_valuation_dichotomy (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F)
    (hNonzero : ∀ i, b i ≠ 0) (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (h : IsAdmissibleBlock D w δ b) :
    (max (w (b 0)) (w (b 1)) < maxCoordValuation w b ∧ w (b 2) = maxCoordValuation w b ∧ w (b 3) = maxCoordValuation w b) ∨
    ((∀ i, w (b i) = maxCoordValuation w b) ∧ w (derivativeBracket D b 0 1) < minorSup D w b ∧ w (derivativeBracket D b 2 3) < minorSup D w b) := by
  have hN := coordinate_sup_pos w b hNonzero
  have hNormEighthPos : (0 : Γ) < maxCoordValuation w b ^ 8 := pow_pos hN 8
  have hbe : b 2 ^ 8 - b 3 ^ 8 = b 0 ^ 8 - b 1 ^ 8 := by linear_combination -heq
  unfold IsAdmissibleBlock at h
  split_ifs at h with hem
  · left
    have hm : max (w (b 0)) (w (b 1)) < maxCoordValuation w b := by
      rwa [firstPairMaxRatio, div_lt_one₀ hN] at hem
    have h23 : max (w (b 2)) (w (b 3)) = maxCoordValuation w b := by
      rw [coordinate_sup_eq_pair_max w b] at hm ⊢
      rcases max_choice (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) with h' | h' <;>
        rw [h'] at hm ⊢
      · exact absurd hm (lt_irrefl _)
    have hs : w (b 2 ^ 8 - b 3 ^ 8) < maxCoordValuation w b ^ 8 := by
      rw [hbe]
      refine lt_of_le_of_lt (Valuation.map_sub _ _ _) ?_
      rw [map_pow, map_pow]
      exact max_lt (pow_lt_pow_left₀ (lt_of_le_of_lt (le_max_left _ _) hm) zero_le (by norm_num))
        (pow_lt_pow_left₀ (lt_of_le_of_lt (le_max_right _ _) hm) zero_le (by norm_num))
    exact ⟨hm, both_eq_max_of_octic_diff_lt2 w h23 hs⟩
  · right
    obtain ⟨hSpec29, hnb, hnn, -⟩ := h
    have hMaxLowEq : max (w (b 0)) (w (b 1)) = maxCoordValuation w b := by
      refine le_antisymm (max_le (coordinate_le_sup3 w b 0) (coordinate_le_sup3 w b 1)) ?_
      rw [firstPairMaxRatio, div_lt_one₀ hN] at hem
      exact not_lt.1 hem
    have hMaxHighEq : max (w (b 2)) (w (b 3)) = maxCoordValuation w b := by
      rw [firstPairMaxRatio, coordinate_sup_swap_pairs, div_eq_one_iff_eq (ne_of_gt hN)] at hSpec29
      rw [← hSpec29]; simp [swapPairs3]
    have hs : w (b 0 ^ 8 - b 1 ^ 8) < maxCoordValuation w b ^ 8 := by
      rwa [normalizedOcticDifference, div_lt_one₀ hNormEighthPos] at hnb
    have hs' : w (b 2 ^ 8 - b 3 ^ 8) < maxCoordValuation w b ^ 8 := by rwa [hbe]
    obtain ⟨h0, h1⟩ := both_eq_max_of_octic_diff_lt2 w hMaxLowEq hs
    obtain ⟨h2, h3⟩ := both_eq_max_of_octic_diff_lt2 w hMaxHighEq hs'
    refine ⟨fun i => by fin_cases i <;> assumption, ?_⟩
    have hN2 : (0 : Γ) < maxCoordValuation w b ^ 2 := pow_pos hN 2
    rw [normalizedBracketPairMax, normalizedBracketSup, div_lt_div_iff_of_pos_right hN2, max_lt_iff] at hnn
    exact hnn

end translation_gives_choice

namespace translation_gives_choice
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem minor_valuation_symm (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (i j : Fin 4) :
    w (derivativeBracket D a j i) = w (derivativeBracket D a i j) := by
  rw [← Valuation.map_neg]; congr 1; simp only [derivativeBracket]; ring

theorem transfer (D : Derivation K F F) (w : Valuation F Γ) (a b : Fin 4 → F) (σ : Fin 4 → Fin 4)
    (hσ : Function.Surjective σ) (c : Fin 4 → F) (hc : ∀ x, D (c x) = 0) (hw : ∀ x, w (c x) = 1)
    (hb : ∀ x, b x = c x * a (σ x)) :
    (∀ x, w (b x) = w (a (σ x))) ∧ (∀ x y, w (derivativeBracket D b x y) = w (derivativeBracket D a (σ x) (σ y))) ∧
      maxCoordValuation w b = maxCoordValuation w a ∧ minorSup D w b = minorSup D w a := by
  have h1 : ∀ x, w (b x) = w (a (σ x)) := fun x => by rw [hb, map_mul, hw, one_mul]
  have h2 : ∀ x y, w (derivativeBracket D b x y) = w (derivativeBracket D a (σ x) (σ y)) := fun x y => by
    have : derivativeBracket D b x y = c x * c y * derivativeBracket D a (σ x) (σ y) := by
      simp only [derivativeBracket, hb, Derivation.leibniz, hc, smul_eq_mul]; ring
    rw [this, map_mul, map_mul, hw, hw, one_mul, one_mul]
  refine ⟨h1, h2, le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · exact Finset.sup_le fun x _ => (h1 x).symm ▸ coordinate_le_sup3 w a (σ x)
  · refine Finset.sup_le fun y _ => ?_
    obtain ⟨x, rfl⟩ := hσ y
    exact (h1 x) ▸ coordinate_le_sup3 w b x
  · refine Finset.sup_le fun q _ => ?_
    rw [h2]; exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D a q.1 q.2))
      (Finset.mem_univ (σ q.1, σ q.2))
  · refine Finset.sup_le fun q _ => ?_
    obtain ⟨x, hx⟩ := hσ q.1
    obtain ⟨y, hy⟩ := hσ q.2
    have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D b q.1 q.2))
      (Finset.mem_univ (x, y))
    simp only at this
    rw [h2, hx, hy] at this
    exact this

theorem transfer_admissible_dichotomy (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a b : Fin 4 → F)
    (σ : Fin 4 → Fin 4) (hσ : Function.Surjective σ) (c : Fin 4 → F) (hc : ∀ x, D (c x) = 0)
    (hw : ∀ x, w (c x) = 1) (hb : ∀ x, b x = c x * a (σ x))
    (hNonzero : ∀ i, b i ≠ 0) (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (h : IsAdmissibleBlock D w δ b) :
    (w (a (σ 0)) < maxCoordValuation w a ∧ w (a (σ 1)) < maxCoordValuation w a ∧ w (a (σ 2)) = maxCoordValuation w a ∧
      w (a (σ 3)) = maxCoordValuation w a) ∨
    ((∀ i, w (a i) = maxCoordValuation w a) ∧ w (derivativeBracket D a (σ 0) (σ 1)) < minorSup D w a ∧
      w (derivativeBracket D a (σ 1) (σ 0)) < minorSup D w a ∧ w (derivativeBracket D a (σ 2) (σ 3)) < minorSup D w a ∧
      w (derivativeBracket D a (σ 3) (σ 2)) < minorSup D w a) := by
  obtain ⟨h1, h2, h3, h4⟩ := transfer D w a b σ hσ c hc hw hb
  rcases admissible_valuation_dichotomy D w δ b hNonzero heq h with ⟨hm, hb2, hCaseRest⟩ | ⟨hAllNorm, hp, hq⟩
  · left
    rw [max_lt_iff, h1, h1, h3] at hm
    rw [h1, h3] at hb2 hCaseRest
    exact ⟨hm.1, hm.2, hb2, hCaseRest⟩
  · right
    rw [h2, h4] at hp hq
    refine ⟨fun i => ?_, hp, by rwa [minor_valuation_symm], hq, by rwa [minor_valuation_symm]⟩
    obtain ⟨x, rfl⟩ := hσ i
    rw [← h1, hAllNorm x, h3]

end translation_gives_choice

namespace translation_gives_choice
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem deriv_octic_relation2 [CharZero F] (D : Derivation K F F) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) :
    a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) = a 1 ^ 7 * D (a 1) + a 2 ^ 7 * D (a 2) := by
  have h := congrArg D heq
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h
  have hMulLe33 : (8 : F) * (a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) - a 1 ^ 7 * D (a 1) -
      a 2 ^ 7 * D (a 2)) = 0 := by
    push_cast at h; linear_combination h
  rcases mul_eq_zero.1 hMulLe33 with h | h
  · norm_num at h
  · linear_combination h

theorem valuation_third_lt_of_sum_eq_zero (w : Valuation F Γ) {x y z : F} {M : Γ} (h : x + y + z = 0) (hx : w x < M)
    (hy : w y < M) : w z < M := by
  have : z = -(x + y) := by linear_combination h
  rw [this, Valuation.map_neg]
  exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hx hy)

theorem valuation_seventh_pow_mul_lt_iff (w : Valuation F Γ) {u p : F} {N E : Γ} (hN : 0 < N) (hu : w u = N) :
    w (u ^ 7 * p) < N ^ 7 * E ↔ w p < E := by
  rw [map_mul, map_pow, hu]
  have h7 : (0 : Γ) < N ^ 7 := pow_pos hN 7
  constructor
  · intro h; by_contra h'
    exact absurd (mul_le_mul_of_nonneg_left (not_lt.1 h') (le_of_lt h7)) (not_le.2 h)
  · intro h; exact mul_lt_mul_of_pos_left h h7

theorem third_weighted_term_lt (w : Valuation F Γ) {u1 uTwo6 uThree2 p1 p2 pThree2 : F} {N E : Γ} (hN : 0 < N)
    (h1 : w u1 = N) (h2 : w uTwo6 = N) (h3 : w uThree2 = N)
    (h : u1 ^ 7 * p1 + uTwo6 ^ 7 * p2 + uThree2 ^ 7 * pThree2 = 0) (hp1 : w p1 < E) (hp2 : w p2 < E) :
    w pThree2 < E :=
  (valuation_seventh_pow_mul_lt_iff w hN h3).1 (valuation_third_lt_of_sum_eq_zero w h ((valuation_seventh_pow_mul_lt_iff w hN h1).2 hp1) ((valuation_seventh_pow_mul_lt_iff w hN h2).2 hp2))

theorem not_all_minors_lt_sup (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F)
    (h : ∀ x y : Fin 4, x < y → w (derivativeBracket D a x y) < minorSup D w a) : False := by
  have hE : (0 : Γ) < minorSup D w a := lt_of_le_of_lt zero_le (h 0 1 (by decide))
  have : minorSup D w a < minorSup D w a := by
    refine (Finset.sup_lt_iff hE).2 fun q _ => ?_
    obtain ⟨x, y⟩ := q
    rcases lt_trichotomy x y with hxy | rfl | hxy
    · exact h x y hxy
    · simpa [derivativeBracket] using hE
    · rw [minor_valuation_symm]; exact h y x hxy
  exact lt_irrefl _ this

theorem weighted_minor_sums_eq_zero [CharZero F] (D : Derivation K F F) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) :
    (a 1) ^ 7 * derivativeBracket D a 1 0 + (a 2) ^ 7 * derivativeBracket D a 2 0 + (a 3) ^ 7 * derivativeBracket D a 0 3 = 0 ∧
    (a 0) ^ 7 * derivativeBracket D a 0 1 + (a 3) ^ 7 * derivativeBracket D a 3 1 + (a 2) ^ 7 * derivativeBracket D a 1 2 = 0 ∧
    (a 0) ^ 7 * derivativeBracket D a 0 2 + (a 3) ^ 7 * derivativeBracket D a 3 2 + (a 1) ^ 7 * derivativeBracket D a 2 1 = 0 := by
  have hd := deriv_octic_relation2 D a heq
  refine ⟨?_, ?_, ?_⟩ <;> simp only [derivativeBracket]
  · linear_combination (-(D (a 0))) * heq + a 0 * hd
  · linear_combination (D (a 1)) * heq - a 1 * hd
  · linear_combination (D (a 2)) * heq - a 2 * hd

variable [CharZero F] (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F)

theorem incompatible_small_pairs_01_02 (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hNonzero : ∀ i, a i ≠ 0)
    (hAllNorm : ∀ i, w (a i) = maxCoordValuation w a) (hThirdLt2 : w (derivativeBracket D a 0 1) < minorSup D w a)
    (h23 : w (derivativeBracket D a 2 3) < minorSup D w a) (hZeroTwoLt : w (derivativeBracket D a 0 2) < minorSup D w a)
    (h13 : w (derivativeBracket D a 1 3) < minorSup D w a) : False := by
  have hN := coordinate_sup_pos w a hNonzero
  obtain ⟨hRelSum2, r1, -⟩ := weighted_minor_sums_eq_zero D a heq
  have hZeroThreeLt := third_weighted_term_lt w hN (hAllNorm 1) (hAllNorm 2) (hAllNorm 3) hRelSum2 (by rwa [minor_valuation_symm]) (by rwa [minor_valuation_symm])
  have h12 := third_weighted_term_lt w hN (hAllNorm 0) (hAllNorm 3) (hAllNorm 2) r1 hThirdLt2 (by rwa [minor_valuation_symm])
  refine not_all_minors_lt_sup D w a fun x y hxy => ?_
  fin_cases x <;> fin_cases y <;> first | exact absurd hxy (by decide) | assumption

theorem incompatible_small_pairs_01_03 (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hNonzero : ∀ i, a i ≠ 0)
    (hAllNorm : ∀ i, w (a i) = maxCoordValuation w a) (hThirdLt2 : w (derivativeBracket D a 0 1) < minorSup D w a)
    (h23 : w (derivativeBracket D a 2 3) < minorSup D w a) (hZeroThreeLt : w (derivativeBracket D a 0 3) < minorSup D w a)
    (h12 : w (derivativeBracket D a 1 2) < minorSup D w a) : False := by
  have hN := coordinate_sup_pos w a hNonzero
  obtain ⟨hRelSum2, r1, -⟩ := weighted_minor_sums_eq_zero D a heq
  have hCycleA : (a 1) ^ 7 * derivativeBracket D a 1 0 + (a 3) ^ 7 * derivativeBracket D a 0 3 + (a 2) ^ 7 * derivativeBracket D a 2 0 = 0 := by
    linear_combination hRelSum2
  have hSumZero22 : (a 0) ^ 7 * derivativeBracket D a 0 1 + (a 2) ^ 7 * derivativeBracket D a 1 2 + (a 3) ^ 7 * derivativeBracket D a 3 1 = 0 := by
    linear_combination r1
  have hZeroTwoLt := third_weighted_term_lt w hN (hAllNorm 1) (hAllNorm 3) (hAllNorm 2) hCycleA (by rwa [minor_valuation_symm]) hZeroThreeLt
  have h13 := third_weighted_term_lt w hN (hAllNorm 0) (hAllNorm 2) (hAllNorm 3) hSumZero22 hThirdLt2 h12
  rw [minor_valuation_symm] at hZeroTwoLt h13
  refine not_all_minors_lt_sup D w a fun x y hxy => ?_
  fin_cases x <;> fin_cases y <;> first | exact absurd hxy (by decide) | assumption

theorem incompatible_small_pairs_02_03 (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hNonzero : ∀ i, a i ≠ 0)
    (hAllNorm : ∀ i, w (a i) = maxCoordValuation w a) (hZeroTwoLt : w (derivativeBracket D a 0 2) < minorSup D w a)
    (h13 : w (derivativeBracket D a 1 3) < minorSup D w a) (hZeroThreeLt : w (derivativeBracket D a 0 3) < minorSup D w a)
    (h12 : w (derivativeBracket D a 1 2) < minorSup D w a) : False := by
  have hN := coordinate_sup_pos w a hNonzero
  obtain ⟨-, r1, r2⟩ := weighted_minor_sums_eq_zero D a heq
  have hSumZero22 : (a 3) ^ 7 * derivativeBracket D a 3 1 + (a 2) ^ 7 * derivativeBracket D a 1 2 + (a 0) ^ 7 * derivativeBracket D a 0 1 = 0 := by
    linear_combination r1
  have hCycleB : (a 0) ^ 7 * derivativeBracket D a 0 2 + (a 1) ^ 7 * derivativeBracket D a 2 1 + (a 3) ^ 7 * derivativeBracket D a 3 2 = 0 := by
    linear_combination r2
  have hThirdLt2 := third_weighted_term_lt w hN (hAllNorm 3) (hAllNorm 2) (hAllNorm 0) hSumZero22 (by rwa [minor_valuation_symm]) h12
  have h23 := third_weighted_term_lt w hN (hAllNorm 0) (hAllNorm 1) (hAllNorm 3) hCycleB hZeroTwoLt (by rwa [minor_valuation_symm])
  rw [minor_valuation_symm] at h23
  refine not_all_minors_lt_sup D w a fun x y hxy => ?_
  fin_cases x <;> fin_cases y <;> first | exact absurd hxy (by decide) | assumption

end translation_gives_choice

namespace translation_gives_choice
variable {K F : Type} [Field K] [Field F] [Algebra K F]

def sig (q : Fin 3 × Bool) : Fin 4 → Fin 4 :=
  if q.2 then ![![2, 3, 0, 1], ![1, 3, 0, 2], ![2, 1, 0, 3]] q.1
  else ![![0, 1, 2, 3], ![0, 2, 1, 3], ![0, 3, 2, 1]] q.1

def coordinateBlockScale (ζ : F) (i : Fin 3) : Fin 4 → F := if i = 2 then ![1, ζ, 1, ζ] else fun _ => 1

theorem sig_surjective (q : Fin 3 × Bool) : Function.Surjective (sig q) := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s <;> decide

theorem select_coordinate_block_apply (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool) (x : Fin 4) :
    selectedColumn a ζ q x = coordinateBlockScale ζ q.1 x * a (sig q x) := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s <;> fin_cases x <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, sig, coordinateBlockScale]

theorem valuation_eighth_root_neg_one3 (w : Valuation F Γ) {ζ : F} (hz : ζ ^ 8 = -1) : w ζ = 1 := by
  have h : w ζ ^ 8 = 1 := by rw [← map_pow, hz, Valuation.map_neg, map_one]
  rcases lt_trichotomy (w ζ) 1 with h' | h' | h'
  · exact absurd h (ne_of_lt (pow_lt_one₀ zero_le h' (by norm_num)))
  · exact h'
  · exact absurd h (ne_of_gt (one_lt_pow₀ h' (by norm_num)))

theorem derivation_eighth_root_neg_one [CharZero F] (D : Derivation K F F) {ζ : F} (hz : ζ ^ 8 = -1) : D ζ = 0 := by
  have h := congrArg D hz
  rw [Derivation.leibniz_pow, map_neg, Derivation.map_one_eq_zero, neg_zero] at h
  simp only [nsmul_eq_mul, smul_eq_mul] at h
  have hζ : ζ ≠ 0 := by rintro rfl; norm_num at hz
  rcases mul_eq_zero.1 h with h | h
  · norm_num at h
  rcases mul_eq_zero.1 h with h | h
  · exact absurd (pow_eq_zero_iff (by norm_num) |>.1 h) hζ
  · exact h

theorem derivation_pairing_factor_eq_zero [CharZero F] (D : Derivation K F F) {ζ : F} (hz : ζ ^ 8 = -1) (i : Fin 3)
    (x : Fin 4) :
    D (coordinateBlockScale ζ i x) = 0 := by
  have := derivation_eighth_root_neg_one D hz
  unfold coordinateBlockScale; split_ifs <;> fin_cases x <;> simp [this]

theorem valuation_pairing_factor_eq_one (w : Valuation F Γ) {ζ : F} (hz : ζ ^ 8 = -1) (i : Fin 3) (x : Fin 4) :
    w (coordinateBlockScale ζ i x) = 1 := by
  have := valuation_eighth_root_neg_one3 w hz
  unfold coordinateBlockScale; split_ifs <;> fin_cases x <;> simp [this]

theorem matched_basic_select_coordinate_block [CharZero F] (D : Derivation K F F) (a : Fin 4 → F) {ζ : F} (hz : ζ ^ 8 = -1)
    (hs : NondegenerateSolution D a) (q : Fin 3 × Bool) : NondegenerateSolution D (selectedColumn a ζ q) := by
  have hζ : ζ ≠ 0 := by rintro rfl; norm_num at hz
  have hD := derivation_eighth_root_neg_one D hz
  obtain ⟨heq, hNonzero, ⟨hOneLeI, hThreeLePow, hISpec⟩, hOff⟩ := hs
  refine ⟨?_, fun x => ?_, ?_, fun x y hxy => ?_⟩
  · obtain ⟨i, s⟩ := q
    fin_cases i <;> cases s <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, mul_pow, hz] <;>
      first | linear_combination heq | linear_combination -heq
  · rw [select_coordinate_block_apply]; exact mul_ne_zero (by unfold coordinateBlockScale; split_ifs <;> fin_cases x <;> simp [hζ]) (hNonzero _)
  · obtain ⟨i, s⟩ := q
    fin_cases i <;> cases s <;> refine ⟨?_, ?_, ?_⟩ <;> intro h <;>
      simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, mul_pow, hz] at h <;>
      first
      | exact hOneLeI (by linear_combination h) | exact hOneLeI (by linear_combination -h)
      | exact hOneLeI (by linear_combination h + heq) | exact hOneLeI (by linear_combination h - heq)
      | exact hOneLeI (by linear_combination -h + heq) | exact hOneLeI (by linear_combination -h - heq)
      | exact hThreeLePow (by linear_combination h) | exact hThreeLePow (by linear_combination -h)
      | exact hThreeLePow (by linear_combination h + heq) | exact hThreeLePow (by linear_combination h - heq)
      | exact hThreeLePow (by linear_combination -h + heq) | exact hThreeLePow (by linear_combination -h - heq)
      | exact hISpec (by linear_combination h) | exact hISpec (by linear_combination -h)
      | exact hISpec (by linear_combination h + heq)
  · have hinj : Function.Injective (sig q) := Finite.injective_iff_surjective.2 (sig_surjective q)
    have : derivativeBracket D (selectedColumn a ζ q) x y = coordinateBlockScale ζ q.1 x * coordinateBlockScale ζ q.1 y * derivativeBracket D a (sig q x) (sig q y) := by
      simp only [derivativeBracket, select_coordinate_block_apply, Derivation.leibniz, derivation_pairing_factor_eq_zero D hz, smul_eq_mul]; ring
    rw [this]
    refine mul_ne_zero (mul_ne_zero ?_ ?_) (hOff _ _ fun h => hxy (hinj h)) <;>
      (unfold coordinateBlockScale; split_ifs <;> fin_cases x <;> fin_cases y <;> simp [hζ])

end translation_gives_choice

namespace translation_gives_choice
variable {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]

theorem selected_pairing_dichotomy (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) {ζ : F}
    (hz : ζ ^ 8 = -1) (hs : NondegenerateSolution D a) (q : Fin 3 × Bool) (h : IsAdmissibleBlock D w δ (selectedColumn a ζ q)) :
    (w (a (sig q 0)) < maxCoordValuation w a ∧ w (a (sig q 1)) < maxCoordValuation w a ∧ w (a (sig q 2)) = maxCoordValuation w a ∧
      w (a (sig q 3)) = maxCoordValuation w a) ∨
    (w (a 0) = maxCoordValuation w a ∧ w (a 1) = maxCoordValuation w a ∧ w (a 2) = maxCoordValuation w a ∧ w (a 3) = maxCoordValuation w a ∧
      w (derivativeBracket D a (sig q 0) (sig q 1)) < minorSup D w a ∧
      w (derivativeBracket D a (sig q 1) (sig q 0)) < minorSup D w a ∧ w (derivativeBracket D a (sig q 2) (sig q 3)) < minorSup D w a ∧
      w (derivativeBracket D a (sig q 3) (sig q 2)) < minorSup D w a) := by
  have hb := matched_basic_select_coordinate_block D a hz hs q
  rcases transfer_admissible_dichotomy D w δ a (selectedColumn a ζ q) (sig q) (sig_surjective q) (coordinateBlockScale ζ q.1) (derivation_pairing_factor_eq_zero D hz q.1)
    (valuation_pairing_factor_eq_one w hz q.1) (select_coordinate_block_apply a ζ q) hb.ne hb.eq h with h | ⟨hAllNorm, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨hAllNorm 0, hAllNorm 1, hAllNorm 2, hAllNorm 3, h⟩

set_option maxHeartbeats 800000 in
theorem block_index_eq_of_admissible (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) {ζ : F}
    (hz : ζ ^ 8 = -1) (hs : NondegenerateSolution D a) (q q' : Fin 3 × Bool) (h : IsAdmissibleBlock D w δ (selectedColumn a ζ q))
    (h' : IsAdmissibleBlock D w δ (selectedColumn a ζ q')) : q'.1 = q.1 := by
  have hPairingFirst := selected_pairing_dichotomy D w δ a hz hs q h
  have hPairingSecond := selected_pairing_dichotomy D w δ a hz hs q' h'
  by_contra hNonzero
  have heq := hs.eq
  have hCoordNe := hs.ne
  obtain ⟨i, s⟩ := q
  obtain ⟨i', s'⟩ := q'
  fin_cases i <;> fin_cases i' <;> simp at hNonzero <;> cases s <;> cases s' <;>
    simp [sig] at hPairingFirst hPairingSecond <;>
    rcases hPairingFirst with ⟨x1, hScaledCBound, hCubicBound, hDeltaLe⟩ | ⟨x1, hScaledCBound, hCubicBound, hDeltaLe, hFirstAlt, hSecondAlt, hThirdAlt, hFourthAlt⟩ <;>
    rcases hPairingSecond with ⟨hOneLeY, y2, hCubeAux, hDeltaFourthVal⟩ | ⟨hOneLeY, y2, hCubeAux, hDeltaFourthVal, hExtraFirst, hExtraSecond, hExtraThird, hStep7⟩ <;>
    first
    | order
    | exact incompatible_small_pairs_01_02 D w a heq hCoordNe (fun i => by fin_cases i <;> assumption) ‹_› ‹_› ‹_› ‹_›
    | exact incompatible_small_pairs_01_03 D w a heq hCoordNe (fun i => by fin_cases i <;> assumption) ‹_› ‹_› ‹_› ‹_›
    | exact incompatible_small_pairs_02_03 D w a heq hCoordNe (fun i => by fin_cases i <;> assumption) ‹_› ‹_› ‹_› ‹_›

end translation_gives_choice

namespace translation_gives_choice
variable {K F : Type} [Field K] [Field F] [Algebra K F]

section approx
variable (w : Valuation F Γ) (δ : F → F) (hap : IsApproximateDerivation2 2 w δ)
include hap

theorem delta_mul_error_le (x y : F) : w (δ (x * y) - x * δ y - y * δ x) ≤ w 2 * (w x * w y) := by
  have h := hap.mul x y
  simpa only [Nat.cast_ofNat] using h

theorem approx_derivation_one_le : w (δ 1) ≤ w 2 := by
  have h := delta_mul_error_le w δ hap 1 1
  rw [one_mul, one_mul, map_one, mul_one, mul_one] at h
  have e : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
  rwa [e, Valuation.map_neg] at h

theorem log_product_error_le (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    w (δ (x * y) / (x * y) - δ x / x - δ y / y) ≤ w 2 := by
  have e : δ (x * y) / (x * y) - δ x / x - δ y / y = (δ (x * y) - x * δ y - y * δ x) / (x * y) := by
    field_simp; ring
  have hp : (0 : Γ) < w x * w y := by
    rw [← map_mul]; exact (Valuation.pos_iff w).2 (mul_ne_zero hx hy)
  rw [e, Valuation.map_div, map_mul, div_le_iff₀ hp]
  exact delta_mul_error_le w δ hap x y

theorem log_delta_pow_succ_error_le (x : F) (hx : x ≠ 0) (n : ℕ) :
    w (δ (x ^ (n + 1)) / x ^ (n + 1) - (n + 1 : F) * (δ x / x)) ≤ w 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : δ (x ^ (n + 1 + 1)) / x ^ (n + 1 + 1) - ((n + 1 + 1 : ℕ) : F) * (δ x / x) =
        (δ (x ^ (n + 1) * x) / (x ^ (n + 1) * x) - δ (x ^ (n + 1)) / x ^ (n + 1) - δ x / x) +
        (δ (x ^ (n + 1)) / x ^ (n + 1) - (n + 1 : F) * (δ x / x)) := by
      rw [pow_succ]; push_cast; ring
    push_cast at e ⊢
    rw [e]
    exact le_trans (Valuation.map_add _ _ _)
      (max_le (log_product_error_le w δ hap _ _ (pow_ne_zero _ hx) hx) ih)

theorem log_inverse_error_le (h : F) (hh : h ≠ 0) : w (δ h⁻¹ / h⁻¹ + δ h / h) ≤ w 2 := by
  have l := log_product_error_le w δ hap h h⁻¹ hh (inv_ne_zero hh)
  rw [mul_inv_cancel₀ hh, div_one] at l
  have e : δ h⁻¹ / h⁻¹ + δ h / h = δ 1 - (δ 1 - δ h / h - δ h⁻¹ / h⁻¹) := by ring
  rw [e]
  refine le_trans (Valuation.map_sub _ _ _) (max_le (approx_derivation_one_le w δ hap) l)

theorem log_eighth_quotient_error_le (hw : w 2 < 1) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    w (δ (g / h ^ 8) / (g / h ^ 8) - δ g / g + 8 * (δ h / h)) ≤ w 2 := by
  have hk : h⁻¹ ≠ 0 := inv_ne_zero hh
  have e1 := log_product_error_le w δ hap g (h⁻¹ ^ 8) hg (pow_ne_zero _ hk)
  have e2 := log_delta_pow_succ_error_le w δ hap h⁻¹ hk 7
  have hValFactor := log_inverse_error_le w δ hap h hh
  have hEightLeOne : w (8 : F) ≤ 1 := by
    have : (8 : F) = 2 ^ 3 := by norm_num
    rw [this, map_pow]; exact pow_le_one₀ zero_le (le_of_lt hw)
  have hq : g / h ^ 8 = g * h⁻¹ ^ 8 := by rw [inv_pow, div_eq_mul_inv]
  have e : δ (g / h ^ 8) / (g / h ^ 8) - δ g / g + 8 * (δ h / h) =
      (δ (g * h⁻¹ ^ 8) / (g * h⁻¹ ^ 8) - δ g / g - δ (h⁻¹ ^ 8) / h⁻¹ ^ 8) +
      (δ (h⁻¹ ^ (7 + 1)) / h⁻¹ ^ (7 + 1) - ((7 : ℕ) + 1 : F) * (δ h⁻¹ / h⁻¹)) +
      8 * (δ h⁻¹ / h⁻¹ + δ h / h) := by
    rw [hq]; norm_num; ring
  rw [e]
  refine le_trans (Valuation.map_add _ _ _) (max_le (le_trans (Valuation.map_add _ _ _)
    (max_le e1 e2)) ?_)
  rw [map_mul]
  calc w 8 * w (δ h⁻¹ / h⁻¹ + δ h / h) ≤ 1 * w 2 := mul_le_mul' hEightLeOne hValFactor
    _ = w 2 := one_mul _

end approx

theorem symbol_sum_inverse_quotient (D : Derivation K F F) (δ : F → F) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    symbol D δ g h + symbol D δ (g / h ^ 8) h⁻¹ =
      -((δ (g / h ^ 8) / (g / h ^ 8) - δ g / g + 8 * (δ h / h)) * (D h / h)) -
      (δ h⁻¹ / h⁻¹ + δ h / h) * (D g / g - 8 * (D h / h)) := by
  unfold symbol
  rw [Derivation.leibniz_div, Derivation.leibniz_inv, Derivation.leibniz_pow]
  simp only [smul_eq_mul, nsmul_eq_mul]
  generalize δ (g / h ^ 8) = A
  generalize δ h⁻¹ = B
  generalize δ g = C
  generalize δ h = E
  field_simp
  ring

end translation_gives_choice

namespace translation_gives_choice
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem unitB_swap_pairs (b : Fin 4 → F) (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    octicDifference (swapPairs3 b) = octicDifference b := by
  simp only [octicDifference, swapPairs3, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination -heq

theorem symbol_term_swap_difference (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) (hNonzero : ∀ i, b i ≠ 0)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (hbe : octicDifference b ≠ 0) (h2 : (2 : F) ≠ 0) :
    weightedSymbol D δ b - weightedSymbol D δ (swapPairs3 b) =
      -(octicDifference b / b 3 ^ 8 * lam D b ^ 2 *
        ((δ ((octicDifference b / b 3 ^ 8) / (b 1 / b 3) ^ 8) / ((octicDifference b / b 3 ^ 8) / (b 1 / b 3) ^ 8) -
          δ (octicDifference b / b 3 ^ 8) / (octicDifference b / b 3 ^ 8) + 8 * (δ (b 1 / b 3) / (b 1 / b 3))) / 2) /
        (b 1 / b 3) ^ 4) -
      4 * (δ (b 1 / b 3)⁻¹ / (b 1 / b 3)⁻¹ + δ (b 1 / b 3) / (b 1 / b 3)) * lam D b *
        (b 0 / b 3) ^ 7 * (derivativeBracket D b 1 0 / (b 1 * b 3)) / (b 1 / b 3) ^ 4 := by
  have h0 := hNonzero 0; have h1 := hNonzero 1; have h3 := hNonzero 3
  have hg : octicDifference b / b 3 ^ 8 ≠ 0 := div_ne_zero hbe (pow_ne_zero _ h3)
  have hh : b 1 / b 3 ≠ 0 := div_ne_zero h1 h3
  have s := symbol_sum_inverse_quotient D δ (octicDifference b / b 3 ^ 8) (b 1 / b 3) hg hh
  have hPermuteValue : weightedSymbol D δ (swapPairs3 b) = octicDifference b * -lam D b *
      symbol D δ ((octicDifference b / b 3 ^ 8) / (b 1 / b 3) ^ 8) (b 1 / b 3)⁻¹ / (2 * b 3 ^ 4 * b 1 ^ 4) := by
    have e2 : octicDifference b / b 1 ^ 8 = (octicDifference b / b 3 ^ 8) / (b 1 / b 3) ^ 8 := by
      rw [div_pow]; field_simp
    have hValFactor : b 3 / b 1 = (b 1 / b 3)⁻¹ := by rw [inv_div]
    have hLamNeg : lam D (swapPairs3 b) = -lam D b := by
      simp only [lam, derivativeBracket, swapPairs3]; simp; field_simp; ring
    rw [← e2, ← hValFactor, ← hLamNeg, ← unitB_swap_pairs b heq]
    rfl
  have hLogDerivRatio : D (b 1 / b 3) / (b 1 / b 3) = lam D b := by
    simp only [lam, derivativeBracket]; rw [Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp
  have hLogDerivDiff : D (octicDifference b / b 3 ^ 8) / (octicDifference b / b 3 ^ 8) - 8 * (D (b 1 / b 3) / (b 1 / b 3)) =
      8 * b 0 ^ 7 * derivativeBracket D b 1 0 / (octicDifference b * b 1) := by
    have hb : octicDifference b = b 0 ^ 8 - b 1 ^ 8 := rfl
    rw [Derivation.leibniz_div, Derivation.leibniz_div, hb, map_sub, Derivation.leibniz_pow,
      Derivation.leibniz_pow, Derivation.leibniz_pow]
    rw [hb] at hbe
    simp only [smul_eq_mul, nsmul_eq_mul, derivativeBracket]
    have hDiffNe : b 0 ^ 8 - b 1 ^ 8 ≠ 0 := hbe
    field_simp
    ring
  rw [hPermuteValue]
  unfold weightedSymbol
  rw [hLogDerivDiff, hLogDerivRatio] at s
  generalize δ ((octicDifference b / b 3 ^ 8) / (b 1 / b 3) ^ 8) = A at s ⊢
  generalize δ (b 1 / b 3)⁻¹ = B at s ⊢
  generalize δ (octicDifference b / b 3 ^ 8) = C at s ⊢
  generalize δ (b 1 / b 3) = E at s ⊢
  generalize symbol D δ (octicDifference b / b 3 ^ 8) (b 1 / b 3) = X at s ⊢
  generalize symbol D δ ((octicDifference b / b 3 ^ 8) / (b 1 / b 3) ^ 8) (b 1 / b 3)⁻¹ = Y at s ⊢
  linear_combination (norm := skip) (octicDifference b * lam D b / (2 * b 1 ^ 4 * b 3 ^ 4)) * s
  field_simp
  ring

end translation_gives_choice

namespace translation_gives_choice
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem symbol_term_swap_difference_le (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F)
    (hNonzero : ∀ i, b i ≠ 0) (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (hbe : octicDifference b ≠ 0)
    (h2 : (2 : F) ≠ 0) (hw : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ) (hAllNorm : ∀ i, w (b i) = maxCoordValuation w b) :
    w (weightedSymbol D δ b - weightedSymbol D δ (swapPairs3 b)) ≤ max (normalizedOcticDifference w b * normalizedBracketSup D w b ^ 2) (normalizedBracketPairMax D w b * normalizedBracketSup D w b) := by
  have hN := coordinate_sup_pos w b hNonzero
  have hNormNe : maxCoordValuation w b ≠ 0 := ne_of_gt hN
  have hg : octicDifference b / b 3 ^ 8 ≠ 0 := div_ne_zero hbe (pow_ne_zero _ (hNonzero 3))
  have hh : b 1 / b 3 ≠ 0 := div_ne_zero (hNonzero 1) (hNonzero 3)
  have hLogBound := log_eighth_quotient_error_le w δ hap hw (octicDifference b / b 3 ^ 8) (b 1 / b 3) hg hh
  have hRatioBound := log_inverse_error_le w δ hap (b 1 / b 3) hh
  rw [symbol_term_swap_difference D δ b hNonzero heq hbe h2]
  generalize (δ ((octicDifference b / b 3 ^ 8) / (b 1 / b 3) ^ 8) / ((octicDifference b / b 3 ^ 8) / (b 1 / b 3) ^ 8) -
    δ (octicDifference b / b 3 ^ 8) / (octicDifference b / b 3 ^ 8) + 8 * (δ (b 1 / b 3) / (b 1 / b 3))) = e1 at hLogBound ⊢
  generalize (δ (b 1 / b 3)⁻¹ / (b 1 / b 3)⁻¹ + δ (b 1 / b 3) / (b 1 / b 3)) = e2 at hRatioBound ⊢
  have hRatioVal : w (octicDifference b / b 3 ^ 8) = normalizedOcticDifference w b := by rw [Valuation.map_div, map_pow, hAllNorm 3]; rfl
  have hRatioOne : w (b 1 / b 3) = 1 := by rw [Valuation.map_div, hAllNorm, hAllNorm, div_self hNormNe]
  have wr : w (b 0 / b 3) = 1 := by rw [Valuation.map_div, hAllNorm, hAllNorm, div_self hNormNe]
  have hN2 : (0 : Γ) < maxCoordValuation w b ^ 2 := pow_pos hN 2
  have wl : w (lam D b) ≤ normalizedBracketSup D w b := by
    rw [lam, Valuation.map_div, map_mul, hAllNorm, hAllNorm, ← sq, normalizedBracketSup, div_le_div_iff_of_pos_right hN2]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D b q.1 q.2)) (Finset.mem_univ (3, 1))
  have wp : w (derivativeBracket D b 1 0 / (b 1 * b 3)) ≤ normalizedBracketPairMax D w b := by
    rw [Valuation.map_div, map_mul, hAllNorm, hAllNorm, ← sq, normalizedBracketPairMax, div_le_div_iff_of_pos_right hN2,
      minor_valuation_symm]
    exact le_max_left _ _
  have hTwoPos3 : (0 : Γ) < w 2 := (Valuation.pos_iff w).2 h2
  have hFourLe18 : w (4 : F) ≤ 1 := by
    have : (4 : F) = 2 ^ 2 := by norm_num
    rw [this, map_pow]; exact pow_le_one₀ zero_le (le_of_lt hw)
  refine le_trans (Valuation.map_sub _ _ _) (max_le_max ?_ ?_)
  · rw [Valuation.map_neg, Valuation.map_div, map_pow, hRatioOne, one_pow, div_one, map_mul, map_mul,
      map_pow, hRatioVal, Valuation.map_div]
    calc normalizedOcticDifference w b * w (lam D b) ^ 2 * (w e1 / w 2) ≤ normalizedOcticDifference w b * normalizedBracketSup D w b ^ 2 * 1 :=
          mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le wl 2))
            ((div_le_one₀ hTwoPos3).2 hLogBound)
      _ = normalizedOcticDifference w b * normalizedBracketSup D w b ^ 2 := mul_one _
  · rw [Valuation.map_div, map_pow, hRatioOne, one_pow, div_one, map_mul, map_mul, map_mul, map_mul,
      map_pow, wr, one_pow, mul_one]
    have h42 : w 4 * w e2 ≤ 1 := mul_le_one' hFourLe18 (le_trans hRatioBound (le_of_lt hw))
    calc w 4 * w e2 * w (lam D b) * w (derivativeBracket D b 1 0 / (b 1 * b 3)) ≤ 1 * normalizedBracketSup D w b * normalizedBracketPairMax D w b :=
          mul_le_mul' (mul_le_mul' h42 wl) wp
      _ = normalizedBracketPairMax D w b * normalizedBracketSup D w b := by rw [one_mul, mul_comm]

end translation_gives_choice

namespace translation_gives_choice
variable {K F : Type} [Field K] [Field F] [Algebra K F]

omit [Field F] in
theorem swap_pairs_swap_pairs6 (b : Fin 4 → F) : swapPairs3 (swapPairs3 b) = b := by
  funext x; fin_cases x <;> rfl

theorem first_pair_ratio_le_one (w : Valuation F Γ) (b : Fin 4 → F) (hNonzero : ∀ i, b i ≠ 0) : firstPairMaxRatio w b ≤ 1 := by
  rw [firstPairMaxRatio, div_le_one₀ (coordinate_sup_pos w b hNonzero)]
  exact max_le (coordinate_le_sup3 w b 0) (coordinate_le_sup3 w b 1)

theorem max_sq_eq_of_sub_sq_le (w : Valuation F Γ) (M : Γ) (x y : F) (hd : w (x - y) ^ 2 ≤ M) :
    max M (w x ^ 2) = max M (w y ^ 2) := by
  have key : ∀ u v : F, w (u - v) ^ 2 ≤ M → w u ^ 2 ≤ max M (w v ^ 2) := by
    intro u v h
    have t := w.map_add v (u - v)
    rw [add_sub_cancel] at t
    rcases le_total (w v) (w (u - v)) with h' | h'
    · rw [max_eq_right h'] at t
      exact le_max_of_le_left (le_trans (pow_le_pow_left₀ zero_le t 2) h)
    · rw [max_eq_left h'] at t
      exact le_max_of_le_right (pow_le_pow_left₀ zero_le t 2)
  have hd' : w (y - x) ^ 2 ≤ M := by rwa [Valuation.map_sub_swap]
  exact le_antisymm (max_le (le_max_left _ _) (key x y hd))
    (max_le (le_max_left _ _) (key y x hd'))

theorem normalized_minor_sup_swap_pairs (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) :
    normalizedBracketSup D w (swapPairs3 b) = normalizedBracketSup D w b := by
  have t := transfer D w b (swapPairs3 b) ![2, 3, 0, 1] (by decide) (fun _ => 1)
    (fun _ => Derivation.map_one_eq_zero D) (fun _ => map_one w)
    (fun x => by fin_cases x <;> simp [swapPairs3])
  show minorSup D w (swapPairs3 b) / maxCoordValuation w (swapPairs3 b) ^ 2 = minorSup D w b / maxCoordValuation w b ^ 2
  rw [t.2.2.2, coordinate_sup_swap_pairs]

theorem within_pair_minor_sup_swap_pairs (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) :
    normalizedBracketPairMax D w (swapPairs3 b) = normalizedBracketPairMax D w b := by
  unfold normalizedBracketPairMax; rw [coordinate_sup_swap_pairs, max_comm]; rfl

theorem normalized_unitB_swap_pairs (w : Valuation F Γ) (b : Fin 4 → F)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) : normalizedOcticDifference w (swapPairs3 b) = normalizedOcticDifference w b := by
  unfold normalizedOcticDifference; rw [unitB_swap_pairs b heq, coordinate_sup_swap_pairs]

theorem chart_bound_sup_swap_pairs (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) :
    chartBoundSup D w δ (swapPairs3 b) = chartBoundSup D w δ b := by
  have hk : ∀ k, kleinFourPermute k (swapPairs3 b) = kleinFourPermute (![2, 3, 0, 1] k) b := by
    intro k; funext x; fin_cases k <;> fin_cases x <;> rfl
  unfold chartBoundSup
  simp only [hk]
  apply le_antisymm
  · exact Finset.sup_le fun k _ =>
      Finset.le_sup (f := fun k => chartBound5 D w δ (kleinFourPermute k b)) (Finset.mem_univ _)
  · refine Finset.sup_le fun k _ => ?_
    obtain ⟨j, rfl⟩ : ∃ j, ![(2 : Fin 4), 3, 0, 1] j = k := by fin_cases k <;> decide
    exact Finset.le_sup (f := fun k => chartBound5 D w δ (kleinFourPermute (![2, 3, 0, 1] k) b)) (Finset.mem_univ j)

theorem bounds_eq_of_admissible_swap [CharZero F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (b : Fin 4 → F) (hs : NondegenerateSolution D b) (hw : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ) (hr : IsAdmissibleBlock D w δ b)
    (hr' : IsAdmissibleBlock D w δ (swapPairs3 b)) :
    primaryBoundSquared D w δ b = primaryBoundSquared D w δ (swapPairs3 b) ∧ secondaryBound D w δ b = secondaryBound D w δ (swapPairs3 b) := by
  have hNonzero := hs.ne
  have heq := hs.eq
  have hbe : octicDifference b ≠ 0 := sub_ne_zero.2 hs.off.1
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have hN := coordinate_sup_pos w b hNonzero
  have hem : firstPairMaxRatio w b = 1 := by
    by_contra hc
    have hlt : firstPairMaxRatio w b < 1 := lt_of_le_of_ne (first_pair_ratio_le_one w b hNonzero) hc
    have hRPrime := hr'
    unfold IsAdmissibleBlock at hRPrime
    have ha : ¬ firstPairMaxRatio w (swapPairs3 b) < 1 := by
      rcases admissible_valuation_dichotomy D w δ b hNonzero heq hr with ⟨-, h2', hCaseRest2⟩ | ⟨hAllNorm, -⟩
      · rw [firstPairMaxRatio, coordinate_sup_swap_pairs, div_lt_one₀ hN]
        simp [swapPairs3, h2', hCaseRest2]
      · rw [firstPairMaxRatio, div_lt_one₀ hN] at hlt
        exact absurd hlt (by rw [hAllNorm 0, hAllNorm 1, max_self]; exact lt_irrefl _)
    rw [ite_eq_right_of_eq_false _ _ (eq_false ha), swap_pairs_swap_pairs6] at hRPrime
    exact hc hRPrime.1
  have hr1 := hr
  unfold IsAdmissibleBlock at hr1
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [hem]; exact lt_irrefl 1))] at hr1
  obtain ⟨hRFirst, hnb, -, -⟩ := hr1
  have hAllNorm : ∀ i, w (b i) = maxCoordValuation w b := by
    rcases admissible_valuation_dichotomy D w δ b hNonzero heq hr with ⟨hm, -⟩ | ⟨hAllNorm, -⟩
    · rw [firstPairMaxRatio, div_eq_one_iff_eq (ne_of_gt hN)] at hem
      exact absurd hm (by rw [hem]; exact lt_irrefl _)
    · exact hAllNorm
  have close := symbol_term_swap_difference_le D w δ b hNonzero heq hbe h2 hw hap hAllNorm
  have hFourPos3 : (0 : Γ) < w 4 := (Valuation.pos_iff w).2 (by norm_num)
  have hFourLe18 : w (4 : F) ≤ 1 := by
    have : (4 : F) = 2 ^ 2 := by norm_num
    rw [this, map_pow]; exact pow_le_one₀ zero_le (le_of_lt hw)
  have hpos : normalizedOcticDifference w b ^ 2 * normalizedBracketSup D w b ^ 4 ≤ octicPairingBoundTerm D w b := by
    rw [octicPairingBoundTerm, hem, one_pow, one_pow, one_mul, mul_one]
    rw [le_div_iff₀ (lt_of_lt_of_le hFourPos3 (le_max_right _ _)), mul_comm (normalizedBracketSup D w b ^ 4)]
    exact mul_le_of_le_one_right zero_le (max_le (le_of_lt hnb) hFourLe18)
  have hd : w (weightedSymbol D δ b - weightedSymbol D δ (swapPairs3 b)) ^ 2 ≤
      max ((normalizedBracketPairMax D w b * normalizedBracketSup D w b) ^ 2) (octicPairingBoundTerm D w b) := by
    refine le_trans (pow_le_pow_left₀ zero_le close 2) ?_
    rcases le_total (normalizedOcticDifference w b * normalizedBracketSup D w b ^ 2) (normalizedBracketPairMax D w b * normalizedBracketSup D w b) with h | h
    · rw [max_eq_right h]; exact le_max_left _ _
    · rw [max_eq_left h]; refine le_max_of_le_right (le_trans (le_of_eq ?_) hpos)
      rw [mul_pow, ← pow_mul]
  have hz2 : primaryBoundSquared D w δ b = primaryBoundSquared D w δ (swapPairs3 b) := by
    unfold primaryBoundSquared
    rw [within_pair_minor_sup_swap_pairs, normalized_minor_sup_swap_pairs, normalized_unitB_swap_pairs w b heq, hRFirst, hem, one_pow]
    have hp : octicPairingBoundTerm D w (swapPairs3 b) = octicPairingBoundTerm D w b := by
      unfold octicPairingBoundTerm; rw [normalized_unitB_swap_pairs w b heq, normalized_minor_sup_swap_pairs, hem, hRFirst]
    rw [hp, ite_eq_left_of_eq_true _ _ (eq_true hnb), ite_eq_left_of_eq_true _ _ (eq_true hnb)]
    exact max_sq_eq_of_sub_sq_le w _ _ _ hd
  refine ⟨hz2, ?_⟩
  unfold secondaryBound
  rw [← hz2, hem, hRFirst, normalized_minor_sup_swap_pairs, within_pair_minor_sup_swap_pairs, chart_bound_sup_swap_pairs]

end translation_gives_choice

theorem translation_gives_choice : TranslationGivesChoice := by
  intro _ K F _ _ _ _ _ D w δ a ζ hw hap hz hs q
  have : CharZero F := (RingHom.charZero_iff (algebraMap K F).injective).1 inferInstance
  refine ⟨translation_gives_choice.matched_basic_select_coordinate_block D a hz hs q, fun hq => ?_⟩
  have hex : ∃ q, IsAdmissibleBlock D w δ (selectedColumn a ζ q) := ⟨q, hq⟩
  have key : ∀ q0, IsAdmissibleBlock D w δ (selectedColumn a ζ q0) → q0.1 = q.1 →
      primaryBoundSquared D w δ (selectedColumn a ζ q0) = primaryBoundSquared D w δ (selectedColumn a ζ q) ∧
      secondaryBound D w δ (selectedColumn a ζ q0) = secondaryBound D w δ (selectedColumn a ζ q) := by
    intro q0 h0 h1
    obtain ⟨i, s⟩ := q
    obtain ⟨i0, s0⟩ := q0
    simp only at h1
    subst h1
    have hb : NondegenerateSolution D (reorderCoordinates ζ i0 a) := by
      simpa [selectedColumn, homogeneous_vanish_of_generic] using translation_gives_choice.matched_basic_select_coordinate_block D a hz hs (i0, false)
    cases s0 <;> cases s
    · exact ⟨rfl, rfl⟩
    · simp only [selectedColumn, homogeneous_vanish_of_generic] at h0 hq ⊢
      exact translation_gives_choice.bounds_eq_of_admissible_swap D w δ _ hb hw hap h0 hq
    · simp only [selectedColumn, homogeneous_vanish_of_generic] at h0 hq ⊢
      obtain ⟨e1, e2⟩ := translation_gives_choice.bounds_eq_of_admissible_swap D w δ _ hb hw hap hq h0
      exact ⟨e1.symm, e2.symm⟩
    · exact ⟨rfl, rfl⟩
  have hu := translation_gives_choice.block_index_eq_of_admissible D w δ a hz hs q hex.choose hq hex.choose_spec
  refine ⟨?_, ?_, fun q' hq' => translation_gives_choice.block_index_eq_of_admissible D w δ a hz hs q q' hq hq'⟩
  · unfold selectedPrimaryBoundSquared; rw [dite_eq_left_of_eq_true (eq_true hex)]; exact (key _ hex.choose_spec hu).1
  · unfold selectedSecondaryBound; rw [dite_eq_left_of_eq_true (eq_true hex)]; exact (key _ hex.choose_spec hu).2

end ArithmeticCore.OcticBounds
