/- Reading edition
Combines strict bounds on within-pair minors with maximal coordinate choices to identify
the normalized cross-pair valuation and establish the cross-pair approximation bound.
-/

import P.Arithmetic.O.OcticFourTermFinitenessAssembly

noncomputable section

namespace ArithmeticCore.OcticBounds

open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth IntermediateField

namespace cross_pair_approximation_bound

def mk (r : ℝ) (n : ℤ) : Γ := ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem eq_mk_dim_neg_valuation_order {x : Γ} (hx : x ≠ 0) : x = mk (size2 x) (-secondaryOrder x) := by
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  simp only [mk, size2, secondaryOrder, hx, dite_false, WithZero.unzero_coe, neg_neg]
  rfl

theorem dim_mk (r : ℝ) (n : ℤ) : size2 (mk r n) = r := by
  simp [size2, mk]

theorem valuation_order_mk (r : ℝ) (n : ℤ) : secondaryOrder (mk r n) = -n := by
  simp [secondaryOrder, mk]

theorem mk_le_mk_iff2 {r r' : ℝ} {n n' : ℤ} : mk r n ≤ mk r' n' ↔ r < r' ∨ (r = r' ∧ n ≤ n') := by
  simp only [mk, WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  exact Prod.Lex.toLex_le_toLex

theorem mk_lt_mk_iff {r r' : ℝ} {n n' : ℤ} : mk r n < mk r' n' ↔ r < r' ∨ (r = r' ∧ n < n') := by
  simp only [mk, WithZero.coe_lt_coe, Multiplicative.ofAdd_lt]
  exact Prod.Lex.toLex_lt_toLex

theorem fin_four_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> simp

theorem eq_zero_of_nonneg_finsum_zero2 {ι : Type} (f : ι → ℤ) (hfin : {d | f d ≠ 0}.Finite) (hsum : ∑ᶠ d, f d = 0)
    (hpos : ∀ d, 0 ≤ f d) (d0 : ι) : f d0 = 0 := by
  classical
  set s : Finset ι := hfin.toFinset ∪ {d0} with hs
  have hsub : Function.support f ⊆ ↑s := by
    intro d hd
    exact Finset.mem_union_left _ (hfin.mem_toFinset.mpr hd)
  rw [finsum_eq_sum_of_support_subset f hsub] at hsum
  have h1 := Finset.single_le_sum (fun i _ => hpos i) (show d0 ∈ s by simp [hs])
  have h2 := hpos d0
  have h3 := Finset.sum_nonneg (fun i (_ : i ∈ s) => hpos i)
  omega

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem direction_lt_of_base_lt8 (S : DirectionalValuationSystem 2 K F D) {x y : F} (h : S.projectedUnitValuation x < S.projectedUnitValuation y) (d : S.Dir) :
    S.w d x < S.w d y := by
  have hy : y ≠ 0 := by rintro rfl; simp at h
  by_cases hx : x = 0
  · subst hx
    simp only [map_zero]
    exact zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hy)
  have e1 := eq_mk_dim_neg_valuation_order ((Valuation.ne_zero_iff S.projectedUnitValuation).mpr hx)
  have e2 := eq_mk_dim_neg_valuation_order ((Valuation.ne_zero_iff S.projectedUnitValuation).mpr hy)
  rw [S.real2] at e1 e2
  rw [e1, e2, mk_lt_mk_iff] at h
  have hValFactor := eq_mk_dim_neg_valuation_order ((Valuation.ne_zero_iff (S.w d)).mpr hx)
  have hSizeY := eq_mk_dim_neg_valuation_order ((Valuation.ne_zero_iff (S.w d)).mpr hy)
  rw [S.size] at hValFactor hSizeY
  rw [hValFactor, hSizeY, mk_lt_mk_iff]
  rcases h with h | ⟨_, h⟩
  · exact Or.inl h
  · simp at h

theorem order_nonneg_of_direction_le_base (S : DirectionalValuationSystem 2 K F D) {g : F} (hg : g ≠ 0) (d : S.Dir)
    (h : S.w d g ≤ S.projectedUnitValuation g) : 0 ≤ secondaryOrder (S.w d g) := by
  have e1 := eq_mk_dim_neg_valuation_order ((Valuation.ne_zero_iff S.projectedUnitValuation).mpr hg)
  rw [S.real2] at e1
  have hValFactor := eq_mk_dim_neg_valuation_order ((Valuation.ne_zero_iff (S.w d)).mpr hg)
  rw [S.size] at hValFactor
  rw [hValFactor, e1, mk_le_mk_iff2] at h
  rcases h with h | ⟨_, h⟩
  · exact absurd h (lt_irrefl _)
  · omega

theorem direction_eq_base_of_valuation_order_zero (S : DirectionalValuationSystem 2 K F D) {g : F} (hg : g ≠ 0) (d : S.Dir) (h : secondaryOrder (S.w d g) = 0) :
    S.w d g = S.projectedUnitValuation g := by
  have e1 := eq_mk_dim_neg_valuation_order ((Valuation.ne_zero_iff S.projectedUnitValuation).mpr hg)
  rw [S.real2] at e1
  have hValFactor := eq_mk_dim_neg_valuation_order ((Valuation.ne_zero_iff (S.w d)).mpr hg)
  rw [S.size] at hValFactor
  rw [hValFactor, h]
  exact e1.symm

def firstPairMax (w : Valuation F Γ) (a : Fin 4 → F) : Γ := max (w (a 0)) (w (a 1))

def secondPairMax (w : Valuation F Γ) (a : Fin 4 → F) : Γ := max (w (a 2)) (w (a 3))

def minorSup2 (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) : Γ :=
  Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D a q.1 q.2)

def logDerivDiff2 (D : Derivation K F F) (a : Fin 4 → F) (i j : Fin 4) : F := derivativeBracket D a i j / (a i * a j)

theorem coordinate_sup_eq_max_pair_maxima (w : Valuation F Γ) (a : Fin 4 → F) : maxCoordValuation w a = max (firstPairMax w a) (secondPairMax w a) := by
  unfold maxCoordValuation firstPairMax secondPairMax
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    rcases fin_four_cases i with rfl | rfl | rfl | rfl <;> simp
  · refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
      exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ _)

theorem pair_normalized_minor_bound_eq_div (w : Valuation F Γ) (a : Fin 4 → F) (h : ∀ i, a i ≠ 0) :
    pairNormalizedMinorBound D w a = minorSup2 D w a / (firstPairMax w a * secondPairMax w a) := by
  have h1 : firstPairMax w a ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le ((Valuation.pos_iff w).mpr (h 0)) (le_max_left _ _))
  have h2 : secondPairMax w a ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le ((Valuation.pos_iff w).mpr (h 2)) (le_max_left _ _))
  have hN : max (firstPairMax w a) (secondPairMax w a) ≠ 0 := ne_of_gt (lt_of_lt_of_le
    (zero_lt_iff.mpr h1) (le_max_left _ _))
  have hn : min (firstPairMax w a) (secondPairMax w a) ≠ 0 := by
    rcases min_choice (firstPairMax w a) (secondPairMax w a) with e | e <;> rw [e] <;> assumption
  show minorSup2 D w a / maxCoordValuation w a ^ 2 / (min (firstPairMax w a) (secondPairMax w a) / maxCoordValuation w a) = _
  rw [coordinate_sup_eq_max_pair_maxima, ← max_mul_min (firstPairMax w a) (secondPairMax w a)]
  field_simp

theorem minor_sup_pos (w : Valuation F Γ) {a : Fin 4 → F} (hs : NondegenerateSolution D a) : 0 < minorSup2 D w a :=
  lt_of_lt_of_le ((Valuation.pos_iff w).mpr (hs.exists_nondegenerate_index 0 1 (by decide)))
    (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D a q.1 q.2)) (Finset.mem_univ (0, 1)))

theorem minor_valuation_le_sup (w : Valuation F Γ) (a : Fin 4 → F) (i j : Fin 4) : w (derivativeBracket D a i j) ≤ minorSup2 D w a :=
  Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D a q.1 q.2)) (Finset.mem_univ (i, j))

theorem minor_self_eq_zero (a : Fin 4 → F) (i : Fin 4) : derivativeBracket D a i i = 0 := by
  simp only [derivativeBracket]; ring

theorem minor_swap_eq_neg (a : Fin 4 → F) (i j : Fin 4) : derivativeBracket D a j i = -derivativeBracket D a i j := by
  simp only [derivativeBracket]; ring

theorem mul_minor_eq_sub (a : Fin 4 → F) (i j k : Fin 4) :
    a k * derivativeBracket D a i j = a i * derivativeBracket D a k j - a j * derivativeBracket D a k i := by
  simp only [derivativeBracket]; ring

theorem normalized_minor_sub_identity (a : Fin 4 → F) (h : ∀ i, a i ≠ 0) (i j k l : Fin 4) :
    logDerivDiff2 D a k l - logDerivDiff2 D a i j = logDerivDiff2 D a j l - logDerivDiff2 D a i k := by
  unfold logDerivDiff2 derivativeBracket
  have := h i; have := h j; have := h k; have := h l
  field_simp
  ring

theorem differentiate_octic_eq [CharZero F] {b : Fin 4 → F} (he : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2) := by
  have h := congrArg D he
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat] at h
  have hEightNeZero : (8 : F) ≠ 0 := by norm_num
  apply mul_left_cancel₀ hEightNeZero
  linear_combination h

theorem weighted_minor_sub_eq_unit_b_mul_odd_minor {b : Fin 4 → F} (he : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (hD : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2)) :
    b 2 ^ 7 * b 1 * derivativeBracket D b 2 3 - b 0 ^ 7 * b 3 * derivativeBracket D b 0 1 = octicDifference b * derivativeBracket D b 1 3 := by
  unfold octicDifference derivativeBracket
  linear_combination (-(b 1 * D (b 3))) * he + (b 1 * b 3) * hD

theorem weighted_minor_sub_eq_unit_b_mul_even_minor {b : Fin 4 → F} (he : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (hD : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2)) :
    b 3 ^ 7 * b 0 * derivativeBracket D b 2 3 - b 1 ^ 7 * b 2 * derivativeBracket D b 0 1 = octicDifference b * derivativeBracket D b 0 2 := by
  unfold octicDifference derivativeBracket
  linear_combination (-(b 0 * D (b 2))) * he + (b 0 * b 2) * hD

end cross_pair_approximation_bound

namespace cross_pair_approximation_bound

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem normalized_lt_iff_mul_lt {x m T N : Γ} (hN : 0 < N) : x / N ^ 2 < m / N * (T / N ^ 2) ↔ N * x < m * T := by
  rw [div_mul_div_comm, div_lt_div_iff₀ (pow_pos hN 2) (mul_pos hN (pow_pos hN 2))]
  rw [show x * (N * N ^ 2) = (N * x) * N ^ 2 by ac_rfl]
  exact mul_lt_mul_iff_of_pos_right (pow_pos hN 2)

theorem both_eq_max_of_eighth_diff_lt (w : Valuation F Γ) {x y : F} {N : Γ} (hmax : max (w x) (w y) = N)
    (h : w (x ^ 8 - y ^ 8) < N ^ 8) : w x = N ∧ w y = N := by
  have hx : w x ≤ N := hmax ▸ le_max_left _ _
  have hy : w y ≤ N := hmax ▸ le_max_right _ _
  rcases max_choice (w x) (w y) with e | e
  · have hWxEq : w x = N := e ▸ hmax
    refine ⟨hWxEq, ?_⟩
    by_contra hNonzero
    have hlt : w (y ^ 8) < w (x ^ 8) := by
      rw [map_pow, map_pow, hWxEq]
      exact pow_lt_pow_left₀ (lt_of_le_of_ne hy hNonzero) zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left w hlt, map_pow, hWxEq] at h
    exact lt_irrefl _ h
  · have hWyEq : w y = N := e ▸ hmax
    refine ⟨?_, hWyEq⟩
    by_contra hNonzero
    have hlt : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow, hWyEq]
      exact pow_lt_pow_left₀ (lt_of_le_of_ne hx hNonzero) zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right w hlt, map_pow, hWyEq] at h
    exact lt_irrefl _ h

theorem coordinate_sup_swap_pairs (w : Valuation F Γ) (a : Fin 4 → F) : maxCoordValuation w (swapPairs3 a) = maxCoordValuation w a := by
  rw [coordinate_sup_eq_max_pair_maxima, coordinate_sup_eq_max_pair_maxima, max_comm]
  rfl

theorem swap_pairs_eq_add_two (a : Fin 4 → F) : swapPairs3 a = fun i => a (i + 2) := by
  funext i
  rcases fin_four_cases i with rfl | rfl | rfl | rfl <;> rfl

theorem minor_sup_swap_pairs (w : Valuation F Γ) (a : Fin 4 → F) : minorSup2 D w (swapPairs3 a) = minorSup2 D w a := by
  have e : ∀ i : Fin 4, i + 2 + 2 = i := by decide
  unfold minorSup2
  rw [swap_pairs_eq_add_two]
  apply le_antisymm
  · apply Finset.sup_le
    intro q _
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D a q.1 q.2))
      (Finset.mem_univ (q.1 + 2, q.2 + 2))
  · apply Finset.sup_le
    intro q _
    have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D (fun i => a (i + 2)) q.1 q.2))
      (Finset.mem_univ (q.1 + 2, q.2 + 2))
    have h2 : derivativeBracket D (fun i => a (i + 2)) (q.1 + 2) (q.2 + 2) = derivativeBracket D a q.1 q.2 := by
      simp only [derivativeBracket, e]
    rw [h2] at this
    exact this

theorem pair_minor_bounds_of_admissible_block [CharZero F] (w : Valuation F Γ) (δ : F → F) {b : Fin 4 → F}
    (he : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (hNonzero : ∀ i, b i ≠ 0) (hT : 0 < minorSup2 D w b)
    (hR : IsAdmissibleBlock D w δ b) :
    secondPairMax w b * w (derivativeBracket D b 0 1) < firstPairMax w b * minorSup2 D w b ∧ firstPairMax w b * w (derivativeBracket D b 2 3) < secondPairMax w b * minorSup2 D w b ∧
    w (derivativeBracket D b 0 1) < minorSup2 D w b ∧ w (derivativeBracket D b 2 3) < minorSup2 D w b := by
  have hx : ∀ i, 0 < w (b i) := fun i => (Valuation.pos_iff w).mpr (hNonzero i)
  have hm1 : 0 < firstPairMax w b := lt_of_lt_of_le (hx 0) (le_max_left _ _)
  have hNe : maxCoordValuation w b = max (firstPairMax w b) (secondPairMax w b) := coordinate_sup_eq_max_pair_maxima w b
  have hN : 0 < maxCoordValuation w b := by rw [hNe]; exact lt_of_lt_of_le hm1 (le_max_left _ _)
  have hRhoLe : firstPairMax w b ≤ maxCoordValuation w b := hNe ▸ le_max_left _ _
  have hRhoInvLe : secondPairMax w b ≤ maxCoordValuation w b := hNe ▸ le_max_right _ _
  unfold IsAdmissibleBlock at hR
  split_ifs at hR with hem
  · have hRhoLt : firstPairMax w b < maxCoordValuation w b := by
      have h := hem
      unfold firstPairMaxRatio at h
      rw [div_lt_iff₀ hN, one_mul] at h
      exact h
    have h1 : maxCoordValuation w b * w (derivativeBracket D b 0 1) < firstPairMax w b * minorSup2 D w b := by
      have h := hR.1
      unfold normalizedFirstMinor firstPairMaxRatio normalizedBracketSup at h
      exact (normalized_lt_iff_mul_lt hN).mp h
    have hMaxEq20 : secondPairMax w b = maxCoordValuation w b := by
      rcases lt_max_iff.mp (hNe ▸ hRhoLt) with h | h
      · exact absurd h (lt_irrefl _)
      · rw [hNe, max_eq_right h.le]
    have hLeftLt : w (derivativeBracket D b 0 1) < minorSup2 D w b :=
      (mul_lt_mul_iff_of_pos_left hN).mp (h1.trans_le (mul_le_mul' hRhoLe le_rfl))
    have hbe : w (octicDifference b) ≤ firstPairMax w b ^ 8 := by
      unfold octicDifference
      refine (w.map_sub _ _).trans (max_le ?_ ?_) <;> rw [map_pow]
      · exact pow_le_pow_left' (le_max_left _ _) 8
      · exact pow_le_pow_left' (le_max_right _ _) 8
    have hRhoPowLt : firstPairMax w b ^ 8 < maxCoordValuation w b ^ 8 := pow_lt_pow_left₀ hRhoLt zero_le (by norm_num)
    have hPairBound := both_eq_max_of_eighth_diff_lt w (x := b 2) (y := b 3) (N := maxCoordValuation w b) hMaxEq20 (by
      rw [show b 2 ^ 8 - b 3 ^ 8 = octicDifference b by unfold octicDifference; linear_combination -he]
      exact hbe.trans_lt hRhoPowLt)
    have hD := differentiate_octic_eq (D := D) he
    have hB : maxCoordValuation w b ^ 7 * (firstPairMax w b * w (derivativeBracket D b 2 3)) ≤ firstPairMax w b ^ 8 * minorSup2 D w b := by
      have hMulLt : firstPairMax w b ^ 7 * (maxCoordValuation w b * w (derivativeBracket D b 0 1)) < firstPairMax w b ^ 8 * minorSup2 D w b := by
        rw [show firstPairMax w b ^ 8 * minorSup2 D w b = firstPairMax w b ^ 7 * (firstPairMax w b * minorSup2 D w b) by
          rw [pow_succ, mul_assoc]]
        exact mul_lt_mul_of_pos_left h1 (pow_pos hm1 7)
      by_cases hk : w (b 0) ≤ w (b 1)
      · have hx1 : w (b 1) = firstPairMax w b := (max_eq_right hk).symm
        have e := weighted_minor_sub_eq_unit_b_mul_odd_minor he hD
        have hWitness := w.map_add (b 0 ^ 7 * b 3 * derivativeBracket D b 0 1) (octicDifference b * derivativeBracket D b 1 3)
        rw [← eq_add_of_sub_eq' e] at hWitness
        simp only [map_mul, map_pow, hPairBound.1, hPairBound.2, hx1] at hWitness
        rw [show maxCoordValuation w b ^ 7 * (firstPairMax w b * w (derivativeBracket D b 2 3)) =
          maxCoordValuation w b ^ 7 * firstPairMax w b * w (derivativeBracket D b 2 3) from (mul_assoc _ _ _).symm]
        refine hWitness.trans (max_le ?_ ?_)
        · refine le_trans ?_ hMulLt.le
          rw [show firstPairMax w b ^ 7 * (maxCoordValuation w b * w (derivativeBracket D b 0 1)) =
            firstPairMax w b ^ 7 * maxCoordValuation w b * w (derivativeBracket D b 0 1) from (mul_assoc _ _ _).symm]
          exact mul_le_mul' (mul_le_mul' (pow_le_pow_left' (le_max_left _ _) 7) le_rfl) le_rfl
        · exact mul_le_mul' hbe (minor_valuation_le_sup w b 1 3)
      · have hx0 : w (b 0) = firstPairMax w b := (max_eq_left (le_of_not_ge hk)).symm
        have e := weighted_minor_sub_eq_unit_b_mul_even_minor he hD
        have hWitness := w.map_add (b 1 ^ 7 * b 2 * derivativeBracket D b 0 1) (octicDifference b * derivativeBracket D b 0 2)
        rw [← eq_add_of_sub_eq' e] at hWitness
        simp only [map_mul, map_pow, hPairBound.1, hPairBound.2, hx0] at hWitness
        rw [show maxCoordValuation w b ^ 7 * (firstPairMax w b * w (derivativeBracket D b 2 3)) =
          maxCoordValuation w b ^ 7 * firstPairMax w b * w (derivativeBracket D b 2 3) from (mul_assoc _ _ _).symm]
        refine hWitness.trans (max_le ?_ ?_)
        · refine le_trans ?_ hMulLt.le
          rw [show firstPairMax w b ^ 7 * (maxCoordValuation w b * w (derivativeBracket D b 0 1)) =
            firstPairMax w b ^ 7 * maxCoordValuation w b * w (derivativeBracket D b 0 1) from (mul_assoc _ _ _).symm]
          exact mul_le_mul' (mul_le_mul' (pow_le_pow_left' (le_max_right _ _) 7) le_rfl) le_rfl
        · exact mul_le_mul' hbe (minor_valuation_le_sup w b 0 2)
    have hNPow7Pos : 0 < maxCoordValuation w b ^ 7 := pow_pos hN 7
    have hRhoPow7Lt : firstPairMax w b ^ 7 < maxCoordValuation w b ^ 7 := pow_lt_pow_left₀ hRhoLt zero_le (by norm_num)
    have hRightLt : w (derivativeBracket D b 2 3) < minorSup2 D w b := by
      have h2 : maxCoordValuation w b ^ 7 * (firstPairMax w b * w (derivativeBracket D b 2 3)) < maxCoordValuation w b ^ 7 * (firstPairMax w b * minorSup2 D w b) := by
        refine hB.trans_lt ?_
        rw [show firstPairMax w b ^ 8 * minorSup2 D w b = firstPairMax w b ^ 7 * (firstPairMax w b * minorSup2 D w b) by
          rw [pow_succ, mul_assoc]]
        exact mul_lt_mul_of_pos_right hRhoPow7Lt (mul_pos hm1 hT)
      exact (mul_lt_mul_iff_of_pos_left hm1).mp ((mul_lt_mul_iff_of_pos_left hNPow7Pos).mp h2)
    have A2 : firstPairMax w b * w (derivativeBracket D b 2 3) < secondPairMax w b * minorSup2 D w b := by
      rw [hMaxEq20]
      have h2 : maxCoordValuation w b ^ 7 * (firstPairMax w b * w (derivativeBracket D b 2 3)) < maxCoordValuation w b ^ 7 * (maxCoordValuation w b * minorSup2 D w b) := by
        refine hB.trans_lt ?_
        rw [show maxCoordValuation w b ^ 7 * (maxCoordValuation w b * minorSup2 D w b) = maxCoordValuation w b ^ 8 * minorSup2 D w b by
          rw [pow_succ (maxCoordValuation w b) 7, mul_assoc]]
        exact mul_lt_mul_of_pos_right hRhoPowLt hT
      exact (mul_lt_mul_iff_of_pos_left hNPow7Pos).mp h2
    exact ⟨by rw [hMaxEq20]; exact h1, A2, hLeftLt, hRightLt⟩
  · have hRhoMulEq : firstPairMax w b = maxCoordValuation w b := by
      refine le_antisymm hRhoLe ?_
      have h := not_lt.mp hem
      unfold firstPairMaxRatio at h
      rw [le_div_iff₀ hN, one_mul] at h
      exact h
    have hRhoEqMax : secondPairMax w b = maxCoordValuation w b := by
      have h := hR.1
      unfold firstPairMaxRatio at h
      rw [coordinate_sup_swap_pairs] at h
      exact (div_eq_one_iff_eq hN.ne').mp h
    have hnn : max (w (derivativeBracket D b 0 1)) (w (derivativeBracket D b 2 3)) < minorSup2 D w b := by
      have h := hR.2.2.1
      unfold normalizedBracketPairMax normalizedBracketSup at h
      exact (div_lt_div_iff_of_pos_right (pow_pos hN 2)).mp h
    have hLeftLt := lt_of_le_of_lt (le_max_left _ _) hnn
    have hRightLt := lt_of_le_of_lt (le_max_right _ _) hnn
    rw [hRhoMulEq, hRhoEqMax]
    exact ⟨mul_lt_mul_of_pos_left hLeftLt hN, mul_lt_mul_of_pos_left hRightLt hN, hLeftLt, hRightLt⟩

theorem localValuationBound [CharZero F] (w : Valuation F Γ) (δ : F → F) {a : Fin 4 → F} (hs : NondegenerateSolution D a)
    (s : Bool) (hR : IsAdmissibleBlock D w δ (homogeneous_vanish_of_generic s a)) :
    secondPairMax w a * w (derivativeBracket D a 0 1) < firstPairMax w a * minorSup2 D w a ∧ firstPairMax w a * w (derivativeBracket D a 2 3) < secondPairMax w a * minorSup2 D w a ∧
    w (derivativeBracket D a 0 1) < minorSup2 D w a ∧ w (derivativeBracket D a 2 3) < minorSup2 D w a := by
  cases s
  · exact pair_minor_bounds_of_admissible_block w δ hs.eq hs.ne (minor_sup_pos w hs) hR
  · have he : swapPairs3 a 0 ^ 8 + swapPairs3 a 3 ^ 8 = swapPairs3 a 1 ^ 8 + swapPairs3 a 2 ^ 8 := by
      show a 2 ^ 8 + a 1 ^ 8 = a 3 ^ 8 + a 0 ^ 8
      linear_combination -hs.eq
    have hNonzero : ∀ i, swapPairs3 a i ≠ 0 := by
      intro i
      rcases fin_four_cases i with rfl | rfl | rfl | rfl <;> exact hs.ne _
    have hT : 0 < minorSup2 D w (swapPairs3 a) := by rw [minor_sup_swap_pairs]; exact minor_sup_pos w hs
    have h := pair_minor_bounds_of_admissible_block w δ he hNonzero hT hR
    rw [minor_sup_swap_pairs] at h
    exact ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

end cross_pair_approximation_bound

namespace cross_pair_approximation_bound

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem coordinate_le_first_pair_max (w : Valuation F Γ) (a : Fin 4 → F) {i : Fin 4} (hi : i = 0 ∨ i = 1) :
    w (a i) ≤ firstPairMax w a := by
  rcases hi with rfl | rfl
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem coordinate_le_second_pair_max (w : Valuation F Γ) (a : Fin 4 → F) {i : Fin 4} (hi : i = 2 ∨ i = 3) :
    w (a i) ≤ secondPairMax w a := by
  rcases hi with rfl | rfl
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem minor_valuation_symm2 (w : Valuation F Γ) (a : Fin 4 → F) (i j : Fin 4) :
    w (derivativeBracket D a j i) = w (derivativeBracket D a i j) := by
  rw [minor_swap_eq_neg a i j, Valuation.map_neg]

theorem minor_sup_eq_maximal_cross_minor (w : Valuation F Γ) {a : Fin 4 → F} (hNonzero : ∀ i, a i ≠ 0) (hT : 0 < minorSup2 D w a)
    (A1 : secondPairMax w a * w (derivativeBracket D a 0 1) < firstPairMax w a * minorSup2 D w a)
    (A2 : firstPairMax w a * w (derivativeBracket D a 2 3) < secondPairMax w a * minorSup2 D w a)
    (hLeftLt : w (derivativeBracket D a 0 1) < minorSup2 D w a) (hRightLt : w (derivativeBracket D a 2 3) < minorSup2 D w a)
    (k l : Fin 4) (hk : k = 0 ∨ k = 1) (hl : l = 2 ∨ l = 3) (hxk : w (a k) = firstPairMax w a)
    (hxl : w (a l) = secondPairMax w a) : minorSup2 D w a = w (derivativeBracket D a k l) := by
  have hm1 : 0 < firstPairMax w a := lt_of_lt_of_le ((Valuation.pos_iff w).mpr (hNonzero 0)) (le_max_left _ _)
  have hMaxEq20 : 0 < secondPairMax w a := lt_of_lt_of_le ((Valuation.pos_iff w).mpr (hNonzero 2)) (le_max_left _ _)
  have hp1 : ∀ i j : Fin 4, (i = 0 ∨ i = 1) → (j = 0 ∨ j = 1) →
      w (derivativeBracket D a i j) ≤ w (derivativeBracket D a 0 1) := by
    rintro i j (rfl | rfl) (rfl | rfl)
    · simp [minor_self_eq_zero]
    · exact le_rfl
    · rw [minor_valuation_symm2 w a 0 1]
    · simp [minor_self_eq_zero]
  have hp2 : ∀ i j : Fin 4, (i = 2 ∨ i = 3) → (j = 2 ∨ j = 3) →
      w (derivativeBracket D a i j) ≤ w (derivativeBracket D a 2 3) := by
    rintro i j (rfl | rfl) (rfl | rfl)
    · simp [minor_self_eq_zero]
    · exact le_rfl
    · rw [minor_valuation_symm2 w a 2 3]
    · simp [minor_self_eq_zero]
  have hc : ∀ i j : Fin 4, (i = 0 ∨ i = 1) → (j = 2 ∨ j = 3) →
      w (derivativeBracket D a i j) ≤ w (derivativeBracket D a k l) ∨ w (derivativeBracket D a i j) < minorSup2 D w a := by
    intro i j hi hj
    have s1 : firstPairMax w a * w (derivativeBracket D a i j) ≤ firstPairMax w a * w (derivativeBracket D a k j) ∨
        firstPairMax w a * w (derivativeBracket D a i j) ≤ secondPairMax w a * w (derivativeBracket D a 0 1) := by
      have hWitness := w.map_sub (a i * derivativeBracket D a k j) (a j * derivativeBracket D a k i)
      rw [← mul_minor_eq_sub a i j k, map_mul, map_mul, map_mul, hxk] at hWitness
      rcases le_max_iff.mp hWitness with h | h
      · exact Or.inl (h.trans (mul_le_mul' (coordinate_le_first_pair_max w a hi) le_rfl))
      · exact Or.inr (h.trans (mul_le_mul' (coordinate_le_second_pair_max w a hj) (hp1 k i hk hi)))
    have s2 : secondPairMax w a * w (derivativeBracket D a k j) ≤ firstPairMax w a * w (derivativeBracket D a 2 3) ∨
        secondPairMax w a * w (derivativeBracket D a k j) ≤ secondPairMax w a * w (derivativeBracket D a k l) := by
      have hWitness := w.map_sub (a k * derivativeBracket D a l j) (a j * derivativeBracket D a l k)
      rw [← mul_minor_eq_sub a k j l, map_mul, map_mul, map_mul, hxl, hxk] at hWitness
      rcases le_max_iff.mp hWitness with h | h
      · exact Or.inl (h.trans (mul_le_mul' le_rfl (hp2 l j hl hj)))
      · refine Or.inr (h.trans (mul_le_mul' (coordinate_le_second_pair_max w a hj) ?_))
        rw [minor_valuation_symm2 w a k l]
    rcases s1 with s1 | s1
    · rcases s2 with s2 | s2
      · right
        have h3 : w (derivativeBracket D a k j) < minorSup2 D w a :=
          (mul_lt_mul_iff_of_pos_left hMaxEq20).mp (s2.trans_lt A2)
        exact (mul_lt_mul_iff_of_pos_left hm1).mp
          (s1.trans_lt (mul_lt_mul_of_pos_left h3 hm1))
      · left
        have h3 : w (derivativeBracket D a k j) ≤ w (derivativeBracket D a k l) := le_of_mul_le_mul_left s2 hMaxEq20
        exact le_of_mul_le_mul_left (s1.trans (mul_le_mul' le_rfl h3)) hm1
    · right
      exact (mul_lt_mul_iff_of_pos_left hm1).mp (s1.trans_lt A1)
  have hc' : ∀ i j : Fin 4, (j = 0 ∨ j = 1) → (i = 2 ∨ i = 3) →
      w (derivativeBracket D a i j) ≤ w (derivativeBracket D a k l) ∨ w (derivativeBracket D a i j) < minorSup2 D w a := by
    intro i j hj hi
    rw [minor_valuation_symm2 w a j i]
    exact hc j i hj hi
  have hMaxEntry : ∀ i j : Fin 4, w (derivativeBracket D a i j) ≤ w (derivativeBracket D a k l) ∨ w (derivativeBracket D a i j) < minorSup2 D w a := by
    intro i j
    rcases fin_four_cases i with rfl | rfl | rfl | rfl <;> rcases fin_four_cases j with rfl | rfl | rfl | rfl
    all_goals first
      | exact Or.inl (by rw [minor_self_eq_zero, map_zero]; exact zero_le)
      | exact Or.inr hLeftLt
      | exact Or.inr (by rw [minor_valuation_symm2 w a 0 1]; exact hLeftLt)
      | exact Or.inr hRightLt
      | exact Or.inr (by rw [minor_valuation_symm2 w a 2 3]; exact hRightLt)
      | exact hc _ _ (by decide) (by decide)
      | exact hc' _ _ (by decide) (by decide)
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => w (derivativeBracket D a q.1 q.2))
  have hq' : minorSup2 D w a = w (derivativeBracket D a q.1 q.2) := hq
  refine le_antisymm ?_ (minor_valuation_le_sup w a k l)
  rcases hMaxEntry q.1 q.2 with h | h
  · rw [hq']; exact h
  · rw [← hq'] at h; exact absurd h (lt_irrefl _)

theorem cross_bound_eq_normalized_minor (w : Valuation F Γ) {a : Fin 4 → F} (hs : NondegenerateSolution D a)
    (A1 : secondPairMax w a * w (derivativeBracket D a 0 1) < firstPairMax w a * minorSup2 D w a)
    (A2 : firstPairMax w a * w (derivativeBracket D a 2 3) < secondPairMax w a * minorSup2 D w a)
    (hLeftLt : w (derivativeBracket D a 0 1) < minorSup2 D w a) (hRightLt : w (derivativeBracket D a 2 3) < minorSup2 D w a)
    (k l : Fin 4) (hk : k = 0 ∨ k = 1) (hl : l = 2 ∨ l = 3) (hxk : w (a k) = firstPairMax w a)
    (hxl : w (a l) = secondPairMax w a) : pairNormalizedMinorBound D w a = w (logDerivDiff2 D a k l) := by
  rw [pair_normalized_minor_bound_eq_div w a hs.ne, logDerivDiff2, Valuation.map_div, map_mul, hxk, hxl,
    minor_sup_eq_maximal_cross_minor w hs.ne (minor_sup_pos w hs) A1 A2 hLeftLt hRightLt k l hk hl hxk hxl]

def firstPairMaxIndex (w : Valuation F Γ) (a : Fin 4 → F) : Fin 4 := if w (a 0) ≤ w (a 1) then 1 else 0

def secondPairMaxIndex (w : Valuation F Γ) (a : Fin 4 → F) : Fin 4 := if w (a 2) ≤ w (a 3) then 3 else 2

theorem first_pair_argmax_spec (w : Valuation F Γ) (a : Fin 4 → F) :
    (firstPairMaxIndex w a = 0 ∨ firstPairMaxIndex w a = 1) ∧ w (a (firstPairMaxIndex w a)) = firstPairMax w a := by
  unfold firstPairMaxIndex firstPairMax
  split_ifs with h
  · exact ⟨Or.inr rfl, (max_eq_right h).symm⟩
  · exact ⟨Or.inl rfl, (max_eq_left (le_of_not_ge h)).symm⟩

theorem second_pair_argmax_spec (w : Valuation F Γ) (a : Fin 4 → F) :
    (secondPairMaxIndex w a = 2 ∨ secondPairMaxIndex w a = 3) ∧ w (a (secondPairMaxIndex w a)) = secondPairMax w a := by
  unfold secondPairMaxIndex secondPairMax
  split_ifs with h
  · exact ⟨Or.inr rfl, (max_eq_right h).symm⟩
  · exact ⟨Or.inl rfl, (max_eq_left (le_of_not_ge h)).symm⟩

theorem normalized_cross_minor_ne_zero {a : Fin 4 → F} (hs : NondegenerateSolution D a) {k l : Fin 4} (hk : k = 0 ∨ k = 1)
    (hl : l = 2 ∨ l = 3) : logDerivDiff2 D a k l ≠ 0 := by
  have hKNeL : k ≠ l := by
    rcases hk with rfl | rfl <;> rcases hl with rfl | rfl <;> decide
  exact div_ne_zero (hs.exists_nondegenerate_index k l hKNeL) (mul_ne_zero (hs.ne k) (hs.ne l))

theorem first_pair_minor_lt_cross_minor (w : Valuation F Γ) {a : Fin 4 → F} (hs : NondegenerateSolution D a)
    (A1 : secondPairMax w a * w (derivativeBracket D a 0 1) < firstPairMax w a * minorSup2 D w a)
    (A2 : firstPairMax w a * w (derivativeBracket D a 2 3) < secondPairMax w a * minorSup2 D w a)
    (hLeftLt : w (derivativeBracket D a 0 1) < minorSup2 D w a) (hRightLt : w (derivativeBracket D a 2 3) < minorSup2 D w a)
    (rowIdx5 k1_2 colIdx2 : Fin 4) (hRowLow : rowIdx5 = 0 ∨ rowIdx5 = 1) (hSecondLow2 : k1_2 = 0 ∨ k1_2 = 1) (hColHigh : colIdx2 = 2 ∨ colIdx2 = 3)
    (hx0 : w (a rowIdx5) = firstPairMax w a) (hx1 : w (a k1_2) = firstPairMax w a) (hxl : w (a colIdx2) = secondPairMax w a) :
    w (logDerivDiff2 D a rowIdx5 k1_2) < w (logDerivDiff2 D a rowIdx5 colIdx2) := by
  have hpos : 0 < w (logDerivDiff2 D a rowIdx5 colIdx2) := (Valuation.pos_iff w).mpr (normalized_cross_minor_ne_zero hs hRowLow hColHigh)
  have hm1 : 0 < firstPairMax w a := lt_of_lt_of_le ((Valuation.pos_iff w).mpr (hs.ne 0)) (le_max_left _ _)
  have hMaxEq20 : 0 < secondPairMax w a := lt_of_lt_of_le ((Valuation.pos_iff w).mpr (hs.ne 2)) (le_max_left _ _)
  have hr : w (logDerivDiff2 D a rowIdx5 colIdx2) = minorSup2 D w a / (firstPairMax w a * secondPairMax w a) := by
    rw [← cross_bound_eq_normalized_minor w hs A1 A2 hLeftLt hRightLt rowIdx5 colIdx2 hRowLow hColHigh hx0 hxl, pair_normalized_minor_bound_eq_div w a hs.ne]
  have hRatioLt9 : w (derivativeBracket D a 0 1) / (firstPairMax w a * firstPairMax w a) < minorSup2 D w a / (firstPairMax w a * secondPairMax w a) := by
    rw [div_lt_div_iff₀ (mul_pos hm1 hm1) (mul_pos hm1 hMaxEq20)]
    have h := mul_lt_mul_of_pos_left A1 hm1
    calc w (derivativeBracket D a 0 1) * (firstPairMax w a * secondPairMax w a) = firstPairMax w a * (secondPairMax w a * w (derivativeBracket D a 0 1)) := by ac_rfl
      _ < firstPairMax w a * (firstPairMax w a * minorSup2 D w a) := h
      _ = minorSup2 D w a * (firstPairMax w a * firstPairMax w a) := by ac_rfl
  rcases hRowLow with rfl | rfl <;> rcases hSecondLow2 with rfl | rfl
  · simp only [logDerivDiff2, minor_self_eq_zero, zero_div, map_zero]; exact hpos
  · rw [logDerivDiff2, Valuation.map_div, map_mul, hx0, hx1, hr]; exact hRatioLt9
  · rw [logDerivDiff2, Valuation.map_div, map_mul, hx0, hx1, hr, minor_valuation_symm2 w a 0 1]; exact hRatioLt9
  · simp only [logDerivDiff2, minor_self_eq_zero, zero_div, map_zero]; exact hpos

theorem second_pair_log_minor_lt_cross_log_minor (w : Valuation F Γ) {a : Fin 4 → F} (hs : NondegenerateSolution D a)
    (A1 : secondPairMax w a * w (derivativeBracket D a 0 1) < firstPairMax w a * minorSup2 D w a)
    (A2 : firstPairMax w a * w (derivativeBracket D a 2 3) < secondPairMax w a * minorSup2 D w a)
    (hLeftLt : w (derivativeBracket D a 0 1) < minorSup2 D w a) (hRightLt : w (derivativeBracket D a 2 3) < minorSup2 D w a)
    (rowIdx5 colIdx2 l1 : Fin 4) (hRowLow : rowIdx5 = 0 ∨ rowIdx5 = 1) (hColHigh : colIdx2 = 2 ∨ colIdx2 = 3) (hThirdHigh : l1 = 2 ∨ l1 = 3)
    (hx0 : w (a rowIdx5) = firstPairMax w a) (hy0 : w (a colIdx2) = secondPairMax w a) (hy1 : w (a l1) = secondPairMax w a) :
    w (logDerivDiff2 D a colIdx2 l1) < w (logDerivDiff2 D a rowIdx5 colIdx2) := by
  have hpos : 0 < w (logDerivDiff2 D a rowIdx5 colIdx2) := (Valuation.pos_iff w).mpr (normalized_cross_minor_ne_zero hs hRowLow hColHigh)
  have hm1 : 0 < firstPairMax w a := lt_of_lt_of_le ((Valuation.pos_iff w).mpr (hs.ne 0)) (le_max_left _ _)
  have hMaxEq20 : 0 < secondPairMax w a := lt_of_lt_of_le ((Valuation.pos_iff w).mpr (hs.ne 2)) (le_max_left _ _)
  have hr : w (logDerivDiff2 D a rowIdx5 colIdx2) = minorSup2 D w a / (firstPairMax w a * secondPairMax w a) := by
    rw [← cross_bound_eq_normalized_minor w hs A1 A2 hLeftLt hRightLt rowIdx5 colIdx2 hRowLow hColHigh hx0 hy0, pair_normalized_minor_bound_eq_div w a hs.ne]
  have hRatioLt9 : w (derivativeBracket D a 2 3) / (secondPairMax w a * secondPairMax w a) < minorSup2 D w a / (firstPairMax w a * secondPairMax w a) := by
    rw [div_lt_div_iff₀ (mul_pos hMaxEq20 hMaxEq20) (mul_pos hm1 hMaxEq20)]
    have h := mul_lt_mul_of_pos_left A2 hMaxEq20
    calc w (derivativeBracket D a 2 3) * (firstPairMax w a * secondPairMax w a) = secondPairMax w a * (firstPairMax w a * w (derivativeBracket D a 2 3)) := by ac_rfl
      _ < secondPairMax w a * (secondPairMax w a * minorSup2 D w a) := h
      _ = minorSup2 D w a * (secondPairMax w a * secondPairMax w a) := by ac_rfl
  rcases hColHigh with rfl | rfl <;> rcases hThirdHigh with rfl | rfl
  · simp only [logDerivDiff2, minor_self_eq_zero, zero_div, map_zero]; exact hpos
  · rw [logDerivDiff2, Valuation.map_div, map_mul, hy0, hy1, hr]; exact hRatioLt9
  · rw [logDerivDiff2, Valuation.map_div, map_mul, hy0, hy1, hr, minor_valuation_symm2 w a 2 3]; exact hRatioLt9
  · simp only [logDerivDiff2, minor_self_eq_zero, zero_div, map_zero]; exact hpos

end cross_pair_approximation_bound

namespace cross_pair_approximation_bound

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem first_argmax_attains_base_max (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (d : S.Dir) :
    S.projectedUnitValuation (a (firstPairMaxIndex (S.w d) a)) = firstPairMax S.projectedUnitValuation a := by
  obtain ⟨hk, hxk⟩ := first_pair_argmax_spec S.projectedUnitValuation a
  obtain ⟨hk', hCongruence2⟩ := first_pair_argmax_spec (S.w d) a
  refine le_antisymm (coordinate_le_first_pair_max S.projectedUnitValuation a hk') (not_lt.mp fun hlt => ?_)
  rw [← hxk] at hlt
  have h := direction_lt_of_base_lt8 S hlt d
  rw [hCongruence2] at h
  exact absurd (coordinate_le_first_pair_max (S.w d) a hk) (not_le.mpr h)

theorem second_argmax_attains_base_max (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (d : S.Dir) :
    S.projectedUnitValuation (a (secondPairMaxIndex (S.w d) a)) = secondPairMax S.projectedUnitValuation a := by
  obtain ⟨hl, hxl⟩ := second_pair_argmax_spec S.projectedUnitValuation a
  obtain ⟨hl', hLogSumBound2⟩ := second_pair_argmax_spec (S.w d) a
  refine le_antisymm (coordinate_le_second_pair_max S.projectedUnitValuation a hl') (not_lt.mp fun hlt => ?_)
  rw [← hxl] at hlt
  have h := direction_lt_of_base_lt8 S hlt d
  rw [hLogSumBound2] at h
  exact absurd (coordinate_le_second_pair_max (S.w d) a hl) (not_le.mpr h)

end cross_pair_approximation_bound

theorem cross_pair_approximation_bound : Hypotheses2 CrossPairApproximationBound := by
  intro _ _ _ K F _ _ _ _ _ D S a z X _ hs hF hmax
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨_, _, ⟨⟨s, hR, _⟩, _⟩, _⟩ := hF
  obtain ⟨A1, A2, hLeftLt, hRightLt⟩ := cross_pair_approximation_bound.localValuationBound S.projectedUnitValuation S.δ0 hs s hR
  obtain ⟨hk, hxk⟩ := cross_pair_approximation_bound.first_pair_argmax_spec S.projectedUnitValuation a
  obtain ⟨hl, hxl⟩ := cross_pair_approximation_bound.second_pair_argmax_spec S.projectedUnitValuation a
  have hg0 := cross_pair_approximation_bound.normalized_cross_minor_ne_zero hs hk hl
  have hw0 : pairNormalizedMinorBound D S.projectedUnitValuation a =
      S.projectedUnitValuation (cross_pair_approximation_bound.logDerivDiff2 D a (cross_pair_approximation_bound.firstPairMaxIndex S.projectedUnitValuation a) (cross_pair_approximation_bound.secondPairMaxIndex S.projectedUnitValuation a)) :=
    cross_pair_approximation_bound.cross_bound_eq_normalized_minor S.projectedUnitValuation hs A1 A2 hLeftLt hRightLt _ _ hk hl hxk hxl
  have hSubringLe : ∀ d, S.w d (cross_pair_approximation_bound.logDerivDiff2 D a (cross_pair_approximation_bound.firstPairMaxIndex S.projectedUnitValuation a) (cross_pair_approximation_bound.secondPairMaxIndex S.projectedUnitValuation a)) ≤
      pairNormalizedMinorBound D (S.w d) a := by
    intro d
    obtain ⟨hk', hCongruence2⟩ := cross_pair_approximation_bound.first_pair_argmax_spec (S.w d) a
    obtain ⟨hl', hLogSumBound2⟩ := cross_pair_approximation_bound.second_pair_argmax_spec (S.w d) a
    have hm1 : 0 < cross_pair_approximation_bound.firstPairMax (S.w d) a :=
      lt_of_lt_of_le ((Valuation.pos_iff _).mpr (hs.ne 0)) (le_max_left _ _)
    have hMaxEq20 : 0 < cross_pair_approximation_bound.secondPairMax (S.w d) a :=
      lt_of_lt_of_le ((Valuation.pos_iff _).mpr (hs.ne 2)) (le_max_left _ _)
    have h1 : S.w d (cross_pair_approximation_bound.logDerivDiff2 D a (cross_pair_approximation_bound.firstPairMaxIndex (S.w d) a) (cross_pair_approximation_bound.secondPairMaxIndex (S.w d) a)) ≤
        pairNormalizedMinorBound D (S.w d) a := by
      rw [cross_pair_approximation_bound.pair_normalized_minor_bound_eq_div _ _ hs.ne, cross_pair_approximation_bound.logDerivDiff2, Valuation.map_div, map_mul, hCongruence2, hLogSumBound2]
      exact (div_le_div_iff_of_pos_right (mul_pos hm1 hMaxEq20)).mpr (cross_pair_approximation_bound.minor_valuation_le_sup _ _ _ _)
    refine le_of_eq_of_le ?_ h1
    apply Valuation.map_eq_of_sub_lt
    rw [cross_pair_approximation_bound.normalized_minor_sub_identity a hs.ne]
    refine lt_of_le_of_lt ((S.w d).map_sub _ _) (max_lt ?_ ?_)
    · exact cross_pair_approximation_bound.direction_lt_of_base_lt8 S (cross_pair_approximation_bound.second_pair_log_minor_lt_cross_log_minor S.projectedUnitValuation hs A1 A2 hLeftLt hRightLt _ _ _ hk' hl' hl
        (cross_pair_approximation_bound.first_argmax_attains_base_max S a d) (cross_pair_approximation_bound.second_argmax_attains_base_max S a d) hxl) d
    · exact cross_pair_approximation_bound.direction_lt_of_base_lt8 S (cross_pair_approximation_bound.first_pair_minor_lt_cross_minor S.projectedUnitValuation hs A1 A2 hLeftLt hRightLt _ _ _ hk' hk hl'
        (cross_pair_approximation_bound.first_argmax_attains_base_max S a d) hxk (cross_pair_approximation_bound.second_argmax_attains_base_max S a d)) d
  have hOrderLocal : ∀ d, secondaryOrder (S.w d (cross_pair_approximation_bound.logDerivDiff2 D a (cross_pair_approximation_bound.firstPairMaxIndex S.projectedUnitValuation a)
      (cross_pair_approximation_bound.secondPairMaxIndex S.projectedUnitValuation a))) = 0 := by
    have hnn : ∀ d, 0 ≤ secondaryOrder (S.w d (cross_pair_approximation_bound.logDerivDiff2 D a (cross_pair_approximation_bound.firstPairMaxIndex S.projectedUnitValuation a)
        (cross_pair_approximation_bound.secondPairMaxIndex S.projectedUnitValuation a))) :=
      fun d => cross_pair_approximation_bound.order_nonneg_of_direction_le_base S hg0 d ((hSubringLe d).trans ((hmax d).trans hw0.le))
    intro d
    exact cross_pair_approximation_bound.eq_zero_of_nonneg_finsum_zero2 _ (S.fin _) (S.sum _) hnn d
  have heq : ∀ d, S.w d (cross_pair_approximation_bound.logDerivDiff2 D a (cross_pair_approximation_bound.firstPairMaxIndex S.projectedUnitValuation a) (cross_pair_approximation_bound.secondPairMaxIndex S.projectedUnitValuation a)) =
      S.projectedUnitValuation (cross_pair_approximation_bound.logDerivDiff2 D a (cross_pair_approximation_bound.firstPairMaxIndex S.projectedUnitValuation a) (cross_pair_approximation_bound.secondPairMaxIndex S.projectedUnitValuation a)) :=
    fun d => cross_pair_approximation_bound.direction_eq_base_of_valuation_order_zero S hg0 d (hOrderLocal d)
  refine ⟨rfl, fun d => le_antisymm (hmax d) ?_, ?_⟩
  · rw [hw0, ← heq d]
    exact hSubringLe d
  intro hCond h23
  have hLevelOne : cross_pair_approximation_bound.firstPairMaxIndex S.projectedUnitValuation a = 1 := by
    unfold cross_pair_approximation_bound.firstPairMaxIndex
    rw [if_pos hCond.le]
  have el : cross_pair_approximation_bound.secondPairMaxIndex S.projectedUnitValuation a = 3 := by
    unfold cross_pair_approximation_bound.secondPairMaxIndex
    rw [if_pos h23.le]
  rw [hLevelOne, el] at heq hg0
  obtain ⟨c, hc⟩ := S.scale (cross_pair_approximation_bound.logDerivDiff2 D a 1 3)
  have hc0 : algebraMap K F c ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hc
    exact hg0 ((Valuation.zero_iff _).mp hc)
  have hCNe : S.projectedUnitValuation (algebraMap K F c) ≠ 0 := (Valuation.ne_zero_iff _).mpr hc0
  have hcd : ∀ d, S.w d (algebraMap K F c) = S.projectedUnitValuation (algebraMap K F c) :=
    fun d => cross_pair_approximation_bound.direction_eq_base_of_valuation_order_zero S hc0 d (S.const d c)
  have hreg : ∀ d, S.w d (cross_pair_approximation_bound.logDerivDiff2 D a 1 3 / algebraMap K F c) ≤ 1 := by
    intro d
    rw [Valuation.map_div, heq d, hcd d, hc, div_self hCNe]
  obtain ⟨c', hc'⟩ := S.regular _ hreg
  have hRatioOne : S.projectedUnitValuation (cross_pair_approximation_bound.logDerivDiff2 D a 1 3 / algebraMap K F c) = 1 := by
    rw [Valuation.map_div, hc, div_self hCNe]
  have hCOne : S.projectedUnitValuation (algebraMap K F c') = 1 := by
    rw [← hRatioOne]
    apply Valuation.map_eq_of_sub_lt
    rw [Valuation.map_sub_swap, hRatioOne]
    exact hc'
  refine ⟨-(c * c'), ?_⟩
  have h1 := hs.ne 1
  have h3 := hs.ne 3
  have e : lam D a - algebraMap K F (-(c * c')) =
      -(algebraMap K F c * (cross_pair_approximation_bound.logDerivDiff2 D a 1 3 / algebraMap K F c - algebraMap K F c')) := by
    unfold lam cross_pair_approximation_bound.logDerivDiff2
    rw [cross_pair_approximation_bound.minor_swap_eq_neg a 1 3, map_neg, map_mul]
    field_simp
    ring
  rw [e]
  simp only [Valuation.map_neg, map_neg, map_mul, hCOne, mul_one]
  calc S.projectedUnitValuation (algebraMap K F c) * S.projectedUnitValuation (cross_pair_approximation_bound.logDerivDiff2 D a 1 3 / algebraMap K F c -
        algebraMap K F c') < S.projectedUnitValuation (algebraMap K F c) * 1 :=
        mul_lt_mul_of_pos_left hc' (zero_lt_iff.mpr hCNe)
    _ = S.projectedUnitValuation (algebraMap K F c) := mul_one _

end ArithmeticCore.OcticBounds
