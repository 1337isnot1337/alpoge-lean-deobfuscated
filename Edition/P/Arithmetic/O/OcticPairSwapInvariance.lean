/- Reading edition
Bounds the change in the weighted symbol under exchanging coordinate pairs and uses this
estimate to preserve flatness and the normalized field condition.
-/

import P.Arithmetic.O.OcticFourTermFinitenessAssembly

noncomputable section

namespace ArithmeticCore.OcticBounds

open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth IntermediateField

namespace has_pair_gadget

def mk (r : ℝ) (n : ℤ) : Γ := ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem eq_mk_dim_neg_valuation_order2 {x : Γ} (hx : x ≠ 0) : x = mk (size2 x) (-secondaryOrder x) := by
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  simp only [mk, size2, secondaryOrder, hx, dite_false, WithZero.unzero_coe, neg_neg]
  rfl

theorem exists_mk_eq_of_ne_zero {x : Γ} (hx : x ≠ 0) : ∃ r n, x = mk r n := ⟨_, _, eq_mk_dim_neg_valuation_order2 hx⟩

theorem dim_mk (r : ℝ) (n : ℤ) : size2 (mk r n) = r := by
  simp [size2, mk]

theorem valuation_order_mk (r : ℝ) (n : ℤ) : secondaryOrder (mk r n) = -n := by
  simp [secondaryOrder, mk]

theorem mk_lt_mk_iff {r r' : ℝ} {n n' : ℤ} : mk r n < mk r' n' ↔ r < r' ∨ (r = r' ∧ n < n') := by
  simp only [mk, WithZero.coe_lt_coe, Multiplicative.ofAdd_lt]
  exact Prod.Lex.toLex_lt_toLex

theorem one_eq_mk_zero_zero2 : (1 : Γ) = mk 0 0 := rfl

theorem lt_of_zero_or_dim_lt3 {x y : Γ} (hy : y ≠ 0) (h : x = 0 ∨ size2 x < size2 y) : x < y := by
  rcases h with h | h
  · rw [h]; exact zero_lt_iff.mpr hy
  · by_cases hx : x = 0
    · rw [hx]; exact zero_lt_iff.mpr hy
    obtain ⟨r, n, rfl⟩ := exists_mk_eq_of_ne_zero hx
    obtain ⟨r', n', rfl⟩ := exists_mk_eq_of_ne_zero hy
    simp only [dim_mk] at h
    exact mk_lt_mk_iff.mpr (Or.inl h)

theorem dim_neg_of_order_zero_lt_one2 {x : Γ} (hx : x ≠ 0) (h0 : secondaryOrder x = 0) (h : x < 1) : size2 x < 0 := by
  obtain ⟨r, n, rfl⟩ := exists_mk_eq_of_ne_zero hx
  simp only [valuation_order_mk] at h0
  have : n = 0 := by omega
  subst this
  rw [one_eq_mk_zero_zero2, mk_lt_mk_iff] at h
  simp only [dim_mk]
  rcases h with h | ⟨_, h⟩
  · exact h
  · exact absurd h (lt_irrefl _)

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem direction_lt_one_of_base_lt_one (S : DirectionalValuationSystem 2 K F D) {g : F} (hg : S.projectedUnitValuation g < 1) (d : S.Dir) : S.w d g < 1 := by
  by_cases h0 : g = 0
  · simp [h0]
  have hNonzero : S.projectedUnitValuation g ≠ 0 := (Valuation.ne_zero_iff _).mpr h0
  have hl := dim_neg_of_order_zero_lt_one2 hNonzero (S.real2 g) hg
  refine lt_of_zero_or_dim_lt3 one_ne_zero (Or.inr ?_)
  rw [S.size d g, one_eq_mk_zero_zero2, dim_mk]
  exact hl

omit [Field F] in
theorem swap_pairs_swap_pairs5 (a : Fin 4 → F) : swapPairs3 (swapPairs3 a) = a := by
  funext i; fin_cases i <;> rfl

omit [Field F] in
theorem orient_swap_pairs (s : Bool) (a : Fin 4 → F) : homogeneous_vanish_of_generic s (swapPairs3 a) = homogeneous_vanish_of_generic (!s) a := by
  cases s <;> simp [homogeneous_vanish_of_generic, swap_pairs_swap_pairs5]

theorem coordinate_sup_swap_pairs (w : Valuation F Γ) (a : Fin 4 → F) : maxCoordValuation w (swapPairs3 a) = maxCoordValuation w a := by
  unfold maxCoordValuation
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i
    · exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 2)
    · exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 3)
    · exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 0)
    · exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 1)
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i
    · exact Finset.le_sup (f := fun i => w (swapPairs3 a i)) (Finset.mem_univ 2)
    · exact Finset.le_sup (f := fun i => w (swapPairs3 a i)) (Finset.mem_univ 3)
    · exact Finset.le_sup (f := fun i => w (swapPairs3 a i)) (Finset.mem_univ 0)
    · exact Finset.le_sup (f := fun i => w (swapPairs3 a i)) (Finset.mem_univ 1)

def swapIndex (i : Fin 4) : Fin 4 := ![2, 3, 0, 1] i

theorem minor_swap_pairs (a : Fin 4 → F) (i j : Fin 4) : derivativeBracket D (swapPairs3 a) i j = derivativeBracket D a (swapIndex i) (swapIndex j) := by
  fin_cases i <;> fin_cases j <;> rfl

theorem normalized_minor_sup_swap_pairs (w : Valuation F Γ) (a : Fin 4 → F) : normalizedBracketSup D w (swapPairs3 a) = normalizedBracketSup D w a := by
  unfold normalizedBracketSup
  rw [coordinate_sup_swap_pairs]
  congr 1
  apply le_antisymm
  · refine Finset.sup_le fun q _ => ?_
    rw [minor_swap_pairs]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D a q.1 q.2))
      (Finset.mem_univ (swapIndex q.1, swapIndex q.2))
  · refine Finset.sup_le fun q _ => ?_
    have : derivativeBracket D a q.1 q.2 = derivativeBracket D (swapPairs3 a) (swapIndex q.1) (swapIndex q.2) := by
      rw [minor_swap_pairs]; obtain ⟨i, j⟩ := q; fin_cases i <;> fin_cases j <;> rfl
    rw [this]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D (swapPairs3 a) q.1 q.2))
      (Finset.mem_univ (swapIndex q.1, swapIndex q.2))

theorem minimum_pair_ratio_swap_pairs (w : Valuation F Γ) (a : Fin 4 → F) : pairMaxRatio w (swapPairs3 a) = pairMaxRatio w a := by
  show min (max (w (a 2)) (w (a 3))) (max (w (a 0)) (w (a 1))) / maxCoordValuation w (swapPairs3 a) = _
  rw [coordinate_sup_swap_pairs, min_comm]; rfl

theorem normalized_pair_minor_max_swap_pairs2 (w : Valuation F Γ) (a : Fin 4 → F) : normalizedBracketPairMax D w (swapPairs3 a) = normalizedBracketPairMax D w a := by
  show max (w (derivativeBracket D a 2 3)) (w (derivativeBracket D a 0 1)) / maxCoordValuation w (swapPairs3 a) ^ 2 = _
  rw [coordinate_sup_swap_pairs, max_comm]; rfl

theorem unit_b_swap_pairs {a : Fin 4 → F} (h : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) :
    octicDifference (swapPairs3 a) = octicDifference a := by
  show a 2 ^ 8 - a 3 ^ 8 = a 0 ^ 8 - a 1 ^ 8
  linear_combination -h

theorem normalized_octic_diff_swap_pairs2 (w : Valuation F Γ) {a : Fin 4 → F} (h : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) :
    normalizedOcticDifference w (swapPairs3 a) = normalizedOcticDifference w a := by
  unfold normalizedOcticDifference; rw [unit_b_swap_pairs h, coordinate_sup_swap_pairs]

theorem lam_swap_pairs (a : Fin 4 → F) : lam D (swapPairs3 a) = -lam D a := by
  show (a 1 * D (a 3) - a 3 * D (a 1)) / (a 3 * a 1) =
    -((a 3 * D (a 1) - a 1 * D (a 3)) / (a 1 * a 3))
  rw [mul_comm (a 3) (a 1)]; ring

theorem admissible_pair_bounds_swap_pairs {w : Valuation F Γ} {δ : F → F} {a : Fin 4 → F} {X : Γ}
    (h : AdmissiblePairBounds D w δ a X) : AdmissiblePairBounds D w δ (swapPairs3 a) X := by
  obtain ⟨s, h1, h2, h3⟩ := h
  refine ⟨!s, ?_, ?_, ?_⟩ <;> rwa [orient_swap_pairs, Bool.not_not]

theorem normalized_field_swap_pairs {S : DirectionalValuationSystem 2 K F D} {a : Fin 4 → F} {L : Γ} (h : normalizedField S a L) :
    normalizedField S (swapPairs3 a) L := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, fun d => ?_, fun e1 e2 => ?_⟩
  · rw [← h1]; simp only [pairNormalizedMinorBound, normalized_minor_sup_swap_pairs, minimum_pair_ratio_swap_pairs]
  · rw [← h2 d]; simp only [pairNormalizedMinorBound, normalized_minor_sup_swap_pairs, minimum_pair_ratio_swap_pairs]
  · obtain ⟨κ, hκ⟩ := h3 e2 e1
    refine ⟨-κ, ?_⟩
    have : lam D (swapPairs3 a) - algebraMap K F (-κ) = -(lam D a - algebraMap K F κ) := by
      rw [lam_swap_pairs, map_neg]; ring
    rw [this, Valuation.map_neg, map_neg, Valuation.map_neg]
    exact hκ

theorem first_pair_values_eq_of_unitB_ne {w : Valuation F Γ} {a : Fin 4 → F}
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hb : normalizedOcticDifference w a ≠ pairMaxRatio w a ^ 8) :
    w (a 0) = w (a 1) := by
  by_contra hNonzero
  have hValNe : w (a 0 ^ 8) ≠ w (-(a 1 ^ 8)) := by
    rw [Valuation.map_neg, map_pow, map_pow]
    rcases lt_or_gt_of_ne hNonzero with h | h
    · exact (pow_lt_pow_left₀ h zero_le (by norm_num)).ne
    · exact (pow_lt_pow_left₀ h zero_le (by norm_num)).ne'
  have hmax : ∀ x y : Γ, max x y ^ 8 = max (x ^ 8) (y ^ 8) := by
    intro x y
    rcases le_total x y with h | h
    · rw [max_eq_right h, max_eq_right (pow_le_pow_left₀ zero_le h 8)]
    · rw [max_eq_left h, max_eq_left (pow_le_pow_left₀ zero_le h 8)]
  have hbe : w (octicDifference a) = max (w (a 0)) (w (a 1)) ^ 8 := by
    show w (a 0 ^ 8 - a 1 ^ 8) = _
    rw [sub_eq_add_neg, Valuation.map_add_of_distinct_val _ hValNe, Valuation.map_neg, map_pow,
      map_pow, hmax]
  have hUnitBLe : w (octicDifference a) ≤ max (w (a 2)) (w (a 3)) ^ 8 := by
    have : octicDifference a = a 2 ^ 8 - a 3 ^ 8 := by unfold octicDifference; linear_combination heq
    rw [this, hmax]
    refine (Valuation.map_sub _ _ _).trans ?_
    rw [map_pow, map_pow]
  have hle : max (w (a 0)) (w (a 1)) ≤ max (w (a 2)) (w (a 3)) := by
    by_contra h
    push Not at h
    exact absurd (hbe ▸ hUnitBLe) (not_le.mpr (pow_lt_pow_left₀ h zero_le (by norm_num)))
  apply hb
  unfold normalizedOcticDifference pairMaxRatio
  rw [hbe, min_eq_left hle, div_pow]

theorem valuation_delta_one_le_two3 {w : Valuation F Γ} {δ : F → F} (hap : IsApproximateDerivation2 2 w δ) : w (δ 1) ≤ w 2 := by
  have h := hap.mul 1 1
  simpa using h

theorem log_delta_mul_error_le {w : Valuation F Γ} {δ : F → F} (hap : IsApproximateDerivation2 2 w δ) {x y : F} (hx : x ≠ 0)
    (hy : y ≠ 0) : w (δ (x * y) / (x * y) - δ x / x - δ y / y) ≤ w 2 := by
  have h := hap.mul x y
  have e : δ (x * y) / (x * y) - δ x / x - δ y / y =
      (δ (x * y) - x * δ y - y * δ x) / (x * y) := by
    field_simp; ring
  have hxy : w (x * y) ≠ 0 := by simp [hx, hy]
  rw [e, map_div₀, div_le_iff₀ (zero_lt_iff.mpr hxy), map_mul]
  simpa using h

theorem log_delta_inv_add_le {w : Valuation F Γ} {δ : F → F} (hap : IsApproximateDerivation2 2 w δ) {x : F} (hx : x ≠ 0) :
    w (δ x⁻¹ / x⁻¹ + δ x / x) ≤ w 2 := by
  have h1 := log_delta_mul_error_le hap (inv_ne_zero hx) hx
  rw [inv_mul_cancel₀ hx, div_one] at h1
  have e : δ x⁻¹ / x⁻¹ + δ x / x = δ 1 - (δ 1 - δ x⁻¹ / x⁻¹ - δ x / x) := by ring
  rw [e]
  exact (Valuation.map_sub _ _ _).trans (max_le (valuation_delta_one_le_two3 hap) h1)

theorem log_delta_sq_error_le {w : Valuation F Γ} {δ : F → F} (hap : IsApproximateDerivation2 2 w δ) {x : F} (hx : x ≠ 0) :
    w (δ (x ^ 2) / x ^ 2 - 2 * (δ x / x)) ≤ w 2 := by
  have h := log_delta_mul_error_le hap hx hx
  rw [← sq] at h
  have e : δ (x ^ 2) / x ^ 2 - 2 * (δ x / x) = δ (x ^ 2) / x ^ 2 - δ x / x - δ x / x := by ring
  rwa [e]

theorem valuation_four_eight_le_two {w : Valuation F Γ} (hw : w 2 < 1) : w 4 ≤ w 2 ∧ w 8 ≤ w 2 := by
  have h4 : w 4 ≤ w 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_of_le_one_left' hw.le
  refine ⟨h4, ?_⟩
  rw [show (8 : F) = 2 * 4 by norm_num, map_mul]; exact mul_le_of_le_one_left' hw.le |>.trans h4

theorem approx_log_derivative_pow_eight {w : Valuation F Γ} {δ : F → F} (hap : IsApproximateDerivation2 2 w δ) (hw : w 2 < 1) {x : F}
    (hx : x ≠ 0) : w (δ (x ^ 8) / x ^ 8 - 8 * (δ x / x)) ≤ w 2 := by
  have A := log_delta_sq_error_le hap (pow_ne_zero 4 hx)
  have B := log_delta_sq_error_le hap (pow_ne_zero 2 hx)
  have C := log_delta_sq_error_le hap hx
  rw [show (x ^ 4) ^ 2 = x ^ 8 by ring] at A
  rw [show (x ^ 2) ^ 2 = x ^ 4 by ring] at B
  have e : δ (x ^ 8) / x ^ 8 - 8 * (δ x / x) = (δ (x ^ 8) / x ^ 8 - 2 * (δ (x ^ 4) / x ^ 4)) +
      2 * (δ (x ^ 4) / x ^ 4 - 2 * (δ (x ^ 2) / x ^ 2)) +
      4 * (δ (x ^ 2) / x ^ 2 - 2 * (δ x / x)) := by ring
  rw [e]
  refine Valuation.map_add_le _ (Valuation.map_add_le _ A ?_) ?_
  · rw [map_mul]; exact (mul_le_of_le_one_left' hw.le).trans B
  · rw [map_mul]; exact (mul_le_of_le_one_left' ((valuation_four_eight_le_two hw).1.trans hw.le)).trans C

theorem approx_log_derivative_mul_inv_pow {w : Valuation F Γ} {δ : F → F} (hap : IsApproximateDerivation2 2 w δ) (hw : w 2 < 1) {g h : F}
    (hg : g ≠ 0) (hh : h ≠ 0) :
    w (δ (g * h⁻¹ ^ 8) / (g * h⁻¹ ^ 8) - δ g / g + 8 * (δ h / h)) ≤ w 2 := by
  have hu : h⁻¹ ≠ 0 := inv_ne_zero hh
  have A := log_delta_mul_error_le hap hg (pow_ne_zero 8 hu)
  have B := approx_log_derivative_pow_eight hap hw hu
  have C := log_delta_inv_add_le hap hh
  have e : δ (g * h⁻¹ ^ 8) / (g * h⁻¹ ^ 8) - δ g / g + 8 * (δ h / h) =
      (δ (g * h⁻¹ ^ 8) / (g * h⁻¹ ^ 8) - δ g / g - δ (h⁻¹ ^ 8) / h⁻¹ ^ 8) +
      (δ (h⁻¹ ^ 8) / h⁻¹ ^ 8 - 8 * (δ h⁻¹ / h⁻¹)) + 8 * (δ h⁻¹ / h⁻¹ + δ h / h) := by ring
  rw [e]
  refine Valuation.map_add_le _ (Valuation.map_add_le _ A B) ?_
  rw [map_mul]; exact (mul_le_of_le_one_left' ((valuation_four_eight_le_two hw).2.trans hw.le)).trans C

theorem weighted_symbol_swap_sub_eq [CharZero F] (δ : F → F) {a : Fin 4 → F}
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hNonzero : ∀ i, a i ≠ 0) (hb : octicDifference a ≠ 0) :
    weightedSymbol D δ (swapPairs3 a) - weightedSymbol D δ a =
      octicDifference a * lam D a ^ 2 * (δ (octicDifference a / a 3 ^ 8 * (a 1 / a 3)⁻¹ ^ 8) /
        (octicDifference a / a 3 ^ 8 * (a 1 / a 3)⁻¹ ^ 8) - δ (octicDifference a / a 3 ^ 8) / (octicDifference a / a 3 ^ 8) +
        8 * (δ (a 1 / a 3) / (a 1 / a 3))) / (2 * a 1 ^ 4 * a 3 ^ 4) +
      -4 * (δ (a 1 / a 3)⁻¹ / (a 1 / a 3)⁻¹ + δ (a 1 / a 3) / (a 1 / a 3)) * a 0 ^ 7 *
        derivativeBracket D a 0 1 * derivativeBracket D a 3 1 / (a 1 ^ 6 * a 3 ^ 5) := by
  have h0 := hNonzero 0; have h1 := hNonzero 1; have h3 := hNonzero 3
  have e1 : a 3 / a 1 = (a 1 / a 3)⁻¹ := (inv_div _ _).symm
  have e2 : octicDifference a / a 1 ^ 8 = octicDifference a / a 3 ^ 8 * (a 1 / a 3)⁻¹ ^ 8 := by
    field_simp
  have hx : weightedSymbol D δ (swapPairs3 a) = octicDifference a * -lam D a *
      symbol D δ (octicDifference a / a 3 ^ 8 * (a 1 / a 3)⁻¹ ^ 8) ((a 1 / a 3)⁻¹) /
        (2 * a 3 ^ 4 * a 1 ^ 4) := by
    rw [← lam_swap_pairs, ← e2, ← e1, ← unit_b_swap_pairs heq]; rfl
  rw [hx]
  unfold weightedSymbol symbol
  generalize δ (octicDifference a / a 3 ^ 8 * (a 1 / a 3)⁻¹ ^ 8) = u1
  generalize δ ((a 1 / a 3)⁻¹) = hLeMul3
  generalize δ (octicDifference a / a 3 ^ 8) = hLeU
  generalize δ (a 1 / a 3) = u4
  have hRatioEq : octicDifference a / a 3 ^ 8 * (a 3 / a 1) ^ 8 = octicDifference a / a 1 ^ 8 := by field_simp
  rw [← e1, hRatioEq]
  have hb' : a 0 ^ 8 - a 1 ^ 8 ≠ 0 := hb
  unfold lam derivativeBracket octicDifference at *
  simp only [Derivation.leibniz_div, Derivation.leibniz_pow, map_sub, smul_eq_mul, nsmul_eq_mul]
  field_simp
  ring

theorem symbol_swap_error_lt_of_ordered_pairs [CharZero F] {w : Valuation F Γ} {δ : F → F} {a : Fin 4 → F} {X : Γ}
    (hw : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ) (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hNonzero : ∀ i, a i ≠ 0) (hbe : octicDifference a ≠ 0) (hp : derivativeBracket D a 0 1 ≠ 0) (hDataZ : AdmissiblePairBounds D w δ a X)
    (hFirstPairEq : w (a 0) = w (a 1)) (h23 : w (a 2) = w (a 3)) (hle : w (a 0) ≤ w (a 2))
    (hb : normalizedOcticDifference w a ≠ pairMaxRatio w a ^ 8) : w (weightedSymbol D δ (swapPairs3 a) - weightedSymbol D δ a) < X := by
  have hwa : ∀ i, w (a i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).mpr (hNonzero i)
  have hTwoNe : w 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have hN : maxCoordValuation w a = w (a 2) := by
    unfold maxCoordValuation
    apply le_antisymm
    · refine Finset.sup_le fun i _ => ?_
      fin_cases i
      · exact hle
      · show w (a 1) ≤ w (a 2); rw [← hFirstPairEq]; exact hle
      · exact le_rfl
      · show w (a 3) ≤ w (a 2); rw [← h23]
    · exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 2)
  have hDegScale : pairMaxRatio w a = w (a 0 / a 2) := by
    unfold pairMaxRatio; rw [← hFirstPairEq, ← h23, max_self, max_self, min_eq_left hle, hN, map_div₀]
  have hem : firstPairMaxRatio w a = w (a 0 / a 2) := by unfold firstPairMaxRatio; rw [← hFirstPairEq, max_self, hN, map_div₀]
  have hNormOne : firstPairMaxRatio w (swapPairs3 a) = 1 := by
    show max (w (a 2)) (w (a 3)) / maxCoordValuation w (swapPairs3 a) = 1
    rw [coordinate_sup_swap_pairs, hN, ← h23, max_self, div_self (hwa 2)]
  have hnb : normalizedOcticDifference w a = w (octicDifference a / a 2 ^ 8) := by unfold normalizedOcticDifference; rw [hN, map_div₀, map_pow]
  have hc0 : w (a 0 / a 2) ≠ 0 := by rw [map_div₀]; exact div_ne_zero (hwa 0) (hwa 2)
  have hRatioLe2 : w (octicDifference a / a 2 ^ 8) ≤ w (a 0 / a 2) ^ 8 := by
    simp only [map_div₀, map_pow, div_pow]
    rw [div_eq_mul_inv, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right ?_ zero_le
    show w (a 0 ^ 8 - a 1 ^ 8) ≤ _
    refine (Valuation.map_sub _ _ _).trans ?_
    rw [map_pow, map_pow, ← hFirstPairEq, max_self]
  have hlt : w (octicDifference a / a 2 ^ 8) < w (a 0 / a 2) ^ 8 :=
    lt_of_le_of_ne hRatioLe2 (by rw [← hnb, ← hDegScale]; exact hb)
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun q => w (derivativeBracket D a q.1 q.2))
  have hmax : ∀ i j, w (derivativeBracket D a i j) ≤ w (derivativeBracket D a q.1 q.2) := fun i j =>
    hq ▸ Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D a q.1 q.2)) (Finset.mem_univ (i, j))
  have hComboNe2 : w (derivativeBracket D a 0 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr hp
  have hqw : w (derivativeBracket D a q.1 q.2) ≠ 0 := fun h0 => hComboNe2 (le_antisymm ((hmax 0 1).trans h0.le) zero_le)
  have hComboNe : derivativeBracket D a q.1 q.2 ≠ 0 := (Valuation.ne_zero_iff _).mp hqw
  have hep : normalizedBracketSup D w a = w (derivativeBracket D a q.1 q.2 / a 2 ^ 2) := by
    unfold normalizedBracketSup; rw [hq, hN, map_div₀, map_pow]
  obtain ⟨s, hR, hz, -⟩ := hDataZ
  have hInvariant : normalizedBracketSup D w (homogeneous_vanish_of_generic s a) = normalizedBracketSup D w a ∧ normalizedOcticDifference w (homogeneous_vanish_of_generic s a) = normalizedOcticDifference w a ∧
      normalizedBracketPairMax D w (homogeneous_vanish_of_generic s a) = normalizedBracketPairMax D w a ∧ firstPairMaxRatio w (homogeneous_vanish_of_generic s a) = w (a 0 / a 2) := by
    cases s
    · exact ⟨rfl, rfl, rfl, hem⟩
    · refine ⟨normalized_minor_sup_swap_pairs _ _, normalized_octic_diff_swap_pairs2 _ heq, normalized_pair_minor_max_swap_pairs2 _ _, ?_⟩
      have hR' : IsAdmissibleBlock D w δ (swapPairs3 a) := hR
      unfold IsAdmissibleBlock at hR'
      rw [if_neg (by rw [hNormOne]; exact lt_irrefl _), swap_pairs_swap_pairs5] at hR'
      show firstPairMaxRatio w (swapPairs3 a) = _
      rw [hNormOne, ← hem, hR'.1]
  obtain ⟨hs1, hsMid, hAuxBound3, hsAux⟩ := hInvariant
  unfold primaryBoundSquared at hz
  have hpos : octicPairingBoundTerm D w (homogeneous_vanish_of_generic s a) ≤ X ^ 2 := hz ▸ le_max_of_le_left (le_max_right _ _)
  have hSqLe : (normalizedBracketPairMax D w a * normalizedBracketSup D w a) ^ 2 ≤ X ^ 2 := by
    rw [← hs1, ← hAuxBound3]; exact hz ▸ le_max_of_le_left (le_max_left _ _)
  have h4 : w 4 < 1 := (valuation_four_eight_le_two hw).1.trans_lt hw
  obtain ⟨m, hm0, hmw, hmLt⟩ : ∃ m : F, m ≠ 0 ∧
      w m = max (w (octicDifference a / a 2 ^ 8)) (w 4 * w (a 0 / a 2) ^ 8) ∧ w m < w (a 0 / a 2) ^ 8 := by
    rcases le_total (w (octicDifference a / a 2 ^ 8)) (w 4 * w (a 0 / a 2) ^ 8) with h | h
    · refine ⟨4 * (a 0 / a 2) ^ 8, ?_, ?_, ?_⟩
      · exact mul_ne_zero (by norm_num) (pow_ne_zero _ (div_ne_zero (hNonzero 0) (hNonzero 2)))
      · rw [max_eq_right h, map_mul, map_pow]
      · rw [map_mul, map_pow]
        exact mul_lt_of_lt_one_left (pow_pos (zero_lt_iff.mpr hc0) 8) h4
    · exact ⟨octicDifference a / a 2 ^ 8, div_ne_zero hbe (pow_ne_zero _ (hNonzero 2)), (max_eq_left h).symm, hlt⟩
  have hValEq : octicPairingBoundTerm D w (homogeneous_vanish_of_generic s a) = w ((derivativeBracket D a q.1 q.2 / a 2 ^ 2) ^ 4 * (octicDifference a / a 2 ^ 8) ^ 2 /
      ((a 0 / a 2) ^ 4 * m)) := by
    unfold octicPairingBoundTerm; rw [hs1, hsMid, hsAux, hep, hnb, ← hmw]; simp only [map_mul, map_div₀, map_pow]
  have hh : a 1 / a 3 ≠ 0 := div_ne_zero (hNonzero 1) (hNonzero 3)
  have hg : octicDifference a / a 3 ^ 8 ≠ 0 := div_ne_zero hbe (pow_ne_zero _ (hNonzero 3))
  have hAux := approx_log_derivative_mul_inv_pow hap hw hg hh
  have hAuxH := log_delta_inv_add_le hap hh
  rw [weighted_symbol_swap_sub_eq δ heq hNonzero hbe]
  set E2 := δ (octicDifference a / a 3 ^ 8 * (a 1 / a 3)⁻¹ ^ 8) / (octicDifference a / a 3 ^ 8 * (a 1 / a 3)⁻¹ ^ 8) -
    δ (octicDifference a / a 3 ^ 8) / (octicDifference a / a 3 ^ 8) + 8 * (δ (a 1 / a 3) / (a 1 / a 3)) with hE2_2
  set sumLogDeriv := δ (a 1 / a 3)⁻¹ / (a 1 / a 3)⁻¹ + δ (a 1 / a 3) / (a 1 / a 3) with hSetDef4
  have f1 : w (derivativeBracket D a 3 1 / derivativeBracket D a q.1 q.2) ≤ 1 := by
    rw [map_div₀]; exact (div_le_one₀ (zero_lt_iff.mpr hqw)).mpr (hmax 3 1)
  have hRatioOne : w (a 2 / a 3) = 1 := by rw [map_div₀, h23, div_self (hwa 3)]
  have hRatioOne2 : w (a 0 / a 1) = 1 := by rw [map_div₀, hFirstPairEq, div_self (hwa 1)]
  have hRatioLe : w (a 0 / a 2) ≤ 1 := by
    rw [map_div₀]; exact (div_le_one₀ (zero_lt_iff.mpr (hwa 2))).mpr hle
  have hne' := hNonzero
  have h0 := hNonzero 0; have h1 := hNonzero 1; have h2 := hNonzero 2; have h3 := hNonzero 3
  refine Valuation.map_add_lt _ ?_ ?_
  ·
    have key : (octicDifference a * lam D a ^ 2 * E2 / (2 * a 1 ^ 4 * a 3 ^ 4)) ^ 2 =
        (derivativeBracket D a q.1 q.2 / a 2 ^ 2) ^ 4 * (octicDifference a / a 2 ^ 8) ^ 2 / ((a 0 / a 2) ^ 4 * m) *
        ((derivativeBracket D a 3 1 / derivativeBracket D a q.1 q.2) ^ 4 * (E2 / 2) ^ 2 * (a 2 / a 3) ^ 12 * (a 0 / a 1) ^ 12 *
          (m / (a 0 / a 2) ^ 8)) := by
      unfold lam
      field_simp
    have f2 : w (E2 / 2) ≤ 1 := by
      rw [map_div₀]; exact (div_le_one₀ (zero_lt_iff.mpr hTwoNe)).mpr hAux
    have hScaledLt : w (m / (a 0 / a 2) ^ 8) < 1 := by
      rw [map_div₀, map_pow]; exact (div_lt_one₀ (pow_pos (zero_lt_iff.mpr hc0) 8)).mpr hmLt
    have hr : w ((derivativeBracket D a 3 1 / derivativeBracket D a q.1 q.2) ^ 4 * (E2 / 2) ^ 2 * (a 2 / a 3) ^ 12 *
        (a 0 / a 1) ^ 12 * (m / (a 0 / a 2) ^ 8)) < 1 := by
      simp only [map_mul, map_pow, hRatioOne, hRatioOne2, one_pow, mul_one]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (mul_le_one₀ (pow_le_one₀ zero_le f1) zero_le
        (pow_le_one₀ zero_le f2))) hScaledLt
    have hP : 0 < w ((derivativeBracket D a q.1 q.2 / a 2 ^ 2) ^ 4 * (octicDifference a / a 2 ^ 8) ^ 2 /
        ((a 0 / a 2) ^ 4 * m)) := by
      refine zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr ?_)
      exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (div_ne_zero hComboNe (pow_ne_zero _ h2)))
        (pow_ne_zero _ (div_ne_zero hbe (pow_ne_zero _ h2))))
        (mul_ne_zero (pow_ne_zero _ (div_ne_zero h0 h2)) hm0)
    have hsq : w (octicDifference a * lam D a ^ 2 * E2 / (2 * a 1 ^ 4 * a 3 ^ 4)) ^ 2 < X ^ 2 := by
      rw [← map_pow, key, map_mul]
      exact (mul_lt_of_lt_one_right hP hr).trans_le (hValEq ▸ hpos)
    exact (pow_lt_pow_iff_left₀ zero_le zero_le two_ne_zero).mp hsq
  ·
    have key : -4 * sumLogDeriv * a 0 ^ 7 * derivativeBracket D a 0 1 * derivativeBracket D a 3 1 / (a 1 ^ 6 * a 3 ^ 5) =
        derivativeBracket D a 0 1 / a 2 ^ 2 * (derivativeBracket D a q.1 q.2 / a 2 ^ 2) *
        ((derivativeBracket D a 3 1 / derivativeBracket D a q.1 q.2) * (a 0 / a 1) ^ 6 * (a 2 / a 3) ^ 5 * (a 0 / a 2) *
          (-4 * sumLogDeriv)) := by
      field_simp
    have g1 : w (-4 * sumLogDeriv) < 1 := by
      rw [map_mul, Valuation.map_neg]
      exact (mul_le_of_le_one_left' (h4.le)).trans_lt (hAuxH.trans_lt hw)
    have hr : w ((derivativeBracket D a 3 1 / derivativeBracket D a q.1 q.2) * (a 0 / a 1) ^ 6 * (a 2 / a 3) ^ 5 * (a 0 / a 2) *
        (-4 * sumLogDeriv)) < 1 := by
      rw [map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, hRatioOne, hRatioOne2, one_pow, one_pow, mul_one,
        mul_one]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (mul_le_one₀ f1 zero_le hRatioLe)) g1
    have hp0 : 0 < w (derivativeBracket D a 0 1 / a 2 ^ 2) * w (derivativeBracket D a q.1 q.2 / a 2 ^ 2) := by
      refine zero_lt_iff.mpr (mul_ne_zero ?_ ?_) <;> rw [map_div₀, map_pow] <;>
        exact div_ne_zero (by assumption) (pow_ne_zero _ (hwa 2))
    have hnn : w (derivativeBracket D a 0 1 / a 2 ^ 2) ≤ normalizedBracketPairMax D w a := by
      unfold normalizedBracketPairMax
      rw [hN, map_div₀, map_pow, div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul' (le_max_left _ _) le_rfl
    have hProdLe14 : normalizedBracketPairMax D w a * normalizedBracketSup D w a ≤ X :=
      (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp hSqLe
    rw [key, map_mul, map_mul]
    calc w (derivativeBracket D a 0 1 / a 2 ^ 2) * w (derivativeBracket D a q.1 q.2 / a 2 ^ 2) * _
        < w (derivativeBracket D a 0 1 / a 2 ^ 2) * w (derivativeBracket D a q.1 q.2 / a 2 ^ 2) :=
          mul_lt_of_lt_one_right hp0 hr
      _ ≤ normalizedBracketPairMax D w a * normalizedBracketSup D w a := by rw [hep]; exact mul_le_mul' hnn le_rfl
      _ ≤ X := hProdLe14

theorem weighted_symbol_swap_sub_lt [CharZero F] {w : Valuation F Γ} {δ : F → F} {a : Fin 4 → F} {X : Γ}
    (hw : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ) (hMatched8 : NondegenerateSolution D a) (hDataZ : AdmissiblePairBounds D w δ a X)
    (hb : normalizedOcticDifference w a ≠ pairMaxRatio w a ^ 8) : w (weightedSymbol D δ (swapPairs3 a) - weightedSymbol D δ a) < X := by
  have hFirstPairEq := first_pair_values_eq_of_unitB_ne (w := w) hMatched8.eq hb
  have hFermat : (swapPairs3 a) 0 ^ 8 + (swapPairs3 a) 3 ^ 8 = (swapPairs3 a) 1 ^ 8 + (swapPairs3 a) 2 ^ 8 := by
    show a 2 ^ 8 + a 1 ^ 8 = a 3 ^ 8 + a 0 ^ 8
    linear_combination -hMatched8.eq
  have h23 : w (a 2) = w (a 3) :=
    first_pair_values_eq_of_unitB_ne (w := w) (a := swapPairs3 a) hFermat (by rw [normalized_octic_diff_swap_pairs2 w hMatched8.eq, minimum_pair_ratio_swap_pairs]; exact hb)
  have hbe : octicDifference a ≠ 0 := sub_ne_zero.mpr hMatched8.off.1
  rcases le_total (w (a 0)) (w (a 2)) with hle | hle
  · exact symbol_swap_error_lt_of_ordered_pairs hw hap hMatched8.eq hMatched8.ne hbe (hMatched8.exists_nondegenerate_index 0 1 (by decide)) hDataZ hFirstPairEq h23 hle hb
  · have := symbol_swap_error_lt_of_ordered_pairs (a := swapPairs3 a) hw hap hFermat (fun i => by fin_cases i <;> exact hMatched8.ne _)
      (by rw [unit_b_swap_pairs hMatched8.eq]; exact hbe) (hMatched8.exists_nondegenerate_index 2 3 (by decide)) (admissible_pair_bounds_swap_pairs hDataZ) h23 hFirstPairEq
      hle (by rw [normalized_octic_diff_swap_pairs2 w hMatched8.eq, minimum_pair_ratio_swap_pairs]; exact hb)
    rwa [swap_pairs_swap_pairs5, Valuation.map_sub_swap] at this

theorem full_swap_pairs [CharZero F] {w : Valuation F Γ} {δ : F → F} {a : Fin 4 → F} {X : Γ}
    (hw : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ) (hMatched8 : NondegenerateSolution D a)
    (h : ValuationAdmissibility D w δ a X) : ValuationAdmissibility D w δ (swapPairs3 a) X := by
  obtain ⟨hDataZ, hSnd⟩ := h
  refine ⟨admissible_pair_bounds_swap_pairs hDataZ, ?_⟩
  rw [normalized_octic_diff_swap_pairs2 w hMatched8.eq, minimum_pair_ratio_swap_pairs]
  by_cases hb : normalizedOcticDifference w a = pairMaxRatio w a ^ 8
  · exact Or.inl hb
  right
  rcases hSnd with h | h
  · exact absurd h hb
  rw [← h]
  refine Valuation.map_eq_of_sub_lt _ ?_
  rw [h]
  exact weighted_symbol_swap_sub_lt hw hap hMatched8 hDataZ hb

end has_pair_gadget

theorem has_pair_gadget : FlatNormalizationSwapInvariant := by
  intro K F _ _ _ _ _ D S a z X _ hMatched8 L hF hS
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h2 : S.projectedUnitValuation 2 < 1 := by simpa using S.small
  obtain ⟨hX, hSep, h0, hd⟩ := hF
  exact ⟨⟨hX, hSep, has_pair_gadget.full_swap_pairs h2 S.generatorPencil2 hMatched8 h0,
    fun d => has_pair_gadget.full_swap_pairs (has_pair_gadget.direction_lt_one_of_base_lt_one S h2 d) (S.ap d) hMatched8 (hd d)⟩,
    has_pair_gadget.normalized_field_swap_pairs hS⟩

end ArithmeticCore.OcticBounds
