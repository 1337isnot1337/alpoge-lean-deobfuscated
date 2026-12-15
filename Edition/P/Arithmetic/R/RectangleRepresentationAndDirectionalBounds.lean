/- Reading edition
Combines local estimates for logarithmic derivatives and half-symbols to construct a
rectangle representation and bound its weighted pair sums across directional valuations.
-/

import P.Arithmetic.F.FourPolynomialDegreeAndPlaceReductions

noncomputable section

namespace ArithmeticCore.DiophantineExamples

open ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth Polynomial Equiv
open Classical

namespace rectangle_bounds_of_local_estimates

theorem le_iff_dim_lt_or_eq {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a ≤ b ↔ size2 a < size2 b ∨ (size2 a = size2 b ∧ secondaryOrder b ≤ secondaryOrder a) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [size2, secondaryOrder, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, WithZero.coe_le_coe]
  rw [← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, by omega⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, by omega⟩

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
  (u : Fin 4 → F) (S : DirectionalValuationSystem 2 K F D)

theorem sub_of_residue_ratio_le_order (g : F) (h : ∀ d, directionalRadiusOrder u S d ≤ secondaryOrder (S.w d g)) : Sub u S :=
  ⟨fun d => secondaryOrder (S.w d g), S.fin g, h, (S.sum g).le⟩

theorem valuation_lt_of_base_lt (d : S.Dir) {a b : F} (h : S.projectedUnitValuation a < S.projectedUnitValuation b) : S.w d a < S.w d b := by
  have hb : b ≠ 0 := by
    rintro rfl
    simp at h
  by_cases ha : a = 0
  · subst ha
    simpa [pos_iff_ne_zero] using hb
  have ha0 : S.projectedUnitValuation a ≠ 0 := by simpa using ha
  have hNonneg6 : S.projectedUnitValuation b ≠ 0 := by simpa using hb
  have hlg : size2 (S.projectedUnitValuation a) < size2 (S.projectedUnitValuation b) := by
    have := (le_iff_dim_lt_or_eq hNonneg6 ha0).not.mp (not_le.mpr h)
    rw [S.real2, S.real2] at this
    simp only [le_refl, and_true, not_or, not_lt] at this
    exact lt_of_le_of_ne this.1 fun e => this.2 e.symm
  rw [← S.size d, ← S.size d] at hlg
  refine lt_of_not_ge fun hle => ?_
  rcases (le_iff_dim_lt_or_eq (by simpa using hb) (by simpa using ha)).mp hle with h1 | ⟨h1, _⟩
  · exact absurd h1 (not_lt.mpr hlg.le)
  · exact absurd h1 hlg.ne'

theorem residueRatio_le_valuationOrder (d : S.Dir) (g : F) (hg : g ≠ 0)
    (hR : pairingGrowth D (S.w d) (S.δ d) u ≠ 0) (hlg : size2 (S.w d g) = size2 (pairingGrowth D (S.w d) (S.δ d) u))
    (hle : S.w d g ≤ pairingGrowth D (S.w d) (S.δ d) u) : directionalRadiusOrder u S d ≤ secondaryOrder (S.w d g) := by
  rcases (le_iff_dim_lt_or_eq (by simpa using hg) hR).mp hle with h | ⟨_, h⟩
  · exact absurd hlg h.ne
  · exact h

theorem valuation_two_lt_one2 (d : S.Dir) : S.w d 2 < 1 := by
  have := valuation_lt_of_base_lt S d (a := 2) (b := 1) (by simpa using S.small)
  simpa using this

theorem sub_of_matching_dimension_and_bounds (hR : ∀ d, pairingGrowth D (S.w d) (S.δ d) u ≠ 0)
    (hC : ∀ d, size2 (pairingGrowth D (S.w d) (S.δ d) u) = size2 (pairingGrowth D S.projectedUnitValuation S.δ0 u))
    (g : F) (hg : g ≠ 0) (hg0 : size2 (S.projectedUnitValuation g) = size2 (pairingGrowth D S.projectedUnitValuation S.δ0 u))
    (hle : ∀ d, S.w d g ≤ pairingGrowth D (S.w d) (S.δ d) u) : Sub u S :=
  sub_of_residue_ratio_le_order u S g fun d => residueRatio_le_valuationOrder u S d g hg (hR d) (by rw [S.size, hg0, hC]) (hle d)

end

theorem valuationOrder_eq_zero_of_forall_nonneg {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (g : F) (h : ∀ d, 0 ≤ secondaryOrder (S.w d g)) (d : S.Dir) : secondaryOrder (S.w d g) = 0 := by
  have hs := S.sum g
  have hf : (Function.support fun d => secondaryOrder (S.w d g)).Finite := S.fin g
  rw [finsum_eq_sum _ hf] at hs
  by_contra hNonzero
  have hd : d ∈ hf.toFinset := by simpa using hNonzero
  have h1 := Finset.single_le_sum (fun i _ => h i) hd
  have hpos : 0 < secondaryOrder (S.w d g) := lt_of_le_of_ne (h d) (Ne.symm hNonzero)
  omega

def V {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (η : F) : Γ :=
  w η ^ 98 * (w (u 0 + u 1) * w (u 0 + u 2) * w (u 0 + u 3)) ^ 28 *
    max (w (u 0 + u 1)) (max (w (u 0 + u 2)) (w (u 0 + u 3))) ^ 14

def pairProductWeight {F : Type} [Field F] (u : Fin 4 → F) (η : F) (m : Fin 4) : F :=
  η ^ 98 * ((u 0 + u 1) * (u 0 + u 2) * (u 0 + u 3)) ^ 28 * (u 0 + u m) ^ 14

def ScaleCondition {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (η : F) : Prop :=
  (∀ k : Fin 4, k ≠ 0 → w (u 0 + u k) = n746359 w u) ∧
  (∀ k l : Fin 4, k ≠ l → w (u k) = n746359 w u → w (u l) = n746359 w u →
    w (logDeriv2 D (u k / u l) - η * (u k + u l)) < w (η * (u k + u l))) ∧
  (∀ k l : Fin 4, k ≠ l → (w (u k) < n746359 w u ∨ w (u l) < n746359 w u) → pp D w u k l < f670928 D w u)

def SmallLogHeightCondition {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DirectionalValuationSystem 2 K F D) (q : S.Dir → F → F) (u : Fin 4 → F) (η : F) : Prop :=
  (∀ k, S.projectedUnitValuation (u k) = n746359 S.projectedUnitValuation u) → ∀ (σ : Perm (Fin 4)) (d : S.Dir),
    S.projectedUnitValuation (auxiliaryExpression D (S.δ d) (q d) (u ∘ σ)) < S.projectedUnitValuation (η * u 0) ^ 2

theorem valuation_delta_one_le_two2 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : IsApproximateDerivation2 2 w δ) : w (δ 1) ≤ w 2 := by
  have := hA.mul 1 1
  simp only [mul_one, one_mul, map_one] at this
  have e : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
  rwa [e, Valuation.map_neg] at this

theorem delta_zero {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : IsApproximateDerivation2 2 w δ) : δ 0 = 0 := by
  have := hA.mul 0 0
  simp only [mul_zero, zero_mul, map_zero, sub_zero, le_zero_iff] at this
  exact (Valuation.zero_iff w).mp this

theorem valuation_delta_neg_one_le_two {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : IsApproximateDerivation2 2 w δ) : w (δ (-1)) ≤ w 2 := by
  have h := hA.add 1 (-1)
  simp only [add_neg_cancel, delta_zero hA, Valuation.map_neg, map_one, max_self,
    mul_one] at h
  have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  exact (Valuation.map_sub _ _ _).trans
    (max_le (by rwa [Valuation.map_neg]) (valuation_delta_one_le_two2 hA))

theorem half_symbol_eq_log_det_div_two {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    halfSymbol D δ g h = (δ g / g * logDeriv2 D h - δ h / h * logDeriv2 D g) / 2 := by
  unfold halfSymbol symbol logDeriv2
  field_simp

theorem log_deriv_neg3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) : logDeriv2 D (-g) = logDeriv2 D g := by
  unfold logDeriv2
  rw [map_neg, neg_div_neg_eq]

theorem log_deriv_div6 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) : logDeriv2 D (g / h) = logDeriv2 D g - logDeriv2 D h := by
  unfold logDeriv2
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem valuation_half_mul_le {F : Type} [Field F] {w : Valuation F Γ} (hPow20 : w 2 ≠ 0) {e x : F}
    (he : w e ≤ w 2) : w (e / 2 * x) ≤ w x := by
  rw [map_mul, map_div₀]
  exact mul_le_of_le_one_left zero_le ((div_le_one₀ (zero_lt_iff.mpr hPow20)).mpr he)

theorem delta_log_neg_error_le_two {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : IsApproximateDerivation2 2 w δ) {A : F} (hNonneg : A ≠ 0) : w (δ (-A) / (-A) - δ A / A) ≤ w 2 := by
  have h := hA.mul (-1) A
  simp only [neg_one_mul, Valuation.map_neg, map_one, one_mul] at h
  have e : δ (-A) / (-A) - δ A / A =
      -((δ (-A) - -1 * δ A - A * δ (-1)) + A * δ (-1)) / A := by
    field_simp
    ring
  have hA' : w A ≠ 0 := (Valuation.ne_zero_iff w).mpr hNonneg
  rw [e, map_div₀, Valuation.map_neg, div_le_iff₀ (zero_lt_iff.mpr hA')]
  refine (Valuation.map_add _ _ _).trans (max_le (by simpa [mul_comm] using h) ?_)
  rw [map_mul, mul_comm (w 2)]
  exact mul_le_mul_of_nonneg_left (valuation_delta_neg_one_le_two hA) zero_le

theorem delta_log_div_error_le_two {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : IsApproximateDerivation2 2 w δ) {A B : F} (hNonneg : A ≠ 0) (hB0 : B ≠ 0) :
    w (δ (B / A) / (B / A) - (δ B / B - δ A / A)) ≤ w 2 := by
  have h := hA.mul (B / A) A
  rw [div_mul_cancel₀ B hNonneg, map_div₀, div_mul_cancel₀ _ ((Valuation.ne_zero_iff w).mpr hNonneg)] at h
  have e : δ (B / A) / (B / A) - (δ B / B - δ A / A) =
      -(δ B - B / A * δ A - A * δ (B / A)) / B := by
    field_simp
    ring
  have hB' : w B ≠ 0 := (Valuation.ne_zero_iff w).mpr hB0
  rw [e, map_div₀, Valuation.map_neg, div_le_iff₀ (zero_lt_iff.mpr hB')]
  exact h

theorem delta_log_inv_error_le_two {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : IsApproximateDerivation2 2 w δ) {A : F} (hNonneg : A ≠ 0) : w (δ (1 / A) / (1 / A) + δ A / A) ≤ w 2 := by
  have h := hA.mul (1 / A) A
  rw [div_mul_cancel₀ 1 hNonneg, map_div₀, map_one,
    div_mul_cancel₀ _ ((Valuation.ne_zero_iff w).mpr hNonneg), mul_one] at h
  have e : δ (1 / A) / (1 / A) + δ A / A = δ 1 - (δ 1 - 1 / A * δ A - A * δ (1 / A)) := by
    field_simp
    ring
  rw [e]
  exact (Valuation.map_sub _ _ _).trans (max_le (valuation_delta_one_le_two2 hA) h)


theorem half_symbol_neg_error_le {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (hA : IsApproximateDerivation2 2 w δ) (hPow20 : w 2 ≠ 0)
    {A B : F} (hNonneg : A ≠ 0) (hB0 : B ≠ 0) :
    w (halfSymbol D δ (-A) (-B) - halfSymbol D δ A B) ≤ max (w (logDeriv2 D A)) (w (logDeriv2 D B)) := by
  have e : halfSymbol D δ (-A) (-B) - halfSymbol D δ A B =
      (δ (-A) / (-A) - δ A / A) / 2 * logDeriv2 D B - (δ (-B) / (-B) - δ B / B) / 2 * logDeriv2 D A := by
    rw [half_symbol_eq_log_det_div_two D δ (neg_ne_zero.mpr hNonneg) (neg_ne_zero.mpr hB0),
      half_symbol_eq_log_det_div_two D δ hNonneg hB0,
      log_deriv_neg3, log_deriv_neg3]
    ring
  rw [e]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · exact (valuation_half_mul_le hPow20 (delta_log_neg_error_le_two hA hNonneg)).trans (le_max_right _ _)
  · exact (valuation_half_mul_le hPow20 (delta_log_neg_error_le_two hA hB0)).trans (le_max_left _ _)

theorem half_symbol_swap {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g h : F) : halfSymbol D δ h g = -halfSymbol D δ g h := by
  unfold halfSymbol symbol
  rw [mul_comm h g]
  ring

theorem half_symbol_div_inv_error_le {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (hA : IsApproximateDerivation2 2 w δ) (hPow20 : w 2 ≠ 0)
    {A B : F} (hNonneg : A ≠ 0) (hB0 : B ≠ 0) :
    w (halfSymbol D δ (B / A) (1 / A) - halfSymbol D δ A B) ≤ max (w (logDeriv2 D A)) (w (logDeriv2 D B)) := by
  have hBA : B / A ≠ 0 := div_ne_zero hB0 hNonneg
  have hOneAdd : 1 / A ≠ 0 := one_div_ne_zero hNonneg
  have e : halfSymbol D δ (B / A) (1 / A) - halfSymbol D δ A B =
      -((δ (B / A) / (B / A) - (δ B / B - δ A / A)) / 2 * logDeriv2 D A)
        - (δ (1 / A) / (1 / A) + δ A / A) / 2 * logDeriv2 D B
        + (δ (1 / A) / (1 / A) + δ A / A) / 2 * logDeriv2 D A := by
    rw [half_symbol_eq_log_det_div_two D δ hBA hOneAdd, half_symbol_eq_log_det_div_two D δ hNonneg hB0,
      log_deriv_div6 D hB0 hNonneg, log_deriv_div6 D one_ne_zero hNonneg]
    have : logDeriv2 D 1 = 0 := by simp [logDeriv2]
    rw [this]
    ring
  rw [e]
  have t1 := valuation_half_mul_le (x := logDeriv2 D A) hPow20 (delta_log_div_error_le_two hA hNonneg hB0)
  have t2 := valuation_half_mul_le (x := logDeriv2 D B) hPow20 (delta_log_inv_error_le_two hA hNonneg)
  have hEstimate13 := valuation_half_mul_le (x := logDeriv2 D A) hPow20 (delta_log_inv_error_le_two hA hNonneg)
  refine (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_sub _ _ _).trans
    (max_le ?_ ?_)) ?_)
  · rw [Valuation.map_neg]
    exact t1.trans (le_max_left _ _)
  · exact t2.trans (le_max_right _ _)
  · exact hEstimate13.trans (le_max_left _ _)

theorem half_symbol_cycle_error_le {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (hA : IsApproximateDerivation2 2 w δ) (hPow20 : w 2 ≠ 0)
    {a b c : F} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    w (halfSymbol D δ (b / a) (c / a) - halfSymbol D δ (a / c) (b / c)) ≤
      max (w (logDeriv2 D (a / c))) (w (logDeriv2 D (b / c))) := by
  have h := half_symbol_div_inv_error_le D hA hPow20 (div_ne_zero ha hc) (div_ne_zero hb hc)
  have e1 : b / c / (a / c) = b / a := by field_simp
  have e2 : 1 / (a / c) = c / a := by field_simp
  rwa [e1, e2] at h

theorem triple_form_neg_eq_half_symbol_sq {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ q : F → F} (hA : IsApproximateDerivation2 2 w δ)
    (hF : QuadraticCorrectionBounds w δ q) (hPow20 : w 2 ≠ 0) {A B : F} (hNonneg : A ≠ 0) (hB0 : B ≠ 0)
    (hRatio01Estimate : w (logDeriv2 D A) < w (halfSymbol D δ A B)) (hOrdZero : w (logDeriv2 D B) < w (halfSymbol D δ A B)) :
    w (quadraticSymbol D δ q (-A) (-B)) = w (halfSymbol D δ A B) ^ 2 := by
  have hj : w (halfSymbol D δ (-A) (-B)) = w (halfSymbol D δ A B) := by
    have h := half_symbol_neg_error_le D hA hPow20 hNonneg hB0
    have hlt : w (halfSymbol D δ (-A) (-B) - halfSymbol D δ A B) < w (halfSymbol D δ A B) := h.trans_lt (max_lt hRatio01Estimate hOrdZero)
    have : halfSymbol D δ (-A) (-B) = halfSymbol D δ A B + (halfSymbol D δ (-A) (-B) - halfSymbol D δ A B) := by ring
    rw [this, Valuation.map_add_eq_of_lt_left _ hlt]
  have hq : ∀ g : F, g ≠ 0 → w (q g / g ^ 2) ≤ 1 := by
    intro g hg
    rw [map_div₀, map_pow]
    exact (div_le_one₀ (zero_lt_iff.mpr (pow_ne_zero 2 ((Valuation.ne_zero_iff w).mpr hg)))).mpr
      (hF.bound g)
  have hSum8 : ∀ x : F, w x < w (halfSymbol D δ A B) → w x ^ 2 < w (halfSymbol D δ A B) ^ 2 := fun x hx =>
    pow_lt_pow_left₀ hx zero_le two_ne_zero
  unfold quadraticSymbol
  rw [log_deriv_neg3, log_deriv_neg3, add_assoc, add_assoc,
    Valuation.map_add_eq_of_lt_left, map_pow, hj]
  rw [map_pow, hj]
  refine Valuation.map_add_lt _ ?_ (Valuation.map_add_lt _ ?_ ?_)
  · rw [map_mul, map_pow]
    exact (mul_le_of_le_one_left zero_le (hq _ (neg_ne_zero.mpr hNonneg))).trans_lt (hSum8 _ hOrdZero)
  · rw [map_mul, map_pow]
    exact (mul_le_of_le_one_left zero_le (hq _ (neg_ne_zero.mpr hB0))).trans_lt (hSum8 _ hRatio01Estimate)
  · rw [map_mul, sq]
    exact mul_lt_mul'' hRatio01Estimate hOrdZero zero_le zero_le

theorem valuation_half_symbol_swap {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (g h : F) : w (halfSymbol D δ h g) = w (halfSymbol D δ g h) := by
  rw [half_symbol_swap, Valuation.map_neg]

theorem half_symbol_cycle_of_dominance {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (hA : IsApproximateDerivation2 2 w δ) (hPow20 : w 2 ≠ 0)
    {a b c : F} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hOrderEq8 : w (logDeriv2 D (a / c)) < w (halfSymbol D δ (a / c) (b / c)))
    (hLogDeriv : w (logDeriv2 D (b / c)) < w (halfSymbol D δ (a / c) (b / c))) :
    w (halfSymbol D δ (b / a) (c / a)) = w (halfSymbol D δ (a / c) (b / c)) := by
  have hlt := (half_symbol_cycle_error_le D hA hPow20 ha hb hc).trans_lt (max_lt hOrderEq8 hLogDeriv)
  have : halfSymbol D δ (b / a) (c / a) =
      halfSymbol D δ (a / c) (b / c) + (halfSymbol D δ (b / a) (c / a) - halfSymbol D δ (a / c) (b / c)) := by ring
  rw [this, Valuation.map_add_eq_of_lt_left _ hlt]

theorem half_symbol_perm_of_dominance {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (hA : IsApproximateDerivation2 2 w δ) (hPow20 : w 2 ≠ 0)
    {u : Fin 4 → F} (hNonzero : ∀ i, u i ≠ 0) {x y z : Fin 4} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hom : ∀ i j, i ≠ j → w (logDeriv2 D (u i / u j)) < w (halfSymbol D δ (u x / u z) (u y / u z)))
    {x' y' z' : Fin 4} (hx' : x' = x ∨ x' = y ∨ x' = z) (hy' : y' = x ∨ y' = y ∨ y' = z)
    (hz' : z' = x ∨ z' = y ∨ z' = z) (h1 : x' ≠ y') (h2 : x' ≠ z') (h3 : y' ≠ z') :
    w (halfSymbol D δ (u x' / u z') (u y' / u z')) = w (halfSymbol D δ (u x / u z) (u y / u z)) := by
  have c1 : w (halfSymbol D δ (u y / u x) (u z / u x)) = w (halfSymbol D δ (u x / u z) (u y / u z)) :=
    half_symbol_cycle_of_dominance D hA hPow20 (hNonzero x) (hNonzero y) (hNonzero z) (hom x z hxz) (hom y z hyz)
  have c2 : w (halfSymbol D δ (u z / u y) (u x / u y)) = w (halfSymbol D δ (u x / u z) (u y / u z)) :=
    (half_symbol_cycle_of_dominance D hA hPow20 (hNonzero y) (hNonzero z) (hNonzero x) (by rw [c1]; exact hom y x hxy.symm)
      (by rw [c1]; exact hom z x hxz.symm)).trans c1
  have s0 : w (halfSymbol D δ (u y / u z) (u x / u z)) = w (halfSymbol D δ (u x / u z) (u y / u z)) :=
    valuation_half_symbol_swap D w δ _ _
  have s1 : w (halfSymbol D δ (u x / u y) (u z / u y)) = w (halfSymbol D δ (u x / u z) (u y / u z)) :=
    (valuation_half_symbol_swap D w δ _ _).trans c2
  have s2 : w (halfSymbol D δ (u z / u x) (u y / u x)) = w (halfSymbol D δ (u x / u z) (u y / u z)) :=
    (valuation_half_symbol_swap D w δ _ _).trans c1
  rcases hx' with rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl <;>
    rcases hz' with rfl | rfl | rfl <;>
    first | rfl | exact s0 | exact c1 | exact c2 | exact s1 | exact s2 | contradiction

theorem log_deriv_lt_of_pair_max_lt {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hNonzero : ∀ i, u i ≠ 0) (G : F)
    (h : f670928 D w u < w ((∏ i, u i) * G ^ 7) / n746359 w u ^ 4) :
    ∀ i j, i ≠ j → w (logDeriv2 D (u i / u j)) < w G := by
  intro i j hij
  by_contra hle
  rw [not_lt] at hle
  have hn : 0 < n746359 w u := lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hNonzero i)))
    (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i))
  have hpp : pp D w u i j ≤ f670928 D w u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  have hP : w (∏ i, u i) ≤ w (u i) * w (u j) * n746359 w u ^ 2 := by
    rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
      ← mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    have := Finset.prod_le_pow_card ((Finset.univ.erase i).erase j) (fun i => w (u i)) (n746359 w u)
      (fun x _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ x))
    rwa [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at this
  have h1 : w ((∏ i, u i) * G ^ 7) / n746359 w u ^ 4 ≤
      w (u i) * w (u j) * n746359 w u ^ 2 * w (logDeriv2 D (u i / u j)) ^ 7 / n746359 w u ^ 4 := by
    rw [map_mul, map_pow, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (mul_le_mul' hP (pow_le_pow_left₀ zero_le hle 7)) zero_le
  have h2 : w (u i) * w (u j) * n746359 w u ^ 2 * w (logDeriv2 D (u i / u j)) ^ 7 / n746359 w u ^ 4 =
      pp D w u i j := by
    have := hn.ne'
    unfold pp
    rw [map_mul, map_mul, map_pow]
    field_simp
  exact absurd (hpp.trans_lt (h.trans_le (h1.trans h2.le))) (lt_irrefl _)

theorem coord_max_comp_bijective {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    {f : Fin 4 → Fin 4} (hf : Function.Bijective f) : n746359 w (u ∘ f) = n746359 w u := by
  unfold n746359
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (f i))
  · refine Finset.sup_le fun i _ => ?_
    obtain ⟨i', rfl⟩ := hf.2 i
    exact Finset.le_sup (f := fun i => w ((u ∘ f) i)) (Finset.mem_univ i')

theorem matched_basic_comp_bijective {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : NondegenerateSolution D u) {f : Fin 4 → Fin 4}
    (hf : Function.Bijective f) : NondegenerateSolution D (u ∘ f) where
  eq := by
    rw [← hu.eq]
    exact hf.sum_comp u
  ne := fun i => hu.ne (f i)
  off := fun i j hij => hu.off (f i) (f j) (hf.1.ne hij)
  exists_nondegenerate_index := by
    obtain ⟨i, j, h⟩ := hu.exists_nondegenerate_index
    obtain ⟨i', rfl⟩ := hf.2 i
    obtain ⟨j', rfl⟩ := hf.2 j
    exact ⟨i', j', h⟩

theorem pp_comp_bijective {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) {f : Fin 4 → Fin 4}
    (hf : Function.Bijective f) (a b : Fin 4) : pp D w (u ∘ f) a b = pp D w u (f a) (f b) := by
  unfold pp
  rw [coord_max_comp_bijective w u hf]
  rfl

theorem pp_symm_of_nonzero {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (hNonzero : ∀ i, u i ≠ 0)
    (a b : Fin 4) : pp D w u a b = pp D w u b a := by
  unfold pp
  have e : logDeriv2 D (u b / u a) = -logDeriv2 D (u a / u b) := by
    rw [log_deriv_div6 D (hNonzero b) (hNonzero a), log_deriv_div6 D (hNonzero a) (hNonzero b)]
    ring
  rw [e, Odd.neg_pow (by decide), mul_neg, Valuation.map_neg, mul_comm (u b)]

theorem pair_max_comp_bijective {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) {f : Fin 4 → Fin 4}
    (hf : Function.Bijective f) : f670928 D w (u ∘ f) = f670928 D w u := by
  unfold f670928
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [pp_comp_bijective D w u hf]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (f c.1, f c.2))
  · refine Finset.sup_le fun c _ => ?_
    obtain ⟨a, ha⟩ := hf.2 c.1
    obtain ⟨b, hb⟩ := hf.2 c.2
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ f) c.1 c.2)
      (Finset.mem_univ (a, b))
    refine le_trans (le_of_eq ?_) this
    show pp D w u c.1 c.2 = pp D w (u ∘ f) a b
    rw [pp_comp_bijective D w u hf, ha, hb]

theorem pairing_max_comp_bijective {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) {f : Fin 4 → Fin 4}
    (hf : Function.Bijective f) :
    o153732 D w (u ∘ f) = max (pp D w u (f 0) (f 1)) (pp D w u (f 2) (f 3)) := by
  unfold o153732
  rw [pp_comp_bijective D w u hf, pp_comp_bijective D w u hf]

theorem fin_four_pairing_cases : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    (((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) ∧ ((c = 2 ∧ d = 3) ∨ (c = 3 ∧ d = 2))) ∨
    (((a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2)) ∧ ((c = 0 ∧ d = 1) ∨ (c = 1 ∧ d = 0))) ∨
    (((a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0)) ∧ ((c = 1 ∧ d = 3) ∨ (c = 3 ∧ d = 1))) ∨
    (((a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1)) ∧ ((c = 0 ∧ d = 2) ∨ (c = 2 ∧ d = 0))) ∨
    (((a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0)) ∧ ((c = 1 ∧ d = 2) ∨ (c = 2 ∧ d = 1))) ∨
    (((a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)) ∧ ((c = 0 ∧ d = 3) ∨ (c = 3 ∧ d = 0))) := by
  intro a b c d
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp

theorem not_lt_of_no_submaximal_pairing {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (hNonzero : ∀ i, u i ≠ 0)
    (hDataZ : ¬ HasSubmaximalPairing D w u) (π : Perm (Fin 4)) : ¬ o153732 D w (u ∘ π) < f670928 D w u := by
  intro hlt
  have inj := π.injective
  have hj := fin_four_pairing_cases (π 0) (π 1) (π 2) (π 3)
    (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
    (inj.ne (by decide)) (inj.ne (by decide))
  rw [pairing_max_comp_bijective D w u π.bijective] at hlt
  have normalize_permutation_endpoints : ∀ a b x y : Fin 4, ((a = x ∧ b = y) ∨ (a = y ∧ b = x)) →
      pp D w u a b = pp D w u x y := by
    rintro a b x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact pp_symm_of_nonzero D w hNonzero _ _
  have t0 : o153732 D w (permutePairing 0 u) = max (pp D w u 0 1) (pp D w u 2 3) := by
    rw [show permutePairing 0 u = u ∘ swap (1 : Fin 4) 1 from rfl,
      pairing_max_comp_bijective D w u (swap (1 : Fin 4) 1).bijective]
    simp
  have t1 : o153732 D w (permutePairing 1 u) = max (pp D w u 0 2) (pp D w u 1 3) := by
    rw [show permutePairing 1 u = u ∘ swap (1 : Fin 4) 2 from rfl,
      pairing_max_comp_bijective D w u (swap (1 : Fin 4) 2).bijective]
    simp [Equiv.swap_apply_of_ne_of_ne]
  have t2 : o153732 D w (permutePairing 2 u) = max (pp D w u 0 3) (pp D w u 1 2) := by
    rw [show permutePairing 2 u = u ∘ swap (1 : Fin 4) 3 from rfl,
      pairing_max_comp_bijective D w u (swap (1 : Fin 4) 3).bijective]
    simp [Equiv.swap_apply_of_ne_of_ne, pp_symm_of_nonzero D w hNonzero 2 1]
  apply hDataZ
  rcases hj with ⟨hab, hcd⟩ | ⟨hab, hcd⟩ | ⟨hab, hcd⟩ | ⟨hab, hcd⟩ | ⟨hab, hcd⟩ | ⟨hab, hcd⟩ <;>
    rw [normalize_permutation_endpoints _ _ _ _ hab, normalize_permutation_endpoints _ _ _ _ hcd] at hlt
  · exact ⟨0, by rw [t0]; exact hlt⟩
  · exact ⟨0, by rw [t0, max_comm]; exact hlt⟩
  · exact ⟨1, by rw [t1]; exact hlt⟩
  · exact ⟨1, by rw [t1, max_comm]; exact hlt⟩
  · exact ⟨2, by rw [t2]; exact hlt⟩
  · exact ⟨2, by rw [t2, max_comm]; exact hlt⟩

theorem exists_other_maximal_coord {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : NondegenerateSolution D u) (w : Valuation F Γ) (l : Fin 4)
    (hl : w (u l) = n746359 w u) : ∃ m, m ≠ l ∧ w (u m) = n746359 w u := by
  by_contra h
  push Not at h
  have hlt : ∀ m ∈ Finset.univ.erase l, w (u m) < n746359 w u := by
    intro m hm
    exact lt_of_le_of_ne (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ m))
      (h m (Finset.ne_of_mem_erase hm))
  have e : u l = -∑ i ∈ Finset.univ.erase l, u i := by
    rw [eq_neg_iff_add_eq_zero, Finset.add_sum_erase _ _ (Finset.mem_univ l)]
    exact hu.eq
  have h0 : n746359 w u ≠ 0 := by
    rw [← hl]
    exact (Valuation.ne_zero_iff w).mpr (hu.ne l)
  have := Valuation.map_sum_lt w h0 hlt
  rw [← Valuation.map_neg, ← e, hl] at this
  exact lt_irrefl _ this

theorem exists_index_outside_three2 : ∀ k l m : Fin 4, ∃ x, x ≠ k ∧ x ≠ l ∧ x ≠ m := by
  decide

theorem perm_tail_cases (σ : Perm (Fin 4)) (y : Fin 4) (hy : y ≠ σ 0) :
    y = σ 1 ∨ y = σ 2 ∨ y = σ 3 := by
  obtain ⟨i, rfl⟩ := σ.surjective y
  fin_cases i <;> simp_all

theorem injective_of_four_distinct {l k x m : Fin 4} (h1 : l ≠ k) (h2 : l ≠ x) (h3 : l ≠ m) (h4 : k ≠ x)
    (h5 : k ≠ m) (h6 : x ≠ m) : Function.Injective ![l, k, x, m] := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all

theorem swapped_half_symbol_bound (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : NondegenerateSolution D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hA : IsApproximateDerivation2 2 w δ) (hF : QuadraticCorrectionBounds w δ q) (hw : ∀ g, secondaryOrder (w g) = 0)
    (hSetAux : ActiveKeysBounded D w δ q u) (hDataZ : ¬ HasSubmaximalPairing D w u) (hO : ¬ AllPairSumsBelowMax w u) :
    ∀ k, normalizedRankWeight D w δ (u ∘ swap 0 k) ≤ f670928 D w u := by
  obtain ⟨⟨-, -, hScaleBound13, -⟩, -⟩ := hL
  have hNonzero := hu.ne
  have hPow20 : w 2 ≠ 0 := by
    have h : algebraMap K F 2 ≠ 0 := (map_ne_zero (algebraMap K F)).mpr two_ne_zero
    exact (Valuation.ne_zero_iff w).mpr (by rw [← map_ofNat (algebraMap K F) 2]; exact h)
  let J : Fin 4 → F := fun k => halfSymbol D δ ((u ∘ swap 0 k) 1 / (u ∘ swap 0 k) 3)
    ((u ∘ swap 0 k) 2 / (u ∘ swap 0 k) 3)
  have hjk : ∀ k, normalizedRankWeight D w δ (u ∘ swap 0 k) = w ((∏ i, u i) * J k ^ 7) / n746359 w u ^ 4 := by
    intro k
    have hp : ∏ i, (u ∘ swap 0 k) i = ∏ i, u i := Equiv.prod_comp (swap 0 k) u
    unfold normalizedRankWeight
    rw [coord_max_comp_bijective w u (swap 0 k).bijective, hp]
  have hnNonneg : n746359 w u ≠ 0 := by
    refine ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hNonzero 0))) ?_)
    exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)
  by_contra hcon
  push Not at hcon
  obtain ⟨hK6, hkReal⟩ := hcon
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ
    (fun k => normalizedRankWeight D w δ (u ∘ swap 0 k)) Finset.univ_nonempty
  have hPowLe : f670928 D w u < normalizedRankWeight D w δ (u ∘ swap 0 k) := hkReal.trans_le (hk hK6 (Finset.mem_univ _))
  have hom := log_deriv_lt_of_pair_max_lt D w u hNonzero (J k) (by rw [← hjk]; exact hPowLe)
  by_cases hDistBound : w (u k) = n746359 w u
  · have hSigma : (swap (0 : Fin 4) k) 0 = k := swap_apply_left 0 k
    have h0 : w ((u ∘ swap 0 k) 0) = n746359 w u := by simpa [hSigma] using hDistBound
    have hIs : IsAdmissibleAuxiliaryValue D w δ q (u ∘ swap 0 k) (auxiliaryExpression D δ q (u ∘ swap 0 k) / (u ∘ swap 0 k) 0) := by
      refine Or.inr ⟨fun i hN => ?_, Or.inl ⟨?_, rfl⟩⟩
      · have := hN.1
        rw [show permutePairing i (u ∘ swap 0 k) = u ∘ ((swap (1 : Fin 4) i.succ).trans (swap 0 k)) from rfl,
          pair_max_comp_bijective D w u ((swap (1 : Fin 4) i.succ).trans (swap 0 k)).bijective] at this
        exact not_lt_of_no_submaximal_pairing D w hNonzero hDataZ _ this
      · rw [coord_max_comp_bijective w u (swap 0 k).bijective]
        exact h0
    have hLow4 := hSetAux (swap 0 k) _ hIs
    have hRadius : pairingGrowth D w δ u = normalizedRankWeight D w δ (u ∘ swap 0 k) ^ 14 := by
      rw [pairingGrowth, dif_neg hDataZ]
      congr 1
      apply le_antisymm
      · exact max_le hPowLe.le (Finset.sup_le fun l _ => hk l (Finset.mem_univ l))
      · exact le_max_of_le_right
          (Finset.le_sup (f := fun l => normalizedRankWeight D w δ (u ∘ swap 0 l)) (Finset.mem_univ k))
    have hEvalEq6 : w (auxiliaryExpression D δ q (u ∘ swap 0 k)) = w (J k) ^ 2 := by
      unfold auxiliaryExpression
      rw [neg_div, neg_div]
      exact triple_form_neg_eq_half_symbol_sq D hA hF hPow20 (div_ne_zero (hNonzero _) (hNonzero _))
        (div_ne_zero (hNonzero _) (hNonzero _)) (hom _ _ ((swap 0 k).injective.ne (by decide)))
        (hom _ _ ((swap 0 k).injective.ne (by decide)))
    have hUnit : nu2 w (u ∘ swap 0 k) (auxiliaryExpression D δ q (u ∘ swap 0 k) / (u ∘ swap 0 k) 0) =
        normalizedRankWeight D w δ (u ∘ swap 0 k) ^ 14 := by
      have hp : ∏ i, (u ∘ swap 0 k) i = ∏ i, u i := Equiv.prod_comp (swap 0 k) u
      rw [hjk k]
      unfold nu2
      rw [hp]
      simp only [map_div₀, map_mul, map_pow]
      rw [hEvalEq6, h0]
      field_simp
    rw [hRadius, hUnit] at hLow4
    exact lt_irrefl _ hLow4
  · obtain ⟨l, -, hl⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => w (u i))
    have hl' : w (u l) = n746359 w u := hl.symm
    obtain ⟨m, hml, hm⟩ := exists_other_maximal_coord hu w l hl'
    have hlk : l ≠ k := fun h => hDistBound (h ▸ hl')
    have hAuxBound6 : m ≠ k := fun h => hDistBound (h ▸ hm)
    obtain ⟨x, hxk, hxl, hxm⟩ := exists_index_outside_three2 k l m
    have hfi := injective_of_four_distinct hlk hxl.symm hml.symm hxk.symm hAuxBound6.symm hxm
    have hf : Function.Bijective ![l, k, x, m] := Finite.injective_iff_bijective.mp hfi
    have cover : ∀ y, y ≠ l → y = k ∨ y = x ∨ y = m := by
      intro y hy
      obtain ⟨i, rfl⟩ := hf.2 y
      fin_cases i <;> simp_all
    have hK : w (u k * halfSymbol D δ (u k / u m) (u x / u m) + u l * halfSymbol D δ (u l / u m) (u x / u m)) ≤
        w (u m * logDeriv2 D (u x / u m)) :=
      (hScaleBound13 K F D (u ∘ ![l, k, x, m]) (matched_basic_comp_bijective hu hf) w δ q h2 hA hF
        (by rw [coord_max_comp_bijective w u hf]; exact hm)).1
    have hV : w (halfSymbol D δ (u l / u m) (u x / u m)) = w (J k) :=
      half_symbol_perm_of_dominance D hA hPow20 hNonzero (x := (swap 0 k) 1) (y := (swap 0 k) 2) (z := (swap 0 k) 3)
        ((swap 0 k).injective.ne (by decide)) ((swap 0 k).injective.ne (by decide))
        ((swap 0 k).injective.ne (by decide)) hom
        (perm_tail_cases (swap 0 k) l (by rw [swap_apply_left]; exact hlk))
        (perm_tail_cases (swap 0 k) x (by rw [swap_apply_left]; exact hxk))
        (perm_tail_cases (swap 0 k) m (by rw [swap_apply_left]; exact hAuxBound6))
        hxl.symm hml.symm hxm
    have hV0 : 0 < w (J k) := lt_of_le_of_lt zero_le (hom l m hml.symm)
    have hlt : w (u m * logDeriv2 D (u x / u m)) < w (u l * halfSymbol D δ (u l / u m) (u x / u m)) := by
      rw [map_mul, map_mul, hm, hl', hV]
      exact mul_lt_mul_of_pos_left (hom x m hxm) (zero_lt_iff.mpr hnNonneg)
    have heq : w (u k * halfSymbol D δ (u k / u m) (u x / u m)) =
        w (u l * halfSymbol D δ (u l / u m) (u x / u m)) := by
      have h1 := hK.trans_lt hlt
      have e : u k * halfSymbol D δ (u k / u m) (u x / u m) = -(u l * halfSymbol D δ (u l / u m) (u x / u m)) +
          (u k * halfSymbol D δ (u k / u m) (u x / u m) + u l * halfSymbol D δ (u l / u m) (u x / u m)) := by ring
      rw [e, Valuation.map_add_eq_of_lt_left _ (by rwa [Valuation.map_neg]), Valuation.map_neg]
    have hWV : w (J k) < w (halfSymbol D δ (u k / u m) (u x / u m)) := by
      by_contra hle
      rw [not_lt] at hle
      have hk' : w (u k) < n746359 w u :=
        lt_of_le_of_ne (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ k)) hDistBound
      rw [map_mul, map_mul, hl', hV] at heq
      have := (mul_le_mul_of_nonneg_left hle zero_le).trans_lt (mul_lt_mul_of_pos_right hk' hV0)
      rw [heq] at this
      exact lt_irrefl _ this
    have hom' : ∀ i j, i ≠ j → w (logDeriv2 D (u i / u j)) <
        w (halfSymbol D δ (u k / u m) (u x / u m)) := fun i j h => (hom i j h).trans hWV
    have hLowerBound : ∀ i : Fin 4, i ≠ 0 → (swap 0 l) i ≠ l := fun i hi => by
      rw [← swap_apply_left (0 : Fin 4) l]
      exact (swap 0 l).injective.ne hi
    have hJLog : w (J l) = w (halfSymbol D δ (u k / u m) (u x / u m)) :=
      half_symbol_perm_of_dominance D hA hPow20 hNonzero hxk.symm hAuxBound6.symm hxm hom'
        (cover _ (hLowerBound _ (by decide)))
        (cover _ (hLowerBound _ (by decide)))
        (cover _ (hLowerBound _ (by decide)))
        ((swap 0 l).injective.ne (by decide)) ((swap 0 l).injective.ne (by decide))
        ((swap 0 l).injective.ne (by decide))
    have hP : 0 < w (∏ i, u i) := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr
      (Finset.prod_ne_zero_iff.mpr fun i _ => hNonzero i))
    have hStrict : normalizedRankWeight D w δ (u ∘ swap 0 k) < normalizedRankWeight D w δ (u ∘ swap 0 l) := by
      rw [hjk, hjk, map_mul, map_mul, map_pow, map_pow, hJLog, div_eq_mul_inv, div_eq_mul_inv]
      exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left
        (pow_lt_pow_left₀ hWV zero_le (by norm_num)) hP)
        (zero_lt_iff.mpr (inv_ne_zero (pow_ne_zero 4 hnNonneg)))
    exact absurd (hk l (Finset.mem_univ l)) (not_le.mpr hStrict)

theorem valuation_two_mul_lt {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {x : F}
    {g : Γ} (hx : w x ≤ g) (hg : g ≠ 0) : w (2 * x) < g := by
  rw [map_mul]
  calc w 2 * w x ≤ w 2 * g := mul_le_mul_of_nonneg_left hx zero_le
    _ < g := mul_lt_of_lt_one_left (zero_lt_iff.mpr hg) h2

theorem lt_of_mul_lt_mul_left3 {a b c : Γ} (h : a * b < a * c) : b < c :=
  lt_of_mul_lt_mul_left h zero_le

theorem all_pair_sums_lt_of_three {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1)
    (V : Fin 4 → F) (N : Γ) (hN : N ≠ 0) (hV : ∀ i, w (V i) = N)
    (hs : V 0 + V 1 + V 2 + V 3 = 0) (hPair2 : w (V 0 + V 1) < N) (hNondeg9 : w (V 0 + V 2) < N)
    (h12 : w (V 1 + V 2) < N) : ∀ i j, w (V i + V j) < N := by
  have hii : ∀ i, w (V i + V i) < N := fun i => by
    rw [← two_mul]; exact valuation_two_mul_lt w h2 (hV i).le hN
  have hLt03 : w (V 0 + V 3) < N := by
    rw [show V 0 + V 3 = -(V 1 + V 2) by linear_combination hs, Valuation.map_neg]; exact h12
  have h13 : w (V 1 + V 3) < N := by
    rw [show V 1 + V 3 = -(V 0 + V 2) by linear_combination hs, Valuation.map_neg]; exact hNondeg9
  have h23 : w (V 2 + V 3) < N := by
    rw [show V 2 + V 3 = -(V 0 + V 1) by linear_combination hs, Valuation.map_neg]; exact hPair2
  have hAux2 : w (V 1 + V 0) < N := by rw [add_comm]; exact hPair2
  have hPow20 : w (V 2 + V 0) < N := by rw [add_comm]; exact hNondeg9
  have hThirtyLe : w (V 3 + V 0) < N := by rw [add_comm]; exact hLt03
  have h21 : w (V 2 + V 1) < N := by rw [add_comm]; exact h12
  have h31 : w (V 3 + V 1) < N := by rw [add_comm]; exact h13
  have h32 : w (V 3 + V 2) < N := by rw [add_comm]; exact h23
  intro i j
  fin_cases i <;> fin_cases j <;> first | exact hii _ | assumption

theorem exists_pair_difference_approx {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1)
    (V P : Fin 4 → F) (N ε : Γ) (hN : N ≠ 0) (hε : ε ≠ 0) (hV : ∀ i, w (V i) = N)
    (hs : V 0 + V 1 + V 2 + V 3 = 0) (hPowLe3 : P 3 = 0)
    (hR1 : V 0 * P 0 + V 1 * P 1 + V 2 * P 2 = 0)
    (hp0 : w (P 0) = ε) (hp : ∀ i, w (P i) ≤ ε) (hSqBound : w (P 1 - P 2 + P 0) < ε)
    (hOneLeZ : ε ≤ max (w (P 0 - P 1)) (w (P 2 - P 3)))
    (hZ2 : ε ≤ max (w (P 0 - P 2)) (w (P 1 - P 3)))
    (hO : ∃ i j, ¬ w (V i + V j) < N) :
    ∃ η, ∀ k l, k ≠ l → w (V k + V l) = N ∧
      w ((P k - P l) - η * (V k + V l)) < w (η * (V k + V l)) := by
  have hProdAux13 : N * ε ≠ 0 := mul_ne_zero hN hε
  have hε0 : 0 < ε := zero_lt_iff.mpr hε
  have hNBound : 0 < N := zero_lt_iff.mpr hN
  have hle : ∀ i j, w (V i + V j) ≤ N := fun i j =>
    Valuation.map_add_le w (hV i).le (hV j).le
  set e := P 1 - P 2 + P 0 with he
  have hX : w ((V 1 + V 2) * P 2 + (V 0 + V 1) * P 0) < N * ε := by
    rw [show (V 1 + V 2) * P 2 + (V 0 + V 1) * P 0 = 2 * (V 1 * P 0) - V 1 * e by
      rw [he]; linear_combination hR1]
    refine Valuation.map_sub_lt w (valuation_two_mul_lt w h2 ?_ hProdAux13) ?_
    · rw [map_mul, hV, hp0]
    · rw [map_mul, hV]; exact mul_lt_mul_of_pos_left hSqBound hNBound
  have hProdBound : ∀ a b : F, w a < N → w b ≤ ε → w (a * b) < N * ε := fun a b ha hb => by
    rw [map_mul]
    calc w a * w b ≤ w a * ε := mul_le_mul_of_nonneg_left hb zero_le
      _ < N * ε := mul_lt_mul_of_pos_right ha hε0
  have hDistBound : ∀ a b : F, w a = N → w (a * b) < N * ε → w b < ε := fun a b ha h => by
    rw [map_mul, ha] at h; exact lt_of_mul_lt_mul_left3 h
  have h12 : w (V 1 + V 2) = N := by
    refine le_antisymm (hle 1 2) (not_lt.mp fun h12 => ?_)
    have hPair2 : w (V 0 + V 1) < N := by
      have : w ((V 0 + V 1) * P 0) < N * ε := by
        rw [show (V 0 + V 1) * P 0 =
          ((V 1 + V 2) * P 2 + (V 0 + V 1) * P 0) - (V 1 + V 2) * P 2 by ring]
        exact Valuation.map_sub_lt w hX (hProdBound _ _ h12 (hp 2))
      rw [map_mul, hp0] at this
      exact lt_of_mul_lt_mul_right this hε0.le
    have hNondeg9 : w (V 0 + V 2) < N := by
      rw [show V 0 + V 2 = (V 0 + V 1) - (V 1 + V 2) + 2 * V 2 by ring]
      exact Valuation.map_add_lt w (Valuation.map_sub_lt w hPair2 h12)
        (valuation_two_mul_lt w h2 (hV 2).le hN)
    obtain ⟨i, j, hij⟩ := hO
    exact hij (all_pair_sums_lt_of_three w h2 V N hN hV hs hPair2 hNondeg9 h12 i j)
  have hNondeg9 : w (V 0 + V 2) = N := by
    refine le_antisymm (hle 0 2) (not_lt.mp fun hNondeg9 => ?_)
    have hSqrtLe4 : w (P 2 + P 0) < ε := by
      refine hDistBound (V 1 + V 2) _ h12 ?_
      rw [show (V 1 + V 2) * (P 2 + P 0) = ((V 1 + V 2) * P 2 + (V 0 + V 1) * P 0)
        - (V 0 + V 2) * P 0 + 2 * (V 2 * P 0) by ring]
      refine Valuation.map_add_lt w (Valuation.map_sub_lt w hX (hProdBound _ _ hNondeg9 (hp 0))) ?_
      exact valuation_two_mul_lt w h2 (by rw [map_mul, hV, hp0]) hProdAux13
    have ha : w (P 0 - P 2) < ε := by
      rw [show P 0 - P 2 = (P 2 + P 0) - 2 * P 2 by ring]
      exact Valuation.map_sub_lt w hSqrtLe4 (valuation_two_mul_lt w h2 (hp 2) hε)
    have hb : w (P 1 - P 3) < ε := by
      rw [hPowLe3, sub_zero, show P 1 = e + (P 2 + P 0) - 2 * P 0 by rw [he]; ring]
      exact Valuation.map_sub_lt w (Valuation.map_add_lt w hSqBound hSqrtLe4)
        (valuation_two_mul_lt w h2 (hp 0) hε)
    exact absurd hZ2 (not_le.mpr (max_lt ha hb))
  have hPair2 : w (V 0 + V 1) = N := by
    refine le_antisymm (hle 0 1) (not_lt.mp fun hPair2 => ?_)
    have hb : w (P 2) < ε := by
      refine hDistBound (V 1 + V 2) _ h12 ?_
      rw [show (V 1 + V 2) * P 2 =
        ((V 1 + V 2) * P 2 + (V 0 + V 1) * P 0) - (V 0 + V 1) * P 0 by ring]
      exact Valuation.map_sub_lt w hX (hProdBound _ _ hPair2 (hp 0))
    have ha : w (P 0 - P 1) < ε := by
      rw [show P 0 - P 1 = 2 * P 0 - e - P 2 by rw [he]; ring]
      exact Valuation.map_sub_lt w
        (Valuation.map_sub_lt w (valuation_two_mul_lt w h2 (hp 0) hε) hSqBound) hb
    exact absurd hOneLeZ (not_le.mpr (max_lt ha (by rw [hPowLe3, sub_zero]; exact hb)))
  have hLt03 : w (V 0 + V 3) = N := by
    rw [show V 0 + V 3 = -(V 1 + V 2) by linear_combination hs, Valuation.map_neg, h12]
  have h13 : w (V 1 + V 3) = N := by
    rw [show V 1 + V 3 = -(V 0 + V 2) by linear_combination hs, Valuation.map_neg, hNondeg9]
  have h23 : w (V 2 + V 3) = N := by
    rw [show V 2 + V 3 = -(V 0 + V 1) by linear_combination hs, Valuation.map_neg, hPair2]
  have hVSumNe : V 0 + V 3 ≠ 0 := by
    intro h; rw [h, map_zero] at hLt03; exact hN hLt03.symm
  refine ⟨P 0 / (V 0 + V 3), ?_⟩
  set η := P 0 / (V 0 + V 3) with hEtaDef
  have hEta : P 0 = η * (V 0 + V 3) := by rw [hEtaDef, div_mul_cancel₀ _ hVSumNe]
  have hEtaEq7 : w η * N = ε := by rw [hEtaDef, map_div₀, hLt03, hp0, div_mul_cancel₀ _ hN]
  have hMapProperty : ∀ x : F, w x = N → w (2 * (η * x)) < ε := fun x hx =>
    valuation_two_mul_lt w h2 (by rw [map_mul, hx, hEtaEq7]) hε
  have hErrorDiffLt : w ((P 2 - η * (V 2 + V 3)) - (P 1 - η * (V 1 + V 3))) < ε := by
    rw [show (P 2 - η * (V 2 + V 3)) - (P 1 - η * (V 1 + V 3)) = -(2 * (η * V 2)) - e by
      rw [he]; linear_combination hEta + η * hs]
    exact Valuation.map_sub_lt w (by rw [Valuation.map_neg]; exact hMapProperty _ (hV 2)) hSqBound
  have hQ : w (V 0 * V 1 + V 0 * V 2 + V 1 * V 2) ≤ N * N := by
    refine Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_ <;>
      rw [map_mul, hV, hV]
  have hBasicBound : w (P 1 - η * (V 1 + V 3)) < ε := by
    refine hDistBound (V 1 + V 2) _ h12 ?_
    rw [show (V 1 + V 2) * (P 1 - η * (V 1 + V 3)) =
      2 * (η * (V 0 * V 1 + V 0 * V 2 + V 1 * V 2))
        - V 2 * ((P 2 - η * (V 2 + V 3)) - (P 1 - η * (V 1 + V 3))) by
      linear_combination hR1 - V 0 * hEta - η * (V 0 + V 1 + V 2) * hs]
    refine Valuation.map_sub_lt w (valuation_two_mul_lt w h2 ?_ hProdAux13) ?_
    · rw [map_mul]
      calc w η * w (V 0 * V 1 + V 0 * V 2 + V 1 * V 2) ≤ w η * (N * N) :=
            mul_le_mul_of_nonneg_left hQ zero_le
        _ = N * ε := by rw [← mul_assoc, hEtaEq7, mul_comm]
    · rw [map_mul, hV]; exact mul_lt_mul_of_pos_left hErrorDiffLt hNBound
  have hDistLe5 : w (P 2 - η * (V 2 + V 3)) < ε := by
    rw [show P 2 - η * (V 2 + V 3) = (P 1 - η * (V 1 + V 3)) +
      ((P 2 - η * (V 2 + V 3)) - (P 1 - η * (V 1 + V 3))) by ring]
    exact Valuation.map_add_lt w hBasicBound hErrorDiffLt
  have hd : ∀ k, w (P k - η * (V k + V 3)) < ε := by
    intro k
    fin_cases k
    · show w (P 0 - η * (V 0 + V 3)) < ε
      rw [← hEta, sub_self, map_zero]; exact hε0
    · exact hBasicBound
    · exact hDistLe5
    · show w (P 3 - η * (V 3 + V 3)) < ε
      rw [hPowLe3, zero_sub, Valuation.map_neg, ← two_mul, mul_left_comm]
      exact hMapProperty _ (hV 3)
  have hsum : ∀ k l, k ≠ l → w (V k + V l) = N := by
    have hAux2 : w (V 1 + V 0) = N := by rw [add_comm]; exact hPair2
    have hPow20 : w (V 2 + V 0) = N := by rw [add_comm]; exact hNondeg9
    have hThirtyLe : w (V 3 + V 0) = N := by rw [add_comm]; exact hLt03
    have h21 : w (V 2 + V 1) = N := by rw [add_comm]; exact h12
    have h31 : w (V 3 + V 1) = N := by rw [add_comm]; exact h13
    have h32 : w (V 3 + V 2) = N := by rw [add_comm]; exact h23
    intro k l hCeil
    fin_cases k <;> fin_cases l <;> first | exact absurd rfl hCeil | assumption
  intro k l hCeil
  refine ⟨hsum k l hCeil, ?_⟩
  rw [map_mul, hsum k l hCeil, hEtaEq7]
  rw [show (P k - P l) - η * (V k + V l) = (P k - η * (V k + V 3)) - (P l - η * (V l + V 3))
    - 2 * (η * V l) by ring]
  exact Valuation.map_sub_lt w (Valuation.map_sub_lt w (hd k) (hd l)) (hMapProperty _ (hV l))

theorem log_deriv_div_eq_sub2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    logDeriv2 D (g / h) = logDeriv2 D g - logDeriv2 D h := by
  simp only [logDeriv2, Derivation.leibniz_div, smul_eq_mul]
  field_simp

theorem coord_max_of_constant_valuation {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) (N : Γ)
    (hWitness : ∀ i, w (v i) = N) : n746359 w v = N := by
  simp only [n746359, hWitness]; exact Finset.sup_const Finset.univ_nonempty N

theorem pp_of_constant_valuation {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (N : Γ) (hN : N ≠ 0) (hWitness : ∀ i, w (v i) = N)
    (i j : Fin 4) : pp D w v i j = w (logDeriv2 D (v i / v j)) ^ 7 := by
  rw [pp, coord_max_of_constant_valuation w v N hWitness, map_mul, map_mul, hWitness, hWitness, Valuation.map_pow, sq,
    mul_div_cancel_left₀ _ (mul_ne_zero hN hN)]

theorem half_symbol_weight_of_constant_val {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (v : Fin 4 → F) (N : Γ) (hN : N ≠ 0)
    (hWitness : ∀ i, w (v i) = N) : normalizedRankWeight D w δ v = w (halfSymbol D δ (v 1 / v 3) (v 2 / v 3)) ^ 7 := by
  rw [normalizedRankWeight, coord_max_of_constant_valuation w v N hWitness, map_mul, map_prod, Valuation.map_pow]
  simp only [hWitness, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_div_cancel_left₀ _ (pow_ne_zero _ hN)

theorem pow_seven_le_max_pow_seven {ε a b : Γ} (h : ε ≤ max a b) : ε ^ 7 ≤ max (a ^ 7) (b ^ 7) := by
  rcases le_max_iff.mp h with h | h
  · exact le_max_of_le_left (pow_le_pow_left₀ zero_le h 7)
  · exact le_max_of_le_right (pow_le_pow_left₀ zero_le h 7)

theorem valuation_two_mul_sq_lt {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {M g : Γ}
    (hM : M ≤ g) (hg : g ≠ 0) : w 2 * M ^ 2 < g ^ 2 :=
  calc w 2 * M ^ 2 ≤ w 2 * g ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le hM 2) zero_le
    _ < g ^ 2 := mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero 2 hg)) h2

theorem pairing_lower_bound_of_three {ε : Γ} (W : Fin 4 → Fin 4 → Γ) (hAux2 : W 1 0 = W 0 1)
    (hPow20 : W 2 0 = W 0 2) (hThirtyLe : W 3 0 = W 0 3) (h21 : W 2 1 = W 1 2) (h31 : W 3 1 = W 1 3)
    (h32 : W 3 2 = W 2 3) (t0 : ε ≤ W 0 1 ∨ ε ≤ W 2 3) (t1 : ε ≤ W 0 2 ∨ ε ≤ W 1 3)
    (t2 : ε ≤ W 0 3 ∨ ε ≤ W 1 2) (a b c d : Fin 4) (hab : a ≠ b) (hac : a ≠ c) (hDep2 : a ≠ d)
    (hbc : b ≠ c) (hBounded3 : b ≠ d) (hcd : c ≠ d) : ε ≤ W a b ∨ ε ≤ W c d := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    (try simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue, ne_eq,
      not_true_eq_false, hAux2, hPow20, hThirtyLe, h21, h31, h32] at *) <;> tauto

theorem paired_log_deriv_sum_lt (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : NondegenerateSolution D u)
    (w : Valuation F Γ) (δ q : F → F) (h2 : w 2 < 1) (hA : IsApproximateDerivation2 2 w δ) (hF : QuadraticCorrectionBounds w δ q)
    (N ε : Γ) (hN : N ≠ 0) (hε : ε ≠ 0) (hDistBound : ∀ k, w (u k) = N)
    (hmax : ∀ i j, w (logDeriv2 D (u i / u j)) ≤ ε)
    (hJ3 : ∀ i j, i ≠ 3 → j ≠ 3 → w (halfSymbol D δ (u i / u 3) (u j / u 3)) ≤ ε)
    (hHeightBound3 : ∀ σ : Perm (Fin 4), w (auxiliaryExpression D δ q (u ∘ σ)) < ε ^ 2) (σ : Perm (Fin 4))
    (hSigmaCube : σ 3 = 3) (hσ2 : w (logDeriv2 D (u (σ 2) / u 3)) = ε) :
    w (logDeriv2 D (u (σ 0) / u (σ 1)) + logDeriv2 D (u (σ 2) / u 3)) < ε := by
  have hWitness : ∀ i, w ((u ∘ σ) i) = N := fun i => hDistBound _
  have hSolution : NondegenerateSolution D (u ∘ σ) := by
    refine ⟨(Equiv.sum_comp σ u).trans hu.eq, fun i => hu.ne _,
      fun i j hij => hu.off _ _ (σ.injective.ne hij), ?_⟩
    obtain ⟨i, j, h⟩ := hu.exists_nondegenerate_index
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩
  have hK := (hL.1.2.2.1 K F D (u ∘ σ) hSolution w δ q h2 hA hF
    (by rw [coord_max_of_constant_valuation w _ N hWitness]; exact hWitness 3)).2
  have hNonzero : ∀ x : Fin 4, x ≠ 3 → σ x ≠ 3 := fun x hx h =>
    hx (σ.injective (h.trans hSigmaCube.symm))
  have hs1 : size D w δ ((u ∘ σ) 1 / (u ∘ σ) 3) ((u ∘ σ) 2 / (u ∘ σ) 3) ≤ ε := by
    simp only [size, Function.comp_apply, hSigmaCube]
    exact max_le (hJ3 _ _ (hNonzero 1 (by decide)) (hNonzero 2 (by decide)))
      (max_le (hmax _ _) (hmax _ _))
  have hs0 : size D w δ ((u ∘ σ) 0 / (u ∘ σ) 3) ((u ∘ σ) 2 / (u ∘ σ) 3) ≤ ε := by
    simp only [size, Function.comp_apply, hSigmaCube]
    exact max_le (hJ3 _ _ (hNonzero 0 (by decide)) (hNonzero 2 (by decide)))
      (max_le (hmax _ _) (hmax _ _))
  have hK2 := lt_of_le_of_lt hK (valuation_two_mul_sq_lt w h2 (max_le (max_le
    (by rw [hWitness]; exact mul_le_mul_of_nonneg_left hs1 zero_le)
    (by rw [hWitness]; exact mul_le_mul_of_nonneg_left hs0 zero_le))
    (by rw [map_mul, hWitness]; exact mul_le_mul_of_nonneg_left (hmax _ _) zero_le))
    (mul_ne_zero hN hε))
  have hA' : w (auxiliaryExpression D δ q (u ∘ σ)) < ε ^ 2 := hHeightBound3 σ
  have hB' : w (auxiliaryExpression D δ q ((u ∘ σ) ∘ swap 0 1)) < ε ^ 2 := by
    have e : (u ∘ σ) ∘ swap 0 1 = u ∘ ⇑(σ * swap (0 : Fin 4) 1 : Perm (Fin 4)) := by
      rw [Perm.coe_mul]; rfl
    rw [e]; exact hHeightBound3 _
  have hsq : ∀ (x : F) (y : F), w x = N → w y < ε ^ 2 → w (x ^ 2 * y) < (N * ε) ^ 2 :=
    fun x y hx hy => by
      rw [map_mul, Valuation.map_pow, hx, mul_pow]
      exact mul_lt_mul_of_pos_left hy (zero_lt_iff.mpr (pow_ne_zero 2 hN))
  have hlt := Valuation.map_sub_lt w (Valuation.map_add_lt w (hsq _ _ (hWitness 1) hA')
    (hsq _ _ (hWitness 0) hB')) hK2
  rw [sub_sub_cancel] at hlt
  have hom : w (logDeriv2 D ((u ∘ σ) 2 / (u ∘ σ) 3)) = ε := by
    simp only [Function.comp_apply, hSigmaCube]; exact hσ2
  have hg : sumLogDerivRatios D (u ∘ σ) = logDeriv2 D (u (σ 0) / u (σ 1)) + logDeriv2 D (u (σ 2) / u 3) := by
    simp only [sumLogDerivRatios, Function.comp_apply, hSigmaCube]
  rw [map_mul, map_mul, map_mul, hWitness, hWitness, hom, hg,
    show (N * ε) ^ 2 = N * N * ε * ε by rw [mul_pow, sq, sq, ← mul_assoc]] at hlt
  exact lt_of_mul_lt_mul_left3 hlt

theorem rectangle_of_all_coords_maximal (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : NondegenerateSolution D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hA : IsApproximateDerivation2 2 w δ) (hF : QuadraticCorrectionBounds w δ q) (hw : ∀ g, secondaryOrder (w g) = 0)
    (hSetAux : ActiveKeysBounded D w δ q u) (hDataZ : ¬ HasSubmaximalPairing D w u) (hO : ¬ AllPairSumsBelowMax w u)
    (hIndexJ : ∀ k, normalizedRankWeight D w δ (u ∘ swap 0 k) ≤ f670928 D w u) (hDistBound : ∀ k, w (u k) = n746359 w u) :
    ∃ η, ScaleCondition D w u η := by
  set N := n746359 w u with hNSpec
  have hN : N ≠ 0 := by rw [← hDistBound 0]; exact (Valuation.ne_zero_iff w).mpr (hu.ne 0)
  have hNBound : 0 < N := zero_lt_iff.mpr hN
  have log_deriv_div4 : ∀ i j, logDeriv2 D (u i / u j) = logDeriv2 D (u i) - logDeriv2 D (u j) := fun i j =>
    log_deriv_div_eq_sub2 D (hu.ne i) (hu.ne j)
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ
    (fun i => w (logDeriv2 D (u i / u 3))) Finset.univ_nonempty
  set ε := w (logDeriv2 D (u m / u 3)) with hEpsDef
  have hmax : ∀ i j, w (logDeriv2 D (u i / u j)) ≤ ε := by
    intro i j
    rw [show logDeriv2 D (u i / u j) = logDeriv2 D (u i / u 3) - logDeriv2 D (u j / u 3) by
      rw [log_deriv_div4, log_deriv_div4, log_deriv_div4]; ring]
    exact Valuation.map_sub_le w (hm i (Finset.mem_univ _)) (hm j (Finset.mem_univ _))
  have hEvalCompat5 : ∀ σ : Perm (Fin 4), ∀ i, w ((u ∘ σ) i) = N := fun σ i => hDistBound _
  have hpp : ∀ v : Fin 4 → F, (∀ i, w (v i) = N) →
      ∀ i j, pp D w v i j = w (logDeriv2 D (v i / v j)) ^ 7 :=
    fun v hWitness => pp_of_constant_valuation D w v N hN hWitness
  have hPermBound2 : ∀ σ : Perm (Fin 4), f670928 D w (u ∘ σ) ≤ ε ^ 7 := fun σ =>
    Finset.sup_le fun c _ => by
      rw [hpp _ (hEvalCompat5 σ)]; exact pow_le_pow_left₀ zero_le (hmax _ _) 7
  have hep : f670928 D w u = ε ^ 7 := by
    apply le_antisymm (hPermBound2 1)
    rw [hEpsDef, ← hpp u hDistBound m 3]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (m, 3))
  have hRadius : pairingGrowth D w δ u = (ε ^ 7) ^ 14 := by
    unfold pairingGrowth; rw [dif_neg hDataZ, max_eq_left (Finset.sup_le fun k _ => hIndexJ k), hep]
  have hε : ε ≠ 0 := by
    intro h
    have := (hL.2.1 K F D u hu w δ q h2 hA hF).1
    rw [hRadius, h] at this; simp at this
  have hε0 : 0 < ε := zero_lt_iff.mpr hε
  have hFine : ∀ i : Fin 3, ε ≤ max (w (logDeriv2 D (u (swap 1 i.succ 0) / u (swap 1 i.succ 1))))
      (w (logDeriv2 D (u (swap 1 i.succ 2) / u (swap 1 i.succ 3)))) := by
    intro i
    have h := not_lt.mp fun h => hDataZ ⟨i, h⟩
    have hWitness : ∀ j, w (permutePairing i u j) = N := fun j => hDistBound _
    rw [o153732, hpp _ hWitness, hpp _ hWitness, hep] at h
    by_contra hc
    push Not at hc
    have := max_lt
      (pow_lt_pow_left₀ (lt_of_le_of_lt (le_max_left _ _) hc) zero_le (by norm_num : 7 ≠ 0))
      (pow_lt_pow_left₀ (lt_of_le_of_lt (le_max_right _ _) hc) zero_le (by norm_num : 7 ≠ 0))
    exact absurd h (not_le.mpr this)
  have hSwap : ∀ a b, w (logDeriv2 D (u a / u b)) = w (logDeriv2 D (u b / u a)) := fun a b => by
    rw [log_deriv_div4, log_deriv_div4, Valuation.map_sub_swap]
  have hSwapCases : ∀ (i : Fin 3) (a b c d : Fin 4), swap 1 i.succ 0 = a → swap 1 i.succ 1 = b →
      swap 1 i.succ 2 = c → swap 1 i.succ 3 = d →
      ε ≤ w (logDeriv2 D (u a / u b)) ∨ ε ≤ w (logDeriv2 D (u c / u d)) := by
    intro i a b c d ha hb hc hd
    have := hFine i
    rw [ha, hb, hc, hd] at this
    exact le_max_iff.mp this
  have hNondeg : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ε ≤ max (w (logDeriv2 D (u a / u b))) (w (logDeriv2 D (u c / u d))) := fun a b c d h1 h2 h3 h4 h5 h6 =>
    le_max_iff.mpr (pairing_lower_bound_of_three (fun a b => w (logDeriv2 D (u a / u b))) (hSwap 1 0) (hSwap 2 0)
      (hSwap 3 0) (hSwap 2 1) (hSwap 3 1) (hSwap 3 2) (hSwapCases 0 0 1 2 3 (by decide) (by decide)
        (by decide) (by decide))
      (hSwapCases 1 0 2 1 3 (by decide) (by decide) (by decide) (by decide))
      (by
        have h := hSwapCases 2 0 3 2 1 (by decide) (by decide) (by decide) (by decide)
        rwa [hSwap 2 1] at h)
      a b c d h1 h2 h3 h4 h5 h6)
  have hApproxDist : ∀ σ : Perm (Fin 4), ∀ i : Fin 3, ¬ LocalConfiguration D w (permutePairing i (u ∘ σ)) := by
    intro σ i hNLeReal
    have hWitness : ∀ j, w (permutePairing i (u ∘ σ) j) = N := fun j => hDistBound _
    have h1 := hNLeReal.1
    rw [o153732, hpp _ hWitness, hpp _ hWitness] at h1
    have h2' : f670928 D w (permutePairing i (u ∘ σ)) ≤ ε ^ 7 := hPermBound2 ((swap 1 i.succ).trans σ)
    set π : Perm (Fin 4) := (swap 1 i.succ).trans σ with hπ
    have hp := hNondeg (π 0) (π 1) (π 2) (π 3) (π.injective.ne (by decide))
      (π.injective.ne (by decide)) (π.injective.ne (by decide)) (π.injective.ne (by decide))
      (π.injective.ne (by decide)) (π.injective.ne (by decide))
    exact absurd (h1.trans_le h2') (not_lt.mpr (pow_seven_le_max_pow_seven hp))
  have hHeightBound3 : ∀ σ : Perm (Fin 4), w (auxiliaryExpression D δ q (u ∘ σ)) < ε ^ 2 := by
    intro σ
    have hLow4 := hSetAux σ (auxiliaryExpression D δ q (u ∘ σ) / (u ∘ σ) 0)
      (Or.inr ⟨hApproxDist σ, Or.inl ⟨by rw [coord_max_of_constant_valuation w _ N (hEvalCompat5 σ)]; exact hEvalCompat5 σ 0, rfl⟩⟩)
    have hx : w ((∏ i, (u ∘ σ) i) ^ 2 * (auxiliaryExpression D δ q (u ∘ σ) / (u ∘ σ) 0) ^ 7 / (u ∘ σ) 0)
        = w (auxiliaryExpression D δ q (u ∘ σ)) ^ 7 := by
      rw [map_div₀, map_mul, Valuation.map_pow, Valuation.map_pow, map_prod, map_div₀]
      simp only [hEvalCompat5 σ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      field_simp
    have e1 : (w (auxiliaryExpression D δ q (u ∘ σ)) ^ 7) ^ 7 = w (auxiliaryExpression D δ q (u ∘ σ)) ^ 49 := by
      rw [← pow_mul]
    have e2 : (ε ^ 7) ^ 14 = (ε ^ 2) ^ 49 := by rw [← pow_mul, ← pow_mul]
    rw [hRadius, nu2, hx, e1, e2] at hLow4
    exact (pow_lt_pow_iff_left₀ zero_le zero_le (by norm_num)).mp hLow4
  have hSwapRankBound : ∀ k, w (halfSymbol D δ ((u ∘ swap 0 k) 1 / (u ∘ swap 0 k) 3)
      ((u ∘ swap 0 k) 2 / (u ∘ swap 0 k) 3)) ≤ ε := by
    intro k
    have h := hIndexJ k
    rw [half_symbol_weight_of_constant_val D w δ (u ∘ swap 0 k) N hN (fun i => hDistBound _), hep] at h
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp h
  have hRankSkew : ∀ g h, halfSymbol D δ h g = - halfSymbol D δ g h := by
    intro g h; simp only [halfSymbol, symbol]; ring
  have hJ3 : ∀ i j, i ≠ 3 → j ≠ 3 → w (halfSymbol D δ (u i / u 3) (u j / u 3)) ≤ ε := by
    have a0 : w (halfSymbol D δ (u 1 / u 3) (u 2 / u 3)) ≤ ε := hSwapRankBound 0 |>.trans_eq' (by
      simp [Equiv.swap_apply_def])
    have a1 : w (halfSymbol D δ (u 0 / u 3) (u 2 / u 3)) ≤ ε := hSwapRankBound 1 |>.trans_eq' (by
      simp [Equiv.swap_apply_def])
    have a2 : w (halfSymbol D δ (u 1 / u 3) (u 0 / u 3)) ≤ ε := hSwapRankBound 2 |>.trans_eq' (by
      simp [Equiv.swap_apply_def])
    have prodB : w (halfSymbol D δ (u 2 / u 3) (u 1 / u 3)) ≤ ε := by rwa [hRankSkew, Valuation.map_neg]
    have valuation_second_log_deriv_diff_eq_one : w (halfSymbol D δ (u 2 / u 3) (u 0 / u 3)) ≤ ε := by rwa [hRankSkew, Valuation.map_neg]
    have b2 : w (halfSymbol D δ (u 0 / u 3) (u 1 / u 3)) ≤ ε := by rwa [hRankSkew, Valuation.map_neg]
    have hd : ∀ g, w (halfSymbol D δ g g) ≤ ε := fun g => by simp [halfSymbol, symbol]
    have d0 := hd (u 0 / u 3)
    have d1 := hd (u 1 / u 3)
    have d2 := hd (u 2 / u 3)
    intro i j hi hj
    fin_cases i <;> fin_cases j <;> first | assumption | (simp at hi; done) | (simp at hj; done)
  have hZeroOff := paired_log_deriv_sum_lt hL D u hu w δ q h2 hA hF N ε hN hε hDistBound hmax hJ3 hHeightBound3
  have hCubeLe : m ≠ 3 := by
    rintro rfl; apply hε; rw [hEpsDef, div_self (hu.ne 3)]; simp [logDeriv2]
  obtain ⟨τ, hTauLe8, hTauNonneg, hTauAux13⟩ : ∃ τ : Perm (Fin 4), τ 3 = 3 ∧ τ 0 = m ∧ ∀ x, τ (τ x) = x :=
    ⟨swap 0 m, swap_apply_of_ne_of_ne (by decide) (Ne.symm hCubeLe), swap_apply_left 0 m,
      swap_apply_self 0 m⟩
  have hTauVal : ∀ i, w ((u ∘ τ) i) = N := fun i => hDistBound _
  have hs : (u ∘ τ) 0 + (u ∘ τ) 1 + (u ∘ τ) 2 + (u ∘ τ) 3 = 0 := by
    rw [← Fin.sum_univ_four]; exact (Equiv.sum_comp τ u).trans hu.eq
  have hPBound4 : ∀ k, logDeriv2 D ((u ∘ τ) k / (u ∘ τ) 3) = logDeriv2 D ((u ∘ τ) k) - logDeriv2 D ((u ∘ τ) 3) :=
    fun k => log_deriv_div4 (τ k) (τ 3)
  have hPowLe3 : logDeriv2 D ((u ∘ τ) 3 / (u ∘ τ) 3) = 0 := by rw [hPBound4, sub_self]
  have hR1 : (u ∘ τ) 0 * logDeriv2 D ((u ∘ τ) 0 / (u ∘ τ) 3) + (u ∘ τ) 1 * logDeriv2 D ((u ∘ τ) 1 / (u ∘ τ) 3)
      + (u ∘ τ) 2 * logDeriv2 D ((u ∘ τ) 2 / (u ∘ τ) 3) = 0 := by
    have hVAux2 : ∀ k, (u ∘ τ) k * logDeriv2 D ((u ∘ τ) k) = D ((u ∘ τ) k) := fun k => by
      rw [logDeriv2, mul_div_cancel₀ _ (show (u ∘ τ) k ≠ 0 from hu.ne _)]
    have hD : D ((u ∘ τ) 0) + D ((u ∘ τ) 1) + D ((u ∘ τ) 2) + D ((u ∘ τ) 3) = 0 := by
      rw [← map_add, ← map_add, ← map_add, hs, map_zero]
    rw [hPBound4, hPBound4, hPBound4]
    linear_combination hVAux2 0 + hVAux2 1 + hVAux2 2 + hD - logDeriv2 D ((u ∘ τ) 3) * hs + hVAux2 3
  have hp0 : w (logDeriv2 D ((u ∘ τ) 0 / (u ∘ τ) 3)) = ε := by
    simp only [Function.comp_apply, hTauNonneg, hTauLe8]
    exact hEpsDef.symm
  have hSqBound : w (logDeriv2 D ((u ∘ τ) 1 / (u ∘ τ) 3) - logDeriv2 D ((u ∘ τ) 2 / (u ∘ τ) 3)
      + logDeriv2 D ((u ∘ τ) 0 / (u ∘ τ) 3)) < ε := by
    have hRhoPositive : (swap (0 : Fin 4) 1 * swap 1 2 : Perm (Fin 4)) 0 = 1 := by decide
    have rho4 : (swap (0 : Fin 4) 1 * swap 1 2 : Perm (Fin 4)) 1 = 2 := by decide
    have hRhoMulLe2 : (swap (0 : Fin 4) 1 * swap 1 2 : Perm (Fin 4)) 2 = 0 := by decide
    have hSwapFixThree : (swap (0 : Fin 4) 1 * swap 1 2 : Perm (Fin 4)) 3 = 3 := by decide
    have h := hZeroOff (τ * (swap 0 1 * swap 1 2)) (by rw [Perm.mul_apply, hSwapFixThree, hTauLe8])
      (by rw [Perm.mul_apply, hRhoMulLe2, hTauNonneg])
    simp only [Perm.mul_apply, hRhoPositive, rho4, hRhoMulLe2, hTauNonneg] at h
    have e : logDeriv2 D ((u ∘ τ) 1 / (u ∘ τ) 3) - logDeriv2 D ((u ∘ τ) 2 / (u ∘ τ) 3)
        + logDeriv2 D ((u ∘ τ) 0 / (u ∘ τ) 3) = logDeriv2 D (u (τ 1) / u (τ 2)) + logDeriv2 D (u m / u 3) := by
      simp only [Function.comp_apply, hTauNonneg, hTauLe8, log_deriv_div4]; ring
    rw [e]; exact h
  have hZ' : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ε ≤ max (w (logDeriv2 D ((u ∘ τ) a / (u ∘ τ) 3) - logDeriv2 D ((u ∘ τ) b / (u ∘ τ) 3)))
        (w (logDeriv2 D ((u ∘ τ) c / (u ∘ τ) 3) - logDeriv2 D ((u ∘ τ) d / (u ∘ τ) 3))) := by
    intro a b c d h1 h2 h3 h4 h5 h6
    have := hNondeg (τ a) (τ b) (τ c) (τ d) (τ.injective.ne h1) (τ.injective.ne h2)
      (τ.injective.ne h3) (τ.injective.ne h4) (τ.injective.ne h5) (τ.injective.ne h6)
    simp only [Function.comp_apply, log_deriv_div4] at this ⊢
    simpa only [sub_sub_sub_cancel_right] using this
  have hOAux : ∃ i j, ¬ w ((u ∘ τ) i + (u ∘ τ) j) < N := by
    by_contra hc
    push Not at hc
    apply hO
    intro i j
    have := hc (τ i) (τ j)
    simpa only [Function.comp_apply, hTauAux13] using this
  obtain ⟨η, hη⟩ := exists_pair_difference_approx w h2 (u ∘ τ) (fun k => logDeriv2 D ((u ∘ τ) k / (u ∘ τ) 3)) N ε
    hN hε hTauVal hs hPowLe3 hR1 hp0 (fun i => hmax _ _) hSqBound
    (hZ' 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (hZ' 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) hOAux
  refine ⟨η, ?_⟩
  unfold ScaleCondition
  refine ⟨fun k hk => ?_, fun k l hCeil _ _ => ?_, fun k l _ h => ?_⟩
  · have := (hη (τ 0) (τ k) (τ.injective.ne (Ne.symm hk))).1
    simpa only [Function.comp_apply, hTauAux13] using this
  · have := (hη (τ k) (τ l) (τ.injective.ne hCeil)).2
    simp only [Function.comp_apply, hTauAux13] at this
    rwa [log_deriv_div4 k, log_deriv_div4 l, sub_sub_sub_cancel_right, ← log_deriv_div4 k l] at this
  · exfalso
    rcases h with h | h <;> exact absurd (hDistBound _) (ne_of_lt h)

theorem pp_comm_of_nonzero {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (k l : Fin 4) : pp D w u k l = pp D w u l k := by
  have h : logDeriv2 D (u l / u k) = -logDeriv2 D (u k / u l) := by
    have hk := hu k
    have hl := hu l
    simp only [logDeriv2, Derivation.leibniz_div, smul_eq_mul]
    field_simp
    ring
  rw [pp, pp, h, Odd.neg_pow (by decide), mul_neg, Valuation.map_neg, mul_comm (u k) (u l)]

theorem pair_sum_max_of_one_small_coord {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hsum : ∑ i, u i = 0) (a : Fin 4) (hDistBound : ∀ k, k ≠ a → w (u k) = n746359 w u)
    (ha : w (u a) < n746359 w u) (k : Fin 4) (hk : k ≠ 0) : w (u 0 + u k) = n746359 w u := by
  have h4 : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hsum
  have key : ∀ x y, w x < n746359 w u → w y = n746359 w u → w (x + y) = n746359 w u := fun x y hx hy =>
    (w.map_add_eq_of_lt_right (hy ▸ hx)).trans hy
  have hKey7 : ∀ x y z, x = -(y + z) → w y < n746359 w u → w z = n746359 w u → w x = n746359 w u := by
    intro x y z h hy hz
    rw [h, Valuation.map_neg]
    exact key y z hy hz
  have hFour5 : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
  rcases hFour5 k with rfl | rfl | rfl | rfl <;> rcases hFour5 a with rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hk
    | exact key _ _ ha (hDistBound _ (by decide))
    | (rw [add_comm]; exact key _ _ ha (hDistBound _ (by decide)))
    | exact hKey7 _ _ (u 3) (by linear_combination h4) ha (hDistBound 3 (by decide))
    | exact hKey7 _ _ (u 2) (by linear_combination h4) ha (hDistBound 2 (by decide))
    | exact hKey7 _ _ (u 1) (by linear_combination h4) ha (hDistBound 1 (by decide))

theorem log_deriv_approx_of_small_first {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (h2 : w 2 < 1) (x : Fin 4 → F) (N : Γ)
    (hx : x 0 + x 1 + x 2 + x 3 = 0) (hNonzero : ∀ i, x i ≠ 0)
    (h0 : w (x 0) < N) (h1 : w (x 1) = N) (h2' : w (x 2) = N) (h3 : w (x 3) = N)
    (hM : logDeriv2 D (x 1 / x 2) ≠ 0)
    (hp : w (x 0 * logDeriv2 D (x 0 / x 3)) < N * w (logDeriv2 D (x 1 / x 2))) :
    ∀ i j : Fin 4, i ≠ 0 → j ≠ 0 → i ≠ j →
      w (logDeriv2 D (x i / x j) - logDeriv2 D (x 1 / x 2) / (x 1 + x 2) * (x i + x j)) <
        w (logDeriv2 D (x 1 / x 2) / (x 1 + x 2) * (x i + x j)) := by
  set f : Fin 4 → F := fun i => D (x i) / x i with hF4
  have hom : ∀ i j, logDeriv2 D (x i / x j) = f i - f j := by
    intro i j
    have hi := hNonzero i
    have hj := hNonzero j
    simp only [logDeriv2, hF4, Derivation.leibniz_div, smul_eq_mul]
    field_simp
    try ring
  have hxf : ∀ i, x i * f i = D (x i) := fun i => by
    simp only [hF4]
    field_simp [hNonzero i]
  have hf : x 0 * f 0 + x 1 * f 1 + x 2 * f 2 + x 3 * f 3 = 0 := by
    rw [hxf, hxf, hxf, hxf, ← map_add, ← map_add, ← map_add, hx, map_zero]
  have hN : N ≠ 0 := by
    rw [← h1]
    simpa using hNonzero 1
  have hNPos : 0 < N := pos_iff_ne_zero.mpr hN
  simp only [hom] at hM hp
  have hMPos : 0 < w (f 1 - f 2) := pos_iff_ne_zero.mpr (by simpa using hM)
  have hNM : 0 < N * w (f 1 - f 2) := mul_pos hNPos hMPos
  have hTwoLt : ∀ g, w g ≤ N * w (f 1 - f 2) → w (2 * g) < N * w (f 1 - f 2) := by
    intro g hg
    rw [map_mul]
    calc w 2 * w g ≤ w 2 * (N * w (f 1 - f 2)) := by gcongr
      _ < 1 * (N * w (f 1 - f 2)) := mul_lt_mul_of_pos_right h2 hNM
      _ = _ := one_mul _
  have hsum : ∀ y z, w y = N → w z < N → w (y + z) = N := fun y z hy hz =>
    (w.map_add_eq_of_lt_left (hy ▸ hz)).trans hy
  have hs : ∀ i j y z, x i + x j = -(y + z) → w y = N → w z < N → w (x i + x j) = N := by
    intro i j y z h hy hz
    rw [h, Valuation.map_neg]
    exact hsum y z hy hz
  have h12 : w (x 1 + x 2) = N := hs 1 2 (x 3) (x 0) (by linear_combination hx) h3 h0
  have h13 : w (x 1 + x 3) = N := hs 1 3 (x 2) (x 0) (by linear_combination hx) h2' h0
  have h23 : w (x 2 + x 3) = N := hs 2 3 (x 1) (x 0) (by linear_combination hx) h1 h0
  have hcPair : x 1 + x 2 ≠ 0 := by
    intro h
    rw [h, map_zero] at h12
    exact hN h12.symm
  have shared_intermediate_of_base : ∀ a b, w a < N * w (f 1 - f 2) → w b < N * w (f 1 - f 2) →
      w (a - b) < N * w (f 1 - f 2) := fun a b ha hb => by
    rw [sub_eq_add_neg]
    exact w.map_add_lt ha (by rwa [Valuation.map_neg])
  have hSmallPair : ∀ a b, w a < N * w (f 1 - f 2) → w b < N * w (f 1 - f 2) →
      w (a + b) < N * w (f 1 - f 2) := fun a b ha hb => w.map_add_lt ha hb
  have hA : w (x 0 * (f 1 - f 2) - x 0 * (f 0 - f 3)) < N * w (f 1 - f 2) := by
    refine shared_intermediate_of_base _ _ ?_ hp
    rw [map_mul]
    exact mul_lt_mul_of_pos_right h0 hMPos
  have hle : ∀ y, w y = N → w ((f 1 - f 2) * y) ≤ N * w (f 1 - f 2) := fun y hy => by
    rw [map_mul, hy, mul_comm]
  have hMapLe : w (x 2 * (f 1 - f 2)) ≤ N * w (f 1 - f 2) := by
    rw [mul_comm]
    exact hle _ h2'
  have key : ∀ i j, w (x i + x j) = N → ∀ E, (f i - f j) * (x 1 + x 2) -
      (f 1 - f 2) * (x i + x j) = E → w E < N * w (f 1 - f 2) →
      w (f i - f j - (f 1 - f 2) / (x 1 + x 2) * (x i + x j)) <
        w ((f 1 - f 2) / (x 1 + x 2) * (x i + x j)) := by
    intro i j hij E hE hELocal
    have hT : f i - f j - (f 1 - f 2) / (x 1 + x 2) * (x i + x j) = E / (x 1 + x 2) := by
      rw [← hE]
      field_simp
    rw [hT, map_div₀, map_mul, map_div₀, h12, hij, div_mul_cancel₀ _ hN, div_lt_iff₀ hNPos,
      mul_comm]
    exact hELocal
  have hc : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  intro i j hi hj hij
  simp only [hom]
  rcases hc i with rfl | rfl | rfl | rfl <;> rcases hc j with rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl hi | exact absurd rfl hj | exact absurd rfl hij | skip
  ·
    refine key 1 2 h12 0 (by ring) ?_
    rw [map_zero]
    exact hNM
  ·
    refine key 1 3 h13 _ (by linear_combination hf + (-f 1 + f 2 - f 3) * hx)
      (hSmallPair _ _ hA (hTwoLt _ hMapLe))
  ·
    have e : x 2 + x 1 = x 1 + x 2 := add_comm _ _
    refine key 2 1 (e ▸ h12) (-(2 * ((f 1 - f 2) * (x 1 + x 2)))) (by ring) ?_
    rw [Valuation.map_neg]
    exact hTwoLt _ (hle _ h12)
  ·
    exact key 2 3 h23 _ (by linear_combination hf + (-f 1 + f 2 - f 3) * hx) hA
  ·
    have e : x 3 + x 1 = x 1 + x 3 := add_comm _ _
    refine key 3 1 (e ▸ h13)
      (-(x 0 * (f 1 - f 2) - x 0 * (f 0 - f 3) + 2 * (x 2 * (f 1 - f 2))) -
        2 * ((f 1 - f 2) * (x 1 + x 3)))
      (by linear_combination -hf + (f 1 - f 2 + f 3) * hx) ?_
    refine shared_intermediate_of_base _ _ ?_ (hTwoLt _ (hle _ h13))
    rw [Valuation.map_neg]
    exact hSmallPair _ _ hA (hTwoLt _ hMapLe)
  ·
    have e : x 3 + x 2 = x 2 + x 3 := add_comm _ _
    refine key 3 2 (e ▸ h23)
      (-(x 0 * (f 1 - f 2) - x 0 * (f 0 - f 3)) - 2 * ((f 1 - f 2) * (x 2 + x 3)))
      (by linear_combination -hf + (f 1 - f 2 + f 3) * hx) ?_
    refine shared_intermediate_of_base _ _ ?_ (hTwoLt _ (hle _ h23))
    rw [Valuation.map_neg]
    exact hA

theorem weighted_lt_of_seventh_power_lt {s X N M : Γ} (hs : s < N) (h : s * X ^ 7 < N * M ^ 7) :
    s * X < N * M := by
  by_contra hc
  rw [not_lt] at hc
  have hN : 0 < N := lt_of_le_of_lt zero_le hs
  have h1 : (N * M) ^ 7 ≤ s ^ 6 * (s * X ^ 7) := by
    calc (N * M) ^ 7 ≤ (s * X) ^ 7 := pow_le_pow_left' hc 7
      _ = s ^ 6 * (s * X ^ 7) := by rw [mul_pow, pow_succ, mul_assoc]
  have h2 : s ^ 6 * (s * X ^ 7) ≤ N ^ 6 * (s * X ^ 7) :=
    mul_le_mul' (pow_le_pow_left' hs.le 6) le_rfl
  have h3 : N ^ 6 * (s * X ^ 7) < N ^ 6 * (N * M ^ 7) := mul_lt_mul_of_pos_left h (pow_pos hN 6)
  have h4 : N ^ 6 * (N * M ^ 7) = (N * M) ^ 7 := by rw [mul_pow, pow_succ N 6, mul_assoc]
  exact lt_irrefl _ (h4 ▸ h1.trans_lt (h2.trans_lt h3))

theorem fin_four_exhaustive : ∀ a b c d x : Fin 4, b ≠ a → c ≠ a → d ≠ a → b ≠ c → b ≠ d →
    c ≠ d → x = a ∨ x = b ∨ x = c ∨ x = d := by
  decide

theorem exists_two_distinct_avoiding : ∀ a : Fin 4, ∃ b c : Fin 4, b ≠ a ∧ c ≠ a ∧ b ≠ c := by
  decide

theorem exists_fourth_distinct : ∀ a b c : Fin 4, b ≠ a → c ≠ a → b ≠ c →
    ∃ d, d ≠ a ∧ d ≠ b ∧ d ≠ c := by
  decide

theorem pp_self_of_nonzero {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (k : Fin 4) :
    pp D w u k k = 0 := by
  simp [pp, logDeriv2, div_self (hu k)]

theorem exists_eta_of_one_small_coord {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : NondegenerateSolution D u) (w : Valuation F Γ) (h2 : w 2 < 1) (a : Fin 4)
    (hDistBound : ∀ k, k ≠ a → w (u k) = n746359 w u) (ha : w (u a) < n746359 w u)
    (hp : ∀ j, j ≠ a → pp D w u a j < f670928 D w u) :
    ∃ η, ∀ k l : Fin 4, k ≠ l → w (u k) = n746359 w u → w (u l) = n746359 w u →
      w (logDeriv2 D (u k / u l) - η * (u k + u l)) < w (η * (u k + u l)) := by
  have hNonzero := hu.ne
  have hN : n746359 w u ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le ha)
  have hNPos : 0 < n746359 w u := pos_iff_ne_zero.mpr hN
  have hsn : (Finset.univ.filter fun p : Fin 4 × Fin 4 =>
      p.1 ≠ a ∧ p.2 ≠ a ∧ p.1 ≠ p.2).Nonempty := by
    obtain ⟨prodB, c0, h1, h2, h3⟩ := exists_two_distinct_avoiding a
    exact ⟨(prodB, c0), by simp [h1, h2, h3]⟩
  obtain ⟨⟨b, c⟩, hbc, hmax⟩ := Finset.exists_max_image _
    (fun p : Fin 4 × Fin 4 => w (logDeriv2 D (u p.1 / u p.2))) hsn
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hbc hmax
  obtain ⟨hba, hca, hbc⟩ := hbc
  obtain ⟨d, hda, hdb, hdc⟩ := exists_fourth_distinct a b c hba hca hbc
  have hep : 0 < f670928 D w u := by
    obtain ⟨i, j, hij⟩ := hu.exists_nondegenerate_index
    have eq_zero_of_vanishing : logDeriv2 D (u i / u j) ≠ 0 := div_ne_zero hij (div_ne_zero (hNonzero i) (hNonzero j))
    have hpp : pp D w u i j ≠ 0 := by
      rw [pp]
      exact div_ne_zero ((w.ne_zero_iff).mpr
        (mul_ne_zero (mul_ne_zero (hNonzero i) (hNonzero j)) (pow_ne_zero 7 eq_zero_of_vanishing))) (pow_ne_zero 2 hN)
    exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hpp)
      (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j)))
  obtain ⟨⟨i, j⟩, -, hij⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
  have hij' : f670928 D w u = pp D w u i j := hij
  have hia : i ≠ a := by
    rintro rfl
    by_cases hj : j = i
    · subst hj
      rw [pp_self_of_nonzero D w u hNonzero] at hij'
      exact hep.ne' hij'
    · exact (hp j hj).ne hij'.symm
  have hajNe : j ≠ a := by
    rintro rfl
    rw [pp_comm_of_nonzero D w u hNonzero] at hij'
    exact (hp i hia).ne hij'.symm
  have hii : i ≠ j := by
    rintro rfl
    rw [pp_self_of_nonzero D w u hNonzero] at hij'
    exact hep.ne' hij'
  have hfp : ∀ k l, k ≠ a → l ≠ a → pp D w u k l = w (logDeriv2 D (u k / u l)) ^ 7 := by
    intro k l hk hl
    rw [pp, map_mul, map_mul, map_pow, hDistBound k hk, hDistBound l hl, ← pow_two, mul_div_cancel_left₀ _
      (pow_ne_zero 2 hN)]
  have hle : f670928 D w u ≤ w (logDeriv2 D (u b / u c)) ^ 7 := by
    rw [hij', hfp i j hia hajNe]
    exact pow_le_pow_left' (hmax (i, j) ⟨hia, hajNe, hii⟩) 7
  have hM : logDeriv2 D (u b / u c) ≠ 0 := by
    intro h
    rw [h, map_zero, zero_pow (by norm_num)] at hle
    exact hep.ne' (le_antisymm hle zero_le)
  have hsum : u a + u b + u c + u d = 0 := by
    have hU : (Finset.univ : Finset (Fin 4)) = {a, b, c, d} := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact fin_four_exhaustive a b c d x hba hca hda hbc hdb.symm hdc.symm
    have := hu.eq
    rw [hU, Finset.sum_insert (by simp [hba.symm, hca.symm, hda.symm]),
      Finset.sum_insert (by simp [hbc, hdb.symm]), Finset.sum_insert (by simp [hdc.symm]),
      Finset.sum_singleton] at this
    linear_combination this
  have hpd : w (u a * logDeriv2 D (u a / u d)) < n746359 w u * w (logDeriv2 D (u b / u c)) := by
    have h1 := (hp d hda).trans_le hle
    rw [pp, map_mul, map_mul, map_pow, hDistBound d hda, div_lt_iff₀ (pow_pos hNPos 2)] at h1
    rw [map_mul]
    refine weighted_lt_of_seventh_power_lt ha ?_
    refine (mul_lt_mul_iff_of_pos_right hNPos).mp ?_
    calc w (u a) * w (logDeriv2 D (u a / u d)) ^ 7 * n746359 w u
        = w (u a) * n746359 w u * w (logDeriv2 D (u a / u d)) ^ 7 := by
          ac_rfl
      _ < w (logDeriv2 D (u b / u c)) ^ 7 * n746359 w u ^ 2 := h1
      _ = n746359 w u * w (logDeriv2 D (u b / u c)) ^ 7 * n746359 w u := by
          rw [pow_two]
          ac_rfl
  have core := log_deriv_approx_of_small_first D w h2 ![u a, u b, u c, u d] (n746359 w u) hsum
    (fun i => by fin_cases i <;> simp [hNonzero]) ha (hDistBound b hba) (hDistBound c hca) (hDistBound d hda)
    hM hpd
  refine ⟨logDeriv2 D (u b / u c) / (u b + u c), fun k l hCeil hk hl => ?_⟩
  have hka : k ≠ a := fun h => (h ▸ ha).ne hk
  have hla : l ≠ a := fun h => (h ▸ ha).ne hl
  rcases fin_four_exhaustive a b c d k hba hca hda hbc hdb.symm hdc.symm with hk | hk | hk | hk <;>
    rcases fin_four_exhaustive a b c d l hba hca hda hbc hdb.symm hdc.symm with
      hl | hl | hl | hl <;>
    first
    | exact absurd hk hka
    | exact absurd hl hla
    | exact absurd (hk.trans hl.symm) hCeil
    | (rw [hk, hl]; simpa using core 1 2 (by decide) (by decide) (by decide))
    | (rw [hk, hl]; simpa using core 1 3 (by decide) (by decide) (by decide))
    | (rw [hk, hl]; simpa using core 2 1 (by decide) (by decide) (by decide))
    | (rw [hk, hl]; simpa using core 2 3 (by decide) (by decide) (by decide))
    | (rw [hk, hl]; simpa using core 3 1 (by decide) (by decide) (by decide))
    | (rw [hk, hl]; simpa using core 3 2 (by decide) (by decide) (by decide))

theorem weighted_seventh_power_lt {s N Y Z : Γ} (hs : s < N) (hDataZ : 0 < s * Z ^ 7)
    (h : N * Y ≤ s * Z) : N * Y ^ 7 < s * Z ^ 7 := by
  have hN : 0 < N := lt_of_le_of_lt zero_le hs
  have h6 : s ^ 6 < N ^ 6 := (pow_lt_pow_iff_left₀ zero_le zero_le (by norm_num)).mpr hs
  have h1 : N ^ 6 * (N * Y ^ 7) ≤ s ^ 6 * (s * Z ^ 7) := by
    calc N ^ 6 * (N * Y ^ 7) = (N * Y) ^ 7 := by rw [mul_pow, pow_succ N 6, mul_assoc]
      _ ≤ (s * Z) ^ 7 := pow_le_pow_left' h 7
      _ = s ^ 6 * (s * Z ^ 7) := by rw [mul_pow, pow_succ, mul_assoc]
  have h2 : s ^ 6 * (s * Z ^ 7) < N ^ 6 * (s * Z ^ 7) := mul_lt_mul_of_pos_right h6 hDataZ
  exact lt_of_mul_lt_mul_left (h1.trans_lt h2) zero_le

theorem paired_weights_lt_of_two_small {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (x : Fin 4 → F) (N E : Γ)
    (hx : x 0 + x 1 + x 2 + x 3 = 0) (hNonzero : ∀ i, x i ≠ 0)
    (h0 : w (x 0) < N) (h1 : w (x 1) < N) (h2 : w (x 2) = N) (h3 : w (x 3) = N)
    (hE : 0 < E) (hle : ∀ i j, w (x i * x j * logDeriv2 D (x i / x j) ^ 7) ≤ E * N ^ 2) :
    w (x 0 * x 1 * logDeriv2 D (x 0 / x 1) ^ 7) < E * N ^ 2 ∧
      w (x 2 * x 3 * logDeriv2 D (x 2 / x 3) ^ 7) < E * N ^ 2 := by
  set f : Fin 4 → F := fun i => D (x i) / x i with hF4
  have hom : ∀ i j, logDeriv2 D (x i / x j) = f i - f j := by
    intro i j
    have hi := hNonzero i
    have hj := hNonzero j
    simp only [logDeriv2, hF4, Derivation.leibniz_div, smul_eq_mul]
    field_simp
    try ring
  have hxf : ∀ i, x i * f i = D (x i) := fun i => by
    simp only [hF4]
    field_simp [hNonzero i]
  have hf : x 0 * f 0 + x 1 * f 1 + x 2 * f 2 + x 3 * f 3 = 0 := by
    rw [hxf, hxf, hxf, hxf, ← map_add, ← map_add, ← map_add, hx, map_zero]
  have hN : 0 < N := lt_of_le_of_lt zero_le h0
  have hEBound2 : 0 < E * N ^ 2 := mul_pos hE (pow_pos hN 2)
  have hrel : x 3 * (f 3 - f 2) = -(x 0 * (f 0 - f 2) + x 1 * (f 1 - f 2)) := by
    linear_combination hf - f 2 * hx
  have hPoint4 : ∀ t : Fin 4, w (x t * x 2 * logDeriv2 D (x t / x 2) ^ 7) =
      w (x t) * N * w (f t - f 2) ^ 7 := fun t => by
    rw [hom, map_mul, map_mul, map_pow, h2]
  simp only [hom] at hle ⊢
  constructor
  ·
    have hsub : f 0 - f 1 = (f 0 - f 2) - (f 1 - f 2) := by ring
    have hMaxBound : w (f 0 - f 1) ≤ max (w (f 0 - f 2)) (w (f 1 - f 2)) := by
      rw [hsub, sub_eq_add_neg]
      refine (w.map_add _ _).trans ?_
      rw [Valuation.map_neg]
    have key : ∀ t s : Fin 4, w (x t) < N → w (x s) < N → w (x 0) * w (x 1) = w (x t) * w (x s) →
        w (f 0 - f 1) ≤ w (f t - f 2) →
        w (x 0 * x 1 * (f 0 - f 1) ^ 7) < E * N ^ 2 := by
      intro t s ht hs he hft
      rw [map_mul, map_mul, map_pow, he]
      by_cases hz : w (x t) * w (f t - f 2) ^ 7 = 0
      · have : w (f t - f 2) = 0 := by
          rcases mul_eq_zero.mp hz with h | h
          · exact absurd h (by simpa using hNonzero t)
          · exact pow_eq_zero_iff (by norm_num) |>.mp h
        have hAtZero : w (f 0 - f 1) = 0 := le_antisymm (hft.trans this.le) zero_le
        rw [hAtZero, zero_pow (by norm_num), mul_zero]
        exact hEBound2
      calc w (x t) * w (x s) * w (f 0 - f 1) ^ 7 ≤ w (x t) * w (x s) * w (f t - f 2) ^ 7 :=
            mul_le_mul' le_rfl (pow_le_pow_left' hft 7)
        _ = w (x s) * (w (x t) * w (f t - f 2) ^ 7) := by ac_rfl
        _ < N * (w (x t) * w (f t - f 2) ^ 7) :=
            mul_lt_mul_of_pos_right hs (pos_iff_ne_zero.mpr hz)
        _ = w (x t) * N * w (f t - f 2) ^ 7 := by ac_rfl
        _ ≤ E * N ^ 2 := (hPoint4 t).symm.le.trans (hom t 2 ▸ hle t 2)
    rcases le_total (w (f 0 - f 2)) (w (f 1 - f 2)) with h | h
    · exact key 1 0 h1 h0 (mul_comm _ _) (hMaxBound.trans (max_le h le_rfl))
    · exact key 0 1 h0 h1 rfl (hMaxBound.trans (max_le le_rfl h))
  ·
    have hMaxBound : w (x 3 * (f 3 - f 2)) ≤
        max (w (x 0 * (f 0 - f 2))) (w (x 1 * (f 1 - f 2))) := by
      rw [hrel, Valuation.map_neg]
      exact w.map_add _ _
    have h23 : w (x 2 * x 3 * (f 2 - f 3) ^ 7) = N * (N * w (f 3 - f 2) ^ 7) := by
      rw [map_mul, map_mul, map_pow, h2, h3, ← Valuation.map_neg, neg_sub, mul_assoc]
    have key : ∀ t : Fin 4, w (x t) < N → w (x 3 * (f 3 - f 2)) ≤ w (x t * (f t - f 2)) →
        w (x 2 * x 3 * (f 2 - f 3) ^ 7) < E * N ^ 2 := by
      intro t ht hle'
      rw [map_mul, map_mul, h3] at hle'
      rw [h23]
      by_cases hz : w (x t) * w (f t - f 2) ^ 7 = 0
      · have hz' : w (x t) * w (f t - f 2) = 0 := by
          rcases mul_eq_zero.mp hz with h | h
          · rw [h, zero_mul]
          · rw [pow_eq_zero_iff (by norm_num) |>.mp h, mul_zero]
        have : w (f 3 - f 2) = 0 := by
          rw [hz'] at hle'
          rcases mul_eq_zero.mp (le_antisymm hle' zero_le) with h | h
          · exact absurd h hN.ne'
          · exact h
        rw [this, zero_pow (by norm_num), mul_zero, mul_zero]
        exact hEBound2
      have hs := weighted_seventh_power_lt ht (pos_iff_ne_zero.mpr hz) hle'
      calc N * (N * w (f 3 - f 2) ^ 7) < N * (w (x t) * w (f t - f 2) ^ 7) :=
            mul_lt_mul_of_pos_left hs hN
        _ = w (x t) * N * w (f t - f 2) ^ 7 := by ac_rfl
        _ ≤ E * N ^ 2 := (hPoint4 t).symm.le.trans (hom t 2 ▸ hle t 2)
    rcases le_total (w (x 0 * (f 0 - f 2))) (w (x 1 * (f 1 - f 2))) with h | h
    · exact key 1 h1 (hMaxBound.trans (max_le h le_rfl))
    · exact key 0 h0 (hMaxBound.trans (max_le le_rfl h))

theorem coord_max_comp_perm {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) : n746359 w (u ∘ σ) = n746359 w u := by
  unfold n746359
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun j => w (u j)) (Finset.mem_univ _)
  · refine Finset.sup_le fun i _ => ?_
    simpa using Finset.le_sup (f := fun j => w ((u ∘ σ) j)) (Finset.mem_univ (σ.symm i))

theorem pp_fine_coordinates {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (i : Fin 3) (x y : Fin 4) :
    pp D w (permutePairing i u) x y = pp D w u (swap 1 i.succ x) (swap 1 i.succ y) := by
  unfold permutePairing
  rw [pp, coord_max_comp_perm]
  rfl

theorem pair_max_pos {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : NondegenerateSolution D u) (w : Valuation F Γ) :
    0 < f670928 D w u := by
  have hNonzero := hu.ne
  have hN : n746359 w u ≠ 0 := by
    intro h
    have := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)
    rw [show Finset.univ.sup (fun i => w (u i)) = n746359 w u from rfl, h] at this
    exact (w.ne_zero_iff.mpr (hNonzero 0)) (le_antisymm this zero_le)
  obtain ⟨i, j, hij⟩ := hu.exists_nondegenerate_index
  have eq_zero_of_vanishing : logDeriv2 D (u i / u j) ≠ 0 := div_ne_zero hij (div_ne_zero (hNonzero i) (hNonzero j))
  have hpp : pp D w u i j ≠ 0 := by
    rw [pp]
    exact div_ne_zero ((w.ne_zero_iff).mpr
      (mul_ne_zero (mul_ne_zero (hNonzero i) (hNonzero j)) (pow_ne_zero 7 eq_zero_of_vanishing))) (pow_ne_zero 2 hN)
  exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hpp)
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j)))

theorem exists_two_complementary_indices : ∀ a b : Fin 4, a ≠ b → ∃ c d : Fin 4, c ≠ a ∧ d ≠ a ∧ c ≠ b ∧
    d ≠ b ∧ c ≠ d := by
  decide

theorem exists_swap_realizing_pairing : ∀ a b c d : Fin 4, b ≠ a → c ≠ a → d ≠ a → b ≠ c → b ≠ d →
    c ≠ d → ∃ i : Fin 3,
      (swap 1 i.succ 0 = a ∧ swap 1 i.succ 1 = b ∨ swap 1 i.succ 0 = b ∧ swap 1 i.succ 1 = a ∨
        swap 1 i.succ 0 = c ∧ swap 1 i.succ 1 = d ∨ swap 1 i.succ 0 = d ∧ swap 1 i.succ 1 = c) ∧
      (swap 1 i.succ 2 = a ∧ swap 1 i.succ 3 = b ∨ swap 1 i.succ 2 = b ∧ swap 1 i.succ 3 = a ∨
        swap 1 i.succ 2 = c ∧ swap 1 i.succ 3 = d ∨ swap 1 i.succ 2 = d ∧ swap 1 i.succ 3 = c) := by
  decide

theorem false_of_two_submaximal_coords {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : NondegenerateSolution D u) (w : Valuation F Γ) (hDataZ : ¬ HasSubmaximalPairing D w u) {a b : Fin 4}
    (hab : a ≠ b) (ha : w (u a) < n746359 w u) (hb : w (u b) < n746359 w u) : False := by
  have hNonzero := hu.ne
  have hNPos : 0 < n746359 w u := lt_of_le_of_lt zero_le ha
  have hle : ∀ k, w (u k) ≤ n746359 w u := fun k =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ k)
  obtain ⟨c, d, hca, hda, hcb, hdb, hcd⟩ := exists_two_complementary_indices a b hab
  have hsum : u a + u b + u c + u d = 0 := by
    have hU : (Finset.univ : Finset (Fin 4)) = {a, b, c, d} := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact fin_four_exhaustive a b c d x hab.symm hca hda hcb.symm hdb.symm hcd
    have := hu.eq
    rw [hU, Finset.sum_insert (by simp [hab, hca.symm, hda.symm]),
      Finset.sum_insert (by simp [hcb.symm, hdb.symm]), Finset.sum_insert (by simp [hcd]),
      Finset.sum_singleton] at this
    linear_combination this
  obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (u i))
  have hm' : n746359 w u = w (u m) := hm
  have imported_bound_spec : ¬ (w (u c) < n746359 w u ∧ w (u d) < n746359 w u) := by
    rintro ⟨hc, hd⟩
    rcases fin_four_exhaustive a b c d m hab.symm hca hda hcb.symm hdb.symm hcd with
      rfl | rfl | rfl | rfl
    · exact ha.ne hm'.symm
    · exact hb.ne hm'.symm
    · exact hc.ne hm'.symm
    · exact hd.ne hm'.symm
  have hc : w (u c) = n746359 w u := by
    refine le_antisymm (hle c) (not_lt.mp fun hc => imported_bound_spec ⟨hc, ?_⟩)
    have e : u d = -(u a + u b + u c) := by linear_combination hsum
    rw [e, Valuation.map_neg]
    exact w.map_add_lt (w.map_add_lt ha hb) hc
  have hd : w (u d) = n746359 w u := by
    refine le_antisymm (hle d) (not_lt.mp fun hd => imported_bound_spec ⟨?_, hd⟩)
    have e : u c = -(u a + u b + u d) := by linear_combination hsum
    rw [e, Valuation.map_neg]
    exact w.map_add_lt (w.map_add_lt ha hb) hd
  have hep := pair_max_pos D u hu w
  have hPairPowBound : ∀ p q : Fin 4, w (u p * u q * logDeriv2 D (u p / u q) ^ 7) ≤ f670928 D w u * n746359 w u ^ 2 :=
    fun p q => (div_le_iff₀ (pow_pos hNPos 2)).mp
      (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (p, q)))
  obtain ⟨hAB, hCD⟩ := paired_weights_lt_of_two_small D w (u ∘ ![a, b, c, d]) (n746359 w u) (f670928 D w u)
    (by simpa using hsum) (fun i => hNonzero _) (by simpa using ha) (by simpa using hb)
    (by simpa using hc) (by simpa using hd) hep (fun i j => hPairPowBound _ _)
  have hAB' : pp D w u a b < f670928 D w u := by
    rw [pp, div_lt_iff₀ (pow_pos hNPos 2)]
    simpa using hAB
  have hPairAux12 : pp D w u c d < f670928 D w u := by
    rw [pp, div_lt_iff₀ (pow_pos hNPos 2)]
    simpa using hCD
  have hP : ∀ x y : Fin 4, (x = a ∧ y = b ∨ x = b ∧ y = a ∨ x = c ∧ y = d ∨ x = d ∧ y = c) →
      pp D w u x y < f670928 D w u := by
    rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hAB'
    · rw [pp_comm_of_nonzero D w u hNonzero]
      exact hAB'
    · exact hPairAux12
    · rw [pp_comm_of_nonzero D w u hNonzero]
      exact hPairAux12
  obtain ⟨i, hPair2, h23⟩ := exists_swap_realizing_pairing a b c d hab.symm hca hda hcb.symm hdb.symm hcd
  refine hDataZ ⟨i, ?_⟩
  show max (pp D w (permutePairing i u) 0 1) (pp D w (permutePairing i u) 2 3) < f670928 D w u
  rw [pp_fine_coordinates, pp_fine_coordinates]
  exact max_lt (hP _ _ hPair2) (hP _ _ h23)

theorem pp_comp_perm {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (ρ : Perm (Fin 4)) (x y : Fin 4) :
    pp D w (u ∘ ρ) x y = pp D w u (ρ x) (ρ y) := by
  rw [pp, coord_max_comp_perm]
  rfl

theorem pair_max_comp_perm {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (ρ : Perm (Fin 4)) :
    f670928 D w (u ∘ ρ) = f670928 D w u := by
  unfold f670928
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [pp_comp_perm]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (ρ c.1, ρ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ ρ) c.1 c.2)
      (Finset.mem_univ (ρ.symm c.1, ρ.symm c.2))
    simpa [pp_comp_perm] using this

theorem permuted_pairing_not_submaximal {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : NondegenerateSolution D u) (w : Valuation F Γ)
    (hDataZ : ¬ HasSubmaximalPairing D w u) (ρ : Perm (Fin 4)) : ¬ o153732 D w (u ∘ ρ) < f670928 D w u := by
  intro h
  have hNonzero := hu.ne
  have hPair2 : pp D w u (ρ 0) (ρ 1) < f670928 D w u :=
    lt_of_le_of_lt (by rw [← pp_comp_perm]; exact le_max_left _ _) h
  have h23 : pp D w u (ρ 2) (ρ 3) < f670928 D w u :=
    lt_of_le_of_lt (by rw [← pp_comp_perm]; exact le_max_right _ _) h
  have hP : ∀ x y : Fin 4, (x = ρ 0 ∧ y = ρ 1 ∨ x = ρ 1 ∧ y = ρ 0 ∨ x = ρ 2 ∧ y = ρ 3 ∨
      x = ρ 3 ∧ y = ρ 2) → pp D w u x y < f670928 D w u := by
    rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hPair2
    · rw [pp_comm_of_nonzero D w u hNonzero]
      exact hPair2
    · exact h23
    · rw [pp_comm_of_nonzero D w u hNonzero]
      exact h23
  have hinj : ∀ x y : Fin 4, x ≠ y → ρ x ≠ ρ y := fun x y h => ρ.injective.ne h
  obtain ⟨i, hValRatio, hDiffPowLt⟩ := exists_swap_realizing_pairing (ρ 0) (ρ 1) (ρ 2) (ρ 3) (hinj 1 0 (by decide))
    (hinj 2 0 (by decide)) (hinj 3 0 (by decide)) (hinj 1 2 (by decide)) (hinj 1 3 (by decide))
    (hinj 2 3 (by decide))
  refine hDataZ ⟨i, ?_⟩
  show max (pp D w (permutePairing i u) 0 1) (pp D w (permutePairing i u) 2 3) < f670928 D w u
  rw [pp_fine_coordinates, pp_fine_coordinates]
  exact max_lt (hP _ _ hValRatio) (hP _ _ hDiffPowLt)

theorem total_radius_eq_pair_max_pow {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (w : Valuation F Γ) (δ : F → F)
    (hDataZ : ¬ HasSubmaximalPairing D w u) (hIndexJ : ∀ k, normalizedRankWeight D w δ (u ∘ swap 0 k) ≤ f670928 D w u) :
    pairingGrowth D w δ u = f670928 D w u ^ 14 := by
  unfold pairingGrowth
  rw [dif_neg hDataZ, max_eq_left (Finset.sup_le fun k _ => hIndexJ k)]

theorem weighted_log_height_lt {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : NondegenerateSolution D u) (w : Valuation F Γ) (δ q : F → F)
    (hSetAux : ActiveKeysBounded D w δ q u) (hDataZ : ¬ HasSubmaximalPairing D w u) (hIndexJ : ∀ k, normalizedRankWeight D w δ (u ∘ swap 0 k) ≤ f670928 D w u)
    (σ : Perm (Fin 4)) (hσ : w (u (σ 0)) = n746359 w u) :
    w ((∏ i, u i) ^ 2 * auxiliaryExpression D δ q (u ∘ σ) ^ 7) < f670928 D w u ^ 2 * n746359 w u ^ 8 := by
  have hNonzero := hu.ne
  have hN : 0 < n746359 w u := by
    rw [← hσ]
    exact pos_iff_ne_zero.mpr ((w.ne_zero_iff).mpr (hNonzero _))
  have hIs : IsAdmissibleAuxiliaryValue D w δ q (u ∘ σ) (auxiliaryExpression D δ q (u ∘ σ) / (u ∘ σ) 0) := by
    refine Or.inr ⟨fun i hN' => ?_, Or.inl ⟨by rw [coord_max_comp_perm]; exact hσ, rfl⟩⟩
    have h1 := hN'.1
    have e : permutePairing i (u ∘ σ) = u ∘ ⇑(σ * swap 1 i.succ) := rfl
    rw [e, pair_max_comp_perm] at h1
    exact permuted_pairing_not_submaximal D u hu w hDataZ _ h1
  have hl := hSetAux σ _ hIs
  rw [total_radius_eq_pair_max_pow D u w δ hDataZ hIndexJ, nu2, show f670928 D w u ^ 14 = (f670928 D w u ^ 2) ^ 7 by
    rw [← pow_mul]] at hl
  have hl' := (pow_lt_pow_iff_left₀ zero_le zero_le (by norm_num)).mp hl
  have hProdBound : ∏ i, (u ∘ σ) i = ∏ i, u i := Equiv.prod_comp σ u
  rw [hProdBound] at hl'
  have hu0 : w ((u ∘ σ) 0) = n746359 w u := hσ
  have e2 : (∏ i, u i) ^ 2 * (auxiliaryExpression D δ q (u ∘ σ) / (u ∘ σ) 0) ^ 7 / (u ∘ σ) 0 =
      (∏ i, u i) ^ 2 * auxiliaryExpression D δ q (u ∘ σ) ^ 7 / (u ∘ σ) 0 ^ 8 := by
    have := hNonzero (σ 0)
    simp only [Function.comp_apply]
    field_simp
  rw [e2, map_div₀, map_pow, hu0, div_lt_iff₀ (pow_pos hN 8)] at hl'
  exact hl'

def cyclicLogDet {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (A B C : F) : F :=
  δ A / A * logDeriv2 D B - δ B / B * logDeriv2 D A + δ B / B * logDeriv2 D C - δ C / C * logDeriv2 D B +
    δ C / C * logDeriv2 D A - δ A / A * logDeriv2 D C

theorem half_symbol_cyclic_det_error_le {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : IsApproximateDerivation2 2 w δ) (h2 : w 2 ≠ 0)
    {A B C : F} (hNonneg : A ≠ 0) (hB0 : B ≠ 0) (hCNonneg : C ≠ 0) :
    w (halfSymbol D δ (A / C) (B / C) - cyclicLogDet D δ A B C / 2) ≤
      max (w (logDeriv2 D (A / C))) (w (logDeriv2 D (B / C))) := by
  have hPow20 : (2 : F) ≠ 0 := fun h => h2 (by rw [h, map_zero])
  set hKPow := δ A - A / C * δ C - C * δ (A / C) with hEEq4
  set E2 := δ B - B / C * δ C - C * δ (B / C) with hE2Def
  have hEBound : w hKPow ≤ w 2 * w A := by
    have := hA.mul (A / C) C
    rw [div_mul_cancel₀ A hCNonneg, map_div₀, div_mul_cancel₀ _ ((w.ne_zero_iff).mpr hCNonneg)] at this
    simpa [hEEq4] using this
  have hTwoLeE : w E2 ≤ w 2 * w B := by
    have := hA.mul (B / C) C
    rw [div_mul_cancel₀ B hCNonneg, map_div₀, div_mul_cancel₀ _ ((w.ne_zero_iff).mpr hCNonneg)] at this
    simpa [hE2Def] using this
  have auxiliaryBlockCompatibility : halfSymbol D δ (A / C) (B / C) - cyclicLogDet D δ A B C / 2 =
      (-(hKPow / A) * logDeriv2 D (B / C) + E2 / B * logDeriv2 D (A / C)) / 2 := by
    have hdBound : δ (A / C) = (δ A - A / C * δ C - hKPow) / C := by
      rw [hEEq4]
      field_simp
      ring
    have hBBound2 : δ (B / C) = (δ B - B / C * δ C - E2) / C := by
      rw [hE2Def]
      field_simp
      ring
    simp only [halfSymbol, symbol, cyclicLogDet, logDeriv2, Derivation.leibniz_div, smul_eq_mul, hdBound, hBBound2]
    field_simp
    ring
  rw [auxiliaryBlockCompatibility, map_div₀, div_le_iff₀ (pos_iff_ne_zero.mpr h2)]
  refine (w.map_add _ _).trans (max_le ?_ ?_)
  · rw [map_mul, Valuation.map_neg, map_div₀]
    calc w hKPow / w A * w (logDeriv2 D (B / C)) ≤ w 2 * w (logDeriv2 D (B / C)) := by
          gcongr
          rw [div_le_iff₀ (pos_iff_ne_zero.mpr ((w.ne_zero_iff).mpr hNonneg))]
          exact hEBound
      _ ≤ max (w (logDeriv2 D (A / C))) (w (logDeriv2 D (B / C))) * w 2 := by
          rw [mul_comm]
          gcongr
          exact le_max_right _ _
  · rw [map_mul, map_div₀]
    calc w E2 / w B * w (logDeriv2 D (A / C)) ≤ w 2 * w (logDeriv2 D (A / C)) := by
          gcongr
          rw [div_le_iff₀ (pos_iff_ne_zero.mpr ((w.ne_zero_iff).mpr hB0))]
          exact hTwoLeE
      _ ≤ max (w (logDeriv2 D (A / C))) (w (logDeriv2 D (B / C))) * w 2 := by
          rw [mul_comm]
          gcongr
          exact le_max_left _ _

theorem swap_zero_tail_perm_cases : ∀ m p a j : Fin 4, p ≠ m → a ≠ m → j ≠ m → p ≠ a → p ≠ j →
    a ≠ j →
    (swap 0 m 1 = p ∧ swap 0 m 2 = a ∧ swap 0 m 3 = j) ∨
    (swap 0 m 1 = a ∧ swap 0 m 2 = j ∧ swap 0 m 3 = p) ∨
    (swap 0 m 1 = j ∧ swap 0 m 2 = p ∧ swap 0 m 3 = a) ∨
    (swap 0 m 1 = a ∧ swap 0 m 2 = p ∧ swap 0 m 3 = j) ∨
    (swap 0 m 1 = p ∧ swap 0 m 2 = j ∧ swap 0 m 3 = a) ∨
    (swap 0 m 1 = j ∧ swap 0 m 2 = a ∧ swap 0 m 3 = p) := by
  decide

theorem half_symbol_bound_of_swap_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : IsApproximateDerivation2 2 w δ) (h2 : w 2 ≠ 0)
    (u : Fin 4 → F) (hNonzero : ∀ i, u i ≠ 0) (Ω : Γ) (hOmegaPos : ∀ x y, w (logDeriv2 D (u x / u y)) ≤ Ω)
    (m p a j : Fin 4) (hpPow : p ≠ m) (ham : a ≠ m) (hjm : j ≠ m) (hpa : p ≠ a) (hpj : p ≠ j)
    (haj : a ≠ j)
    (hjk : w (halfSymbol D δ (u (swap 0 m 1) / u (swap 0 m 3)) (u (swap 0 m 2) / u (swap 0 m 3))) ≤ Ω) :
    w (halfSymbol D δ (u p / u j) (u a / u j)) ≤ Ω := by
  have hHalf2 : ∀ A B C : Fin 4, w (halfSymbol D δ (u A / u C) (u B / u C)) ≤ Ω →
      w (cyclicLogDet D δ (u A) (u B) (u C) / 2) ≤ Ω := by
    intro A B C hj
    have hn := half_symbol_cyclic_det_error_le D w δ hA h2 (hNonzero A) (hNonzero B) (hNonzero C)
    have e : cyclicLogDet D δ (u A) (u B) (u C) / 2 = halfSymbol D δ (u A / u C) (u B / u C) -
        (halfSymbol D δ (u A / u C) (u B / u C) - cyclicLogDet D δ (u A) (u B) (u C) / 2) := by ring
    rw [e]
    refine (w.map_sub _ _).trans (max_le hj (hn.trans (max_le (hOmegaPos _ _) (hOmegaPos _ _))))
  have hw : ∀ x : F, w (-x / 2) = w (x / 2) := fun x => by rw [neg_div, Valuation.map_neg]
  have hΦ : w (cyclicLogDet D δ (u p) (u a) (u j) / 2) ≤ Ω := by
    rcases swap_zero_tail_perm_cases m p a j hpPow ham hjm hpa hpj haj with
      ⟨h1, h2', h3⟩ | ⟨h1, h2', h3⟩ | ⟨h1, h2', h3⟩ | ⟨h1, h2', h3⟩ | ⟨h1, h2', h3⟩ |
        ⟨h1, h2', h3⟩ <;>
      rw [h1, h2', h3] at hjk <;> have hh := hHalf2 _ _ _ hjk
    · exact hh
    · rwa [show cyclicLogDet D δ (u a) (u j) (u p) = cyclicLogDet D δ (u p) (u a) (u j) by
        unfold cyclicLogDet; ring] at hh
    · rwa [show cyclicLogDet D δ (u j) (u p) (u a) = cyclicLogDet D δ (u p) (u a) (u j) by
        unfold cyclicLogDet; ring] at hh
    · rwa [show cyclicLogDet D δ (u a) (u p) (u j) = -cyclicLogDet D δ (u p) (u a) (u j) by
        unfold cyclicLogDet; ring, hw] at hh
    · rwa [show cyclicLogDet D δ (u p) (u j) (u a) = -cyclicLogDet D δ (u p) (u a) (u j) by
        unfold cyclicLogDet; ring, hw] at hh
    · rwa [show cyclicLogDet D δ (u j) (u a) (u p) = -cyclicLogDet D δ (u p) (u a) (u j) by
        unfold cyclicLogDet; ring, hw] at hh
  have hn := half_symbol_cyclic_det_error_le D w δ hA h2 (hNonzero p) (hNonzero a) (hNonzero j)
  have e : halfSymbol D δ (u p / u j) (u a / u j) = cyclicLogDet D δ (u p) (u a) (u j) / 2 +
      (halfSymbol D δ (u p / u j) (u a / u j) - cyclicLogDet D δ (u p) (u a) (u j) / 2) := by ring
  rw [e]
  exact (w.map_add _ _).trans (max_le hΦ (hn.trans (max_le (hOmegaPos _ _) (hOmegaPos _ _))))

theorem log_deriv_reciprocal_ratio {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    logDeriv2 D (h / g) = -logDeriv2 D (g / h) := by
  simp only [logDeriv2, Derivation.leibniz_div, smul_eq_mul]
  field_simp
  ring

theorem matched_basic_comp_perm {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : NondegenerateSolution D u) (σ : Perm (Fin 4)) :
    NondegenerateSolution D (u ∘ σ) where
  eq := by rw [← hu.eq]; exact Equiv.sum_comp σ u
  ne i := hu.ne _
  off i j h := hu.off _ _ (σ.injective.ne h)
  exists_nondegenerate_index := by
    obtain ⟨i, j, h⟩ := hu.exists_nondegenerate_index
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem eq_of_distinct_tuple_eq : ∀ k l a j : Fin 4, k ≠ l → k ≠ a → k ≠ j → l ≠ a → l ≠ j → a ≠ j →
    ∀ x y : Fin 4, ![k, l, a, j] x = ![k, l, a, j] y → x = y := by
  intro k l a j h1 h2 h3 h4 h5 h6 x y hxy
  fin_cases x <;> fin_cases y <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three] at hxy ⊢ <;>
    first | rfl | exact absurd hxy ‹_› | exact absurd hxy.symm ‹_›

theorem valuation_prod_of_three_maximal {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (a : Fin 4)
    (hDistBound : ∀ k, k ≠ a → w (u k) = n746359 w u) : w (∏ i, u i) = w (u a) * n746359 w u ^ 3 := by
  rw [map_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
  congr 1
  rw [Finset.prod_congr rfl fun k hk => hDistBound k (Finset.ne_of_mem_erase hk), Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]

theorem false_of_dominant_ratio_log_deriv {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (v : Fin 4 → F) (N Ω : Γ)
    (h2 : w 2 < 1) (hN : 0 < N) (hOmegaPos : 0 < Ω)
    (h0 : w (v 0) = N) (h1 : w (v 1) = N) (h3 : w (v 3) = N)
    (hBound23_2 : w (logDeriv2 D (v 2 / v 3)) = Ω) (hBlock01Bound : w (logDeriv2 D (v 0 / v 1)) < Ω)
    (hBound13_3 : w (logDeriv2 D (v 1 / v 3)) ≤ Ω) (hBound03_2 : w (logDeriv2 D (v 0 / v 3)) ≤ Ω)
    (hj1 : w (halfSymbol D δ (v 1 / v 3) (v 2 / v 3)) ≤ Ω) (hj0 : w (halfSymbol D δ (v 0 / v 3) (v 2 / v 3)) ≤ Ω)
    (hLower : w (auxiliaryExpression D δ q v) < Ω ^ 2) (hhNonneg2 : w (auxiliaryExpression D δ q (v ∘ swap 0 1)) < Ω ^ 2)
    (hK : w (v 1 ^ 2 * auxiliaryExpression D δ q v + v 0 ^ 2 * auxiliaryExpression D δ q (v ∘ swap 0 1) -
        v 0 * v 1 * logDeriv2 D (v 2 / v 3) * sumLogDerivRatios D v) ≤
      w 2 * max (max (w (v 1) * size D w δ (v 1 / v 3) (v 2 / v 3))
        (w (v 0) * size D w δ (v 0 / v 3) (v 2 / v 3))) (w (v 3 * logDeriv2 D (v 2 / v 3))) ^ 2) :
    False := by
  have hZeroOff : w (sumLogDerivRatios D v) = Ω := by
    unfold sumLogDerivRatios
    rw [w.map_add_eq_of_lt_right (hBlock01Bound.trans_eq hBound23_2.symm), hBound23_2]
  have hP : w (v 0 * v 1 * logDeriv2 D (v 2 / v 3) * sumLogDerivRatios D v) = (N * Ω) ^ 2 := by
    rw [map_mul, map_mul, map_mul, h0, h1, hBound23_2, hZeroOff, pow_two]
    ac_rfl
  have hX1 : w (v 1 ^ 2 * auxiliaryExpression D δ q v) < (N * Ω) ^ 2 := by
    rw [map_mul, map_pow, h1, mul_pow]
    exact mul_lt_mul_of_pos_left hLower (pow_pos hN 2)
  have hXZero : w (v 0 ^ 2 * auxiliaryExpression D δ q (v ∘ swap 0 1)) < (N * Ω) ^ 2 := by
    rw [map_mul, map_pow, h0, mul_pow]
    exact mul_lt_mul_of_pos_left hhNonneg2 (pow_pos hN 2)
  have hLHS : w (v 1 ^ 2 * auxiliaryExpression D δ q v + v 0 ^ 2 * auxiliaryExpression D δ q (v ∘ swap 0 1) -
      v 0 * v 1 * logDeriv2 D (v 2 / v 3) * sumLogDerivRatios D v) = (N * Ω) ^ 2 := by
    rw [Valuation.map_sub_eq_of_lt_right _ ((w.map_add_lt hX1 hXZero).trans_eq hP.symm), hP]
  have hs1 : size D w δ (v 1 / v 3) (v 2 / v 3) ≤ Ω := max_le hj1 (max_le hBound13_3 hBound23_2.le)
  have hs0 : size D w δ (v 0 / v 3) (v 2 / v 3) ≤ Ω := max_le hj0 (max_le hBound03_2 hBound23_2.le)
  have hM : max (max (w (v 1) * size D w δ (v 1 / v 3) (v 2 / v 3))
      (w (v 0) * size D w δ (v 0 / v 3) (v 2 / v 3))) (w (v 3 * logDeriv2 D (v 2 / v 3))) ≤ N * Ω := by
    refine max_le (max_le ?_ ?_) ?_
    · rw [h1]
      exact mul_le_mul' le_rfl hs1
    · rw [h0]
      exact mul_le_mul' le_rfl hs0
    · rw [map_mul, h3, hBound23_2]
  have hlt : w 2 * max (max (w (v 1) * size D w δ (v 1 / v 3) (v 2 / v 3))
      (w (v 0) * size D w δ (v 0 / v 3) (v 2 / v 3))) (w (v 3 * logDeriv2 D (v 2 / v 3))) ^ 2 <
      (N * Ω) ^ 2 :=
    calc _ ≤ w 2 * (N * Ω) ^ 2 := mul_le_mul' le_rfl (pow_le_pow_left' hM 2)
      _ < 1 * (N * Ω) ^ 2 := mul_lt_mul_of_pos_right h2 (pow_pos (mul_pos hN hOmegaPos) 2)
      _ = (N * Ω) ^ 2 := one_mul _
  rw [hLHS] at hK
  exact absurd hK (not_le.mpr hlt)

theorem pp_lt_of_one_small_coord (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : NondegenerateSolution D u)
    (w : Valuation F Γ) (δ q : F → F) (h2 : w 2 < 1) (hA : IsApproximateDerivation2 2 w δ) (hF : QuadraticCorrectionBounds w δ q)
    (hSetAux : ActiveKeysBounded D w δ q u) (hDataZ : ¬ HasSubmaximalPairing D w u)
    (hIndexJ : ∀ k, normalizedRankWeight D w δ (u ∘ swap 0 k) ≤ f670928 D w u) (a : Fin 4)
    (hDistBound : ∀ k, k ≠ a → w (u k) = n746359 w u) (ha : w (u a) < n746359 w u) (j : Fin 4)
    (hj : j ≠ a) : pp D w u a j < f670928 D w u := by
  have hNonzero := hu.ne
  have hN : 0 < n746359 w u := lt_of_le_of_lt zero_le ha
  have hep := pair_max_pos D u hu w
  have hua : 0 < w (u a) := pos_iff_ne_zero.mpr ((w.ne_zero_iff).mpr (hNonzero a))
  have hTwoNe2 : (2 : F) ≠ 0 := by
    have := (map_ne_zero (algebraMap K F)).mpr (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at this
  have hLeftNeZero : w 2 ≠ 0 := (w.ne_zero_iff).mpr hTwoNe2
  obtain ⟨symbolOrMinorSize, hjs, hOrderBound2⟩ := (Finset.univ.filter fun i : Fin 4 => i ≠ a).exists_max_image
    (fun i => w (logDeriv2 D (u a / u i))) ⟨j, by simp [hj]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hjs hOrderBound2
  have hmono : ∀ i, i ≠ a → pp D w u a i ≤ pp D w u a symbolOrMinorSize := by
    intro i hi
    rw [pp, pp, div_le_iff₀ (pow_pos hN 2), div_mul_cancel₀ _ (pow_ne_zero 2 hN.ne')]
    rw [map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, hDistBound i hi, hDistBound symbolOrMinorSize hjs]
    exact mul_le_mul' le_rfl (pow_le_pow_left' (hOrderBound2 i hi) 7)
  refine lt_of_le_of_lt (hmono j hj) ?_
  by_contra hcon
  rw [not_lt] at hcon
  set Ω := w (logDeriv2 D (u a / u symbolOrMinorSize)) with hOmegaDef
  have hE : f670928 D w u * n746359 w u ≤ w (u a) * Ω ^ 7 := by
    have h1 := hcon
    rw [pp, le_div_iff₀ (pow_pos hN 2), map_mul, map_mul, map_pow, hDistBound symbolOrMinorSize hjs] at h1
    refine le_of_mul_le_mul_right ?_ hN
    calc f670928 D w u * n746359 w u * n746359 w u = f670928 D w u * n746359 w u ^ 2 := by rw [pow_two, mul_assoc]
      _ ≤ w (u a) * n746359 w u * Ω ^ 7 := h1
      _ = w (u a) * Ω ^ 7 * n746359 w u := by ac_rfl
  have hAbsPos2 : 0 < Ω := by
    refine pos_iff_ne_zero.mpr fun h0 => ?_
    rw [h0, zero_pow (by norm_num), mul_zero] at hE
    exact (mul_pos hep hN).ne' (le_antisymm hE zero_le)
  have hfp : ∀ k l, k ≠ a → l ≠ a → pp D w u k l = w (logDeriv2 D (u k / u l)) ^ 7 := by
    intro k l hk hl
    rw [pp, map_mul, map_mul, map_pow, hDistBound k hk, hDistBound l hl, ← pow_two,
      mul_div_cancel_left₀ _ (pow_ne_zero 2 hN.ne')]
  have hBlockLtOff : ∀ k l, k ≠ a → l ≠ a → w (logDeriv2 D (u k / u l)) < Ω := by
    intro k l hk hl
    have h1 : w (logDeriv2 D (u k / u l)) ^ 7 * n746359 w u < Ω ^ 7 * n746359 w u := by
      calc w (logDeriv2 D (u k / u l)) ^ 7 * n746359 w u ≤ f670928 D w u * n746359 w u := by
            rw [← hfp k l hk hl]
            exact mul_le_mul' (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
              (Finset.mem_univ (k, l))) le_rfl
        _ ≤ w (u a) * Ω ^ 7 := hE
        _ < n746359 w u * Ω ^ 7 := mul_lt_mul_of_pos_right ha (pow_pos hAbsPos2 7)
        _ = Ω ^ 7 * n746359 w u := mul_comm _ _
    exact (pow_lt_pow_iff_left₀ zero_le zero_le (by norm_num)).mp
      (lt_of_mul_lt_mul_right h1 zero_le)
  have hBlockLe2 : ∀ x y, w (logDeriv2 D (u x / u y)) ≤ Ω := by
    intro x y
    by_cases hx : x = a
    · by_cases hy : y = a
      · rw [hx, hy]
        simp [logDeriv2, div_self (hNonzero a)]
      · rw [hx]
        exact hOrderBound2 y hy
    · by_cases hy : y = a
      · rw [hy, log_deriv_reciprocal_ratio D (hNonzero a) (hNonzero x), Valuation.map_neg]
        exact hOrderBound2 x hx
      · exact (hBlockLtOff x y hx hy).le
  obtain ⟨k, l, hka, hla, hkj, hlj, hCeil⟩ := exists_two_complementary_indices a symbolOrMinorSize (Ne.symm hjs)
  have hProdBound := valuation_prod_of_three_maximal w u a hDistBound
  have hRankLeOff : ∀ m, m ≠ a →
      w (halfSymbol D δ (u (swap 0 m 1) / u (swap 0 m 3)) (u (swap 0 m 2) / u (swap 0 m 3))) ≤ Ω := by
    intro m hm
    have h1 := hIndexJ m
    rw [normalizedRankWeight, coord_max_comp_perm, div_le_iff₀ (pow_pos hN 4), map_mul, map_pow,
      show ∏ i, (u ∘ swap 0 m) i = ∏ i, u i from Equiv.prod_comp _ u, hProdBound] at h1
    have h2' : w (halfSymbol D δ (u (swap 0 m 1) / u (swap 0 m 3)) (u (swap 0 m 2) / u (swap 0 m 3))) ^ 7 *
        (w (u a) * n746359 w u ^ 3) ≤ Ω ^ 7 * (w (u a) * n746359 w u ^ 3) := by
      calc _ = w (u a) * n746359 w u ^ 3 *
            w (halfSymbol D δ (u (swap 0 m 1) / u (swap 0 m 3)) (u (swap 0 m 2) / u (swap 0 m 3))) ^ 7 :=
            mul_comm _ _
        _ ≤ f670928 D w u * n746359 w u ^ 4 := h1
        _ = f670928 D w u * n746359 w u * n746359 w u ^ 3 := by rw [pow_succ' _ 3, mul_assoc]
        _ ≤ w (u a) * Ω ^ 7 * n746359 w u ^ 3 := mul_le_mul' hE le_rfl
        _ = Ω ^ 7 * (w (u a) * n746359 w u ^ 3) := by ac_rfl
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp
      (le_of_mul_le_mul_right h2' (mul_pos hua (pow_pos hN 3)))
  have hjl := half_symbol_bound_of_swap_bound D w δ hA hLeftNeZero u hNonzero Ω hBlockLe2 k l a symbolOrMinorSize hCeil.symm hka.symm
    hkj.symm hla hlj (Ne.symm hjs) (hRankLeOff k hka)
  have hjk := half_symbol_bound_of_swap_bound D w δ hA hLeftNeZero u hNonzero Ω hBlockLe2 l k a symbolOrMinorSize hCeil hla.symm
    hlj.symm hka hkj (Ne.symm hjs) (hRankLeOff l hla)
  have hBoundAux5 : ∀ σ : Perm (Fin 4), w (u (σ 0)) = n746359 w u → w (auxiliaryExpression D δ q (u ∘ σ)) < Ω ^ 2 := by
    intro σ hσ
    have h1 := weighted_log_height_lt D u hu w δ q hSetAux hDataZ hIndexJ σ hσ
    rw [map_mul, map_pow, map_pow, hProdBound] at h1
    have h3 : w (auxiliaryExpression D δ q (u ∘ σ)) ^ 7 * (w (u a) * n746359 w u ^ 3) ^ 2 <
        (Ω ^ 2) ^ 7 * (w (u a) * n746359 w u ^ 3) ^ 2 := by
      calc _ = (w (u a) * n746359 w u ^ 3) ^ 2 * w (auxiliaryExpression D δ q (u ∘ σ)) ^ 7 := mul_comm _ _
        _ < f670928 D w u ^ 2 * n746359 w u ^ 8 := h1
        _ = (f670928 D w u * n746359 w u ^ 4) ^ 2 := by rw [mul_pow, ← pow_mul]
        _ ≤ (w (u a) * Ω ^ 7 * n746359 w u ^ 3) ^ 2 := by
            refine pow_le_pow_left' ?_ 2
            calc f670928 D w u * n746359 w u ^ 4 = f670928 D w u * n746359 w u * n746359 w u ^ 3 := by
                  rw [pow_succ' _ 3, mul_assoc]
              _ ≤ w (u a) * Ω ^ 7 * n746359 w u ^ 3 := mul_le_mul' hE le_rfl
        _ = (Ω ^ 2) ^ 7 * (w (u a) * n746359 w u ^ 3) ^ 2 := by
            rw [pow_right_comm, ← mul_pow]
            congr 1
            ac_rfl
    exact (pow_lt_pow_iff_left₀ zero_le zero_le (by norm_num)).mp
      (lt_of_mul_lt_mul_right h3 zero_le)
  have hi1 := eq_of_distinct_tuple_eq k l a symbolOrMinorSize hCeil hka hkj hla hlj (Ne.symm hjs)
  have hDivUpper := eq_of_distinct_tuple_eq l k a symbolOrMinorSize hCeil.symm hla hlj hka hkj (Ne.symm hjs)
  set σ1 := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hi1) with hσ1
  set σ2 := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hDivUpper) with hσ2
  have e0 : (u ∘ σ1) 0 = u k := rfl
  have e1 : (u ∘ σ1) 1 = u l := rfl
  have e2 : (u ∘ σ1) 2 = u a := rfl
  have e3 : (u ∘ σ1) 3 = u symbolOrMinorSize := rfl
  have hSwapComp : (u ∘ σ1) ∘ swap 0 1 = u ∘ σ2 := by
    funext i
    fin_cases i <;> rfl
  have hK := (hL.1.2.2.1 K F D (u ∘ σ1) (matched_basic_comp_perm D u hu σ1) w δ q h2 hA hF
    (by rw [coord_max_comp_perm, e3]; exact hDistBound symbolOrMinorSize hjs)).2
  rw [hSwapComp] at hK
  refine false_of_dominant_ratio_log_deriv D w δ q (u ∘ σ1) (n746359 w u) Ω h2 hN hAbsPos2
    (by rw [e0]; exact hDistBound k hka) (by rw [e1]; exact hDistBound l hla) (by rw [e3]; exact hDistBound symbolOrMinorSize hjs)
    (by rw [e2, e3]) (by rw [e0, e1]; exact hBlockLtOff k l hka hla) (by rw [e1, e3]; exact hBlockLe2 _ _)
    (by rw [e0, e3]; exact hBlockLe2 _ _) (by rw [e1, e2, e3]; exact hjl)
    (by rw [e0, e2, e3]; exact hjk) (hBoundAux5 σ1 (hDistBound k hka)) ?_ hK
  rw [hSwapComp]
  exact hBoundAux5 σ2 (hDistBound l hla)

theorem rectangle_of_not_all_maximal (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : NondegenerateSolution D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hA : IsApproximateDerivation2 2 w δ) (hF : QuadraticCorrectionBounds w δ q) (hw : ∀ g, secondaryOrder (w g) = 0)
    (hSetAux : ActiveKeysBounded D w δ q u) (hDataZ : ¬ HasSubmaximalPairing D w u) (hO : ¬ AllPairSumsBelowMax w u)
    (hIndexJ : ∀ k, normalizedRankWeight D w δ (u ∘ swap 0 k) ≤ f670928 D w u) (hUpper : ¬ ∀ k, w (u k) = n746359 w u) :
    ∃ η, ScaleCondition D w u η := by
  have hle : ∀ k, w (u k) ≤ n746359 w u := fun k =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ k)
  obtain ⟨a, ha⟩ : ∃ a, w (u a) < n746359 w u := by
    by_contra h
    push Not at h
    exact hUpper fun k => le_antisymm (hle k) (h k)
  have hDistBound : ∀ k, k ≠ a → w (u k) = n746359 w u := fun k hk =>
    le_antisymm (hle k) (not_lt.mp fun hk' => false_of_two_submaximal_coords D u hu w hDataZ hk hk' ha)
  have hp := pp_lt_of_one_small_coord hL D u hu w δ q h2 hA hF hSetAux hDataZ hIndexJ a hDistBound ha
  obtain ⟨η, hη⟩ := exists_eta_of_one_small_coord D u hu w h2 a hDistBound ha hp
  refine ⟨η, fun k hk => pair_sum_max_of_one_small_coord w u hu.eq a hDistBound ha k hk, hη, ?_⟩
  intro k l hCeil hKLe2
  have hka : k = a ∨ l = a := by
    rcases hKLe2 with h | h
    · exact Or.inl (by_contra fun h' => h.ne (hDistBound k h'))
    · exact Or.inr (by_contra fun h' => h.ne (hDistBound l h'))
  rcases hka with rfl | rfl
  · exact hp l (Ne.symm hCeil)
  · rw [pp_comm_of_nonzero D w u hu.ne]
    exact hp k hCeil

theorem delta_one_and_neg_one_bounds {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : IsApproximateDerivation2 2 w δ) : w (δ 1) ≤ w 2 ∧ w (δ (-1)) ≤ w 2 := by
  have h0 : δ 0 = 0 := by
    have h := hA.mul 0 0
    simp only [mul_zero, zero_mul, sub_zero, map_zero] at h
    exact (Valuation.zero_iff w).mp (le_antisymm h zero_le)
  have h1 : w (δ 1) ≤ w 2 := by
    have h := hA.mul 1 1
    simp only [mul_one, one_mul, sub_self, zero_sub, Valuation.map_neg, map_one,
      Nat.cast_ofNat] at h
    exact h
  refine ⟨h1, ?_⟩
  have h := hA.add 1 (-1)
  rw [add_neg_cancel, h0, Valuation.map_neg, map_one, max_self, mul_one, Nat.cast_ofNat] at h
  have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  exact Valuation.map_sub_le w (by rwa [Valuation.map_neg]) h1

theorem delta_log_mul_error_le_two {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : IsApproximateDerivation2 2 w δ) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    w (δ (g * h) / (g * h) - δ g / g - δ h / h) ≤ w 2 := by
  have e : δ (g * h) / (g * h) - δ g / g - δ h / h =
      (δ (g * h) - g * δ h - h * δ g) / (g * h) := by
    field_simp
    ring
  have hA' := hA.mul g h
  rw [Nat.cast_ofNat] at hA'
  have hpos : 0 < w (g * h) := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (mul_ne_zero hg hh))
  rw [e, map_div₀, div_le_iff₀ hpos, map_mul]
  exact hA'

theorem symbol_neg_error_le {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hA : IsApproximateDerivation2 2 w δ) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0)
    {m : Γ} (hMaxBound : w (logDeriv2 D x) ≤ m) (hMeanBound : w (logDeriv2 D y) ≤ m) :
    w (symbol D δ (-x) (-y) - symbol D δ x y) ≤ w 2 * m := by
  have e : symbol D δ (-x) (-y) - symbol D δ x y =
      (δ (-1 * x) / (-1 * x) - δ x / x) * logDeriv2 D y -
        (δ (-1 * y) / (-1 * y) - δ y / y) * logDeriv2 D x := by
    simp only [symbol, logDeriv2, neg_one_mul, map_neg]
    field_simp
    ring
  have hl : ∀ z : F, z ≠ 0 → w (δ (-1 * z) / (-1 * z) - δ z / z) ≤ w 2 := by
    intro z hz
    have h1 := delta_log_mul_error_le_two hA (neg_ne_zero.mpr one_ne_zero) hz
    have h2 : w (δ (-1) / (-1)) ≤ w 2 := by
      rw [div_neg, div_one, Valuation.map_neg]
      exact (delta_one_and_neg_one_bounds hA).2
    have e2 : δ (-1 * z) / (-1 * z) - δ z / z =
        (δ (-1 * z) / (-1 * z) - δ (-1) / (-1) - δ z / z) + δ (-1) / (-1) := by ring
    rw [e2]
    exact Valuation.map_add_le w h1 h2
  rw [e]
  refine Valuation.map_sub_le w ?_ ?_
  · rw [map_mul]
    exact mul_le_mul' (hl x hx) hMeanBound
  · rw [map_mul]
    exact mul_le_mul' (hl y hy) hMaxBound

theorem symbol_div_inv_error_le {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hA : IsApproximateDerivation2 2 w δ) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0)
    {m : Γ} (hMaxBound : w (logDeriv2 D x) ≤ m) (hDivBlockLe : w (logDeriv2 D (y / x)) ≤ m) :
    w (symbol D δ (y / x) (1 / x) - symbol D δ x y) ≤ w 2 * m := by
  have e : symbol D δ (y / x) (1 / x) - symbol D δ x y =
      -((δ (y / x) / (y / x) - (δ y / y - δ x / x)) * logDeriv2 D x +
        (δ (1 / x) / (1 / x) + δ x / x) * logDeriv2 D (y / x)) := by
    simp only [symbol, logDeriv2, Derivation.leibniz_div, Derivation.map_one_eq_zero, smul_eq_mul]
    field_simp
    ring
  have ha : w (δ (y / x) / (y / x) - (δ y / y - δ x / x)) ≤ w 2 := by
    have h1 := delta_log_mul_error_le_two hA (div_ne_zero hy hx) hx
    rw [div_mul_cancel₀ y hx] at h1
    have e1 : δ (y / x) / (y / x) - (δ y / y - δ x / x) =
        -(δ y / y - δ (y / x) / (y / x) - δ x / x) := by ring
    rw [e1, Valuation.map_neg]
    exact h1
  have hb : w (δ (1 / x) / (1 / x) + δ x / x) ≤ w 2 := by
    have h1 := delta_log_mul_error_le_two hA (one_div_ne_zero hx) hx
    rw [one_div_mul_cancel hx] at h1
    have h2 : w (δ 1 / 1) ≤ w 2 := by
      rw [div_one]
      exact (delta_one_and_neg_one_bounds hA).1
    have e1 : δ (1 / x) / (1 / x) + δ x / x =
        δ 1 / 1 - (δ 1 / 1 - δ (1 / x) / (1 / x) - δ x / x) := by
      ring
    rw [e1]
    exact Valuation.map_sub_le w h2 h1
  rw [e, Valuation.map_neg]
  refine Valuation.map_add_le w ?_ ?_
  · rw [map_mul]
    exact mul_le_mul' ha hMaxBound
  · rw [map_mul]
    exact mul_le_mul' hb hDivBlockLe

theorem valuation_half_sub_half_le {F : Type} [Field F] {w : Valuation F Γ} (h2 : (2 : F) ≠ 0) {a b : F}
    {m : Γ} (h : w (a - b) ≤ w 2 * m) : w (a / 2 - b / 2) ≤ m := by
  have hpos : 0 < w 2 := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr h2)
  rw [← sub_div, map_div₀, div_le_iff₀ hpos, mul_comm]
  exact h

theorem distinct_triples_of_swap_and_cycle {P : Fin 4 → Fin 4 → Fin 4 → Prop}
    (hs : ∀ a b c, P a b c → P b a c)
    (hc : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → P a b c → P b c a)
    (h0 : P 1 2 3) (h1 : P 0 2 3) (h2 : P 1 0 3) (h3 : P 1 2 0) :
    ∀ a b c, a ≠ b → b ≠ c → a ≠ c → P a b c := by
  have ratio_height_double : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → P a b c →
      P b a c ∧ P b c a ∧ P c a b ∧ P a c b ∧ P c b a := by
    intro a b c hab hbc hac h
    have k1_2 := hc a b c hab hbc hac h
    have k2 := hc b c a hbc hac.symm hab.symm k1_2
    exact ⟨hs a b c h, k1_2, k2, hs c a b k2, hs b c a k1_2⟩
  obtain ⟨a0, prodB, c0, d0, e0⟩ := ratio_height_double 1 2 3 (by decide) (by decide) (by decide) h0
  obtain ⟨a1, valuation_second_log_deriv_diff_eq_one, c1, d1, e1⟩ := ratio_height_double 0 2 3 (by decide) (by decide) (by decide) h1
  obtain ⟨a2, b2, c2, d2, e2⟩ := ratio_height_double 1 0 3 (by decide) (by decide) (by decide) h2
  obtain ⟨a3, first_index_card_le_two_pow_T, finiteness_branch_of_auxiliary_results, d3, e3⟩ := ratio_height_double 1 2 0 (by decide) (by decide) (by decide) h3
  clear ratio_height_double hs hc
  intro a b c hab hbc hac
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    first | exact absurd rfl hab | exact absurd rfl hbc | exact absurd rfl hac | assumption

theorem small_of_rectangle_and_local_bounds (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : NondegenerateSolution D u) (S : DirectionalValuationSystem 2 K F D)
    (q0 : F → F) (q : S.Dir → F → F) (hB : ∃ t, IsDerivativeControlParameter2 S t) (hF0 : QuadraticCorrectionBounds S.projectedUnitValuation S.δ0 q0)
    (hF : ∀ d, QuadraticCorrectionBounds (S.w d) (S.δ d) (q d)) (hSetAux : ActiveKeysBounded D S.projectedUnitValuation S.δ0 q0 u)
    (hDataZ : ¬ HasSubmaximalPairing D S.projectedUnitValuation u) (η : F) (hS : ScaleCondition D S.projectedUnitValuation u η)
    (hIndexJ : ∀ k, normalizedRankWeight D S.projectedUnitValuation S.δ0 (u ∘ swap 0 k) ≤ f670928 D S.projectedUnitValuation u) : SmallLogHeightCondition D S q u η := by
  intro hDistBound σ d
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hTwoNe2 : (2 : F) ≠ 0 := two_ne_zero
  have hOff2 : S.projectedUnitValuation 2 < 1 := by simpa using S.small
  obtain ⟨N, hNBound2⟩ : ∃ N, n746359 S.projectedUnitValuation u = N := ⟨_, rfl⟩
  have hf : ∀ k, S.projectedUnitValuation (u k) = N := fun k => (hDistBound k).trans hNBound2
  have hN : N ≠ 0 := by
    rw [← hf 0]
    exact (Valuation.ne_zero_iff _).mpr (hu.ne 0)
  obtain ⟨m, hMulLe⟩ : ∃ m, S.projectedUnitValuation η * N = m := ⟨_, rfl⟩
  have hEstimate12 : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have s1 : S.projectedUnitValuation (u 0 + u 1) = N := (hS.1 1 (by decide)).trans hNBound2
  have s2 : S.projectedUnitValuation (u 0 + u 2) = N := (hS.1 2 (by decide)).trans hNBound2
  have hSumEstimate3 : S.projectedUnitValuation (u 0 + u 3) = N := (hS.1 3 (by decide)).trans hNBound2
  have hsum : ∀ a c : Fin 4, a ≠ c → S.projectedUnitValuation (u a + u c) = N := by
    have basis_some : S.projectedUnitValuation (u 1 + u 0) = N := by rw [add_comm]; exact s1
    have hSym20 : S.projectedUnitValuation (u 2 + u 0) = N := by rw [add_comm]; exact s2
    have hSym30 : S.projectedUnitValuation (u 3 + u 0) = N := by rw [add_comm]; exact hSumEstimate3
    have hSymSwap : S.projectedUnitValuation (u 1 + u 2) = N := by
      rw [show u 1 + u 2 = -(u 0 + u 3) by linear_combination hEstimate12, Valuation.map_neg]; exact hSumEstimate3
    have hCombo31Lt : S.projectedUnitValuation (u 1 + u 3) = N := by
      rw [show u 1 + u 3 = -(u 0 + u 2) by linear_combination hEstimate12, Valuation.map_neg]; exact s2
    have hCombo23Lt : S.projectedUnitValuation (u 2 + u 3) = N := by
      rw [show u 2 + u 3 = -(u 0 + u 1) by linear_combination hEstimate12, Valuation.map_neg]; exact s1
    have hSym21 : S.projectedUnitValuation (u 2 + u 1) = N := by rw [add_comm]; exact hSymSwap
    have hSym31 : S.projectedUnitValuation (u 3 + u 1) = N := by rw [add_comm]; exact hCombo31Lt
    have f32 : S.projectedUnitValuation (u 3 + u 2) = N := by rw [add_comm]; exact hCombo23Lt
    intro a c hac
    fin_cases a <;> fin_cases c <;> first | exact absurd rfl hac | assumption
  have hom : ∀ a c : Fin 4, a ≠ c → S.projectedUnitValuation (logDeriv2 D (u a / u c)) = m := by
    intro a c hac
    have h := hS.2.1 a c hac (hDistBound a) (hDistBound c)
    rw [Valuation.map_eq_of_sub_lt _ h, map_mul, hsum a c hac, hMulLe]
  have hm : m ≠ 0 := by
    have h := hS.2.1 0 1 (by decide) (hDistBound 0) (hDistBound 1)
    have h' := (zero_le.trans_lt h).ne'
    rwa [map_mul, hsum 0 1 (by decide), hMulLe] at h'
  have hnA : ∀ f : Fin 4 → Fin 4, n746359 S.projectedUnitValuation (u ∘ f) = N := fun f =>
    (Finset.sup_congr rfl (fun i _ => hf (f i))).trans (Finset.sup_const Finset.univ_nonempty N)
  have hProdBound : ∀ f : Fin 4 → Fin 4, S.projectedUnitValuation (∏ i, (u ∘ f) i) = N ^ 4 := by
    intro f
    rw [map_prod]
    exact (Finset.prod_congr rfl (fun i _ => hf (f i))).trans (by simp)
  have hpp : ∀ f : Fin 4 → Fin 4, Function.Injective f → ∀ i j : Fin 4, i ≠ j →
      pp D S.projectedUnitValuation (u ∘ f) i j = m ^ 7 := by
    intro f hfi i j hij
    unfold pp
    rw [hnA f]
    simp only [Function.comp_apply]
    rw [map_mul, map_mul, map_pow, hom _ _ (hfi.ne hij), hf, hf, ← sq,
      mul_div_cancel_left₀ _ (pow_ne_zero 2 hN)]
  have hProdNe4 : ∀ f : Fin 4 → Fin 4, ∀ i, pp D S.projectedUnitValuation (u ∘ f) i i = 0 := by
    intro f i
    simp [pp, logDeriv2, div_self (hu.ne (f i))]
  have hep : ∀ f : Fin 4 → Fin 4, Function.Injective f → f670928 D S.projectedUnitValuation (u ∘ f) = m ^ 7 := by
    intro f hfi
    unfold f670928
    apply le_antisymm
    · apply Finset.sup_le
      intro c _
      by_cases hc : c.1 = c.2
      · rw [hc, hProdNe4]
        exact zero_le
      · rw [hpp f hfi _ _ hc]
    · rw [← hpp f hfi 0 1 (by decide)]
      exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.projectedUnitValuation (u ∘ f) c.1 c.2)
        (Finset.mem_univ (0, 1))
  have hPos10 : f670928 D S.projectedUnitValuation u = m ^ 7 := hep id Function.injective_id
  have hRadius : pairingGrowth D S.projectedUnitValuation S.δ0 u = m ^ 98 := by
    unfold pairingGrowth
    rw [dif_neg hDataZ, max_eq_left (Finset.sup_le fun k _ => hIndexJ k), hPos10, ← pow_mul]
  have key : ∀ f : Fin 4 → Fin 4, Function.Injective f →
      ¬ o153732 D S.projectedUnitValuation (u ∘ f) < f670928 D S.projectedUnitValuation (u ∘ f) := by
    intro f hfi
    unfold o153732
    rw [hpp f hfi 0 1 (by decide), hpp f hfi 2 3 (by decide), max_self, hep f hfi]
    exact lt_irrefl _
  have hjk : ∀ k : Fin 4, S.projectedUnitValuation (halfSymbol D S.δ0 ((u ∘ swap 0 k) 1 / (u ∘ swap 0 k) 3)
      ((u ∘ swap 0 k) 2 / (u ∘ swap 0 k) 3)) ≤ m := by
    intro k
    have h := hIndexJ k
    unfold normalizedRankWeight at h
    rw [hPos10, hnA, map_mul, hProdBound, map_pow, mul_div_cancel_left₀ _ (pow_ne_zero 4 hN)] at h
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp h
  have P0 : S.projectedUnitValuation (halfSymbol D S.δ0 (u 1 / u 3) (u 2 / u 3)) ≤ m := hjk 0
  have hMulBound6 : S.projectedUnitValuation (halfSymbol D S.δ0 (u 0 / u 3) (u 2 / u 3)) ≤ m := hjk 1
  have BinaryPolynomial2 : S.projectedUnitValuation (halfSymbol D S.δ0 (u 1 / u 3) (u 0 / u 3)) ≤ m := hjk 2
  have hErrorNonneg2 : S.projectedUnitValuation (halfSymbol D S.δ0 (u 1 / u 0) (u 2 / u 0)) ≤ m := hjk 3
  have hSwap : ∀ a b c : Fin 4, S.projectedUnitValuation (halfSymbol D S.δ0 (u a / u c) (u b / u c)) ≤ m →
      S.projectedUnitValuation (halfSymbol D S.δ0 (u b / u c) (u a / u c)) ≤ m := by
    intro a b c h
    have e : halfSymbol D S.δ0 (u b / u c) (u a / u c) = -halfSymbol D S.δ0 (u a / u c) (u b / u c) := by
      simp only [halfSymbol, symbol]
      ring
    rwa [e, Valuation.map_neg]
  have hCoeff3 : ∀ a b c : Fin 4, a ≠ b → b ≠ c → a ≠ c →
      S.projectedUnitValuation (halfSymbol D S.δ0 (u a / u c) (u b / u c)) ≤ m →
      S.projectedUnitValuation (halfSymbol D S.δ0 (u b / u a) (u c / u a)) ≤ m := by
    intro a b c hab hbc hac h
    have hx : u a / u c ≠ 0 := div_ne_zero (hu.ne a) (hu.ne c)
    have hy : u b / u c ≠ 0 := div_ne_zero (hu.ne b) (hu.ne c)
    have e1 : u b / u a = (u b / u c) / (u a / u c) := by
      field_simp [hu.ne a, hu.ne c]
    have e2 : u c / u a = 1 / (u a / u c) := (one_div_div _ _).symm
    have hd := valuation_half_sub_half_le (w := S.projectedUnitValuation) hTwoNe2
      (symbol_div_inv_error_le D S.alpha_grade_zero_projection hx hy (hom a c hac).le (by rw [← e1]; exact (hom b a hab.symm).le))
    rw [e1, e2]
    have e3 : halfSymbol D S.δ0 ((u b / u c) / (u a / u c)) (1 / (u a / u c)) =
        (halfSymbol D S.δ0 ((u b / u c) / (u a / u c)) (1 / (u a / u c)) -
          halfSymbol D S.δ0 (u a / u c) (u b / u c)) + halfSymbol D S.δ0 (u a / u c) (u b / u c) := by ring
    rw [e3]
    exact Valuation.map_add_le _ hd h
  have hP := distinct_triples_of_swap_and_cycle
    (P := fun a b c => S.projectedUnitValuation (halfSymbol D S.δ0 (u a / u c) (u b / u c)) ≤ m) hSwap hCoeff3 P0 hMulBound6 BinaryPolynomial2 hErrorNonneg2
  have hWitness : ∀ i, (u ∘ σ) i ≠ 0 := fun i => hu.ne (σ i)
  have hLow4 : S.projectedUnitValuation (auxiliaryExpression D S.δ0 q0 (u ∘ σ)) < m ^ 2 := by
    have hN' : ∀ i, ¬ LocalConfiguration D S.projectedUnitValuation (permutePairing i (u ∘ σ)) := fun i hN =>
      key (σ ∘ swap 1 i.succ) (σ.injective.comp (swap 1 i.succ).injective) hN.1
    have hIs : IsAdmissibleAuxiliaryValue D S.projectedUnitValuation S.δ0 q0 (u ∘ σ) (auxiliaryExpression D S.δ0 q0 (u ∘ σ) / (u ∘ σ) 0) :=
      Or.inr ⟨hN', Or.inl ⟨(hf (σ 0)).trans (hnA σ).symm, rfl⟩⟩
    have h := hSetAux σ _ hIs
    rw [hRadius] at h
    unfold nu2 at h
    have e : (∏ i, (u ∘ σ) i) ^ 2 * (auxiliaryExpression D S.δ0 q0 (u ∘ σ) / (u ∘ σ) 0) ^ 7 / (u ∘ σ) 0 =
        auxiliaryExpression D S.δ0 q0 (u ∘ σ) ^ 7 * ((∏ i, (u ∘ σ) i) ^ 2 / (u ∘ σ) 0 ^ 8) := by
      field_simp [hWitness 0]
    have hProduct4 : (N ^ 4) ^ 2 / N ^ 8 = 1 := by
      rw [← pow_mul]
      exact div_self (pow_ne_zero _ hN)
    rw [e, map_mul, map_pow, map_div₀, map_pow, map_pow, hProdBound] at h
    simp only [Function.comp_apply] at h
    rw [hf (σ 0), hProduct4, mul_one, ← pow_mul] at h
    have h' : S.projectedUnitValuation (auxiliaryExpression D S.δ0 q0 (u ∘ σ)) ^ 49 < (m ^ 2) ^ 49 := by
      rw [← pow_mul]
      exact h
    exact lt_of_pow_lt_pow_left' 49 h'
  have h13 : σ 1 ≠ σ 3 := σ.injective.ne (by decide)
  have h23 : σ 2 ≠ σ 3 := σ.injective.ne (by decide)
  have h12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
  have hx : (u ∘ σ) 1 / (u ∘ σ) 3 ≠ 0 := div_ne_zero (hWitness 1) (hWitness 3)
  have hy : (u ∘ σ) 2 / (u ∘ σ) 3 ≠ 0 := div_ne_zero (hWitness 2) (hWitness 3)
  have hxBound6 : S.projectedUnitValuation (logDeriv2 D ((u ∘ σ) 1 / (u ∘ σ) 3)) = m := hom _ _ h13
  have hyBound : S.projectedUnitValuation (logDeriv2 D ((u ∘ σ) 2 / (u ∘ σ) 3)) = m := hom _ _ h23
  have hBlockNeg2 : ∀ z : F, logDeriv2 D (-z) = logDeriv2 D z := fun z => by simp [logDeriv2, neg_div_neg_eq]
  have hSpanMem2 : S.projectedUnitValuation (halfSymbol D S.δ0 (-((u ∘ σ) 1 / (u ∘ σ) 3)) (-((u ∘ σ) 2 / (u ∘ σ) 3))) ≤ m := by
    have hd := valuation_half_sub_half_le (w := S.projectedUnitValuation) hTwoNe2 (symbol_neg_error_le D S.alpha_grade_zero_projection hx hy hxBound6.le hyBound.le)
    have hb : S.projectedUnitValuation (halfSymbol D S.δ0 ((u ∘ σ) 1 / (u ∘ σ) 3) ((u ∘ σ) 2 / (u ∘ σ) 3)) ≤ m :=
      hP (σ 1) (σ 2) (σ 3) h12 h23 h13
    have e : halfSymbol D S.δ0 (-((u ∘ σ) 1 / (u ∘ σ) 3)) (-((u ∘ σ) 2 / (u ∘ σ) 3)) =
        (halfSymbol D S.δ0 (-((u ∘ σ) 1 / (u ∘ σ) 3)) (-((u ∘ σ) 2 / (u ∘ σ) 3)) -
          halfSymbol D S.δ0 ((u ∘ σ) 1 / (u ∘ σ) 3) ((u ∘ σ) 2 / (u ∘ σ) 3)) +
          halfSymbol D S.δ0 ((u ∘ σ) 1 / (u ∘ σ) 3) ((u ∘ σ) 2 / (u ∘ σ) 3) := by ring
    rw [e]
    exact Valuation.map_add_le _ hd hb
  have hAtomCount2 : size D S.projectedUnitValuation S.δ0 (-((u ∘ σ) 1 / (u ∘ σ) 3)) (-((u ∘ σ) 2 / (u ∘ σ) 3)) ≤ m := by
    unfold size
    rw [hBlockNeg2, hBlockNeg2]
    exact max_le hSpanMem2 (max_le hxBound6.le hyBound.le)
  have hU := hL.1.2.2.2 K F D u hu S q0 q hB hF0 hF d _ _ (neg_ne_zero.mpr hx)
    (neg_ne_zero.mpr hy)
  have hdiff : S.projectedUnitValuation (auxiliaryExpression D (S.δ d) (q d) (u ∘ σ) - auxiliaryExpression D S.δ0 q0 (u ∘ σ)) < m ^ 2 := by
    unfold auxiliaryExpression
    rw [neg_div, neg_div]
    refine lt_of_le_of_lt hU ?_
    calc S.projectedUnitValuation 2 * size D S.projectedUnitValuation S.δ0 (-((u ∘ σ) 1 / (u ∘ σ) 3)) (-((u ∘ σ) 2 / (u ∘ σ) 3)) ^ 2
        ≤ S.projectedUnitValuation 2 * m ^ 2 := mul_le_mul' le_rfl (pow_le_pow_left' hAtomCount2 2)
      _ < m ^ 2 := mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero 2 hm)) hOff2
  rw [map_mul, hf 0, hMulLe]
  have e : auxiliaryExpression D (S.δ d) (q d) (u ∘ σ) =
      (auxiliaryExpression D (S.δ d) (q d) (u ∘ σ) - auxiliaryExpression D S.δ0 q0 (u ∘ σ)) + auxiliaryExpression D S.δ0 q0 (u ∘ σ) := by ring
  rw [e]
  exact Valuation.map_add_lt _ hdiff hLow4

theorem rectangle_monomial_eq_total_radius {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : NondegenerateSolution D u) (w : Valuation F Γ) (δ : F → F) (η : F) (hS : ScaleCondition D w u η)
    (hDataZ : ¬ HasSubmaximalPairing D w u) (hIndexJ : ∀ k, normalizedRankWeight D w δ (u ∘ swap 0 k) ≤ f670928 D w u) (m : Fin 4)
    (hm : m ≠ 0) : w (pairProductWeight u η m) = pairingGrowth D w δ u := by
  have h4 : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    rwa [Fin.sum_univ_four] at this
  have hle : ∀ i, w (u i) ≤ n746359 w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hN : n746359 w u ≠ 0 := by
    intro h
    have := hle 0
    rw [h, le_zero_iff, Valuation.zero_iff] at this
    exact hu.ne 0 this
  have hNondeg : ∀ k l : Fin 4, k ≠ l → w (u k + u l) = n746359 w u := by
    have h1 : w (u 0 + u 1) = n746359 w u := hS.1 1 (by decide)
    have h2 : w (u 0 + u 2) = n746359 w u := hS.1 2 (by decide)
    have h3 : w (u 0 + u 3) = n746359 w u := hS.1 3 (by decide)
    have h12 : w (u 1 + u 2) = n746359 w u := by
      rw [show u 1 + u 2 = -(u 0 + u 3) by linear_combination h4, Valuation.map_neg, h3]
    have h13 : w (u 1 + u 3) = n746359 w u := by
      rw [show u 1 + u 3 = -(u 0 + u 2) by linear_combination h4, Valuation.map_neg, h2]
    have h23 : w (u 2 + u 3) = n746359 w u := by
      rw [show u 2 + u 3 = -(u 0 + u 1) by linear_combination h4, Valuation.map_neg, h1]
    intro k l hCeil
    fin_cases k <;> fin_cases l
    all_goals first
      | exact absurd rfl hCeil
      | exact h1 | exact h2 | exact h3 | exact h12 | exact h13 | exact h23
      | (rw [add_comm]; first | exact h1 | exact h2 | exact h3 | exact h12 | exact h13 | exact h23)
  have hom : ∀ k l : Fin 4, k ≠ l → w (u k) = n746359 w u → w (u l) = n746359 w u →
      w (logDeriv2 D (u k / u l)) = w η * n746359 w u := by
    intro k l hCeil hk hl
    rw [Valuation.map_eq_of_sub_lt w (hS.2.1 k l hCeil hk hl), Valuation.map_mul, hNondeg k l hCeil]
  have hMaxPair2 : ∀ k l : Fin 4, k ≠ l → w (u k) = n746359 w u → w (u l) = n746359 w u →
      pp D w u k l = (w η * n746359 w u) ^ 7 := by
    intro k l hCeil hk hl
    unfold pp
    rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, hk, hl, hom k l hCeil hk hl, ← sq,
      mul_div_cancel_left₀ _ (pow_ne_zero 2 hN)]
  have hPpEq : ∀ k, pp D w u k k = 0 := by
    intro k
    simp [pp, logDeriv2, div_self (hu.ne k)]
  obtain ⟨i, -, hi⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (u i))
  have hi' : n746359 w u = w (u i) := hi
  have hOtherMax : ∃ j, j ≠ i ∧ w (u j) = n746359 w u := by
    by_contra hNonzero
    push Not at hNonzero
    have hlt : ∀ j ∈ Finset.univ.erase i, w (u j) < n746359 w u := fun j hj =>
      lt_of_le_of_ne (hle j) (hNonzero j (Finset.ne_of_mem_erase hj))
    have hs := Valuation.map_sum_lt w hN hlt
    have he : u i = -∑ j ∈ Finset.univ.erase i, u j := by
      rw [eq_neg_iff_add_eq_zero, Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      exact hu.eq
    have h' : w (u i) < n746359 w u := by
      rw [he, Valuation.map_neg]
      exact hs
    exact h'.ne hi'.symm
  have hX : f670928 D w u = (w η * n746359 w u) ^ 7 := by
    obtain ⟨j, hji, hj⟩ := hOtherMax
    apply le_antisymm
    · obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      have hc' : f670928 D w u = pp D w u c.1 c.2 := hc
      by_cases h12 : c.1 = c.2
      · rw [hc', h12, hPpEq]
        exact zero_le
      by_cases hf : w (u c.1) = n746359 w u ∧ w (u c.2) = n746359 w u
      · rw [hc', hMaxPair2 _ _ h12 hf.1 hf.2]
      · have hOff2 : w (u c.1) < n746359 w u ∨ w (u c.2) < n746359 w u := by
          by_contra h
          push Not at h
          exact hf ⟨le_antisymm (hle _) h.1, le_antisymm (hle _) h.2⟩
        exact absurd hc' (hS.2.2 _ _ h12 hOff2).ne'
    · rw [← hMaxPair2 j i hji hj hi'.symm]
      exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
        (Finset.mem_univ (j, i))
  have hR : pairingGrowth D w δ u = f670928 D w u ^ 14 := by
    unfold pairingGrowth
    rw [dif_neg hDataZ, max_eq_left (Finset.sup_le fun k _ => hIndexJ k)]
  rw [hR, hX]
  simp only [pairProductWeight, Valuation.map_mul, Valuation.map_pow, hNondeg 0 1 (by decide),
    hNondeg 0 2 (by decide), hNondeg 0 3 (by decide), hNondeg 0 m hm.symm]
  simp only [← pow_mul, mul_pow, mul_assoc, ← pow_add]

theorem univ_eq_four_distinct {k l m m' : Fin 4} (hCeil : k ≠ l) (hkm2 : k ≠ m) (hkm' : k ≠ m')
    (hlm : l ≠ m) (hIndep43 : l ≠ m') (hmm' : m ≠ m') :
    (Finset.univ : Finset (Fin 4)) = {k, l, m, m'} := by
  symm
  apply Finset.eq_univ_of_card
  rw [Finset.card_insert_of_notMem (by simp [hCeil, hkm2, hkm']),
    Finset.card_insert_of_notMem (by simp [hlm, hIndep43]), Finset.card_pair hmm']
  rfl

theorem exists_complementary_pair2 (k l : Fin 4) (h : k ≠ l) :
    ∃ m m' : Fin 4, k ≠ m ∧ k ≠ m' ∧ l ≠ m ∧ l ≠ m' ∧ m ≠ m' := by
  revert k l
  decide

theorem pair_sum_val_eq_zero_index_sum {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hsum : ∑ i, u i = 0) (k l : Fin 4) (h : k ≠ l) :
    ∃ y : Fin 4, y ≠ 0 ∧ w (u k + u l) = w (u 0 + u y) := by
  rw [Fin.sum_univ_four] at hsum
  have e : ∀ a b c d : F, a + b = -(c + d) → w (a + b) = w (c + d) := fun a b c d h =>
    by rw [h, Valuation.map_neg]
  fin_cases k <;> fin_cases l <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk] at h ⊢
  all_goals first
    | exact absurd rfl h
    | exact ⟨1, by decide, rfl⟩ | exact ⟨2, by decide, rfl⟩ | exact ⟨3, by decide, rfl⟩
    | (refine ⟨1, by decide, ?_⟩; rw [add_comm]; done)
    | (refine ⟨2, by decide, ?_⟩; rw [add_comm]; done)
    | (refine ⟨3, by decide, ?_⟩; rw [add_comm]; done)
    | (refine ⟨1, by decide, e _ _ _ _ ?_⟩; linear_combination hsum)
    | (refine ⟨2, by decide, e _ _ _ _ ?_⟩; linear_combination hsum)
    | (refine ⟨3, by decide, e _ _ _ _ ?_⟩; linear_combination hsum)

theorem exists_pair_dominating_sum_product {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hsum : ∑ i, u i = 0) (hNonzero : ∀ i, u i ≠ 0) :
    ∃ k l : Fin 4, k ≠ l ∧ (∃ y, y ≠ 0 ∧ w (u 0 + u y) ≤ w (u k)) ∧
      (∃ y, y ≠ 0 ∧ w (u 0 + u y) ≤ w (u l)) ∧
      (w (u 0 + u 1) * w (u 0 + u 2) * w (u 0 + u 3)) ^ 2 *
        max (w (u 0 + u 1)) (max (w (u 0 + u 2)) (w (u 0 + u 3))) * n746359 w u ^ 2 ≤
        w (u k) * w (u l) * w (u k + u l) ^ 7 := by
  set A := n746359 w u with hA
  set S := max (w (u 0 + u 1)) (max (w (u 0 + u 2)) (w (u 0 + u 3))) with hS
  have hxA : ∀ i, w (u i) ≤ A := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hsA : ∀ y, w (u 0 + u y) ≤ A := fun y =>
    (Valuation.map_add w _ _).trans (max_le (hxA 0) (hxA y))
  have hSA : S ≤ A := max_le (hsA 1) (max_le (hsA 2) (hsA 3))
  have hs1 : w (u 0 + u 1) ≤ S := le_max_left _ _
  have hSqrtLe4 : w (u 0 + u 2) ≤ S := (le_max_left _ _).trans (le_max_right _ _)
  have hAuxBound2 : w (u 0 + u 3) ≤ S := (le_max_right _ _).trans (le_max_right _ _)
  have hNonneg : A ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (hNonzero 0))) (hxA 0))
  have hProdBound : ∀ y : Fin 4, y ≠ 0 →
      w (u 0 + u 1) * w (u 0 + u 2) * w (u 0 + u 3) ≤ w (u 0 + u y) * (A * A) := by
    intro y hy
    fin_cases y
    · exact absurd rfl hy
    · calc _ = w (u 0 + u 1) * (w (u 0 + u 2) * w (u 0 + u 3)) := mul_assoc _ _ _
        _ ≤ _ := mul_le_mul' le_rfl (mul_le_mul' (hsA 2) (hsA 3))
    · calc _ = w (u 0 + u 2) * (w (u 0 + u 1) * w (u 0 + u 3)) := by ac_rfl
        _ ≤ _ := mul_le_mul' le_rfl (mul_le_mul' (hsA 1) (hsA 3))
    · calc _ = w (u 0 + u 3) * (w (u 0 + u 1) * w (u 0 + u 2)) := by ac_rfl
        _ ≤ _ := mul_le_mul' le_rfl (mul_le_mul' (hsA 1) (hsA 2))
  have C1 : ∀ k l y : Fin 4, k ≠ l → w (u k) = A → y ≠ 0 → w (u 0 + u y) ≤ w (u l) →
      w (u k + u l) = A → ∃ k l : Fin 4, k ≠ l ∧
        (∃ y, y ≠ 0 ∧ w (u 0 + u y) ≤ w (u k)) ∧ (∃ y, y ≠ 0 ∧ w (u 0 + u y) ≤ w (u l)) ∧
        (w (u 0 + u 1) * w (u 0 + u 2) * w (u 0 + u 3)) ^ 2 * S * A ^ 2 ≤
          w (u k) * w (u l) * w (u k + u l) ^ 7 := by
    intro k l y hCeil hk hy general_type_specialization_of_inputs ht
    refine ⟨k, l, hCeil, ⟨1, by decide, hk ▸ hsA 1⟩, ⟨y, hy, general_type_specialization_of_inputs⟩, ?_⟩
    rw [hk, ht]
    calc _ ≤ (w (u 0 + u y) * (A * A)) ^ 2 * A * A ^ 2 :=
          mul_le_mul' (mul_le_mul' (pow_le_pow_left' (hProdBound y hy) 2) hSA) le_rfl
      _ = w (u 0 + u y) * w (u 0 + u y) * A ^ 7 := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ w (u l) * A * A ^ 7 := mul_le_mul' (mul_le_mul' general_type_specialization_of_inputs (hsA y)) le_rfl
      _ = A * w (u l) * A ^ 7 := by rw [mul_comm (w (u l)) A]
  have hTwoLeC : ∀ k l : Fin 4, k ≠ l → w (u k) = A → w (u l) = A → w (u k + u l) = S →
      ∃ k l : Fin 4, k ≠ l ∧ (∃ y, y ≠ 0 ∧ w (u 0 + u y) ≤ w (u k)) ∧
        (∃ y, y ≠ 0 ∧ w (u 0 + u y) ≤ w (u l)) ∧
        (w (u 0 + u 1) * w (u 0 + u 2) * w (u 0 + u 3)) ^ 2 * S * A ^ 2 ≤
          w (u k) * w (u l) * w (u k + u l) ^ 7 := by
    intro k l hCeil hk hl ht
    refine ⟨k, l, hCeil, ⟨1, by decide, hk ▸ hsA 1⟩, ⟨1, by decide, hl ▸ hsA 1⟩, ?_⟩
    rw [hk, hl, ht]
    have hP : w (u 0 + u 1) * w (u 0 + u 2) * w (u 0 + u 3) ≤ S * S * S :=
      mul_le_mul' (mul_le_mul' hs1 hSqrtLe4) hAuxBound2
    calc _ ≤ (S * S * S) ^ 2 * S * A ^ 2 :=
          mul_le_mul' (mul_le_mul' (pow_le_pow_left' hP 2) le_rfl) le_rfl
      _ = A * A * S ^ 7 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (u i))
  have hk' : w (u k) = A := hk.symm
  have two : ∃ l, l ≠ k ∧ w (u l) = A := by
    by_contra hc
    push Not at hc
    have hlt : ∀ i ∈ Finset.univ.erase k, w (u i) < A := fun i hi =>
      lt_of_le_of_ne (hxA i) (hc i (Finset.ne_of_mem_erase hi))
    have := Valuation.map_sum_lt w hNonneg hlt
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ k), hsum, zero_sub, Valuation.map_neg] at this
    exact absurd hk' this.ne
  obtain ⟨l, hlk, hl⟩ := two
  have hCeil : k ≠ l := hlk.symm
  obtain ⟨m, m', h1, h2, h3, h4, h5⟩ := exists_complementary_pair2 k l hCeil
  have hU := univ_eq_four_distinct hCeil h1 h2 h3 h4 h5
  have hReorderedSum : u k + u l + u m + u m' = 0 := by
    have hs := hsum
    rw [hU, Finset.sum_insert (by simp [hCeil, h1, h2]), Finset.sum_insert (by simp [h3, h4]),
      Finset.sum_pair h5] at hs
    linear_combination hs
  by_cases ht : w (u k + u l) = A
  · exact C1 k l 1 hCeil hk' (by decide) (hl ▸ hsA 1) ht
  have hLe3 : w (u k + u l) < A :=
    lt_of_le_of_ne ((Valuation.map_add w _ _).trans (max_le (hxA k) (hxA l))) ht
  have hmm : w (u m + u m') = w (u k + u l) := by
    rw [show u m + u m' = -(u k + u l) by linear_combination hReorderedSum, Valuation.map_neg]
  obtain ⟨y, hy, hBoundE2⟩ := pair_sum_val_eq_zero_index_sum w u hsum k l hCeil
  have R : ∀ a b : Fin 4, k ≠ a → l ≠ a → u k + u l + u a + u b = 0 →
      (Finset.univ : Finset (Fin 4)) = {k, l, a, b} → w (u k + u l) ≤ w (u a) →
      ∃ k l : Fin 4, k ≠ l ∧ (∃ y, y ≠ 0 ∧ w (u 0 + u y) ≤ w (u k)) ∧
        (∃ y, y ≠ 0 ∧ w (u 0 + u y) ≤ w (u l)) ∧
        (w (u 0 + u 1) * w (u 0 + u 2) * w (u 0 + u 3)) ^ 2 * S * A ^ 2 ≤
          w (u k) * w (u l) * w (u k + u l) ^ 7 := by
    intro a b hka hla hab hFull4 hPowAux4
    by_cases hxa : w (u a) = A
    · have hb : w (u b) = A := by
        rw [show u b = -((u k + u l) + u a) by linear_combination hab, Valuation.map_neg,
          Valuation.map_add_eq_of_lt_right w (by rw [hxa]; exact hLe3), hxa]
      have imported_bound_spec : ∀ i, w (u i) = A := by
        intro i
        have hi : i ∈ ({k, l, a, b} : Finset (Fin 4)) := hFull4 ▸ Finset.mem_univ i
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl | rfl
        · exact hk'
        · exact hl
        · exact hxa
        · exact hb
      have hmax : ∃ y : Fin 4, y ≠ 0 ∧ w (u 0 + u y) = S := by
        rcases max_choice (w (u 0 + u 2)) (w (u 0 + u 3)) with h23 | h23 <;>
        rcases max_choice (w (u 0 + u 1)) (max (w (u 0 + u 2)) (w (u 0 + u 3))) with h | h
        · exact ⟨1, by decide, h.symm⟩
        · exact ⟨2, by decide, (h.trans h23).symm⟩
        · exact ⟨1, by decide, h.symm⟩
        · exact ⟨3, by decide, (h.trans h23).symm⟩
      obtain ⟨y', hy', hSum7⟩ := hmax
      exact hTwoLeC 0 y' hy'.symm (imported_bound_spec 0) (imported_bound_spec y') hSum7
    · have hCancelEq : w (u a) < A := lt_of_le_of_ne (hxA a) hxa
      have hSumKa : w (u k + u a) = A := by
        rw [Valuation.map_add_eq_of_lt_left w (by rw [hk']; exact hCancelEq), hk']
      exact C1 k a y hka hk' hy (hBoundE2 ▸ hPowAux4) hSumKa
  rcases Valuation.map_add' w (u m) (u m') with h | h <;> rw [hmm] at h
  · exact R m m' h1 h3 hReorderedSum hU h
  · exact R m' m h2 h4 (by linear_combination hReorderedSum) (by rw [hU, Finset.pair_comm]) h

theorem rectangle_weight_le_pair_max_pow {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (u : Fin 4 → F) (hu : NondegenerateSolution D u) (S : DirectionalValuationSystem 2 K F D) (η : F) (hS : ScaleCondition D S.projectedUnitValuation u η)
    (d : S.Dir) : V (S.w d) u η ≤ f670928 D (S.w d) u ^ 14 := by
  obtain ⟨hS1, hS2, -⟩ := hS
  have hN : ∀ i, S.projectedUnitValuation (u i) ≤ n746359 S.projectedUnitValuation u := fun i =>
    Finset.le_sup (f := fun i => S.projectedUnitValuation (u i)) (Finset.mem_univ i)
  have hDistBound : ∀ i, (∃ y, y ≠ 0 ∧ S.w d (u 0 + u y) ≤ S.w d (u i)) →
      S.projectedUnitValuation (u i) = n746359 S.projectedUnitValuation u := by
    rintro i ⟨y, hy, h⟩
    refine le_antisymm (hN i) (not_lt.mp fun hlt => ?_)
    rw [← hS1 y hy] at hlt
    exact absurd (valuation_lt_of_base_lt S d hlt) (not_lt.mpr h)
  obtain ⟨k, l, hCeil, hk, hl, hP⟩ := exists_pair_dominating_sum_product (S.w d) u hu.eq hu.ne
  have hom : S.w d (logDeriv2 D (u k / u l)) = S.w d η * S.w d (u k + u l) := by
    rw [← map_mul]
    exact Valuation.map_eq_of_sub_lt _ (valuation_lt_of_base_lt S d (hS2 k l hCeil (hDistBound k hk) (hDistBound l hl)))
  have hpp : pp D (S.w d) u k l ≤ f670928 D (S.w d) u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2) (Finset.mem_univ (k, l))
  refine le_trans ?_ (pow_le_pow_left' hpp 14)
  have hNonneg : (0 : Γ) < n746359 (S.w d) u ^ 2 := by
    refine pow_pos (lt_of_lt_of_le (zero_lt_iff.2 (((S.w d).ne_zero_iff).2 (hu.ne 0))) ?_) 2
    exact Finset.le_sup (f := fun i => S.w d (u i)) (Finset.mem_univ 0)
  have hV : V (S.w d) u η = (S.w d η ^ 7 * ((S.w d (u 0 + u 1) * S.w d (u 0 + u 2) *
      S.w d (u 0 + u 3)) ^ 2 * max (S.w d (u 0 + u 1))
        (max (S.w d (u 0 + u 2)) (S.w d (u 0 + u 3))))) ^ 14 := by
    simp only [V, mul_pow, ← pow_mul, mul_assoc]
  rw [hV]
  apply pow_le_pow_left'
  unfold pp
  rw [map_mul, map_mul, map_pow, hom, le_div_iff₀ hNonneg]
  calc _ = S.w d η ^ 7 * ((S.w d (u 0 + u 1) * S.w d (u 0 + u 2) * S.w d (u 0 + u 3)) ^ 2 *
        max (S.w d (u 0 + u 1)) (max (S.w d (u 0 + u 2)) (S.w d (u 0 + u 3))) *
          n746359 (S.w d) u ^ 2) := by ac_rfl
    _ ≤ S.w d η ^ 7 * (S.w d (u k) * S.w d (u l) * S.w d (u k + u l) ^ 7) :=
        mul_le_mul' le_rfl hP
    _ = _ := by rw [mul_pow]; ac_rfl

theorem le_of_le_max_of_left_lt {p q r : Γ} (h : q ≤ max r p) (hr : r < q) : q ≤ p := by
  rcases le_max_iff.mp h with h | h
  · exact absurd h (not_le.mpr hr)
  · exact h

theorem valuation_le_max_add_right {F : Type} [Field F] (w : Valuation F Γ) (g h : F) :
    w g ≤ max (w (g + h)) (w h) := by
  have := w.map_sub (g + h) h
  rwa [add_sub_cancel_right] at this

theorem valuation_sub_sub_le_max {F : Type} [Field F] (w : Valuation F Γ) (a b c : F) :
    w (a - b - c) ≤ max (w a) (max (w b) (w c)) := by
  calc w (a - b - c) ≤ max (w (a - b)) (w c) := w.map_sub _ _
    _ ≤ max (max (w a) (w b)) (w c) := max_le_max (w.map_sub _ _) le_rfl
    _ = max (w a) (max (w b) (w c)) := max_assoc _ _ _

theorem normalize_weighted_seventh_power {N a e : Γ} (hN : N ≠ 0) (ha : a ≠ 0) (he : e ≠ 0) :
    N * a * (e * N) ^ 7 / N ^ 2 = e ^ 7 * N ^ 6 * a := by
  obtain ⟨N', rfl⟩ := WithZero.ne_zero_iff_exists.mp hN
  obtain ⟨a', rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨e', rfl⟩ := WithZero.ne_zero_iff_exists.mp he
  simp only [← WithZero.coe_mul, ← WithZero.coe_div, ← WithZero.coe_pow]
  congr 1
  apply Multiplicative.toAdd.injective
  simp only [toAdd_mul, toAdd_div, toAdd_pow]
  abel

theorem rectangle_weight_eq_seventh_power {N x e : Γ} (hN : N ≠ 0) (hx : x ≠ 0) (he : e ≠ 0) :
    e ^ 98 * (x * N * N) ^ 28 * N ^ 14 = (e ^ 14 * x ^ 4 * N ^ 10) ^ 7 := by
  obtain ⟨N', rfl⟩ := WithZero.ne_zero_iff_exists.mp hN
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨e', rfl⟩ := WithZero.ne_zero_iff_exists.mp he
  simp only [← WithZero.coe_mul, ← WithZero.coe_div, ← WithZero.coe_pow]
  congr 1
  apply Multiplicative.toAdd.injective
  simp only [toAdd_mul, toAdd_div, toAdd_pow]
  abel

theorem simplify_scaled_pair_weight {N x e : Γ} (hN : N ≠ 0) (hx : x ≠ 0) (he : e ≠ 0) :
    (x / N) ^ 7 * (e ^ 7 * N ^ 6 * x) ^ 2 / (x / N) ^ 5 = e ^ 14 * x ^ 4 * N ^ 10 := by
  obtain ⟨N', rfl⟩ := WithZero.ne_zero_iff_exists.mp hN
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨e', rfl⟩ := WithZero.ne_zero_iff_exists.mp he
  simp only [← WithZero.coe_mul, ← WithZero.coe_div, ← WithZero.coe_pow]
  congr 1
  apply Multiplicative.toAdd.injective
  simp only [toAdd_mul, toAdd_div, toAdd_pow]
  abel

theorem factor_two_weighted_seventh_powers {N z e : Γ} (hN : N ≠ 0) (hz : z ≠ 0) (he : e ≠ 0) :
    N * (e * z) ^ 7 = e ^ 7 * z * (N * z ^ 6) ∧ z * (e * N) ^ 7 = e ^ 7 * z * (N * N ^ 6) := by
  obtain ⟨N', rfl⟩ := WithZero.ne_zero_iff_exists.mp hN
  obtain ⟨z', rfl⟩ := WithZero.ne_zero_iff_exists.mp hz
  obtain ⟨e', rfl⟩ := WithZero.ne_zero_iff_exists.mp he
  simp only [← WithZero.coe_mul, ← WithZero.coe_div, ← WithZero.coe_pow]
  constructor <;> congr 1 <;> apply Multiplicative.toAdd.injective <;>
    simp only [toAdd_mul, toAdd_div, toAdd_pow] <;> abel

theorem scaled_seventh_power_mono {e N v v' : Γ} (hN : N ≠ 0) (h : v ≤ v') :
    (e * v) ^ 7 / N ^ 2 ≤ (e * v') ^ 7 / N ^ 2 :=
  div_le_div₀ zero_le (pow_le_pow_left' (mul_le_mul_right h e) 7)
    (pow_pos (pos_iff_ne_zero.mpr hN) 2) le_rfl

theorem weighted_seventh_power_comparison {e N z p : Γ} (hN : N ≠ 0) (hz : z ≠ 0) (he : e ≠ 0) (hZBound2 : z ≤ N)
    (hFAux6 : z ≤ p) : N * N * ((e * z) ^ 7 / N ^ 2) ≤ N * p * ((e * N) ^ 7 / N ^ 2) := by
  rw [mul_assoc, mul_assoc]
  apply mul_le_mul_right
  have h1 : N * (e * z) ^ 7 ≤ z * (e * N) ^ 7 := by
    rw [(factor_two_weighted_seventh_powers hN hz he).1, (factor_two_weighted_seventh_powers hN hz he).2]
    exact mul_le_mul_right (mul_le_mul_right (pow_le_pow_left' hZBound2 6) N) _
  calc N * ((e * z) ^ 7 / N ^ 2) = N * (e * z) ^ 7 / N ^ 2 := (mul_div_assoc _ _ _).symm
    _ ≤ z * (e * N) ^ 7 / N ^ 2 :=
      div_le_div₀ zero_le h1 (pow_pos (pos_iff_ne_zero.mpr hN) 2) le_rfl
    _ = z * ((e * N) ^ 7 / N ^ 2) := mul_div_assoc _ _ _
    _ ≤ p * ((e * N) ^ 7 / N ^ 2) := mul_le_mul_left hFAux6 _

theorem not_all_three_bounds_strict {a b c d x y z N : Γ} (ha : a ≤ N)
    (hex : a = N ∨ b = N ∨ c = N ∨ d = N)
    (t1 : a ≤ max x b) (hToROne : b ≤ max x a) (hUpper20 : c ≤ max y a)
    (hEstimate13 : a ≤ max z d) (hRoutingBound : d ≤ max z a) (hApprox4 : b ≤ x ∨ d ≤ x) :
    ¬ (x < N ∧ y < N ∧ z < N) := by
  rintro ⟨hx, hy, hz⟩
  have hA : a = N := by
    rcases hex with h | h | h | h
    · exact h
    · have := le_of_le_max_of_left_lt hToROne (by rw [h]; exact hx)
      rw [h] at this
      exact le_antisymm ha this
    · have := le_of_le_max_of_left_lt hUpper20 (by rw [h]; exact hy)
      rw [h] at this
      exact le_antisymm ha this
    · have := le_of_le_max_of_left_lt hRoutingBound (by rw [h]; exact hz)
      rw [h] at this
      exact le_antisymm ha this
  subst hA
  have hB := le_of_le_max_of_left_lt t1 hx
  have hD := le_of_le_max_of_left_lt hEstimate13 hz
  rcases hApprox4 with h | h
  · exact absurd (hB.trans h) (not_le.mpr hx)
  · exact absurd (hD.trans h) (not_le.mpr hx)

theorem four_pair_weight_bounds {a b c d z N e : Γ} (hN : N ≠ 0) (he : e ≠ 0) (hZero : z ≠ 0)
    (ha : a ≤ N) (hb : b ≤ N) (hc : c ≤ N) (hd : d ≤ N)
    (hex : a = N ∨ b = N ∨ c = N ∨ d = N) (hz : z < N)
    (t1 : a ≤ max z d) (t2 : d ≤ max z a) (hEstimate13 : b ≤ max z c) (zilber_pink_of_orthogonal_to_both : c ≤ max z b)
    (all_statements_of_orthogonal_to_both : z ≤ max b c) (both_finiteness_of_orthogonality : z ≤ max a d) :
    a * c * ((e * N) ^ 7 / N ^ 2) ≤ max (a * b) (c * d) * ((e * N) ^ 7 / N ^ 2) ∧
    b * d * ((e * N) ^ 7 / N ^ 2) ≤ max (a * b) (c * d) * ((e * N) ^ 7 / N ^ 2) ∧
    a * d * ((e * z) ^ 7 / N ^ 2) ≤ max (a * b) (c * d) * ((e * N) ^ 7 / N ^ 2) ∧
    b * c * ((e * z) ^ 7 / N ^ 2) ≤ max (a * b) (c * d) * ((e * N) ^ 7 / N ^ 2) := by
  have hC := scaled_seventh_power_mono (e := e) hN hz.le
  have key : (a = N ∧ d = N) ∨ (b = N ∧ c = N) := by
    rcases hex with h | h | h | h
    · refine Or.inl ⟨h, ?_⟩
      have := le_of_le_max_of_left_lt t1 (by rw [h]; exact hz)
      rw [h] at this
      exact le_antisymm hd this
    · refine Or.inr ⟨h, ?_⟩
      have := le_of_le_max_of_left_lt hEstimate13 (by rw [h]; exact hz)
      rw [h] at this
      exact le_antisymm hc this
    · refine Or.inr ⟨?_, h⟩
      have := le_of_le_max_of_left_lt zilber_pink_of_orthogonal_to_both (by rw [h]; exact hz)
      rw [h] at this
      exact le_antisymm hb this
    · refine Or.inl ⟨?_, h⟩
      have := le_of_le_max_of_left_lt t2 (by rw [h]; exact hz)
      rw [h] at this
      exact le_antisymm ha this
  rcases key with ⟨ha', hd'⟩ | ⟨hb', hc'⟩
  · rw [ha', hd'] at *
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [mul_comm N c]
      exact mul_le_mul_left (le_max_right _ _) _
    · rw [mul_comm b N]
      exact mul_le_mul_left (le_max_left _ _) _
    · rcases le_max_iff.mp all_statements_of_orthogonal_to_both with h | h
      · exact (weighted_seventh_power_comparison hN hZero he hz.le h).trans
          (mul_le_mul_left (le_max_left _ _) _)
      · refine (weighted_seventh_power_comparison hN hZero he hz.le h).trans ?_
        rw [mul_comm N c]
        exact mul_le_mul_left (le_max_right _ _) _
    · calc b * c * ((e * z) ^ 7 / N ^ 2) ≤ b * N * ((e * N) ^ 7 / N ^ 2) :=
            mul_le_mul' (mul_le_mul_right hc b) hC
        _ = N * b * ((e * N) ^ 7 / N ^ 2) := by rw [mul_comm b N]
        _ ≤ _ := mul_le_mul_left (le_max_left _ _) _
  · rw [hb', hc'] at *
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact mul_le_mul_left (le_max_left _ _) _
    · exact mul_le_mul_left (le_max_right _ _) _
    · exact (mul_le_mul' (mul_le_mul_right hd a) hC).trans
        (mul_le_mul_left (le_max_left _ _) _)
    · rcases le_max_iff.mp both_finiteness_of_orthogonality with h | h
      · refine (weighted_seventh_power_comparison hN hZero he hz.le h).trans ?_
        rw [mul_comm N a]
        exact mul_le_mul_left (le_max_left _ _) _
      · exact (weighted_seventh_power_comparison hN hZero he hz.le h).trans
          (mul_le_mul_left (le_max_right _ _) _)

theorem base_le_of_direction_le4 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) {a b : F} (h : S.w d a ≤ S.w d b) : S.projectedUnitValuation a ≤ S.projectedUnitValuation b :=
  not_lt.mp fun h' => not_le.mpr (valuation_lt_of_base_lt S d h') h

theorem mul_lt_sq_of_one_lt {a b N : Γ} (ha : a ≤ N) (hb : b ≤ N) (hN : N ≠ 0)
    (h : a < N ∨ b < N) : a * b < N * N := by
  have hp : 0 < N := pos_iff_ne_zero.mpr hN
  rcases h with h | h
  · exact (mul_le_mul_right hb a).trans_lt (mul_lt_mul_of_pos_right h hp)
  · exact (mul_le_mul_left ha b).trans_lt (mul_lt_mul_of_pos_left h hp)

theorem all_pair_bounds_of_six {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hsum : u 0 + u 1 + u 2 + u 3 = 0) (C : Γ → Γ) (M : Γ)
    (hPair2 : w (u 0) * w (u 1) * C (w (u 0 + u 1)) ≤ M)
    (h23 : w (u 2) * w (u 3) * C (w (u 0 + u 1)) ≤ M)
    (hNondeg9 : w (u 0) * w (u 2) * C (w (u 0 + u 2)) ≤ M)
    (h13 : w (u 1) * w (u 3) * C (w (u 0 + u 2)) ≤ M)
    (hLt03 : w (u 0) * w (u 3) * C (w (u 0 + u 3)) ≤ M)
    (h12 : w (u 1) * w (u 2) * C (w (u 0 + u 3)) ≤ M) :
    ∀ k l, k ≠ l → w (u k) * w (u l) * C (w (u k + u l)) ≤ M := by
  have hPP23Eq : w (u 2 + u 3) = w (u 0 + u 1) := by
    rw [show u 2 + u 3 = -(u 0 + u 1) by linear_combination hsum, Valuation.map_neg]
  have hThirteenTenths : w (u 1 + u 3) = w (u 0 + u 2) := by
    rw [show u 1 + u 3 = -(u 0 + u 2) by linear_combination hsum, Valuation.map_neg]
  have hBlockUpperRight : w (u 1 + u 2) = w (u 0 + u 3) := by
    rw [show u 1 + u 2 = -(u 0 + u 3) by linear_combination hsum, Valuation.map_neg]
  intro k l hCeil
  fin_cases k <;> fin_cases l
  all_goals (try simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk] at hCeil ⊢)
  all_goals first
    | exact absurd rfl hCeil
    | exact hPair2
    | exact hNondeg9
    | exact hLt03
    | (rw [hBlockUpperRight]; exact h12)
    | (rw [hThirteenTenths]; exact h13)
    | (rw [hPP23Eq]; exact h23)
    | (rw [add_comm (u _) (u _), mul_comm (w (u _)) (w (u _))]; exact hPair2)
    | (rw [add_comm (u _) (u _), mul_comm (w (u _)) (w (u _))]; exact hNondeg9)
    | (rw [add_comm (u _) (u _), mul_comm (w (u _)) (w (u _))]; exact hLt03)
    | (rw [add_comm (u _) (u _), mul_comm (w (u _)) (w (u _)), hBlockUpperRight]; exact h12)
    | (rw [add_comm (u _) (u _), mul_comm (w (u _)) (w (u _)), hThirteenTenths]; exact h13)
    | (rw [add_comm (u _) (u _), mul_comm (w (u _)) (w (u _)), hPP23Eq]; exact h23)

theorem weight_bound_of_not_controlled {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (u : Fin 4 → F) (hu : NondegenerateSolution D u) (S : DirectionalValuationSystem 2 K F D) (η : F) (hS : ScaleCondition D S.projectedUnitValuation u η)
    (d : S.Dir) (hn : o153732 D (S.w d) u < f670928 D (S.w d) u) (hN : ¬ LocalConfiguration D (S.w d) u) :
    V (S.w d) u η ≤ localValuationBound D (S.w d) (S.δ d) u := by
  classical
  obtain ⟨hS1, hS2, hSBound⟩ := hS
  by_cases hη : η = 0
  · have h0 : V (S.w d) u η = 0 := by simp [V, hη]
    rw [h0]
    exact zero_le
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have hNonzero := hu.ne
  have hRankBound : ∀ i, S.projectedUnitValuation (u i) ≤ n746359 S.projectedUnitValuation u := fun i =>
    Finset.le_sup (f := fun i => S.projectedUnitValuation (u i)) (Finset.mem_univ i)
  have hle : ∀ i, S.w d (u i) ≤ n746359 (S.w d) u := fun i =>
    Finset.le_sup (f := fun i => S.w d (u i)) (Finset.mem_univ i)
  obtain ⟨i0, -, hiBound3⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => S.projectedUnitValuation (u i))
  obtain ⟨hInvJNonneg, -, hj0⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => S.w d (u i))
  change n746359 S.projectedUnitValuation u = S.projectedUnitValuation (u i0) at hiBound3
  change n746359 (S.w d) u = S.w d (u hInvJNonneg) at hj0
  have hex : S.w d (u 0) = n746359 (S.w d) u ∨ S.w d (u 1) = n746359 (S.w d) u ∨
      S.w d (u 2) = n746359 (S.w d) u ∨ S.w d (u 3) = n746359 (S.w d) u := by
    fin_cases hInvJNonneg
    · exact Or.inl hj0.symm
    · exact Or.inr (Or.inl hj0.symm)
    · exact Or.inr (Or.inr (Or.inl hj0.symm))
    · exact Or.inr (Or.inr (Or.inr hj0.symm))
  have hw0 : ∀ g : F, g ≠ 0 → S.w d g ≠ 0 := fun g hg => (Valuation.ne_zero_iff _).mpr hg
  have hai : ∀ i, S.w d (u i) ≠ 0 := fun i => hw0 _ (hNonzero i)
  have hNNeZero : n746359 (S.w d) u ≠ 0 := hj0 ▸ hai hInvJNonneg
  have hNNeZero5 : n746359 S.projectedUnitValuation u ≠ 0 := hiBound3 ▸ (Valuation.ne_zero_iff _).mpr (hNonzero i0)
  have hNPos : 0 < n746359 (S.w d) u ^ 2 := pow_pos (pos_iff_ne_zero.mpr hNNeZero) 2
  have hNPosAux : 0 < n746359 S.projectedUnitValuation u ^ 2 := pow_pos (pos_iff_ne_zero.mpr hNNeZero5) 2
  have he : S.w d η ≠ 0 := hw0 _ hη
  have hX : ∀ k, k ≠ 0 → S.w d (u 0 + u k) ≠ 0 := fun k hk => hw0 _ (hu.off 0 k (Ne.symm hk))
  have hPair23_2 : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hsum
  have hPair13 : u 1 + u 3 = -(u 0 + u 2) := by linear_combination hsum
  have hPairAux11 : u 1 + u 2 = -(u 0 + u 3) := by linear_combination hsum
  have hPP23Eq : S.w d (u 2 + u 3) = S.w d (u 0 + u 1) := by rw [hPair23_2, Valuation.map_neg]
  have hThirteenTenths : S.w d (u 1 + u 3) = S.w d (u 0 + u 2) := by rw [hPair13, Valuation.map_neg]
  have hBlockUpperRight : S.w d (u 1 + u 2) = S.w d (u 0 + u 3) := by rw [hPairAux11, Valuation.map_neg]
  have zmod2_eq_zero_or_one : S.projectedUnitValuation (u 0 + u 1) = n746359 S.projectedUnitValuation u := hS1 1 (by decide)
  have hPair02 : S.projectedUnitValuation (u 0 + u 2) = n746359 S.projectedUnitValuation u := hS1 2 (by decide)
  have hPair03 : S.projectedUnitValuation (u 0 + u 3) = n746359 S.projectedUnitValuation u := hS1 3 (by decide)
  have hCombo23Lt : S.projectedUnitValuation (u 2 + u 3) = n746359 S.projectedUnitValuation u := by rw [hPair23_2, Valuation.map_neg, zmod2_eq_zero_or_one]
  have hCombo31Lt : S.projectedUnitValuation (u 1 + u 3) = n746359 S.projectedUnitValuation u := by rw [hPair13, Valuation.map_neg, hPair02]
  have hSymSwap : S.projectedUnitValuation (u 1 + u 2) = n746359 S.projectedUnitValuation u := by rw [hPairAux11, Valuation.map_neg, hPair03]
  have hTransferMax : ∀ (g : F) k, S.projectedUnitValuation g = n746359 S.projectedUnitValuation u → S.w d g ≤ S.w d (u k) →
      S.projectedUnitValuation (u k) = n746359 S.projectedUnitValuation u := fun g k hg h =>
    le_antisymm (hRankBound k) (hg ▸ base_le_of_direction_le4 S d h)
  have hBaseMaxOfMax : ∀ k, S.w d (u k) = n746359 (S.w d) u → S.projectedUnitValuation (u k) = n746359 S.projectedUnitValuation u := fun k h =>
    hTransferMax (u i0) k hiBound3.symm (h ▸ hle i0)
  have hSlice : ∀ (g : F) k, S.projectedUnitValuation (g + u k) = n746359 S.projectedUnitValuation u → S.projectedUnitValuation g < n746359 S.projectedUnitValuation u →
      S.projectedUnitValuation (u k) = n746359 S.projectedUnitValuation u := by
    intro g k hs hg
    have := S.projectedUnitValuation.map_add g (u k)
    rw [hs] at this
    exact le_antisymm (hRankBound k) (le_of_le_max_of_left_lt this hg)
  have hpp : ∀ k l, k ≠ l → S.projectedUnitValuation (u k) = n746359 S.projectedUnitValuation u → S.projectedUnitValuation (u l) = n746359 S.projectedUnitValuation u →
      pp D (S.w d) u k l = S.w d (u k) * S.w d (u l) *
        ((S.w d η * S.w d (u k + u l)) ^ 7 / n746359 (S.w d) u ^ 2) := by
    intro k l hCeil hk hl
    have h := valuation_lt_of_base_lt S d (hS2 k l hCeil hk hl)
    have hom : S.w d (logDeriv2 D (u k / u l)) = S.w d η * S.w d (u k + u l) := by
      rw [Valuation.map_eq_of_sub_lt _ h, map_mul]
    simp only [pp, map_mul, map_pow, hom, mul_div_assoc]
  have hPpLe : ∀ k l, pp D (S.w d) u k l ≤ f670928 D (S.w d) u := fun k l =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2) (Finset.mem_univ (k, l))
  obtain ⟨⟨k1_2, l1⟩, -, hep⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2)
  change f670928 D (S.w d) u = pp D (S.w d) u k1_2 l1 at hep
  have hKlAux : k1_2 ≠ l1 := by
    rintro rfl
    have h0 : pp D (S.w d) u k1_2 k1_2 = 0 := by
      simp [pp, logDeriv2, div_self (hNonzero k1_2)]
    rw [hep, h0] at hn
    exact absurd hn (not_lt.mpr zero_le)
  have hBothBaseMax : S.projectedUnitValuation (u k1_2) = n746359 S.projectedUnitValuation u ∧ S.projectedUnitValuation (u l1) = n746359 S.projectedUnitValuation u := by
    by_contra hc
    have hlt : S.projectedUnitValuation (u k1_2) < n746359 S.projectedUnitValuation u ∨ S.projectedUnitValuation (u l1) < n746359 S.projectedUnitValuation u := by
      rcases not_and_or.mp hc with h | h
      · exact Or.inl (lt_of_le_of_ne (hRankBound k1_2) h)
      · exact Or.inr (lt_of_le_of_ne (hRankBound l1) h)
    have h3 := hSBound k1_2 l1 hKlAux hlt
    obtain ⟨⟨k2, routing_lower_bound⟩, -, hPos10⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun c : Fin 4 × Fin 4 => pp D S.projectedUnitValuation u c.1 c.2)
    change f670928 D S.projectedUnitValuation u = pp D S.projectedUnitValuation u k2 routing_lower_bound at hPos10
    rw [hPos10] at h3
    simp only [pp] at h3
    have h4 := valuation_lt_of_base_lt S d ((div_lt_div_iff_of_pos_right hNPosAux).mp h3)
    have h5 : pp D (S.w d) u k1_2 l1 < pp D (S.w d) u k2 routing_lower_bound := by
      simp only [pp]
      exact (div_lt_div_iff_of_pos_right hNPos).mpr h4
    exact absurd (hep ▸ hPpLe k2 routing_lower_bound) (not_le.mpr h5)
  have hNN : max (S.w d (u 0) * S.w d (u 1)) (S.w d (u 2) * S.w d (u 3)) *
      ((S.w d η * S.w d (u 0 + u 1)) ^ 7 / n746359 (S.w d) u ^ 2) ≤ o153732 D (S.w d) u := by
    unfold o153732
    by_cases hA : S.projectedUnitValuation (u 0) = n746359 S.projectedUnitValuation u ∧ S.projectedUnitValuation (u 1) = n746359 S.projectedUnitValuation u
    · by_cases hB : S.projectedUnitValuation (u 2) = n746359 S.projectedUnitValuation u ∧ S.projectedUnitValuation (u 3) = n746359 S.projectedUnitValuation u
      · rw [hpp 0 1 (by decide) hA.1 hA.2, hpp 2 3 (by decide) hB.1 hB.2, hPP23Eq]
        rcases le_total (S.w d (u 0) * S.w d (u 1)) (S.w d (u 2) * S.w d (u 3)) with h | h
        · rw [max_eq_right h]
          exact le_max_right _ _
        · rw [max_eq_left h]
          exact le_max_left _ _
      · have hlt : S.projectedUnitValuation (u 2 * u 3) < S.projectedUnitValuation (u 0 * u 1) := by
          rw [map_mul, map_mul, hA.1, hA.2]
          refine mul_lt_sq_of_one_lt (hRankBound 2) (hRankBound 3) hNNeZero5 ?_
          rcases not_and_or.mp hB with h | h
          · exact Or.inl (lt_of_le_of_ne (hRankBound 2) h)
          · exact Or.inr (lt_of_le_of_ne (hRankBound 3) h)
        have h := valuation_lt_of_base_lt S d hlt
        rw [map_mul, map_mul] at h
        rw [max_eq_left h.le, hpp 0 1 (by decide) hA.1 hA.2]
        exact le_max_left _ _
    · have hB : S.projectedUnitValuation (u 2) = n746359 S.projectedUnitValuation u ∧ S.projectedUnitValuation (u 3) = n746359 S.projectedUnitValuation u := by
        rcases not_and_or.mp hA with h | h
        · have h' := lt_of_le_of_ne (hRankBound 0) h
          exact ⟨hSlice _ 2 hPair02 h', hSlice _ 3 hPair03 h'⟩
        · have h' := lt_of_le_of_ne (hRankBound 1) h
          exact ⟨hSlice _ 2 hSymSwap h', hSlice _ 3 hCombo31Lt h'⟩
      have hlt : S.projectedUnitValuation (u 0 * u 1) < S.projectedUnitValuation (u 2 * u 3) := by
        rw [map_mul, map_mul, hB.1, hB.2]
        refine mul_lt_sq_of_one_lt (hRankBound 0) (hRankBound 1) hNNeZero5 ?_
        rcases not_and_or.mp hA with h | h
        · exact Or.inl (lt_of_le_of_ne (hRankBound 0) h)
        · exact Or.inr (lt_of_le_of_ne (hRankBound 1) h)
      have h := valuation_lt_of_base_lt S d hlt
      rw [map_mul, map_mul] at h
      rw [max_eq_right h.le, hpp 2 3 (by decide) hB.1 hB.2, hPP23Eq]
      exact le_max_right _ _
  have hcontra : ∀ M, (∀ k l, k ≠ l → S.w d (u k) * S.w d (u l) *
      ((S.w d η * S.w d (u k + u l)) ^ 7 / n746359 (S.w d) u ^ 2) ≤ M) →
      M ≤ o153732 D (S.w d) u → False := by
    intro M hM hMAux6
    have := hM k1_2 l1 hKlAux
    rw [← hpp k1_2 l1 hKlAux hBothBaseMax.1 hBothBaseMax.2, ← hep] at this
    exact absurd (this.trans hMAux6) (not_le.mpr hn)
  have tr : ∀ k l, S.w d (u k) ≤ max (S.w d (u k + u l)) (S.w d (u l)) := fun k l =>
    valuation_le_max_add_right _ _ _
  have hTriZeroOne := tr 0 1
  have t10 : S.w d (u 1) ≤ max (S.w d (u 0 + u 1)) (S.w d (u 0)) := by
    have := tr 1 0; rwa [add_comm (u 1) (u 0)] at this
  have hChain2_2 := tr 0 2
  have hTwentyLe : S.w d (u 2) ≤ max (S.w d (u 0 + u 2)) (S.w d (u 0)) := by
    have := tr 2 0; rwa [add_comm (u 2) (u 0)] at this
  have hChain3_2 := tr 0 3
  have hBound30 : S.w d (u 3) ≤ max (S.w d (u 0 + u 3)) (S.w d (u 0)) := by
    have := tr 3 0; rwa [add_comm (u 3) (u 0)] at this
  have hMax23 : S.w d (u 2) ≤ max (S.w d (u 0 + u 1)) (S.w d (u 3)) := by
    have := tr 2 3; rwa [hPP23Eq] at this
  have hBoundFrom01 : S.w d (u 3) ≤ max (S.w d (u 0 + u 1)) (S.w d (u 2)) := by
    have := tr 3 2; rwa [add_comm (u 3) (u 2), hPP23Eq] at this
  have hOrderComparison : S.w d (u 1) ≤ max (S.w d (u 0 + u 2)) (S.w d (u 3)) := by
    have := tr 1 3; rwa [hThirteenTenths] at this
  have hBoundFrom02 : S.w d (u 3) ≤ max (S.w d (u 0 + u 2)) (S.w d (u 1)) := by
    have := tr 3 1; rwa [add_comm (u 3) (u 1), hThirteenTenths] at this
  have hChain1 : S.w d (u 1) ≤ max (S.w d (u 0 + u 3)) (S.w d (u 2)) := by
    have := tr 1 2; rwa [hBlockUpperRight] at this
  have hBoundFrom03 : S.w d (u 2) ≤ max (S.w d (u 0 + u 3)) (S.w d (u 1)) := by
    have := tr 2 1; rwa [add_comm (u 2) (u 1), hBlockUpperRight] at this
  have hPair01_3 : S.w d (u 0 + u 1) ≤ max (S.w d (u 2)) (S.w d (u 3)) := by
    rw [← hPP23Eq]; exact (S.w d).map_add _ _
  have hSum02Le : S.w d (u 0 + u 2) ≤ max (S.w d (u 1)) (S.w d (u 3)) := by
    rw [← hThirteenTenths]; exact (S.w d).map_add _ _
  have hSum03Le : S.w d (u 0 + u 3) ≤ max (S.w d (u 1)) (S.w d (u 2)) := by
    rw [← hBlockUpperRight]; exact (S.w d).map_add _ _
  have offDiagBlock : S.w d (u 0 + u 1) ≤ max (S.w d (u 0)) (S.w d (u 1)) := (S.w d).map_add _ _
  have hBound24 : S.w d (u 0 + u 2) ≤ max (S.w d (u 0)) (S.w d (u 2)) := (S.w d).map_add _ _
  have hLe03 : S.w d (u 0 + u 3) ≤ max (S.w d (u 0)) (S.w d (u 3)) := (S.w d).map_add _ _
  have hSizeBound2 : ∀ k, S.w d (u 0 + u k) ≤ n746359 (S.w d) u := fun k =>
    ((S.w d).map_add _ _).trans (max_le (hle 0) (hle k))
  have h2 : S.projectedUnitValuation 2 < 1 := by simpa using S.small
  have ht : ∀ k, k ≠ 0 → S.w d (2 * u 0) < S.w d (u 0 + u k) := by
    intro k hk
    apply valuation_lt_of_base_lt S d
    rw [map_mul, hS1 k hk]
    exact (mul_lt_of_lt_one_left (pos_iff_ne_zero.mpr
      ((Valuation.ne_zero_iff _).mpr (hNonzero 0))) h2).trans_le (hRankBound 0)
  have m1 : S.w d (u 0 + u 1) ≤
      max (S.w d (2 * u 0)) (max (S.w d (u 0 + u 2)) (S.w d (u 0 + u 3))) := by
    rw [show u 0 + u 1 = 2 * u 0 - (u 0 + u 2) - (u 0 + u 3) by linear_combination hsum]
    exact valuation_sub_sub_le_max _ _ _ _
  have rho_inv_mul_rho : S.w d (u 0 + u 2) ≤
      max (S.w d (2 * u 0)) (max (S.w d (u 0 + u 1)) (S.w d (u 0 + u 3))) := by
    rw [show u 0 + u 2 = 2 * u 0 - (u 0 + u 1) - (u 0 + u 3) by linear_combination hsum]
    exact valuation_sub_sub_le_max _ _ _ _
  have hBound2_2 : S.w d (u 0 + u 3) ≤
      max (S.w d (2 * u 0)) (max (S.w d (u 0 + u 1)) (S.w d (u 0 + u 2))) := by
    rw [show u 0 + u 3 = 2 * u 0 - (u 0 + u 1) - (u 0 + u 2) by linear_combination hsum]
    exact valuation_sub_sub_le_max _ _ _ _
  have hApprox4 : S.w d (u 1) ≤ S.w d (u 0 + u 1) ∨ S.w d (u 3) ≤ S.w d (u 0 + u 1) := by
    by_contra h
    simp only [not_or, not_le] at h
    exact hN ⟨hn, h.1, h.2⟩
  have hA1 := not_all_three_bounds_strict (hle 0) hex hTriZeroOne t10 hTwentyLe hChain3_2 hBound30 hApprox4
  have hSmall02Max01 : S.w d (u 0 + u 2) < n746359 (S.w d) u → S.w d (u 0 + u 1) = n746359 (S.w d) u →
      S.w d (u 0 + u 3) = n746359 (S.w d) u → False := by
    intro hz h1 h3
    have hex' : S.w d (u 0) = n746359 (S.w d) u ∨ S.w d (u 1) = n746359 (S.w d) u ∨
        S.w d (u 3) = n746359 (S.w d) u ∨ S.w d (u 2) = n746359 (S.w d) u := by
      rcases hex with h | h | h | h <;> simp [h]
    have ratio_height_double := four_pair_weight_bounds (e := S.w d η) hNNeZero he (hX 2 (by decide)) (hle 0) (hle 1)
      (hle 3) (hle 2) hex' hz hChain2_2 hTwentyLe hOrderComparison hBoundFrom02 hSum02Le hBound24
    rw [mul_comm (S.w d (u 3)) (S.w d (u 2))] at ratio_height_double
    refine hcontra _ (all_pair_bounds_of_six (S.w d) u hsum
      (fun v => (S.w d η * v) ^ 7 / n746359 (S.w d) u ^ 2) _ ?_ ?_ ratio_height_double.2.2.1 ratio_height_double.2.2.2 ?_ ?_) ?_
    · simp only [h1]; exact mul_le_mul_left (le_max_left _ _) _
    · simp only [h1]; exact mul_le_mul_left (le_max_right _ _) _
    · simp only [h3]; exact ratio_height_double.1
    · simp only [h3]; exact ratio_height_double.2.1
    · rw [h1] at hNN; exact hNN
  have hSmall03Max01 : S.w d (u 0 + u 3) < n746359 (S.w d) u → S.w d (u 0 + u 1) = n746359 (S.w d) u →
      S.w d (u 0 + u 2) = n746359 (S.w d) u → False := by
    intro hz h1 h2'
    have ratio_height_double := four_pair_weight_bounds (e := S.w d η) hNNeZero he (hX 3 (by decide)) (hle 0) (hle 1)
      (hle 2) (hle 3) hex hz hChain3_2 hBound30 hChain1 hBoundFrom03 hSum03Le hLe03
    refine hcontra _ (all_pair_bounds_of_six (S.w d) u hsum
      (fun v => (S.w d η * v) ^ 7 / n746359 (S.w d) u ^ 2) _ ?_ ?_ ?_ ?_ ratio_height_double.2.2.1 ratio_height_double.2.2.2) ?_
    · simp only [h1]; exact mul_le_mul_left (le_max_left _ _) _
    · simp only [h1]; exact mul_le_mul_left (le_max_right _ _) _
    · simp only [h2']; exact ratio_height_double.1
    · simp only [h2']; exact ratio_height_double.2.1
    · rw [h1] at hNN; exact hNN
  have hX2 : S.w d (u 0 + u 2) = n746359 (S.w d) u := by
    by_contra hLeftNeZero
    have hTwoLt := lt_of_le_of_ne (hSizeBound2 2) hLeftNeZero
    have hX1 : S.w d (u 0 + u 1) = n746359 (S.w d) u := by
      by_contra hAuxNeZero
      have hOneLt3 := lt_of_le_of_ne (hSizeBound2 1) hAuxNeZero
      have hThreeLt : S.w d (u 0 + u 3) < n746359 (S.w d) u := by
        refine lt_of_le_of_ne (hSizeBound2 3) fun h3 => ?_
        have := hBound2_2.trans_lt (max_lt ((ht 1 (by decide)).trans hOneLt3) (max_lt hOneLt3 hTwoLt))
        exact absurd h3 this.ne
      exact hA1 ⟨hOneLt3, hTwoLt, hThreeLt⟩
    have hCubeMono : S.w d (u 0 + u 3) = n746359 (S.w d) u := by
      by_contra huThreeVal
      have hThreeLt := lt_of_le_of_ne (hSizeBound2 3) huThreeVal
      have := m1.trans_lt (max_lt ((ht 2 (by decide)).trans hTwoLt) (max_lt hTwoLt hThreeLt))
      exact absurd hX1 this.ne
    exact hSmall02Max01 hTwoLt hX1 hCubeMono
  have hCubeMono : S.w d (u 0 + u 3) = n746359 (S.w d) u := by
    by_contra huThreeVal
    have hThreeLt := lt_of_le_of_ne (hSizeBound2 3) huThreeVal
    have hX1 : S.w d (u 0 + u 1) = n746359 (S.w d) u := by
      by_contra hAuxNeZero
      have hOneLt3 := lt_of_le_of_ne (hSizeBound2 1) hAuxNeZero
      have := rho_inv_mul_rho.trans_lt (max_lt ((ht 1 (by decide)).trans hOneLt3) (max_lt hOneLt3 hThreeLt))
      exact absurd hX2 this.ne
    exact hSmall03Max01 hThreeLt hX1 hX2
  have hCTwoLe : min (max (S.w d (u 0)) (S.w d (u 1))) (max (S.w d (u 2)) (S.w d (u 3))) ≤
      S.w d (u 0 + u 1) := by
    rcases hApprox4 with h | h
    · exact min_le_of_left_le (max_le (hTriZeroOne.trans (max_le le_rfl h)) h)
    · exact min_le_of_right_le (max_le (hMax23.trans (max_le le_rfl h)) h)
  have hDistinctMaxPair : ∀ k l, k ≠ l → S.projectedUnitValuation (u k) = n746359 S.projectedUnitValuation u → S.projectedUnitValuation (u l) = n746359 S.projectedUnitValuation u →
      S.w d (u k + u l) = n746359 (S.w d) u → S.w d (u k) = n746359 (S.w d) u →
      S.w d (u 0 + u 1) ≤ S.w d (u l) →
      S.w d η ^ 7 * n746359 (S.w d) u ^ 6 * S.w d (u 0 + u 1) ≤ f670928 D (S.w d) u := by
    intro k l hCeil hk hl hs hkLe hPointNondeg
    calc S.w d η ^ 7 * n746359 (S.w d) u ^ 6 * S.w d (u 0 + u 1)
        ≤ S.w d η ^ 7 * n746359 (S.w d) u ^ 6 * S.w d (u l) := mul_le_mul_right hPointNondeg _
      _ = S.w d (u k) * S.w d (u l) *
          ((S.w d η * S.w d (u k + u l)) ^ 7 / n746359 (S.w d) u ^ 2) := by
        rw [hs, hkLe, ← mul_div_assoc]
        exact (normalize_weighted_seventh_power hNNeZero (hai l) he).symm
      _ = pp D (S.w d) u k l := (hpp k l hCeil hk hl).symm
      _ ≤ f670928 D (S.w d) u := hPpLe k l
  have hEntry2 : S.w d (u 1 + u 0) = S.w d (u 0 + u 1) := by rw [add_comm (u 1) (u 0)]
  have e2_zero : S.w d (u 2 + u 0) = S.w d (u 0 + u 2) := by rw [add_comm (u 2) (u 0)]
  have hPowThirtyEq : S.w d (u 3 + u 0) = S.w d (u 0 + u 3) := by rw [add_comm (u 3) (u 0)]
  have third_root_sub_second_ne_zero : S.w d (u 2 + u 1) = S.w d (u 0 + u 3) := by rw [add_comm (u 2) (u 1), hBlockUpperRight]
  have hPair31 : S.w d (u 3 + u 1) = S.w d (u 0 + u 2) := by rw [add_comm (u 3) (u 1), hThirteenTenths]
  have hCLe : S.w d η ^ 7 * n746359 (S.w d) u ^ 6 * S.w d (u 0 + u 1) ≤ f670928 D (S.w d) u := by
    rcases hex with h | h | h | h
    · rcases le_max_iff.mp hPair01_3 with h' | h'
      · exact hDistinctMaxPair 0 2 (by decide) (hBaseMaxOfMax 0 h) (hTransferMax _ 2 zmod2_eq_zero_or_one h') hX2 h h'
      · exact hDistinctMaxPair 0 3 (by decide) (hBaseMaxOfMax 0 h) (hTransferMax _ 3 zmod2_eq_zero_or_one h') hCubeMono h h'
    · rcases le_max_iff.mp hPair01_3 with h' | h'
      · exact hDistinctMaxPair 1 2 (by decide) (hBaseMaxOfMax 1 h) (hTransferMax _ 2 zmod2_eq_zero_or_one h') (hBlockUpperRight.trans hCubeMono) h h'
      · exact hDistinctMaxPair 1 3 (by decide) (hBaseMaxOfMax 1 h) (hTransferMax _ 3 zmod2_eq_zero_or_one h') (hThirteenTenths.trans hX2) h h'
    · rcases le_max_iff.mp offDiagBlock with h' | h'
      · exact hDistinctMaxPair 2 0 (by decide) (hBaseMaxOfMax 2 h) (hTransferMax _ 0 zmod2_eq_zero_or_one h') (e2_zero.trans hX2) h h'
      · exact hDistinctMaxPair 2 1 (by decide) (hBaseMaxOfMax 2 h) (hTransferMax _ 1 zmod2_eq_zero_or_one h') (third_root_sub_second_ne_zero.trans hCubeMono) h h'
    · rcases le_max_iff.mp offDiagBlock with h' | h'
      · exact hDistinctMaxPair 3 0 (by decide) (hBaseMaxOfMax 3 h) (hTransferMax _ 0 zmod2_eq_zero_or_one h') (hPowThirtyEq.trans hCubeMono) h h'
      · exact hDistinctMaxPair 3 1 (by decide) (hBaseMaxOfMax 3 h) (hTransferMax _ 1 zmod2_eq_zero_or_one h') (hPair31.trans hX2) h h'
  have hXOneNe := hX 1 (by decide)
  have hRatioPos5 : 0 < pairMaxRatio (S.w d) u := by
    unfold pairMaxRatio
    refine div_pos (lt_min ?_ ?_) (pos_iff_ne_zero.mpr hNNeZero)
    · exact (pos_iff_ne_zero.mpr (hai 0)).trans_le (le_max_left _ _)
    · exact (pos_iff_ne_zero.mpr (hai 2)).trans_le (le_max_left _ _)
  have hFourK : pairMaxRatio (S.w d) u ≤ S.w d (u 0 + u 1) / n746359 (S.w d) u := by
    unfold pairMaxRatio
    exact div_le_div₀ zero_le hCTwoLe (pos_iff_ne_zero.mpr hNNeZero) le_rfl
  have hV : V (S.w d) u η =
      (S.w d η ^ 14 * S.w d (u 0 + u 1) ^ 4 * n746359 (S.w d) u ^ 10) ^ 7 := by
    unfold V
    rw [hX2, hCubeMono, max_self, max_eq_right (hSizeBound2 1)]
    exact rectangle_weight_eq_seventh_power hNNeZero hXOneNe he
  have hDataZ : S.w d η ^ 14 * S.w d (u 0 + u 1) ^ 4 * n746359 (S.w d) u ^ 10 ≤
      (S.w d (u 0 + u 1) / n746359 (S.w d) u) ^ 7 * f670928 D (S.w d) u ^ 2 / pairMaxRatio (S.w d) u ^ 5 := by
    rw [← simplify_scaled_pair_weight hNNeZero hXOneNe he]
    exact div_le_div₀ zero_le (mul_le_mul_right (pow_le_pow_left' hCLe 2) _)
      (pow_pos hRatioPos5 5) (pow_le_pow_left' hFourK 5)
  unfold localValuationBound
  refine le_max_of_le_left (le_max_of_le_right ?_)
  rw [hV]
  exact pow_le_pow_left' hDataZ 7

theorem mul_lt_mul_right_of_ne_zero3 {a b c : Γ} (hc : c ≠ 0) (h : a < b) : a * c < b * c :=
  lt_of_not_ge fun h' => h.not_ge (by simpa [mul_inv_cancel_right₀ hc] using mul_le_mul_left h' c⁻¹)

theorem mul_lt_mul_of_lt_of_le2 {a b c d : Γ} (h1 : a < b) (h2 : c ≤ d) (hd : d ≠ 0) : a * c < b * d :=
  (mul_le_mul_right h2 a).trans_lt (mul_lt_mul_right_of_ne_zero3 hd h1)

theorem lt_of_mul_lt_mul_right5 {a b c : Γ} (h : a * c < b * c) : a < b :=
  lt_of_not_ge fun h' => h.not_ge (mul_le_mul_left h' c)

theorem mul_right_cancel_of_ne_zero {a b c : Γ} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  simpa [mul_inv_cancel_right₀ hc] using congrArg (· * c⁻¹) h

theorem direction_le_implies_base_le {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) {a b : F} (h : S.w d a ≤ S.w d b) : S.projectedUnitValuation a ≤ S.projectedUnitValuation b := by
  by_cases ha : a = 0
  · simp [ha]
  have hb : b ≠ 0 := by
    rintro rfl
    rw [map_zero] at h
    exact ha ((Valuation.zero_iff _).mp (le_antisymm h zero_le))
  have hlg : size2 (S.w d a) ≤ size2 (S.w d b) := by
    rcases (le_iff_dim_lt_or_eq (by simpa using ha) (by simpa using hb)).mp h with h1 | ⟨h1, _⟩
    · exact h1.le
    · exact h1.le
  rw [S.size, S.size] at hlg
  rw [le_iff_dim_lt_or_eq (by simpa using ha) (by simpa using hb), S.real2, S.real2]
  rcases hlg.lt_or_eq with h1 | h1
  · exact Or.inl h1
  · exact Or.inr ⟨h1, le_rfl⟩

theorem maximal_and_paired_of_small_sum {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : NondegenerateSolution D u) (projectedUnitValuation W : Valuation F Γ)
    (hdn : ∀ a b, W a ≤ W b → projectedUnitValuation a ≤ projectedUnitValuation b) (η : F) (hS : ScaleCondition D projectedUnitValuation u η)
    (h1 : W (u 0 + u 1) < W (u 1)) (h3 : W (u 0 + u 1) < W (u 3)) :
    (∀ k, projectedUnitValuation (u k) = n746359 projectedUnitValuation u) ∧ W (u 0) = W (u 1) ∧ W (u 2) = W (u 3) := by
  have hle : ∀ k, projectedUnitValuation (u k) ≤ n746359 projectedUnitValuation u := fun k =>
    Finset.le_sup (f := fun i => projectedUnitValuation (u i)) (Finset.mem_univ k)
  have hs1 : projectedUnitValuation (u 0 + u 1) = n746359 projectedUnitValuation u := hS.1 1 (by decide)
  have e0 : W (u 0) = W (u 1) := by
    have : u 0 = (u 0 + u 1) - u 1 := by ring
    rw [this, Valuation.map_sub_eq_of_lt_right _ h1]
  have e2 : W (u 2) = W (u 3) := by
    have hsum := hu.eq
    simp only [Fin.sum_univ_four] at hsum
    have : u 2 = -((u 0 + u 1) + u 3) := by linear_combination hsum
    rw [this, Valuation.map_neg, Valuation.map_add_eq_of_lt_right _ h3]
  have f1 : projectedUnitValuation (u 1) = n746359 projectedUnitValuation u := le_antisymm (hle 1) (by rw [← hs1]; exact hdn _ _ h1.le)
  have hCombined3 : projectedUnitValuation (u 3) = n746359 projectedUnitValuation u := le_antisymm (hle 3) (by rw [← hs1]; exact hdn _ _ h3.le)
  have hAtZero3 : projectedUnitValuation (u 0) = n746359 projectedUnitValuation u := by
    rw [← f1]; exact le_antisymm (hdn _ _ e0.le) (hdn _ _ e0.ge)
  have f2 : projectedUnitValuation (u 2) = n746359 projectedUnitValuation u := by
    rw [← hCombined3]; exact le_antisymm (hdn _ _ e2.le) (hdn _ _ e2.ge)
  refine ⟨fun k => ?_, e0, e2⟩
  match k with
  | 0 => exact hAtZero3
  | 1 => exact f1
  | 2 => exact f2
  | 3 => exact hCombined3

theorem valuation_sub_lt_of_both_lt {F : Type} [Field F] (v : Valuation F Γ) {x y : F} {L : Γ}
    (hx : v x < L) (hy : v y < L) : v (x - y) < L := by
  rw [sub_eq_add_neg]
  exact Valuation.map_add_lt _ hx (by rwa [Valuation.map_neg])

theorem div_le_one_of_le2 {a c : Γ} (hc : c ≠ 0) (h : a ≤ c) : a / c ≤ 1 := by
  rw [div_eq_mul_inv]
  calc a * c⁻¹ ≤ c * c⁻¹ := mul_le_mul_left h _
    _ = 1 := mul_inv_cancel₀ hc

theorem le_of_mul_le_mul_right2 {a b c : Γ} (hc : c ≠ 0) (h : a * c ≤ b * c) : a ≤ b :=
  le_of_not_gt fun h' => h.not_gt (mul_lt_mul_right_of_ne_zero3 hc h')

theorem sq_lt_sq_of_lt {a b : Γ} (h : a < b) : a ^ 2 < b ^ 2 := by
  rw [sq, sq]
  exact mul_lt_mul_of_lt_of_le2 h h.le (zero_le.trans_lt h).ne'

theorem exists_max_with_base_bound {F : Type} [Field F] (projectedUnitValuation W : Valuation F Γ) (a b : F) {L : Γ}
    (ha : projectedUnitValuation a ≤ L) (hb : projectedUnitValuation b ≤ L) : ∃ z, W z = max (W a) (W b) ∧ projectedUnitValuation z ≤ L := by
  rcases le_total (W a) (W b) with h | h
  · exact ⟨b, (max_eq_right h).symm, hb⟩
  · exact ⟨a, (max_eq_left h).symm, ha⟩

theorem log_deriv_neg_eq {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : F) : logDeriv2 D (-x) = logDeriv2 D x := by
  unfold logDeriv2
  rw [map_neg, neg_div_neg_eq]

theorem lt_of_le_valuation_two_mul {F : Type} [Field F] (projectedUnitValuation : Valuation F Γ) (h2 : projectedUnitValuation 2 < 1) {a : F}
    {L : Γ} (hL : L ≠ 0) (ha : projectedUnitValuation a ≤ projectedUnitValuation 2 * L) : projectedUnitValuation a < L :=
  ha.trans_lt (by simpa using mul_lt_mul_right_of_ne_zero3 hL h2)

theorem valuation_lt_of_common_scaling {F : Type} [Field F] (W : Valuation F Γ) {X Y c P Q z : F}
    (hX : X * z = c * P) (hY : Y * z = c * Q) (hc : c ≠ 0) (h : W P < W Q) : W X < W Y := by
  refine lt_of_mul_lt_mul_right5 (c := W z) ?_
  rw [← map_mul, ← map_mul, hX, hY, map_mul, map_mul, mul_comm (W c), mul_comm (W c)]
  exact mul_lt_mul_right_of_ne_zero3 (by simpa using hc) h

theorem pair_sum_lt_of_submaximal_pairing {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (W : Valuation F Γ) (η : F)
    (hNonzero : ∀ k, u k ≠ 0) (hsum : u 0 + u 1 + u 2 + u 3 = 0)
    (hom : ∀ k l, k ≠ l → W (logDeriv2 D (u k / u l)) = W η * W (u k + u l))
    (hWitness : ∀ k, W (u k) = W (u 1)) (h2u : W (2 * u 0) < W (u 0 + u 1))
    (hn : o153732 D W u < f670928 D W u) : W (u 0 + u 1) < W (u 1 + u 3) := by
  by_contra hc
  rw [not_lt] at hc
  have hAuxBound2 : W (u 0 + u 3) ≤ W (u 0 + u 1) := by
    have e : u 0 + u 3 = 2 * u 0 - (u 0 + u 1) + (u 1 + u 3) := by ring
    rw [e]
    exact (Valuation.map_add _ _ _).trans
      (max_le ((Valuation.map_sub _ _ _).trans (max_le h2u.le le_rfl)) hc)
  have hNondeg : ∀ i j : Fin 4, i ≠ j → W (u i + u j) ≤ W (u 0 + u 1) := by
    intro i j hij
    match i, j with
    | 0, 0 => exact absurd rfl hij
    | 1, 1 => exact absurd rfl hij
    | 2, 2 => exact absurd rfl hij
    | 3, 3 => exact absurd rfl hij
    | 0, 1 => exact le_rfl
    | 1, 0 => rw [add_comm]
    | 2, 3 =>
      rw [show u 2 + u 3 = -(u 0 + u 1) by linear_combination hsum, Valuation.map_neg]
    | 3, 2 =>
      rw [show u 3 + u 2 = -(u 0 + u 1) by linear_combination hsum, Valuation.map_neg]
    | 0, 2 =>
      rw [show u 0 + u 2 = -(u 1 + u 3) by linear_combination hsum, Valuation.map_neg]
      exact hc
    | 2, 0 =>
      rw [show u 2 + u 0 = -(u 1 + u 3) by linear_combination hsum, Valuation.map_neg]
      exact hc
    | 1, 3 => exact hc
    | 3, 1 => rw [add_comm]; exact hc
    | 0, 3 => exact hAuxBound2
    | 3, 0 => rw [add_comm]; exact hAuxBound2
    | 1, 2 =>
      rw [show u 1 + u 2 = -(u 0 + u 3) by linear_combination hsum, Valuation.map_neg]
      exact hAuxBound2
    | 2, 1 =>
      rw [show u 2 + u 1 = -(u 0 + u 3) by linear_combination hsum, Valuation.map_neg]
      exact hAuxBound2
  have hBlockRatioBound : ∀ i j : Fin 4, W (logDeriv2 D (u i / u j)) ≤ W η * W (u 0 + u 1) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [div_self (hNonzero i)]
      simp [logDeriv2]
    · rw [hom i j hij]
      exact mul_le_mul_right (hNondeg i j hij) _
  have hpp : ∀ i j, pp D W u i j ≤ pp D W u 0 1 := by
    intro i j
    unfold pp
    rw [div_eq_mul_inv _ (n746359 W u ^ 2), div_eq_mul_inv _ (n746359 W u ^ 2)]
    refine mul_le_mul_left ?_ _
    rw [map_mul, map_mul, map_pow, map_mul, map_mul, map_pow, hWitness i, hWitness j, hWitness 0,
      hom 0 1 (by decide)]
    exact mul_le_mul_right (pow_le_pow_left' (hBlockRatioBound i j) 7) _
  have hle : f670928 D W u ≤ o153732 D W u :=
    (Finset.sup_le fun c _ => hpp c.1 c.2).trans (le_max_left _ _)
  exact absurd hn (not_lt.mpr hle)

theorem scaled_half_symbol_lower_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : NondegenerateSolution D u) (projectedUnitValuation W : Valuation F Γ) (δ q : F → F) (η : F)
    (hInd2 : ∀ a b, projectedUnitValuation a < projectedUnitValuation b → W a < W b) (hdn : ∀ a b, W a ≤ W b → projectedUnitValuation a ≤ projectedUnitValuation b)
    (h2 : projectedUnitValuation 2 < 1) (hPow20 : (2 : F) ≠ 0) (hS : ScaleCondition D projectedUnitValuation u η)
    (hDistBound : ∀ k, projectedUnitValuation (u k) = n746359 projectedUnitValuation u) (e0 : W (u 0) = W (u 1)) (e2 : W (u 2) = W (u 3))
    (hN : LocalConfiguration D W u) (hH : projectedUnitValuation (auxiliaryExpression D δ q u) < projectedUnitValuation (η * u 0) ^ 2)
    (hA : IsApproximateDerivation2 2 W δ) (hq : ∀ g, W (q g) ≤ W g ^ 2)
    (hDistEq : ∀ g h g' : F, g ≠ 0 → h ≠ 0 → g' ≠ 0 →
      W (quadraticSymbol D δ q (g * g') h - quadraticSymbol D δ q g h - quadraticSymbol D δ q g' h) ≤
        W 2 * max (size D W δ g h) (size D W δ g' h) ^ 2 ∧
      W (quadraticSymbol D δ q (-1) h - logDeriv2 D h ^ 2) ≤ W 2 * W (logDeriv2 D h) ^ 2 ∧
      W (quadraticSymbol D δ q h h - logDeriv2 D h ^ 2) ≤ W 2 * W (logDeriv2 D h) ^ 2 ∧ (W h ≤ 1 → W (1 + h) = 1 →
        W ((1 + h) ^ 2 * quadraticSymbol D δ q g (1 + h) - h ^ 2 * quadraticSymbol D δ q g h -
          h * logDeriv2 D g * (logDeriv2 D h - logDeriv2 D g)) ≤
        W 2 * max (W (halfSymbol D δ g (1 + h))) (W (logDeriv2 D g)) * W (logDeriv2 D g))) :
    W (η ^ 2 * (u 0 + u 1)) * min (W (u 0 + u 2)) (W (u 0 + u 3)) ≤
      W (scaledPairSumHalfSymbol D δ u) ^ 2 * W (u 1 * u 3) := by
  have hNonzero := hu.ne
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have hs1 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hu0 := hNonzero 0
  have hu1 := hNonzero 1
  have hu2 := hNonzero 2
  have hu3 := hNonzero 3
  have hnNonneg : n746359 projectedUnitValuation u ≠ 0 := by rw [← hDistBound 0]; simpa using hu0
  have hValZeroOne : projectedUnitValuation (u 0 + u 1) = n746359 projectedUnitValuation u := hS.1 1 (by decide)
  have hBaseTwo2 : projectedUnitValuation (u 0 + u 2) = n746359 projectedUnitValuation u := hS.1 2 (by decide)
  have hWPair13 : projectedUnitValuation (u 1 + u 3) = n746359 projectedUnitValuation u := by
    rw [show u 1 + u 3 = -(u 0 + u 2) by linear_combination hsum, Valuation.map_neg, hBaseTwo2]
  have hRatio23 : projectedUnitValuation (u 2 + u 3) = n746359 projectedUnitValuation u := by
    rw [show u 2 + u 3 = -(u 0 + u 1) by linear_combination hsum, Valuation.map_neg, hValZeroOne]
  have hFormula : ∀ k l, k ≠ l → projectedUnitValuation (logDeriv2 D (u k / u l) - η * (u k + u l)) < projectedUnitValuation (η * (u k + u l)) :=
    fun k l hCeil => hS.2.1 k l hCeil (hDistBound k) (hDistBound l)
  have hη : η ≠ 0 := by
    intro h
    have := hFormula 0 1 (by decide)
    rw [h, zero_mul, map_zero] at this
    exact absurd this (not_lt.mpr zero_le)
  have hElim2 : projectedUnitValuation η * n746359 projectedUnitValuation u ≠ 0 := mul_ne_zero (by simpa using hη) hnNonneg
  have hom : ∀ k l, k ≠ l → W (logDeriv2 D (u k / u l)) = W η * W (u k + u l) := fun k l hCeil => by
    rw [← map_mul]; exact Valuation.map_eq_of_sub_lt _ (hInd2 _ _ (hFormula k l hCeil))
  have eq_zero_of_vanishing : ∀ k l, k ≠ l → projectedUnitValuation (logDeriv2 D (u k / u l)) = projectedUnitValuation η * projectedUnitValuation (u k + u l) := fun k l hCeil => by
    rw [← map_mul]; exact Valuation.map_eq_of_sub_lt _ (hFormula k l hCeil)
  obtain ⟨U, hU⟩ : ∃ U, U = u 1 / u 3 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = (u 0 + u 1) / u 3 := ⟨_, rfl⟩
  have hU3 : U ≠ 0 := by rw [hU]; exact div_ne_zero hu1 hu3
  have hNonneg6 : b ≠ 0 := by rw [hb]; exact div_ne_zero hs1 hu3
  have hB : 1 + b = -u 2 / u 3 := by
    rw [hb]; field_simp; linear_combination hsum
  have hB0 : 1 + b ≠ 0 := by rw [hB]; exact div_ne_zero (neg_ne_zero.mpr hu2) hu3
  have hom_defectIdeal_of_mem_graded : logDeriv2 D (1 + b) = logDeriv2 D (u 2 / u 3) := by rw [hB, neg_div, log_deriv_neg_eq]
  have hDBound6 : D b = -D (u 2 / u 3) := by
    have : b = -(u 2 / u 3) - 1 := by linear_combination hB
    rw [this, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero]
  have hBlockTransform : logDeriv2 D b = -(logDeriv2 D (u 2 / u 3)) * u 2 / (u 0 + u 1) := by
    unfold logDeriv2
    rw [hDBound6, hb]
    field_simp
    try ring
  have hThirteenTenths : projectedUnitValuation (logDeriv2 D U - η * (u 1 + u 3)) < projectedUnitValuation η * n746359 projectedUnitValuation u := by
    have := hFormula 1 3 (by decide); rwa [map_mul, hWPair13, ← hU] at this
  have hPP23Eq : projectedUnitValuation (logDeriv2 D (u 2 / u 3) - η * (u 2 + u 3)) < projectedUnitValuation η * n746359 projectedUnitValuation u := by
    have := hFormula 2 3 (by decide); rwa [map_mul, hRatio23] at this
  have hBlockBErrorEq : logDeriv2 D b - η * u 2 =
      -(logDeriv2 D (u 2 / u 3) - η * (u 2 + u 3)) * u 2 / (u 0 + u 1) := by
    rw [hBlockTransform, show u 2 + u 3 = -(u 0 + u 1) by linear_combination hsum]
    field_simp
    ring
  have hIdentity5 : projectedUnitValuation (logDeriv2 D b - η * u 2) < projectedUnitValuation η * n746359 projectedUnitValuation u := by
    rw [hBlockBErrorEq, map_div₀, map_mul, Valuation.map_neg, hDistBound 2, hValZeroOne, mul_div_cancel_right₀ _ hnNonneg]
    exact hPP23Eq
  have hBlockDiffSmall : projectedUnitValuation (logDeriv2 D b - logDeriv2 D U - η * u 0) < projectedUnitValuation η * n746359 projectedUnitValuation u := by
    have e : logDeriv2 D b - logDeriv2 D U - η * u 0 =
        (logDeriv2 D b - η * u 2) - (logDeriv2 D U - η * (u 1 + u 3)) + 2 * (η * u 2) := by
      linear_combination (-η) * hsum
    rw [e]
    refine Valuation.map_add_lt _ (valuation_sub_lt_of_both_lt _ hIdentity5 hThirteenTenths) ?_
    apply lt_of_le_valuation_two_mul projectedUnitValuation h2 hElim2
    rw [map_mul, map_mul, hDistBound 2]
  have hBaseBlockU : projectedUnitValuation (logDeriv2 D U) = projectedUnitValuation η * n746359 projectedUnitValuation u := by rw [hU, eq_zero_of_vanishing 1 3 (by decide), hWPair13]
  have hBaseBlockOneAddB : projectedUnitValuation (logDeriv2 D (1 + b)) = projectedUnitValuation η * n746359 projectedUnitValuation u := by
    rw [hom_defectIdeal_of_mem_graded, eq_zero_of_vanishing 2 3 (by decide), hRatio23]
  have hWBlockU : W (logDeriv2 D U) = W η * W (u 1 + u 3) := by rw [hU]; exact hom 1 3 (by decide)
  have hWBlockOneAddB : W (logDeriv2 D (1 + b)) = W η * W (u 0 + u 1) := by
    rw [hom_defectIdeal_of_mem_graded, hom 2 3 (by decide), show u 2 + u 3 = -(u 0 + u 1) by linear_combination hsum,
      Valuation.map_neg]
  have hWBlockB : W (logDeriv2 D b) = W (η * u 3) := by
    have : W (logDeriv2 D b) = W (η * u 2) :=
      Valuation.map_eq_of_sub_lt _ (hInd2 _ _ (by rwa [map_mul, hDistBound 2]))
    rw [this, map_mul, map_mul, e2]
  have DetNonvanishing : W (logDeriv2 D b - logDeriv2 D U) = W (η * u 0) :=
    Valuation.map_eq_of_sub_lt _ (hInd2 _ _ (by rwa [map_mul, hDistBound 0]))
  have GrowthHypothesis : W (1 + b) = 1 := by
    rw [hB, map_div₀, Valuation.map_neg, e2, div_self (by simpa using hu3)]
  have hWBLeOne : W b ≤ 1 := by
    rw [hb, map_div₀]; exact div_le_one_of_le2 (by simpa using hu3) hN.2.2.le
  have hOneAddBUnit : projectedUnitValuation (1 + b) = 1 := by
    rw [hB, map_div₀, Valuation.map_neg, hDistBound 2, hDistBound 3, div_self hnNonneg]
  have hBValOne : projectedUnitValuation b = 1 := by rw [hb, map_div₀, hValZeroOne, hDistBound 3, div_self hnNonneg]
  have h2u : W (2 * u 0) < W (u 0 + u 1) :=
    hInd2 _ _ (by rw [hValZeroOne]; exact lt_of_le_valuation_two_mul projectedUnitValuation h2 hnNonneg (by rw [map_mul, hDistBound 0]))
  have hK : W (u 0 + u 1) * W (u 3) < W (u 1 + u 3) * W (u 0) := by
    rw [e0]
    rcases lt_trichotomy (W (u 1)) (W (u 3)) with h | h | h
    · rw [Valuation.map_add_eq_of_lt_right _ h, mul_comm (W (u 3))]
      exact mul_lt_mul_right_of_ne_zero3 (by simpa using hu3) hN.2.1
    · have hWitness : ∀ k, W (u k) = W (u 1) := by
        intro k
        match k with
        | 0 => exact e0
        | 1 => rfl
        | 2 => rw [e2, h]
        | 3 => rw [h]
      have hz := pair_sum_lt_of_submaximal_pairing D u W η hNonzero hsum hom hWitness h2u hN.1
      rw [← h]
      exact mul_lt_mul_right_of_ne_zero3 (by simpa using hu1) hz
    · rw [Valuation.map_add_eq_of_lt_left _ h]
      exact mul_lt_mul_of_lt_of_le2 hN.2.1 h.le (by simpa using hu1)
  have hK2 : W (u 0 + u 1) * W (u 1 + u 3) < W (u 3) * W (u 0) := by
    rw [e0]
    rcases le_total (W (u 1)) (W (u 3)) with h | h
    · have hCube2 : W (u 1 + u 3) ≤ W (u 3) := (Valuation.map_add _ _ _).trans (max_le h le_rfl)
      rw [mul_comm (W (u 3))]
      exact mul_lt_mul_of_lt_of_le2 hN.2.1 hCube2 (by simpa using hu3)
    · have htLower : W (u 1 + u 3) ≤ W (u 1) := (Valuation.map_add _ _ _).trans (max_le le_rfl h)
      exact mul_lt_mul_of_lt_of_le2 hN.2.2 htLower (by simpa using hu1)
  have hThree : W (u 0 + u 1) < W (u 0) := by rw [e0]; exact hN.2.1
  obtain ⟨M', hM'⟩ : ∃ M', M' = b * (η * (u 1 + u 3)) * (η * u 0) := ⟨_, rfl⟩
  have hWMPrimeEq : W (b * logDeriv2 D U * (logDeriv2 D b - logDeriv2 D U)) = W M' := by
    rw [hM']; simp only [map_mul, hWBlockU, DetNonvanishing]
  have hBaseMPrime : projectedUnitValuation M' = (projectedUnitValuation η * n746359 projectedUnitValuation u) ^ 2 := by
    rw [hM']; simp only [map_mul, hBValOne, hWPair13, hDistBound 0, one_mul, sq]
  have hMPrimeMulGrouped : M' * u 3 = η ^ 2 * (u 0 + u 1) * ((u 1 + u 3) * u 0) := by
    rw [hM', hb]; field_simp; try ring
  have hMPrimeMulSq : M' * u 3 ^ 2 = η ^ 2 * (u 0 + u 1) * (u 1 + u 3) * (u 3 * u 0) := by
    rw [hM', hb]; field_simp; try ring
  have hMPrimeMul : M' * u 3 = η ^ 2 * (u 0 + u 1) * (u 1 + u 3) * u 0 := by
    rw [hMPrimeMulGrouped]; ring
  have hc1 : η ^ 2 * (u 0 + u 1) ≠ 0 := mul_ne_zero (pow_ne_zero 2 hη) hs1
  have hcBound3 : η ^ 2 * (u 0 + u 1) * (u 1 + u 3) ≠ 0 := mul_ne_zero hc1 (hu.off 1 3 (by decide))
  have hqW : ∀ g, g ≠ 0 → W (q g / g ^ 2) ≤ 1 := fun g hg => by
    rw [map_div₀, map_pow]; exact div_le_one_of_le2 (pow_ne_zero 2 (by simpa using hg)) (hq g)
  have hqd0 : ∀ g y, g ≠ 0 → projectedUnitValuation (q g / g ^ 2 * y) ≤ projectedUnitValuation y := fun g y hg => by
    rw [map_mul]
    have h1 : projectedUnitValuation (q g) ≤ projectedUnitValuation (g ^ 2) := hdn _ _ (by rw [map_pow]; exact hq g)
    have h3 : projectedUnitValuation (q g / g ^ 2) ≤ 1 := by
      rw [map_div₀]; exact div_le_one_of_le2 (by simpa using pow_ne_zero 2 hg) h1
    exact (mul_le_mul_left h3 _).trans_eq (one_mul _)
  have hMulLe17 : W ((1 + b) ^ 2 * logDeriv2 D (1 + b) ^ 2) < W M' := by
    have e : W ((1 + b) ^ 2 * logDeriv2 D (1 + b) ^ 2) = W ((η * (u 0 + u 1)) ^ 2) := by
      simp only [map_mul, map_pow, GrowthHypothesis, hWBlockOneAddB, one_pow, one_mul]
    rw [e]
    refine valuation_lt_of_common_scaling W (z := u 3) (P := (u 0 + u 1) * u 3) (Q := (u 1 + u 3) * u 0)
      (by ring) hMPrimeMulGrouped hc1 ?_
    rw [map_mul, map_mul]; exact hK
  have relationAxioms : W (b ^ 2 * (q U / U ^ 2 * logDeriv2 D b ^ 2)) < W M' := by
    have e : W (b ^ 2 * (q U / U ^ 2 * logDeriv2 D b ^ 2)) ≤ W (b ^ 2 * (η * u 3) ^ 2) := by
      rw [map_mul W (b ^ 2), map_mul W (q U / U ^ 2), map_pow W (logDeriv2 D b), hWBlockB,
        map_mul W (b ^ 2), map_pow W (η * u 3)]
      exact mul_le_mul_right ((mul_le_mul_left (hqW U hU3) _).trans_eq (one_mul _)) _
    refine e.trans_lt (valuation_lt_of_common_scaling W (z := u 3) (P := (u 0 + u 1) * u 3)
      (Q := (u 1 + u 3) * u 0) ?_ hMPrimeMulGrouped hc1 ?_)
    · rw [hb]; field_simp; try ring
    · rw [map_mul, map_mul]; exact hK
  have NumberFieldIntegrality : W (b ^ 2 * (q b / b ^ 2 * logDeriv2 D U ^ 2)) < W M' := by
    have e : W (b ^ 2 * (q b / b ^ 2 * logDeriv2 D U ^ 2)) ≤ W (b ^ 2 * (η * (u 1 + u 3)) ^ 2) := by
      rw [map_mul W (b ^ 2), map_mul W (q b / b ^ 2), map_pow W (logDeriv2 D U), hWBlockU,
        map_mul W (b ^ 2), map_pow W (η * (u 1 + u 3)), map_mul W η]
      exact mul_le_mul_right ((mul_le_mul_left (hqW b hNonneg6) _).trans_eq (one_mul _)) _
    refine e.trans_lt (valuation_lt_of_common_scaling W (z := u 3 ^ 2) (P := (u 0 + u 1) * (u 1 + u 3))
      (Q := u 3 * u 0) ?_ hMPrimeMulSq hcBound3 ?_)
    · rw [hb]; field_simp; try ring
    · rw [map_mul, map_mul]; exact hK2
  have hTLarge2 : W (b ^ 2 * (logDeriv2 D U * logDeriv2 D b)) < W M' := by
    have e : W (b ^ 2 * (logDeriv2 D U * logDeriv2 D b)) = W (b ^ 2 * ((η * (u 1 + u 3)) * (η * u 3))) := by
      rw [map_mul W (b ^ 2), map_mul W (logDeriv2 D U), hWBlockU, hWBlockB, ← map_mul W η (u 1 + u 3),
        ← map_mul W (η * (u 1 + u 3)) (η * u 3), ← map_mul W (b ^ 2)]
    rw [e]
    refine valuation_lt_of_common_scaling W (z := u 3) (P := u 0 + u 1) (Q := u 0) ?_ hMPrimeMul hcBound3 hThree
    rw [hb]; field_simp; try ring
  have hHReal : auxiliaryExpression D δ q u = quadraticSymbol D δ q (-1 * U) (1 + b) := by
    unfold auxiliaryExpression; rw [hB, hU, neg_one_mul, neg_div, neg_div]
  obtain ⟨hKPow, hEEq4⟩ : ∃ E, E = quadraticSymbol D δ q (-1 * U) (1 + b) - quadraticSymbol D δ q (-1) (1 + b) -
      quadraticSymbol D δ q U (1 + b) := ⟨_, rfl⟩
  obtain ⟨E2, hE2Def⟩ : ∃ E, E = quadraticSymbol D δ q (-1) (1 + b) - logDeriv2 D (1 + b) ^ 2 := ⟨_, rfl⟩
  obtain ⟨hEAux7, hEDef10⟩ : ∃ E, E = (1 + b) ^ 2 * quadraticSymbol D δ q U (1 + b) - b ^ 2 * quadraticSymbol D δ q U b -
      b * logDeriv2 D U * (logDeriv2 D b - logDeriv2 D U) := ⟨_, rfl⟩
  obtain ⟨c1, c2, -, -⟩ := hDistEq (-1) (1 + b) U (by norm_num) hB0 hU3
  obtain ⟨-, -, -, slotLabels⟩ := hDistEq U b U hU3 hNonneg6 hU3
  have hNormBound30 := slotLabels hWBLeOne GrowthHypothesis
  rw [← hEEq4] at c1
  rw [← hE2Def] at c2
  rw [← hEDef10] at hNormBound30
  simp only [size] at c1
  have hDeltaNonneg : δ 0 = 0 := by
    have := hA.mul 0 0
    simp only [mul_zero, zero_mul, sub_zero, map_zero] at this
    exact (Valuation.zero_iff _).mp (le_antisymm this zero_le)
  have hδ1 : W (δ 1) ≤ W 2 := by
    have := hA.mul 1 1
    simp only [mul_one, one_mul, map_one, sub_self, zero_sub, Valuation.map_neg] at this
    exact this
  have hSmall9 : W (δ (-1)) ≤ W 2 := by
    have := hA.add 1 (-1)
    simp only [add_neg_cancel, hDeltaNonneg, map_one, Valuation.map_neg, max_self, mul_one] at this
    have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
    rw [e]
    exact (Valuation.map_sub _ _ _).trans (max_le (by rwa [Valuation.map_neg]) hδ1)
  have hjm : halfSymbol D δ (-1) (1 + b) * 2 = -δ (-1) * logDeriv2 D (1 + b) := by
    unfold halfSymbol symbol logDeriv2
    rw [map_neg, Derivation.map_one_eq_zero, neg_zero]
    field_simp
    try ring
  have hRankNegOneLe : W (halfSymbol D δ (-1) (1 + b)) ≤ W (logDeriv2 D (1 + b)) := by
    refine le_of_mul_le_mul_right2 (c := W 2) (by simpa using hPow20) ?_
    rw [← map_mul, hjm, map_mul, Valuation.map_neg, mul_comm (W (logDeriv2 D (1 + b)))]
    exact mul_le_mul_left hSmall9 _
  have hBlockNegOneZero : projectedUnitValuation (logDeriv2 D (-1)) = 0 := by simp [logDeriv2]
  have hEBound : ∀ L', projectedUnitValuation η * n746359 projectedUnitValuation u ≤ L' → projectedUnitValuation (halfSymbol D δ U (1 + b)) ≤ L' → projectedUnitValuation hKPow ≤ projectedUnitValuation 2 * L' ^ 2 := by
    intro L' hL hj
    have hBLe3 : projectedUnitValuation (logDeriv2 D (1 + b)) ≤ L' := hBaseBlockOneAddB.le.trans hL
    obtain ⟨hOneLeZ2, hLt, hzNe⟩ := exists_max_with_base_bound projectedUnitValuation W (logDeriv2 D (-1)) (logDeriv2 D (1 + b))
      (by rw [hBlockNegOneZero]; exact zero_le) hBLe3
    obtain ⟨topGram, hz2, hzLower⟩ := exists_max_with_base_bound projectedUnitValuation W (halfSymbol D δ (-1) (1 + b)) hOneLeZ2
      ((hdn _ _ hRankNegOneLe).trans hBLe3) hzNe
    obtain ⟨three_term_ratio_bound, hz3, hz3Bound⟩ := exists_max_with_base_bound projectedUnitValuation W (logDeriv2 D U) (logDeriv2 D (1 + b))
      (hBaseBlockU.le.trans hL) hBLe3
    obtain ⟨derivativeFourthPowerValue, hzAux9, hzAuxBound⟩ := exists_max_with_base_bound projectedUnitValuation W (halfSymbol D δ U (1 + b)) three_term_ratio_bound hj hz3Bound
    obtain ⟨hZAux3, hExpansion8, hZBound10⟩ := exists_max_with_base_bound projectedUnitValuation W topGram derivativeFourthPowerValue hzLower hzAuxBound
    rw [← hLt, ← hz2, ← hz3, ← hzAux9, ← hExpansion8] at c1
    have := hdn _ _ (c1.trans_eq (by rw [map_mul, map_pow]) : _ ≤ W (2 * hZAux3 ^ 2))
    rw [map_mul, map_pow] at this
    exact this.trans (mul_le_mul_right (pow_le_pow_left' hZBound10 2) _)
  have hTwoLeE : projectedUnitValuation E2 ≤ projectedUnitValuation 2 * (projectedUnitValuation η * n746359 projectedUnitValuation u) ^ 2 := by
    have := hdn _ _ (c2.trans_eq (by rw [map_mul, map_pow]) : _ ≤ W (2 * logDeriv2 D (1 + b) ^ 2))
    rwa [map_mul, map_pow, hBaseBlockOneAddB] at this
  have hEAux2 : ∀ L', projectedUnitValuation η * n746359 projectedUnitValuation u ≤ L' → projectedUnitValuation (halfSymbol D δ U (1 + b)) ≤ L' →
      projectedUnitValuation hEAux7 ≤ projectedUnitValuation 2 * L' * (projectedUnitValuation η * n746359 projectedUnitValuation u) := by
    intro L' hL hj
    obtain ⟨hSBound5, hZPow6, hSValBound⟩ := exists_max_with_base_bound projectedUnitValuation W (halfSymbol D δ U (1 + b)) (logDeriv2 D U) hj
      (hBaseBlockU.le.trans hL)
    rw [← hZPow6] at hNormBound30
    have := hdn _ _ (hNormBound30.trans_eq (by rw [map_mul, map_mul]) : _ ≤ W (2 * hSBound5 * logDeriv2 D U))
    rw [map_mul, map_mul, hBaseBlockU] at this
    exact this.trans (mul_le_mul_left (mul_le_mul_right hSValBound _) _)
  have hHNonneg : projectedUnitValuation (auxiliaryExpression D δ q u) < (projectedUnitValuation η * n746359 projectedUnitValuation u) ^ 2 := by
    have := hH; rwa [map_mul, hDistBound 0] at this
  have hjSpec : projectedUnitValuation (halfSymbol D δ U (1 + b)) ≤ projectedUnitValuation η * n746359 projectedUnitValuation u := by
    by_contra hc
    rw [not_le] at hc
    have hj0 : projectedUnitValuation (halfSymbol D δ U (1 + b)) ≠ 0 := (zero_le.trans_lt hc).ne'
    have hsq : (projectedUnitValuation η * n746359 projectedUnitValuation u) ^ 2 < projectedUnitValuation (halfSymbol D δ U (1 + b)) ^ 2 := sq_lt_sq_of_lt hc
    have e : halfSymbol D δ U (1 + b) ^ 2 = auxiliaryExpression D δ q u - hKPow - logDeriv2 D (1 + b) ^ 2 - E2 -
        (q U / U ^ 2 * logDeriv2 D (1 + b) ^ 2 + q (1 + b) / (1 + b) ^ 2 * logDeriv2 D U ^ 2 +
          logDeriv2 D U * logDeriv2 D (1 + b)) := by
      rw [hEEq4, hE2Def, hHReal]; unfold quadraticSymbol; ring
    have hlt : projectedUnitValuation (halfSymbol D δ U (1 + b) ^ 2) < projectedUnitValuation (halfSymbol D δ U (1 + b)) ^ 2 := by
      rw [e]
      refine valuation_sub_lt_of_both_lt _ (valuation_sub_lt_of_both_lt _ (valuation_sub_lt_of_both_lt _
        (valuation_sub_lt_of_both_lt _ (hHNonneg.trans hsq) ?_) ?_) ?_) ?_
      · exact lt_of_le_valuation_two_mul projectedUnitValuation h2 (pow_ne_zero 2 hj0) (hEBound _ hc.le le_rfl)
      · rw [map_pow, hBaseBlockOneAddB]; exact hsq
      · exact (lt_of_le_valuation_two_mul projectedUnitValuation h2 (pow_ne_zero 2 hElim2) hTwoLeE).trans hsq
      · refine lt_of_le_of_lt ?_ hsq
        refine Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_
        · exact (hqd0 _ _ hU3).trans (le_of_eq (by rw [map_pow, hBaseBlockOneAddB]))
        · exact (hqd0 _ _ hB0).trans (le_of_eq (by rw [map_pow, hBaseBlockU]))
        · exact le_of_eq (by rw [map_mul, hBaseBlockU, hBaseBlockOneAddB, sq])
    rw [map_pow] at hlt
    exact lt_irrefl _ hlt
  have auxiliaryBlockCompatibility : b ^ 2 * halfSymbol D δ U b ^ 2 = -(b * logDeriv2 D U * (logDeriv2 D b - logDeriv2 D U)) +
      ((1 + b) ^ 2 * auxiliaryExpression D δ q u - (1 + b) ^ 2 * hKPow - (1 + b) ^ 2 * logDeriv2 D (1 + b) ^ 2 -
        (1 + b) ^ 2 * E2 - hEAux7 - b ^ 2 * (q U / U ^ 2 * logDeriv2 D b ^ 2) -
        b ^ 2 * (q b / b ^ 2 * logDeriv2 D U ^ 2) - b ^ 2 * (logDeriv2 D U * logDeriv2 D b)) := by
    rw [hEEq4, hE2Def, hEDef10, hHReal]; unfold quadraticSymbol; ring
  have hMulOneAddBSq : ∀ x, projectedUnitValuation ((1 + b) ^ 2 * x) = projectedUnitValuation x := fun x => by
    rw [map_mul, map_pow, hOneAddBUnit, one_pow, one_mul]
  have T1 : W ((1 + b) ^ 2 * auxiliaryExpression D δ q u) < W M' :=
    hInd2 _ _ (by rw [hMulOneAddBSq, hBaseMPrime]; exact hHNonneg)
  have ValuationMatrixBounds : W ((1 + b) ^ 2 * hKPow) < W M' := by
    refine hInd2 _ _ ?_
    rw [hMulOneAddBSq, hBaseMPrime]
    exact lt_of_le_valuation_two_mul projectedUnitValuation h2 (pow_ne_zero 2 hElim2) (hEBound _ le_rfl hjSpec)
  have hBetaLe5 : W ((1 + b) ^ 2 * E2) < W M' :=
    hInd2 _ _ (by rw [hMulOneAddBSq, hBaseMPrime]; exact lt_of_le_valuation_two_mul projectedUnitValuation h2 (pow_ne_zero 2 hElim2) hTwoLeE)
  have T5 : W hEAux7 < W M' :=
    hInd2 _ _ (by
      rw [hBaseMPrime]
      exact lt_of_le_valuation_two_mul projectedUnitValuation h2 (pow_ne_zero 2 hElim2)
        ((hEAux2 _ le_rfl hjSpec).trans_eq (by rw [mul_assoc, sq])))
  have hR := valuation_sub_lt_of_both_lt W (valuation_sub_lt_of_both_lt W (valuation_sub_lt_of_both_lt W
    (valuation_sub_lt_of_both_lt W (valuation_sub_lt_of_both_lt W (valuation_sub_lt_of_both_lt W
      (valuation_sub_lt_of_both_lt W T1 ValuationMatrixBounds) hMulLe17) hBetaLe5) T5) relationAxioms) NumberFieldIntegrality) hTLarge2
  have hDvdJ : W (b ^ 2 * halfSymbol D δ U b ^ 2) = W M' := by
    rw [auxiliaryBlockCompatibility, Valuation.map_add_eq_of_lt_left, Valuation.map_neg, hWMPrimeEq]
    rwa [Valuation.map_neg, hWMPrimeEq]
  have hValMem2 : scaledPairSumHalfSymbol D δ u = (u 0 + u 1) * halfSymbol D δ U b / (u 1 * u 3) := by
    unfold scaledPairSumHalfSymbol; rw [← hU, ← hb]
  have e1 : scaledPairSumHalfSymbol D δ u ^ 2 * (u 1 * u 3) * u 1 = b ^ 2 * halfSymbol D δ U b ^ 2 * u 3 := by
    rw [hValMem2, hb]; field_simp; try ring
  have hGramEq2 : M' * u 3 = η ^ 2 * (u 0 + u 1) * (u 0 + u 2) * -u 0 := by
    rw [hMPrimeMulGrouped]; linear_combination (η ^ 2 * (u 0 + u 1) * u 0) * hsum
  have key : W (scaledPairSumHalfSymbol D δ u ^ 2 * (u 1 * u 3)) = W (η ^ 2 * (u 0 + u 1)) * W (u 0 + u 2) := by
    apply mul_right_cancel_of_ne_zero (c := W (u 1)) (by simpa using hu1)
    rw [← map_mul W (scaledPairSumHalfSymbol D δ u ^ 2 * (u 1 * u 3)) (u 1), e1,
      map_mul W (b ^ 2 * halfSymbol D δ U b ^ 2) (u 3), hDvdJ, ← map_mul W M' (u 3), hGramEq2,
      map_mul W (η ^ 2 * (u 0 + u 1) * (u 0 + u 2)) (-u 0),
      map_mul W (η ^ 2 * (u 0 + u 1)) (u 0 + u 2), Valuation.map_neg, e0]
  rw [← map_pow, ← map_mul W (scaledPairSumHalfSymbol D δ u ^ 2) (u 1 * u 3), key]
  exact mul_le_mul_right (min_le_left _ _) _

theorem directional_half_symbol_lower_bound (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : NondegenerateSolution D u) (S : DirectionalValuationSystem 2 K F D)
    (q : S.Dir → F → F) (hF : ∀ d, QuadraticCorrectionBounds (S.w d) (S.δ d) (q d)) (η : F)
    (hS : ScaleCondition D S.projectedUnitValuation u η) (hOff2 : SmallLogHeightCondition D S q u η) (d : S.Dir) (hN : LocalConfiguration D (S.w d) u) :
    S.w d (η ^ 2 * (u 0 + u 1)) * min (S.w d (u 0 + u 2)) (S.w d (u 0 + u 3)) ≤
      S.w d (scaledPairSumHalfSymbol D (S.δ d) u) ^ 2 * S.w d (u 1 * u 3) := by
  have hdn : ∀ a b, S.w d a ≤ S.w d b → S.projectedUnitValuation a ≤ S.projectedUnitValuation b := fun a b h => direction_le_implies_base_le S d h
  have hInd2 : ∀ a b, S.projectedUnitValuation a < S.projectedUnitValuation b → S.w d a < S.w d b := fun a b h => valuation_lt_of_base_lt S d h
  obtain ⟨hDistBound, e0, e2⟩ := maximal_and_paired_of_small_sum D u hu S.projectedUnitValuation (S.w d) hdn η hS hN.2.1 hN.2.2
  have hPow20 : (2 : F) ≠ 0 := by
    have : (algebraMap K F) 2 ≠ 0 := (_root_.map_ne_zero _).mpr two_ne_zero
    rwa [map_ofNat] at this
  have hH := hOff2 hDistBound 1 d
  simp only [Equiv.Perm.coe_one, Function.comp_id] at hH
  exact scaled_half_symbol_lower_bound D u hu S.projectedUnitValuation (S.w d) (S.δ d) (q d) η hInd2 hdn (by simpa using S.small)
    hPow20 hS hDistBound e0 e2 hN hH (S.ap d) (hF d).bound
    (hL.1.2.1 K F D u hu (S.w d) (S.δ d) (q d) (valuation_two_lt_one2 S d) (S.ap d) (hF d))

theorem additive_rectangle_weight_bound {G : Type} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    (e x1 cubic_constant_bound_le_n m M a1 a2 a3 b c A J P : G) (hmM : m + M = x1 + cubic_constant_bound_le_n) (hM1 : x1 ≤ M) (hM3 : cubic_constant_bound_le_n ≤ M)
    (hPowerBound : M = x1 ∨ M = cubic_constant_bound_le_n) (hbc : b + c = a2 + a3) (hMemA : c ≤ A) (hA : A = a1 ∨ A = a2 ∨ A = a3)
    (hj : 2 • e + a1 + b ≤ 2 • J + (x1 + cubic_constant_bound_le_n))
    (hPair2 : x1 + x1 + 7 • (e + a1) - 2 • M ≤ P) (h23 : cubic_constant_bound_le_n + cubic_constant_bound_le_n + 7 • (e + a1) - 2 • M ≤ P)
    (hNondeg9 : x1 + cubic_constant_bound_le_n + 7 • (e + a2) - 2 • M ≤ P) (hLt03 : x1 + cubic_constant_bound_le_n + 7 • (e + a3) - 2 • M ≤ P) :
    98 • e + 28 • (a1 + a2 + a3) + 14 • A ≤
      6 • (m - M + P) + 8 • (x1 + x1 + cubic_constant_bound_le_n + cubic_constant_bound_le_n + 7 • J + 3 • M) := by
  have hP : x1 + cubic_constant_bound_le_n + 7 • (e + A) - 2 • M ≤ P := by
    rcases hA with rfl | rfl | rfl
    · rcases hPowerBound with rfl | rfl
      · refine le_trans ?_ hPair2
        gcongr
      · refine le_trans ?_ h23
        gcongr
    · exact hNondeg9
    · exact hLt03
  rw [← sub_nonneg]
  have key : 6 • (m - M + P) + 8 • (x1 + x1 + cubic_constant_bound_le_n + cubic_constant_bound_le_n + 7 • J + 3 • M) -
      (98 • e + 28 • (a1 + a2 + a3) + 14 • A) =
      6 • (P - (x1 + cubic_constant_bound_le_n + 7 • (e + A) - 2 • M)) + 28 • (2 • J + (x1 + cubic_constant_bound_le_n) - (2 • e + a1 + b)) +
        28 • (A - c) + 6 • (m + M - (x1 + cubic_constant_bound_le_n)) - 28 • (a2 + a3 - (b + c)) := by
    abel
  rw [key, hmM, hbc, sub_self, sub_self, smul_zero, smul_zero, add_zero, sub_zero]
  exact add_nonneg (add_nonneg (nsmul_nonneg (sub_nonneg.2 hP) _)
    (nsmul_nonneg (sub_nonneg.2 hj) _)) (nsmul_nonneg (sub_nonneg.2 hMemA) _)

theorem exists_lex_exponent_of_ne_zero {e : Γ} (he : e ≠ 0) :
    ∃ E : ℝ ×ₗ ℤ, e = ((Multiplicative.ofAdd E : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨E, h⟩ := WithZero.ne_zero_iff_exists.mp he
  exact ⟨Multiplicative.toAdd E, h.symm⟩

theorem multiplicative_rectangle_weight_bound (e x1 cubic_constant_bound_le_n a1 a2 a3 J P : Γ) (he : e ≠ 0) (h1 : x1 ≠ 0) (h3 : cubic_constant_bound_le_n ≠ 0)
    (hA7 : a1 ≠ 0) (haAux6 : a2 ≠ 0) (haLower2 : a3 ≠ 0)
    (hj : e ^ 2 * a1 * min a2 a3 ≤ J ^ 2 * (x1 * cubic_constant_bound_le_n))
    (hPair2 : x1 * x1 * (e * a1) ^ 7 / max x1 cubic_constant_bound_le_n ^ 2 ≤ P)
    (h23 : cubic_constant_bound_le_n * cubic_constant_bound_le_n * (e * a1) ^ 7 / max x1 cubic_constant_bound_le_n ^ 2 ≤ P)
    (hNondeg9 : x1 * cubic_constant_bound_le_n * (e * a2) ^ 7 / max x1 cubic_constant_bound_le_n ^ 2 ≤ P)
    (hLt03 : x1 * cubic_constant_bound_le_n * (e * a3) ^ 7 / max x1 cubic_constant_bound_le_n ^ 2 ≤ P) :
    e ^ 98 * (a1 * a2 * a3) ^ 28 * max a1 (max a2 a3) ^ 14 ≤
      (min x1 cubic_constant_bound_le_n / max x1 cubic_constant_bound_le_n * P) ^ 6 * (x1 * x1 * cubic_constant_bound_le_n * cubic_constant_bound_le_n * J ^ 7 * max x1 cubic_constant_bound_le_n ^ 3) ^ 8 := by
  have hNonneg6 : min a2 a3 ≠ 0 := by rcases min_choice a2 a3 with h | h <;> rw [h] <;> assumption
  have hc0 : max a2 a3 ≠ 0 := by rcases max_choice a2 a3 with h | h <;> rw [h] <;> assumption
  have hm0 : min x1 cubic_constant_bound_le_n ≠ 0 := by rcases min_choice x1 cubic_constant_bound_le_n with h | h <;> rw [h] <;> assumption
  have hMBound : max x1 cubic_constant_bound_le_n ≠ 0 := by rcases max_choice x1 cubic_constant_bound_le_n with h | h <;> rw [h] <;> assumption
  have hNonneg : max a1 (max a2 a3) ≠ 0 := by
    rcases max_choice a1 (max a2 a3) with h | h <;> rw [h] <;> assumption
  have hIndexJ : J ≠ 0 := by
    rintro rfl
    have : e ^ 2 * a1 * min a2 a3 = 0 := le_antisymm (by simpa using hj) zero_le
    simp [he, hA7, hNonneg6] at this
  have hP : P ≠ 0 := by
    rintro rfl
    have : x1 * cubic_constant_bound_le_n * (e * a2) ^ 7 / max x1 cubic_constant_bound_le_n ^ 2 = 0 := le_antisymm hNondeg9 zero_le
    simp [he, h1, h3, haAux6, hMBound] at this
  have hmM := min_mul_max x1 cubic_constant_bound_le_n
  have hM1 : x1 ≤ max x1 cubic_constant_bound_le_n := le_max_left _ _
  have hM3 : cubic_constant_bound_le_n ≤ max x1 cubic_constant_bound_le_n := le_max_right _ _
  have hPowerBound := max_choice x1 cubic_constant_bound_le_n
  have hbc := min_mul_max a2 a3
  have hMemA : max a2 a3 ≤ max a1 (max a2 a3) := le_max_right _ _
  have hA : max a1 (max a2 a3) = a1 ∨ max a1 (max a2 a3) = a2 ∨ max a1 (max a2 a3) = a3 := by
    rcases max_choice a1 (max a2 a3) with h | h
    · exact Or.inl h
    · rw [h]
      rcases max_choice a2 a3 with h' | h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr h')
  generalize max a1 (max a2 a3) = A at *
  generalize max a2 a3 = c at *
  generalize min a2 a3 = b at *
  generalize max x1 cubic_constant_bound_le_n = M at *
  generalize min x1 cubic_constant_bound_le_n = m at *
  obtain ⟨E, rfl⟩ := exists_lex_exponent_of_ne_zero he
  obtain ⟨boundConstant, rfl⟩ := exists_lex_exponent_of_ne_zero h1
  obtain ⟨hXLe2, rfl⟩ := exists_lex_exponent_of_ne_zero h3
  obtain ⟨A1, rfl⟩ := exists_lex_exponent_of_ne_zero hA7
  obtain ⟨A2, rfl⟩ := exists_lex_exponent_of_ne_zero haAux6
  obtain ⟨hHost, rfl⟩ := exists_lex_exponent_of_ne_zero haLower2
  obtain ⟨J', rfl⟩ := exists_lex_exponent_of_ne_zero hIndexJ
  obtain ⟨P', rfl⟩ := exists_lex_exponent_of_ne_zero hP
  obtain ⟨m', rfl⟩ := exists_lex_exponent_of_ne_zero hm0
  obtain ⟨M', rfl⟩ := exists_lex_exponent_of_ne_zero hMBound
  obtain ⟨b', rfl⟩ := exists_lex_exponent_of_ne_zero hNonneg6
  obtain ⟨c', rfl⟩ := exists_lex_exponent_of_ne_zero hc0
  obtain ⟨A', rfl⟩ := exists_lex_exponent_of_ne_zero hNonneg
  simp only [← WithZero.coe_mul, ← WithZero.coe_pow, ← WithZero.coe_div, ← ofAdd_add,
    ← ofAdd_nsmul, ← ofAdd_sub, WithZero.coe_le_coe, Multiplicative.ofAdd_le, WithZero.coe_inj,
    EmbeddingLike.apply_eq_iff_eq] at *
  exact additive_rectangle_weight_bound E boundConstant hXLe2 m' M' A1 A2 hHost b' c' A' J' P' hmM hM1 hM3 hPowerBound hbc hMemA hA hj
    hPair2 h23 hNondeg9 hLt03

theorem weight_bound_of_controlled_and_symbol {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (u : Fin 4 → F) (hu : NondegenerateSolution D u) (S : DirectionalValuationSystem 2 K F D) (η : F) (hS : ScaleCondition D S.projectedUnitValuation u η)
    (d : S.Dir) (hN : LocalConfiguration D (S.w d) u)
    (hj : S.w d (η ^ 2 * (u 0 + u 1)) * min (S.w d (u 0 + u 2)) (S.w d (u 0 + u 3)) ≤
      S.w d (scaledPairSumHalfSymbol D (S.δ d) u) ^ 2 * S.w d (u 1 * u 3)) :
    V (S.w d) u η ≤ localValuationBound D (S.w d) (S.δ d) u := by
  obtain ⟨hnn, hNFirstBound, hNSecondBound⟩ := hN
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have h23 : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hsum
  have hw0 : S.w d (u 0) = S.w d (u 1) := by
    have := Valuation.map_add_eq_of_lt_right (S.w d) (x := u 0 + u 1) (y := -u 1)
      (by rwa [Valuation.map_neg])
    rwa [add_neg_cancel_right, Valuation.map_neg] at this
  have hValEq23_2 : S.w d (u 2 + u 3) = S.w d (u 0 + u 1) := by rw [h23, Valuation.map_neg]
  have hWeightAux4 : S.w d (u 2) = S.w d (u 3) := by
    have := Valuation.map_add_eq_of_lt_right (S.w d) (x := u 2 + u 3) (y := -u 3)
      (by rw [Valuation.map_neg, hValEq23_2]; exact hNSecondBound)
    rwa [add_neg_cancel_right, Valuation.map_neg] at this
  have hlt : ∀ k, S.w d (u 0 + u 1) < S.w d (u k) := by
    intro k
    fin_cases k
    · simpa [hw0] using hNFirstBound
    · simpa using hNFirstBound
    · simpa [hWeightAux4] using hNSecondBound
    · simpa using hNSecondBound
  have hDistBound : ∀ k, S.projectedUnitValuation (u k) = n746359 S.projectedUnitValuation u := by
    intro k
    refine le_antisymm (Finset.le_sup (f := fun i => S.projectedUnitValuation (u i)) (Finset.mem_univ k)) ?_
    by_contra hc
    replace hc := lt_of_not_ge hc
    rw [← hS.1 1 (by decide)] at hc
    exact lt_asymm (hlt k) (valuation_lt_of_base_lt S d hc)
  have hom : ∀ k l, k ≠ l → S.w d (logDeriv2 D (u k / u l)) = S.w d η * S.w d (u k + u l) := by
    intro k l hCeil
    have h := valuation_lt_of_base_lt S d (hS.2.1 k l hCeil (hDistBound k) (hDistBound l))
    rw [Valuation.map_eq_of_sub_lt _ h, map_mul]
  have hpp : ∀ k l, k ≠ l → pp D (S.w d) u k l =
      S.w d (u k) * S.w d (u l) * (S.w d η * S.w d (u k + u l)) ^ 7 / n746359 (S.w d) u ^ 2 := by
    intro k l hCeil
    simp only [pp, map_mul, map_pow, hom k l hCeil]
  have hep : ∀ k l, pp D (S.w d) u k l ≤ f670928 D (S.w d) u := fun k l =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2) (Finset.mem_univ (k, l))
  have hnA : n746359 (S.w d) u = max (S.w d (u 1)) (S.w d (u 3)) := by
    apply le_antisymm
    · refine Finset.sup_le fun i _ => ?_
      fin_cases i <;> simp [hw0, hWeightAux4]
    · exact max_le (Finset.le_sup (f := fun i => S.w d (u i)) (Finset.mem_univ 1))
        (Finset.le_sup (f := fun i => S.w d (u i)) (Finset.mem_univ 3))
  have hFourK : pairMaxRatio (S.w d) u = min (S.w d (u 1)) (S.w d (u 3)) / n746359 (S.w d) u := by
    simp only [pairMaxRatio, hw0, hWeightAux4, max_self]
  refine le_max_of_le_right (le_max_of_le_left ?_)
  simp only [ArithmeticCore.DiophantineExamples.symbolOrMinorSize, show LocalConfiguration D (S.w d) u from ⟨hnn, hNFirstBound, hNSecondBound⟩, ↓reduceIte]
  by_cases he : S.w d η = 0
  · simp [V, he]
  have hx : ∀ k, S.w d (u k) ≠ 0 := fun k => (Valuation.ne_zero_iff _).mpr (hu.ne k)
  have ha : ∀ k, k ≠ 0 → S.w d (u 0 + u k) ≠ 0 := fun k hk =>
    (Valuation.ne_zero_iff _).mpr (hu.off 0 k hk.symm)
  simp only [map_mul, map_pow] at hj
  have hPair2 := hep 0 1
  rw [hpp 0 1 (by decide), hw0, hnA] at hPair2
  have hDiffPowLt := hep 2 3
  rw [hpp 2 3 (by decide), hWeightAux4, hValEq23_2, hnA] at hDiffPowLt
  have hNondeg9 := hep 0 2
  rw [hpp 0 2 (by decide), hw0, hWeightAux4, hnA] at hNondeg9
  have hLt03 := hep 0 3
  rw [hpp 0 3 (by decide), hw0, hnA] at hLt03
  rw [hFourK, hnA, Fin.prod_univ_four]
  simp only [V, map_mul, map_pow]
  rw [hw0, hWeightAux4]
  exact multiplicative_rectangle_weight_bound _ _ _ _ _ _ _ _ he (hx 1) (hx 3) (ha 1 (by decide)) (ha 2 (by decide))
    (ha 3 (by decide)) hj hPair2 hDiffPowLt hNondeg9 hLt03

theorem swap_one_succ_fixes_zero (i : Fin 3) : swap (1 : Fin 4) i.succ 0 = 0 :=
  swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero i).symm

theorem coord_max_perm_invariant {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) : n746359 w (u ∘ σ) = n746359 w u := by
  unfold n746359
  apply le_antisymm
  · exact Finset.sup_le fun k _ =>
      Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ k))
  · refine Finset.sup_le fun k _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm k))
    simpa using this

theorem pp_reindex_perm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) (k l : Fin 4) :
    pp D w (u ∘ σ) k l = pp D w u (σ k) (σ l) := by
  unfold ArithmeticCore.DiophantineExamples.pp
  rw [coord_max_perm_invariant]
  rfl

theorem pair_max_perm_invariant {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    f670928 D w (u ∘ σ) = f670928 D w u := by
  unfold ArithmeticCore.DiophantineExamples.f670928
  simp only [pp_reindex_perm]
  apply le_antisymm
  · exact Finset.sup_le fun c _ =>
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
        (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u (σ c.1) (σ c.2))
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa using this

theorem rectangle_weight_fine_coordinates {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (η : F)
    (i : Fin 3) : V w (permutePairing i u) η = V w u η := by
  fin_cases i
  · show V w (u ∘ swap 1 1) η = _
    rw [swap_self]
    rfl
  · show V w (u ∘ swap 1 2) η = _
    have e0 : swap (1 : Fin 4) 2 0 = 0 := by decide
    have e1 : swap (1 : Fin 4) 2 1 = 2 := by decide
    have e2 : swap (1 : Fin 4) 2 2 = 1 := by decide
    have e3 : swap (1 : Fin 4) 2 3 = 3 := by decide
    simp only [V, Function.comp_apply, e0, e1, e2, e3]
    rw [mul_comm (w (u 0 + u 2)) (w (u 0 + u 1)), max_left_comm]
  · show V w (u ∘ swap 1 3) η = _
    have e0 : swap (1 : Fin 4) 3 0 = 0 := by decide
    have e1 : swap (1 : Fin 4) 3 1 = 3 := by decide
    have e2 : swap (1 : Fin 4) 3 2 = 2 := by decide
    have e3 : swap (1 : Fin 4) 3 3 = 1 := by decide
    simp only [V, Function.comp_apply, e0, e1, e2, e3]
    have hp : w (u 0 + u 3) * w (u 0 + u 2) * w (u 0 + u 1) =
        w (u 0 + u 1) * w (u 0 + u 2) * w (u 0 + u 3) := by
      rw [mul_comm (w (u 0 + u 3)) (w (u 0 + u 2)), mul_right_comm,
        mul_comm (w (u 0 + u 2)) (w (u 0 + u 1))]
    have hm : max (w (u 0 + u 3)) (max (w (u 0 + u 2)) (w (u 0 + u 1))) =
        max (w (u 0 + u 1)) (max (w (u 0 + u 2)) (w (u 0 + u 3))) := by
      rw [max_comm (w (u 0 + u 2)) (w (u 0 + u 1)), max_left_comm,
        max_comm (w (u 0 + u 3)) (w (u 0 + u 2))]
    rw [hp, hm]

theorem fine_coordinates_preserve_bounds {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DirectionalValuationSystem 2 K F D) (q : S.Dir → F → F) (u : Fin 4 → F) (η : F) (i : Fin 3)
    (hu : NondegenerateSolution D u) (hS : ScaleCondition D S.projectedUnitValuation u η) (hOff2 : SmallLogHeightCondition D S q u η) :
    NondegenerateSolution D (permutePairing i u) ∧ ScaleCondition D S.projectedUnitValuation (permutePairing i u) η ∧ SmallLogHeightCondition D S q (permutePairing i u) η ∧
      ∀ w : Valuation F Γ, f670928 D w (permutePairing i u) = f670928 D w u ∧ V w (permutePairing i u) η = V w u η := by
  obtain ⟨τ, hτ⟩ : ∃ τ : Perm (Fin 4), τ = swap 1 i.succ := ⟨_, rfl⟩
  have ht : permutePairing i u = u ∘ τ := by rw [hτ]; rfl
  have h0 : τ 0 = 0 := by rw [hτ]; exact swap_one_succ_fixes_zero i
  have hTauAux13 : ∀ k, τ (τ k) = k := fun k => by rw [hτ]; exact swap_apply_self _ _ _
  have hNonzero : ∀ k, k ≠ 0 → τ k ≠ 0 := fun k hk e => hk (by rw [← hTauAux13 k, e, h0])
  refine ⟨?_, ?_, ?_, fun w => ⟨?_, rectangle_weight_fine_coordinates w u η i⟩⟩ <;> rw [ht]
  · refine ⟨(Equiv.sum_comp τ u).trans hu.eq, fun k => hu.ne _,
      fun k l hCeil => hu.off _ _ (τ.injective.ne hCeil), ?_⟩
    obtain ⟨k, l, h⟩ := hu.exists_nondegenerate_index
    exact ⟨τ k, τ l, by simp only [Function.comp_apply, hTauAux13]; exact h⟩
  · obtain ⟨h1, h2, h3⟩ := hS
    refine ⟨fun k hk => ?_, fun k l hCeil hk hl => ?_, fun k l hCeil h => ?_⟩
    · rw [coord_max_perm_invariant]
      show S.projectedUnitValuation (u (τ 0) + u (τ k)) = _
      rw [h0]
      exact h1 _ (hNonzero k hk)
    · rw [coord_max_perm_invariant] at hk hl
      exact h2 _ _ (τ.injective.ne hCeil) hk hl
    · rw [coord_max_perm_invariant] at h
      rw [pp_reindex_perm, pair_max_perm_invariant]
      exact h3 _ _ (τ.injective.ne hCeil) h
  · intro hDistBound σ d
    have hFull3 : ∀ k, S.projectedUnitValuation (u k) = n746359 S.projectedUnitValuation u := fun k => by
      have := hDistBound (τ k)
      rwa [coord_max_perm_invariant, Function.comp_apply, hTauAux13] at this
    have := hOff2 hFull3 (τ * σ) d
    rw [Perm.coe_mul] at this
    show S.projectedUnitValuation (auxiliaryExpression D (S.δ d) (q d) (u ∘ (τ ∘ σ))) < S.projectedUnitValuation (η * u (τ 0)) ^ 2
    rw [h0]
    exact this
  · exact pair_max_perm_invariant D w u τ

theorem pair_sum_vals_eq_of_monomials_max {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (η : F)
    (hsum : ∑ i, u i = 0) (hη : η ≠ 0) (hoff : ∀ i j, i ≠ j → u i + u j ≠ 0)
    (h : ∀ m : Fin 4, m ≠ 0 → w (pairProductWeight u η m) = V w u η) :
    ∀ i j k l, i ≠ j → k ≠ l → w (u i + u j) = w (u k + u l) := by
  have hC : w η ^ 98 * (w (u 0 + u 1) * w (u 0 + u 2) * w (u 0 + u 3)) ^ 28 ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero _ ((map_ne_zero w).mpr hη)) (pow_ne_zero _ ?_)
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;> refine (map_ne_zero w).mpr (hoff _ _ ?_) <;>
      decide
  have hM : ∀ m : Fin 4, m ≠ 0 →
      w (u 0 + u m) = max (w (u 0 + u 1)) (max (w (u 0 + u 2)) (w (u 0 + u 3))) := by
    intro m hm
    have e := h m hm
    simp only [pairProductWeight, V, map_mul, map_pow] at e
    have e2 := mul_left_cancel₀ hC e
    exact (pow_left_inj₀ zero_le zero_le (by norm_num)).mp e2
  have h1 := hM 1 (by decide)
  have h2 := hM 2 (by decide)
  have h3 := hM 3 (by decide)
  have hs : u 0 + u 1 + u 2 + u 3 = 0 := by
    simpa [Fin.sum_univ_four] using hsum
  have hBlockUpperRight : u 1 + u 2 = -(u 0 + u 3) := by linear_combination hs
  have hThirteenTenths : u 1 + u 3 = -(u 0 + u 2) := by linear_combination hs
  have hPP23Eq : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hs
  have imported_bound_spec : ∀ i j : Fin 4, i ≠ j →
      w (u i + u j) = max (w (u 0 + u 1)) (max (w (u 0 + u 2)) (w (u 0 + u 3))) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at hij <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at * <;>
      first
      | exact h1 | exact h2 | exact h3
      | (rw [add_comm]; first | exact h1 | exact h2 | exact h3)
      | (rw [hBlockUpperRight, Valuation.map_neg]; exact h3)
      | (rw [hThirteenTenths, Valuation.map_neg]; exact h2)
      | (rw [hPP23Eq, Valuation.map_neg]; exact h1)
      | (rw [add_comm, hBlockUpperRight, Valuation.map_neg]; exact h3)
      | (rw [add_comm, hThirteenTenths, Valuation.map_neg]; exact h2)
      | (rw [add_comm, hPP23Eq, Valuation.map_neg]; exact h1)
  intro i j k l hij hCeil
  rw [imported_bound_spec i j hij, imported_bound_spec k l hCeil]

theorem false_of_equal_sums_and_two_drops {F : Type} [Field F] (w : Valuation F Γ) (a b c e : F)
    (hs : a + b + c + e = 0) (h1 : w (a + b) = w (a + c)) (h2 : w (c + e) = w (a + c))
    (hb : w b < w c) (he : w e < w a) : False := by
  have hac : w (a + c) = w (b + e) := by
    rw [← Valuation.map_neg w (a + c)]
    congr 1
    linear_combination -hs
  have hbe := w.map_add b e
  rcases le_or_gt (w c) (w a) with hca | hca
  · have hab : w (a + b) = w a := w.map_add_eq_of_lt_left (hb.trans_le hca)
    have h3 := hbe.trans_lt (max_lt (hb.trans_le hca) he)
    rw [← hac, ← h1, hab] at h3
    exact lt_irrefl _ h3
  · have hce : w (c + e) = w c := w.map_add_eq_of_lt_left (he.trans hca)
    have h3 := hbe.trans_lt (max_lt hb (he.trans hca))
    rw [← hac, ← h2, hce] at h3
    exact lt_irrefl _ h3

theorem direction_lt_of_base_nonmaximal {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (x z : Fin 4)
    (hx : S.projectedUnitValuation (u x) = n746359 S.projectedUnitValuation u) (hz : S.projectedUnitValuation (u z) ≠ n746359 S.projectedUnitValuation u) :
    S.w d (u z) < S.w d (u x) := by
  have hle : S.projectedUnitValuation (u z) ≤ n746359 S.projectedUnitValuation u :=
    Finset.le_sup (f := fun i => S.projectedUnitValuation (u i)) (Finset.mem_univ z)
  exact valuation_lt_of_base_lt S d ((lt_of_le_of_ne hle hz).trans_eq hx.symm)

theorem coord_max_sq_pos {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : NondegenerateSolution D u) (w : Valuation F Γ) :
    0 < n746359 w u ^ 2 := by
  have h0 : 0 < w (u 0) := pos_iff_ne_zero.mpr ((w.ne_zero_iff).mpr (hu.ne 0))
  have hle : w (u 0) ≤ n746359 w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)
  exact pow_pos (h0.trans_le hle) 2

theorem pp_self_of_matched_basic {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : NondegenerateSolution D u) (w : Valuation F Γ) (x : Fin 4) :
    pp D w u x x = 0 := by
  simp [pp, logDeriv2, div_self (hu.ne x)]

theorem pp_symm2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (w : Valuation F Γ) (x y : Fin 4) :
    pp D w u x y = pp D w u y x := by
  unfold pp
  congr 1
  have hom : logDeriv2 D (u y / u x) = -logDeriv2 D (u x / u y) := by
    rw [← inv_div, logDeriv2, logDeriv2, Derivation.leibniz_inv, smul_eq_mul]
    by_cases ha : u x / u y = 0
    · simp [ha]
    · field_simp
  rw [hom, show u y * u x * (-logDeriv2 D (u x / u y)) ^ 7 = -(u x * u y * logDeriv2 D (u x / u y) ^ 7) by
    ring, Valuation.map_neg]

theorem pp_perm_apply {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (w : Valuation F Γ) (σ : Perm (Fin 4))
    (a b : Fin 4) : pp D w (u ∘ σ) a b = pp D w u (σ a) (σ b) := by
  have hN : n746359 w (u ∘ σ) = n746359 w u := by
    unfold n746359
    apply le_antisymm <;> apply Finset.sup_le <;> intro i _
    · exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
    · simpa using Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
  simp only [pp, hN, Function.comp]

theorem pp_of_equal_sums_and_base_maxima {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (S : DirectionalValuationSystem 2 K F D) (η : F)
    (hS : ScaleCondition D S.projectedUnitValuation u η) (d : S.Dir)
    (h : ∀ i j k l, i ≠ j → k ≠ l → S.w d (u i + u j) = S.w d (u k + u l)) (x y : Fin 4)
    (hxy : x ≠ y) (hx : S.projectedUnitValuation (u x) = n746359 S.projectedUnitValuation u) (hy : S.projectedUnitValuation (u y) = n746359 S.projectedUnitValuation u) :
    pp D (S.w d) u x y =
      S.w d (u x * u y) * (S.w d η * S.w d (u 0 + u 1)) ^ 7 / n746359 (S.w d) u ^ 2 := by
  have h2 := valuation_lt_of_base_lt S d (hS.2.1 x y hxy hx hy)
  have h3 : S.w d (logDeriv2 D (u x / u y)) = S.w d (η * (u x + u y)) :=
    Valuation.map_eq_of_sub_lt _ h2
  unfold pp
  simp only [map_mul, map_pow, h3]
  rw [h x y 0 1 hxy (by decide)]

theorem cross_pair_le_one_of_paired_weights {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : NondegenerateSolution D u) (S : DirectionalValuationSystem 2 K F D) (η : F)
    (hS : ScaleCondition D S.projectedUnitValuation u η) (d : S.Dir)
    (h : ∀ i j k l, i ≠ j → k ≠ l → S.w d (u i + u j) = S.w d (u k + u l))
    (x x' y y' : Fin 4) (h1 : x ≠ x') (h2 : x ≠ y) (h3 : x ≠ y') (h4 : x' ≠ y)
    (h5 : x' ≠ y') (h6 : y ≠ y') (hs : u x + u x' + u y + u y' = 0)
    (hx : S.projectedUnitValuation (u x) = n746359 S.projectedUnitValuation u) (hy : S.projectedUnitValuation (u y) = n746359 S.projectedUnitValuation u) :
    pp D (S.w d) u x y ≤ pp D (S.w d) u x x' ∨ pp D (S.w d) u x y ≤ pp D (S.w d) u y y' := by
  by_contra hc
  push Not at hc
  obtain ⟨hc1, hcBound3⟩ := hc
  have key : ∀ a b c : Fin 4, a ≠ b → a ≠ c → S.projectedUnitValuation (u a) = n746359 S.projectedUnitValuation u →
      S.projectedUnitValuation (u c) = n746359 S.projectedUnitValuation u → pp D (S.w d) u a b < pp D (S.w d) u a c →
      S.w d (u b) < S.w d (u c) := by
    intro a b c hab hac ha hc hlt
    by_cases hb : S.projectedUnitValuation (u b) = n746359 S.projectedUnitValuation u
    · rw [pp_of_equal_sums_and_base_maxima u S η hS d h a b hab ha hb,
        pp_of_equal_sums_and_base_maxima u S η hS d h a c hac ha hc] at hlt
      have hm : S.w d (u a * u b) < S.w d (u a * u c) := lt_of_not_ge fun hle =>
        hlt.not_ge (by
          simp only [div_eq_mul_inv]
          exact mul_le_mul_left (mul_le_mul_left hle _) _)
      rw [map_mul, map_mul] at hm
      exact lt_of_not_ge fun hle => hm.not_ge (mul_le_mul_right hle _)
    · exact direction_lt_of_base_nonmaximal u S d c b hc hb
  have hb := key x x' y h1 h2 hx hy hc1
  have he := key y y' x h6 h2.symm hy hx (by rw [pp_symm2 D u _ y x]; exact hcBound3)
  exact false_of_equal_sums_and_two_drops (S.w d) (u x) (u x') (u y) (u y') hs (h x x' x y h1 h2)
    (h y y' x y h6 h2) hb he

theorem base_maximal_pp_le_pairing_max {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : NondegenerateSolution D u) (S : DirectionalValuationSystem 2 K F D) (η : F)
    (hS : ScaleCondition D S.projectedUnitValuation u η) (d : S.Dir)
    (h : ∀ i j k l, i ≠ j → k ≠ l → S.w d (u i + u j) = S.w d (u k + u l))
    (k l m n : Fin 4) (hCeil : k ≠ l) (hkm2 : k ≠ m) (hUpper13 : k ≠ n) (hlm : l ≠ m) (hln : l ≠ n)
    (hmn : m ≠ n) (hs : u k + u l + u m + u n = 0) (x y : Fin 4) (hxy : x ≠ y)
    (hx : S.projectedUnitValuation (u x) = n746359 S.projectedUnitValuation u) (hy : S.projectedUnitValuation (u y) = n746359 S.projectedUnitValuation u) :
    pp D (S.w d) u x y ≤ max (pp D (S.w d) u k l) (pp D (S.w d) u m n) := by
  have fin : ∀ a b, (k = a ∧ l = b ∨ l = a ∧ k = b ∨ m = a ∧ n = b ∨ n = a ∧ m = b) →
      pp D (S.w d) u a b ≤ max (pp D (S.w d) u k l) (pp D (S.w d) u m n) := by
    rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact le_max_left _ _
    · exact (pp_symm2 D u _ _ _).le.trans (le_max_left _ _)
    · exact le_max_right _ _
    · exact (pp_symm2 D u _ _ _).le.trans (le_max_right _ _)
  have cover : ∀ z : Fin 4, k = z ∨ l = z ∨ m = z ∨ n = z := by omega
  have cr := fun a a' b b' (h1 : a ≠ a') (h2 : a ≠ b) (h3 : a ≠ b') (h4 : a' ≠ b)
      (h5 : a' ≠ b') (h6 : b ≠ b') (hs' : u a + u a' + u b + u b' = 0)
      (ha : S.projectedUnitValuation (u a) = n746359 S.projectedUnitValuation u) (hb : S.projectedUnitValuation (u b) = n746359 S.projectedUnitValuation u)
      (hp : k = a ∧ l = a' ∨ l = a ∧ k = a' ∨ m = a ∧ n = a' ∨ n = a ∧ m = a')
      (hq : k = b ∧ l = b' ∨ l = b ∧ k = b' ∨ m = b ∧ n = b' ∨ n = b ∧ m = b') =>
    (cross_pair_le_one_of_paired_weights u hu S η hS d h a a' b b' h1 h2 h3 h4 h5 h6 hs' ha hb).elim
      (fun H => H.trans (fin a a' hp)) (fun H => H.trans (fin b b' hq))
  rcases cover x with rfl | rfl | rfl | rfl <;> rcases cover y with rfl | rfl | rfl | rfl <;>
    first
    | exact absurd rfl hxy
    | (refine fin _ _ ?_; simp; done)
    | exact cr k l m n hCeil hkm2 hUpper13 hlm hln hmn (by linear_combination hs) hx hy (by simp)
        (by simp)
    | exact cr k l n m hCeil hUpper13 hkm2 hln hlm hmn.symm (by linear_combination hs) hx hy (by simp)
        (by simp)
    | exact cr l k m n hCeil.symm hlm hln hkm2 hUpper13 hmn (by linear_combination hs) hx hy (by simp)
        (by simp)
    | exact cr l k n m hCeil.symm hln hlm hUpper13 hkm2 hmn.symm (by linear_combination hs) hx hy
        (by simp) (by simp)
    | exact cr m n k l hmn hkm2.symm hlm.symm hUpper13.symm hln.symm hCeil (by linear_combination hs)
        hx hy (by simp) (by simp)
    | exact cr m n l k hmn hlm.symm hkm2.symm hln.symm hUpper13.symm hCeil.symm
        (by linear_combination hs) hx hy (by simp) (by simp)
    | exact cr n m k l hmn.symm hUpper13.symm hln.symm hkm2.symm hlm.symm hCeil
        (by linear_combination hs) hx hy (by simp) (by simp)
    | exact cr n m l k hmn.symm hln.symm hUpper13.symm hlm.symm hkm2.symm hCeil.symm
        (by linear_combination hs) hx hy (by simp) (by simp)

theorem exists_larger_base_maximal_pair {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : NondegenerateSolution D u) (S : DirectionalValuationSystem 2 K F D) (η : F)
    (hS : ScaleCondition D S.projectedUnitValuation u η) (d : S.Dir) (x y : Fin 4) (hxy : x ≠ y)
    (hn : ¬ (S.projectedUnitValuation (u x) = n746359 S.projectedUnitValuation u ∧ S.projectedUnitValuation (u y) = n746359 S.projectedUnitValuation u)) :
    ∃ x' y', x' ≠ y' ∧ S.projectedUnitValuation (u x') = n746359 S.projectedUnitValuation u ∧ S.projectedUnitValuation (u y') = n746359 S.projectedUnitValuation u ∧
      pp D (S.w d) u x y < pp D (S.w d) u x' y' := by
  have lt_of_exponent_lt : ∀ z, S.projectedUnitValuation (u z) ≠ n746359 S.projectedUnitValuation u → S.projectedUnitValuation (u z) < n746359 S.projectedUnitValuation u := fun z hz =>
    lt_of_le_of_ne (Finset.le_sup (f := fun i => S.projectedUnitValuation (u i)) (Finset.mem_univ z)) hz
  have h3 := hS.2.2 x y hxy (by
    rcases not_and_or.mp hn with h | h
    · exact Or.inl (lt_of_exponent_lt x h)
    · exact Or.inr (lt_of_exponent_lt y h))
  obtain ⟨⟨x', y'⟩, -, he⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun c => pp D S.projectedUnitValuation u c.1 c.2)
  have heBound2 : f670928 D S.projectedUnitValuation u = pp D S.projectedUnitValuation u x' y' := he
  have hlt : pp D S.projectedUnitValuation u x y < pp D S.projectedUnitValuation u x' y' := heBound2 ▸ h3
  have hXYNe : x' ≠ y' := by
    rintro rfl
    rw [pp_self_of_matched_basic D u hu] at hlt
    exact not_lt_zero hlt
  have hf : S.projectedUnitValuation (u x') = n746359 S.projectedUnitValuation u ∧ S.projectedUnitValuation (u y') = n746359 S.projectedUnitValuation u := by
    by_contra hn'
    have h4 := hS.2.2 x' y' hXYNe (by
      rcases not_and_or.mp hn' with h | h
      · exact Or.inl (lt_of_exponent_lt x' h)
      · exact Or.inr (lt_of_exponent_lt y' h))
    exact lt_irrefl _ (h4.trans_eq heBound2)
  refine ⟨x', y', hXYNe, hf.1, hf.2, ?_⟩
  unfold pp at hlt ⊢
  rw [div_lt_div_iff_of_pos_right (coord_max_sq_pos u hu _)] at hlt ⊢
  exact valuation_lt_of_base_lt S d hlt

theorem no_submaximal_pairing_of_equal_sums {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (u : Fin 4 → F) (hu : NondegenerateSolution D u) (S : DirectionalValuationSystem 2 K F D) (η : F) (hS : ScaleCondition D S.projectedUnitValuation u η)
    (d : S.Dir) (h : ∀ i j k l, i ≠ j → k ≠ l → S.w d (u i + u j) = S.w d (u k + u l)) :
    ¬ HasSubmaximalPairing D (S.w d) u := by
  intro hz
  obtain ⟨i, hi⟩ := hz
  refine hi.not_ge ?_
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  obtain ⟨k, l, m, n, hCeil, hkm2, hUpper13, hlm, hln, hmn, hs, hT⟩ : ∃ k l m n : Fin 4, k ≠ l ∧
      k ≠ m ∧ k ≠ n ∧ l ≠ m ∧ l ≠ n ∧ m ≠ n ∧ u k + u l + u m + u n = 0 ∧
      o153732 D (S.w d) (permutePairing i u) = max (pp D (S.w d) u k l) (pp D (S.w d) u m n) := by
    fin_cases i
    · exact ⟨0, 1, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide,
        hsum, by simp [o153732, permutePairing, pp_perm_apply]⟩
    · exact ⟨0, 2, 1, 3, by decide, by decide, by decide, by decide, by decide, by decide,
        by linear_combination hsum, by simp [o153732, permutePairing, pp_perm_apply, Equiv.swap_apply_def]⟩
    · exact ⟨0, 3, 2, 1, by decide, by decide, by decide, by decide, by decide, by decide,
        by linear_combination hsum, by simp [o153732, permutePairing, pp_perm_apply, Equiv.swap_apply_def]⟩
  rw [hT]
  have hDistBound := base_maximal_pp_le_pairing_max u hu S η hS d h k l m n hCeil hkm2 hUpper13 hlm hln hmn hs
  unfold f670928
  refine Finset.sup_le fun c _ => ?_
  obtain ⟨x, y⟩ := c
  by_cases hxy : x = y
  · subst hxy
    rw [pp_self_of_matched_basic D u hu]
    exact zero_le
  by_cases hf : S.projectedUnitValuation (u x) = n746359 S.projectedUnitValuation u ∧ S.projectedUnitValuation (u y) = n746359 S.projectedUnitValuation u
  · exact hDistBound x y hxy hf.1 hf.2
  · obtain ⟨x', y', hXYNe, hx', hy', hlt⟩ := exists_larger_base_maximal_pair u hu S η hS d x y hxy hf
    exact hlt.le.trans (hDistBound x' y' hXYNe hx' hy')

end rectangle_bounds_of_local_estimates

open rectangle_bounds_of_local_estimates in
theorem rectangle_bounds_of_local_estimates : LocalToMaximalPairSumCase := by
  intro hL K F _ _ _ _ _ D u hCompat6 S q0 q hB hF0 hF hSetAux hDataZ hO
  have hPow20 : S.projectedUnitValuation 2 < 1 := by simpa using S.small
  have hIndexJ := swapped_half_symbol_bound hL D u hCompat6 S.projectedUnitValuation S.δ0 q0 hPow20 S.alpha_grade_zero_projection hF0 S.real2 hSetAux hDataZ hO
  obtain ⟨η, hS⟩ : ∃ η, ScaleCondition D S.projectedUnitValuation u η := by
    by_cases hDistBound : ∀ k, S.projectedUnitValuation (u k) = n746359 S.projectedUnitValuation u
    · exact rectangle_of_all_coords_maximal hL D u hCompat6 S.projectedUnitValuation S.δ0 q0 hPow20 S.alpha_grade_zero_projection hF0 S.real2 hSetAux hDataZ hO hIndexJ hDistBound
    · exact rectangle_of_not_all_maximal hL D u hCompat6 S.projectedUnitValuation S.δ0 q0 hPow20 S.alpha_grade_zero_projection hF0 S.real2 hSetAux hDataZ hO hIndexJ hDistBound
  have hOff2 := small_of_rectangle_and_local_bounds hL D u hCompat6 S q0 q hB hF0 hF hSetAux hDataZ η hS hIndexJ
  have hVal2 : ∀ m : Fin 4, m ≠ 0 → S.projectedUnitValuation (pairProductWeight u η m) = pairingGrowth D S.projectedUnitValuation S.δ0 u :=
    fun m hm => rectangle_monomial_eq_total_radius D u hCompat6 S.projectedUnitValuation S.δ0 η hS hDataZ hIndexJ m hm
  have hRBound : pairingGrowth D S.projectedUnitValuation S.δ0 u ≠ 0 := (hL.2.1 K F D u hCompat6 S.projectedUnitValuation S.δ0 q0 hPow20 S.alpha_grade_zero_projection hF0).1
  have hg0 : ∀ m : Fin 4, m ≠ 0 → pairProductWeight u η m ≠ 0 := fun m hm h =>
    hRBound (by rw [← hVal2 m hm, h, map_zero])
  have hη : η ≠ 0 := fun h => hg0 1 (by decide) (by simp [pairProductWeight, h])
  have hR : ∀ d, pairingGrowth D (S.w d) (S.δ d) u ≠ 0 := fun d =>
    (hL.2.1 K F D u hCompat6 (S.w d) (S.δ d) (q d) (valuation_two_lt_one2 S d) (S.ap d) (hF d)).1
  have hC : ∀ d, size2 (pairingGrowth D (S.w d) (S.δ d) u) = size2 (pairingGrowth D S.projectedUnitValuation S.δ0 u) :=
    hL.2.2.1 K F D u hCompat6 S q0 q hB hF0 hF
  have hgV : ∀ m : Fin 4, m ≠ 0 → ∀ w : Valuation F Γ, w (pairProductWeight u η m) ≤ V w u η := by
    intro m hm w
    have hmax : w (u 0 + u m) ≤ max (w (u 0 + u 1)) (max (w (u 0 + u 2)) (w (u 0 + u 3))) := by
      fin_cases m
      · exact absurd rfl hm
      · exact le_max_left _ _
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · exact (le_max_right _ _).trans (le_max_right _ _)
    simp only [pairProductWeight, V, map_mul, map_pow]
    exact mul_le_mul' le_rfl (pow_le_pow_left' hmax 14)
  have hV : ∀ d, V (S.w d) u η ≤ pairingGrowth D (S.w d) (S.δ d) u := by
    intro d
    by_cases hz : HasSubmaximalPairing D (S.w d) u
    · obtain ⟨i, hi⟩ := hz
      obtain ⟨stepData, hS', hStep3, hep⟩ := fine_coordinates_preserve_bounds D S q u η i hCompat6 hS hOff2
      have hFrameMul := (hep (S.w d)).1
      have hsym := hL.2.1 K F D u hCompat6 (S.w d) (S.δ d) (q d) (valuation_two_lt_one2 S d) (S.ap d) (hF d)
      have hLocalEstimate :=
        hL.2.1 K F D (permutePairing i u) stepData (S.w d) (S.δ d) (q d) (valuation_two_lt_one2 S d) (S.ap d) (hF d)
      have hn : o153732 D (S.w d) (permutePairing i u) < f670928 D (S.w d) (permutePairing i u) := by rw [hFrameMul]; exact hi
      have hRadius : pairingGrowth D (S.w d) (S.δ d) u = localValuationBound D (S.w d) (S.δ d) (permutePairing i u) := by
        rw [← hsym.2.1 (Equiv.swap 1 i.succ)]
        exact hLocalEstimate.2.2 hn
      rw [hRadius, ← (hep (S.w d)).2]
      by_cases hN : LocalConfiguration D (S.w d) (permutePairing i u)
      · exact weight_bound_of_controlled_and_symbol (permutePairing i u) stepData S η hS' d hN
          (directional_half_symbol_lower_bound hL D (permutePairing i u) stepData S q hF η hS' hStep3 d hN)
      · exact weight_bound_of_not_controlled (permutePairing i u) stepData S η hS' d hn hN
    · refine (rectangle_weight_le_pair_max_pow u hCompat6 S η hS d).trans ?_
      unfold pairingGrowth
      rw [dif_neg hz]
      exact pow_le_pow_left' (le_max_left _ _) 14
  have hle : ∀ m : Fin 4, m ≠ 0 → ∀ d, S.w d (pairProductWeight u η m) ≤ pairingGrowth D (S.w d) (S.δ d) u :=
    fun m hm d => (hgV m hm _).trans (hV d)
  have hFactor : ∀ m : Fin 4, m ≠ 0 → ∀ d, directionalRadiusOrder u S d ≤ secondaryOrder (S.w d (pairProductWeight u η m)) :=
    fun m hm d => residueRatio_le_valuationOrder u S d _ (hg0 m hm) (hR d) (by rw [S.size, hVal2 m hm, hC])
      (hle m hm d)
  refine ⟨sub_of_residue_ratio_le_order u S (pairProductWeight u η 1) (hFactor 1 (by decide)), fun hFlat3 => ?_⟩
  have reduction_main2 : ∀ m : Fin 4, m ≠ 0 → ∀ d, secondaryOrder (S.w d (pairProductWeight u η m)) = 0 := by
    intro m hm
    refine valuationOrder_eq_zero_of_forall_nonneg S _ fun d => ?_
    have := hFactor m hm d
    rwa [hFlat3 d] at this
  have heqR : ∀ m : Fin 4, m ≠ 0 → ∀ d, S.w d (pairProductWeight u η m) = pairingGrowth D (S.w d) (S.δ d) u := by
    intro m hm d
    refine le_antisymm (hle m hm d) ?_
    rw [le_iff_dim_lt_or_eq (hR d) (by simpa using hg0 m hm)]
    refine Or.inr ⟨by rw [S.size, hVal2 m hm, hC], ?_⟩
    rw [reduction_main2 m hm d]
    exact (hFlat3 d).ge
  have hPairSumEq2 : ∀ d i j k l, i ≠ j → k ≠ l → S.w d (u i + u j) = S.w d (u k + u l) := fun d =>
    pair_sum_vals_eq_of_monomials_max (S.w d) u η hCompat6.eq hη hCompat6.off fun m hm =>
      le_antisymm (hgV m hm _) ((hV d).trans (heqR m hm d).ge)
  exact ⟨fun d => no_submaximal_pairing_of_equal_sums u hCompat6 S η hS d (hPairSumEq2 d), fun _ => hPairSumEq2⟩

end ArithmeticCore.DiophantineExamples
