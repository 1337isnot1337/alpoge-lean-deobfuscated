/- Reading edition
Develops valuation estimates over field extensions, with lexicographic value-group
comparisons, characteristic-p and characteristic-zero cases, and quartic coefficient
identities, then combines them to construct an octic with a unique singular root.
-/

import P.Arithmetic.O.OcticFourTermFinitenessAssembly

noncomputable section

namespace ArithmeticCore.OcticBounds

open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth IntermediateField

namespace main_frame_reduction

theorem eq_coe_of_add_dim_neg_valuation_order2 {γ : Γ} (h : γ ≠ 0) :
    γ = ((Multiplicative.ofAdd (toLex (size2 γ, -secondaryOrder γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp [size2, secondaryOrder]

theorem le_iff_valuation_order_ge_of_dim_eq2 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : size2 γ = size2 γ') :
    γ ≤ γ' ↔ secondaryOrder γ' ≤ secondaryOrder γ := by
  have e : γ ≤ γ' ↔ toLex (size2 γ, -secondaryOrder γ) ≤ toLex (size2 γ', -secondaryOrder γ') := by
    conv_lhs => rw [eq_coe_of_add_dim_neg_valuation_order2 h, eq_coe_of_add_dim_neg_valuation_order2 h']
    rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  rw [e, Prod.Lex.toLex_le_toLex]
  constructor
  · rintro (h1 | ⟨-, h2⟩)
    · exact absurd hl (ne_of_lt h1)
    · omega
  · intro h2
    exact Or.inr ⟨hl, by omega⟩

theorem eq_of_dim_eq_of_valuation_order_eq8 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : size2 γ = size2 γ') (ho : secondaryOrder γ = secondaryOrder γ') :
    γ = γ' := by
  rw [eq_coe_of_add_dim_neg_valuation_order2 h, eq_coe_of_add_dim_neg_valuation_order2 h', hl, ho]

theorem valuation_order_eq_zero_of_forall_nonneg {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem p K F D) (g : F) (h : ∀ d, 0 ≤ secondaryOrder (S.w d g)) (d : S.Dir) :
    secondaryOrder (S.w d g) = 0 := by
  by_contra hNonzero
  have hp := finsum_pos h ⟨d, lt_of_le_of_ne (h d) (Ne.symm hNonzero)⟩ (S.fin g)
  rw [S.sum g] at hp
  exact lt_irrefl _ hp

theorem charP_root_val_eq {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem p K F D) (Y : Γ) (hY : Y ≠ 0) (hOrderNonneg13 : secondaryOrder Y = 0)
    (f : S.Dir → Γ) (hfNe42 : ∀ d, f d ≠ 0) (hf : ∀ d, f d ≤ Y) (hlg : ∀ d, size2 (f d) = size2 Y)
    (g : F) (hg0 : g ≠ 0) (hgl : size2 (S.projectedUnitValuation g) = size2 Y) (hg : ∀ d, S.w d g ≤ f d) (d : S.Dir) :
    f d = Y := by
  have hw0 : ∀ d, S.w d g ≠ 0 := fun d => by simpa using hg0
  have hwl : ∀ d, size2 (S.w d g) = size2 (f d) := fun d => by rw [S.size, hgl, hlg]
  have h1 : ∀ d, 0 ≤ secondaryOrder (f d) := fun d => by
    have := (le_iff_valuation_order_ge_of_dim_eq2 (hfNe42 d) hY (hlg d)).mp (hf d); omega
  have h2 : ∀ d, secondaryOrder (f d) ≤ secondaryOrder (S.w d g) := fun d => (le_iff_valuation_order_ge_of_dim_eq2 (hw0 d) (hfNe42 d) (hwl d)).mp (hg d)
  have h3 := valuation_order_eq_zero_of_forall_nonneg S g (fun d => le_trans (h1 d) (h2 d)) d
  exact eq_of_dim_eq_of_valuation_order_eq8 (hfNe42 d) hY (hlg d) (by have := h1 d; have := h2 d; omega)

theorem segment_outputs_of_top_no_admissible_block {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (ζ : F) (X : Γ) (ht : Top S a ζ X)
    (hR : ∀ d, ¬ ∃ q, IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a ζ q))
    (hx : ∀ d, X ^ 2 ≤ selectedPrimaryBoundSquared D (S.w d) (S.δ d) a ζ) (d : S.Dir) :
    IsSelectionBound D (S.w d) (S.δ d) a ζ X :=
  ⟨hR d, le_antisymm (ht.1.2.2.2 d) (hx d), ht.2.2.2 d⟩


theorem max_coord_valuation_eq_max_max {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    maxCoordValuation w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  unfold maxCoordValuation
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i <;> simp
  · have h := fun i => Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
    exact max_le (max_le (h 0) (h 1)) (max_le (h 2) (h 3))

theorem val_zeta_eq_one {F : Type} [Field F] (w : Valuation F Γ) (ζ : F) (hz : ζ ^ 8 = -1) :
    w ζ = 1 := by
  have h : w ζ ^ 8 = 1 := by rw [← map_pow, hz, Valuation.map_neg, map_one]
  rcases lt_trichotomy (w ζ) 1 with h1 | h1 | h1
  · exact absurd h (ne_of_lt (pow_lt_one' h1 (by norm_num)))
  · exact h1
  · exact absurd h (ne_of_gt (one_lt_pow' h1 (by norm_num)))

theorem ext_root_val_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (z : K) (x : F) : D (algebraMap K F z * x) = algebraMap K F z * D x := by
  rw [Derivation.leibniz, Derivation.map_algebraMap]
  simp

theorem quartic_eval_zeta_expand {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool) :
    ∃ (σ τ : Fin 4 → Fin 4) (c : Fin 4 → F), (∀ i, σ (τ i) = i) ∧ (∀ i, c i = 1 ∨ c i = ζ) ∧
      ∀ i, selectedColumn a ζ q i = c i * a (σ i) := by
  rcases q with ⟨i, s⟩
  fin_cases i <;> cases s
  · exact ⟨![0, 1, 2, 3], ![0, 1, 2, 3], ![1, 1, 1, 1], fun i => by fin_cases i <;> rfl,
      fun i => by fin_cases i <;> simp, fun i => by fin_cases i <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates]⟩
  · exact ⟨![2, 3, 0, 1], ![2, 3, 0, 1], ![1, 1, 1, 1], fun i => by fin_cases i <;> rfl,
      fun i => by fin_cases i <;> simp, fun i => by fin_cases i <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]⟩
  · exact ⟨![0, 2, 1, 3], ![0, 2, 1, 3], ![1, 1, 1, 1], fun i => by fin_cases i <;> rfl,
      fun i => by fin_cases i <;> simp, fun i => by fin_cases i <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates]⟩
  · exact ⟨![1, 3, 0, 2], ![2, 0, 3, 1], ![1, 1, 1, 1], fun i => by fin_cases i <;> rfl,
      fun i => by fin_cases i <;> simp, fun i => by fin_cases i <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]⟩
  · exact ⟨![0, 3, 2, 1], ![0, 3, 2, 1], ![1, ζ, 1, ζ], fun i => by fin_cases i <;> rfl,
      fun i => by fin_cases i <;> simp, fun i => by fin_cases i <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates]⟩
  · exact ⟨![2, 1, 0, 3], ![2, 1, 0, 3], ![1, ζ, 1, ζ], fun i => by fin_cases i <;> rfl,
      fun i => by fin_cases i <;> simp, fun i => by fin_cases i <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]⟩

theorem max_coord_valuation_selected_column {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F)
    (hζ : w ζ = 1) (q : Fin 3 × Bool) : maxCoordValuation w (selectedColumn a ζ q) = maxCoordValuation w a := by
  obtain ⟨σ, τ, c, hστ, hc, hb⟩ := quartic_eval_zeta_expand a ζ q
  have hw : ∀ i, w (selectedColumn a ζ q i) = w (a (σ i)) := fun i => by
    rw [hb, map_mul]
    rcases hc i with h | h <;> simp [h, hζ]
  unfold maxCoordValuation
  apply le_antisymm
  · exact Finset.sup_le fun i _ =>
      (hw i).trans_le (Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ _))
  · refine Finset.sup_le fun i _ => ?_
    rw [← hστ i, ← hw]
    exact Finset.le_sup (f := fun i => w (selectedColumn a ζ q i)) (Finset.mem_univ _)

theorem normalized_bracket_sup_selected_column {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (z : K) (hζ : w (algebraMap K F z) = 1)
    (q : Fin 3 × Bool) : normalizedBracketSup D w (selectedColumn a (algebraMap K F z) q) = normalizedBracketSup D w a := by
  obtain ⟨σ, τ, c, hστ, hc, hb⟩ := quartic_eval_zeta_expand a (algebraMap K F z) q
  have hD : ∀ i, D (selectedColumn a (algebraMap K F z) q i) = c i * D (a (σ i)) := fun i => by
    rw [hb]
    rcases hc i with h | h
    · simp [h]
    · rw [h, ext_root_val_bound]
  have hw : ∀ i j, w (derivativeBracket D (selectedColumn a (algebraMap K F z) q) i j) = w (derivativeBracket D a (σ i) (σ j)) :=
    fun i j => by
    have e : derivativeBracket D (selectedColumn a (algebraMap K F z) q) i j = c i * c j * derivativeBracket D a (σ i) (σ j) := by
      unfold derivativeBracket
      rw [hD i, hD j, hb i, hb j]
      ring
    rw [e, map_mul, map_mul]
    rcases hc i with h | h <;> rcases hc j with h' | h' <;> simp [h, h', hζ]
  unfold normalizedBracketSup
  rw [max_coord_valuation_selected_column w a _ hζ q]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun p _ => (hw p.1 p.2).trans_le
      (Finset.le_sup (f := fun p : Fin 4 × Fin 4 => w (derivativeBracket D a p.1 p.2))
        (Finset.mem_univ (σ p.1, σ p.2)))
  · refine Finset.sup_le fun p _ => ?_
    have := Finset.le_sup
      (f := fun p : Fin 4 × Fin 4 => w (derivativeBracket D (selectedColumn a (algebraMap K F z) q) p.1 p.2))
      (Finset.mem_univ (τ p.1, τ p.2))
    calc w (derivativeBracket D a p.1 p.2) = w (derivativeBracket D (selectedColumn a (algebraMap K F z) q) (τ p.1) (τ p.2)) := by
          rw [hw, hστ, hστ]
      _ ≤ _ := this

theorem derivative_bracket_swap {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b : Fin 4 → F) (i j : Fin 4) : derivativeBracket D b j i = - derivativeBracket D b i j := by
  unfold derivativeBracket; ring


theorem val_poly_eval_le {F : Type} [Field F] (w : Valuation F Γ) (g A B : F) (G : Γ)
    (hg : w g ≤ G) (e : g = A + B) : w A ≤ max G (w B) := by
  have h : A = g - B := by rw [e]; ring
  rw [h]
  exact (Valuation.map_sub w g B).trans (max_le_max hg le_rfl)

theorem val_poly_eval_lt {F : Type} [Field F] (w : Valuation F Γ) (g A B C : F) (G : Γ)
    (hg : w g ≤ G) (e : g = A + B + C) : w B ≤ max G (max (w A) (w C)) := by
  have h : B = g - A - C := by rw [e]; ring
  rw [h]
  calc w (g - A - C) ≤ max (w (g - A)) (w C) := Valuation.map_sub w _ _
    _ ≤ max (max (w g) (w A)) (w C) := max_le_max (Valuation.map_sub w _ _) le_rfl
    _ ≤ max G (max (w A) (w C)) :=
      max_le (max_le (le_max_of_le_left hg) (le_max_of_le_right (le_max_left _ _)))
        (le_max_of_le_right (le_max_right _ _))

theorem val_sq_lt_one_of {F : Type} [Field F] (w : Valuation F Γ) (x y z : F) (g : Γ)
    (hx : w x < g) (hy : w y < g) (hz : w z < g) : w (x + y - z) < g := by
  rw [sub_eq_add_neg]
  exact Valuation.map_add_lt w (Valuation.map_add_lt w hx hy) (by rwa [Valuation.map_neg])

theorem root_unique_of_val {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (b : Fin 4 → F) (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (hMulLe33 : (8 : F) ≠ 0) (μ n m : Γ) (h0 : w (b 0) ≤ μ) (h1 : w (b 1) ≤ μ) (hμ : μ < n)
    (h2 : w (b 2) = n) (h3 : w (b 3) = n) (hScaledEq7 : w (derivativeBracket D b 0 2) ≤ m) (hRatioEq18 : w (derivativeBracket D b 1 3) ≤ m)
    (i j : Fin 4) : w (derivativeBracket D b i j) ≤ m := by
  have hn : 0 < n := lt_of_le_of_lt zero_le hμ
  have hnPow : 0 < n ^ 7 := pow_pos hn 7
  have hMuPowLe : μ ^ 7 ≤ n ^ 7 := pow_le_pow_left' hμ.le 7
  have hS : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) - b 1 ^ 7 * D (b 1) - b 2 ^ 7 * D (b 2) = 0 := by
    have hd := congrArg D heq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, Nat.reduceSub] at hd
    have hDerivSum : (8 : F) * (b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) - b 1 ^ 7 * D (b 1) -
        b 2 ^ 7 * D (b 2)) = 0 := by
      push_cast at hd
      linear_combination hd
    exact (mul_eq_zero.mp hDerivSum).resolve_left hMulLe33
  have hComboRel : b 3 ^ 7 * derivativeBracket D b 0 3 = b 1 ^ 7 * derivativeBracket D b 0 1 + b 2 ^ 7 * derivativeBracket D b 0 2 := by
    unfold derivativeBracket; linear_combination b 0 * hS - D (b 0) * heq
  have r1 : b 2 ^ 7 * derivativeBracket D b 1 2 = b 0 ^ 7 * derivativeBracket D b 1 0 + b 3 ^ 7 * derivativeBracket D b 1 3 := by
    unfold derivativeBracket; linear_combination -(b 1) * hS + D (b 1) * heq
  have r2 : b 3 ^ 7 * derivativeBracket D b 2 3 = b 1 ^ 7 * derivativeBracket D b 2 1 - b 0 ^ 7 * derivativeBracket D b 2 0 := by
    unfold derivativeBracket; linear_combination b 2 * hS - D (b 2) * heq
  have hComboSwap : b 2 * derivativeBracket D b 0 1 = b 0 * derivativeBracket D b 2 1 - b 1 * derivativeBracket D b 2 0 := by
    unfold derivativeBracket; ring
  have hp : ∀ i j, w (derivativeBracket D b j i) = w (derivativeBracket D b i j) := fun i j => by
    rw [derivative_bracket_swap, Valuation.map_neg]
  have hs : ∀ i j, w (derivativeBracket D b i j) ≤ m → w (derivativeBracket D b j i) ≤ m := fun i j h => by rw [hp]; exact h
  have e1 : n ^ 7 * w (derivativeBracket D b 1 2) ≤ max (μ ^ 7 * w (derivativeBracket D b 0 1)) (n ^ 7 * m) := by
    have h := congrArg w r1
    rw [map_mul, map_pow, h2] at h
    rw [h]
    refine (Valuation.map_add _ _ _).trans (max_le_max ?_ ?_)
    · rw [map_mul, map_pow, hp 0 1]; exact mul_le_mul_left (pow_le_pow_left' h0 7) _
    · rw [map_mul, map_pow, h3]; exact mul_le_mul_right hRatioEq18 _
  have e2 : n * w (derivativeBracket D b 0 1) ≤ μ * max (w (derivativeBracket D b 1 2)) m := by
    have h := congrArg w hComboSwap
    rw [map_mul, h2] at h
    rw [h]
    refine (Valuation.map_sub _ _ _).trans ?_
    rw [map_mul, map_mul, hp 1 2, hp 0 2, mul_max]
    exact max_le_max (mul_le_mul' h0 le_rfl) (mul_le_mul' h1 hScaledEq7)
  have hComboFirstLe : w (derivativeBracket D b 0 1) ≤ m := by
    by_contra hc
    push Not at hc
    have h12 : w (derivativeBracket D b 1 2) ≤ w (derivativeBracket D b 0 1) := by
      have h : n ^ 7 * w (derivativeBracket D b 1 2) ≤ n ^ 7 * w (derivativeBracket D b 0 1) :=
        e1.trans (max_le (mul_le_mul_left hMuPowLe _) (mul_le_mul_right hc.le _))
      exact le_of_mul_le_mul_left h hnPow
    have hp0 : 0 < w (derivativeBracket D b 0 1) := lt_of_le_of_lt zero_le hc
    have h : n * w (derivativeBracket D b 0 1) ≤ μ * w (derivativeBracket D b 0 1) :=
      e2.trans (mul_le_mul_right (max_le h12 hc.le) _)
    exact absurd h (not_le.mpr (mul_lt_mul_of_pos_right hμ hp0))
  have h12 : w (derivativeBracket D b 1 2) ≤ m := by
    have h : n ^ 7 * w (derivativeBracket D b 1 2) ≤ n ^ 7 * m :=
      e1.trans (max_le (mul_le_mul' hMuPowLe hComboFirstLe) le_rfl)
    exact le_of_mul_le_mul_left h hnPow
  have hPairBound22 : w (derivativeBracket D b 0 3) ≤ m := by
    have h := congrArg w hComboRel
    rw [map_mul, map_pow, h3] at h
    have h' : n ^ 7 * w (derivativeBracket D b 0 3) ≤ n ^ 7 * m := by
      rw [h]
      refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
      · rw [map_mul, map_pow]; exact mul_le_mul' ((pow_le_pow_left' h1 7).trans hMuPowLe) hComboFirstLe
      · rw [map_mul, map_pow, h2]; exact mul_le_mul_right hScaledEq7 _
    exact le_of_mul_le_mul_left h' hnPow
  have h23 : w (derivativeBracket D b 2 3) ≤ m := by
    have h := congrArg w r2
    rw [map_mul, map_pow, h3] at h
    have h' : n ^ 7 * w (derivativeBracket D b 2 3) ≤ n ^ 7 * m := by
      rw [h]
      refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
      · rw [map_mul, map_pow, hp 1 2]; exact mul_le_mul' ((pow_le_pow_left' h1 7).trans hMuPowLe) h12
      · rw [map_mul, map_pow, hp 0 2]; exact mul_le_mul' ((pow_le_pow_left' h0 7).trans hMuPowLe) hScaledEq7
    exact le_of_mul_le_mul_left h' hnPow
  have hd : ∀ i, w (derivativeBracket D b i i) ≤ m := fun i => by simp [derivativeBracket]
  fin_cases i <;> fin_cases j <;>
    first
    | exact hd _ | exact hComboFirstLe | exact h12 | exact hPairBound22 | exact h23 | exact hScaledEq7 | exact hRatioEq18
    | exact hs _ _ hComboFirstLe | exact hs _ _ h12 | exact hs _ _ hPairBound22 | exact hs _ _ h23
    | exact hs _ _ hScaledEq7 | exact hs _ _ hRatioEq18

theorem gamma_chain_mul_lt (t X M T p valueTwo hMulPair2 A B : Γ) (ht : t < 1) (hM : M < 1) (hX : X ≠ 0)
    (hx : max (p * T) (valueTwo ^ 2) = X) (hR : ¬ (p < M * T ∧ valueTwo < M * T))
    (h1 : valueTwo ^ 2 ≤ max (t * X) (M * T * p)) (h2 : hMulPair2 ^ 2 ≤ max (t * X) (M * T * p))
    (hA : A * p ≤ max (t * X) (max (M ^ 7 * hMulPair2 ^ 2) (M ^ 9 * T ^ 2)))
    (hB : B * p ≤ max (t * X) (max (M ^ 7 * valueTwo ^ 2) (M ^ 9 * T ^ 2)))
    (hT : T ≤ max A B) : False := by
  have hXPos18 : 0 < X := zero_lt_iff.mpr hX
  have htX : t * X < X := mul_lt_of_lt_one_left hXPos18 ht
  have hlt : ∀ (k : ℕ) (y : Γ), k ≠ 0 → y ≤ X → M ^ k * y < X := fun k y hk hy =>
    lt_of_le_of_lt (mul_le_mul_right hy _) (mul_lt_of_lt_one_left hXPos18 (pow_lt_one' hM hk))
  have hpT : p * T ≤ X := hx ▸ le_max_left _ _
  have hMTPBound : M * T * p < X := by
    have h := hlt 1 (p * T) one_ne_zero hpT
    rwa [pow_one, mul_comm p T, ← mul_assoc] at h
  have hScaledEq7 : valueTwo ^ 2 < X := lt_of_le_of_lt h1 (max_lt htX hMTPBound)
  have hRatioEq18 : hMulPair2 ^ 2 < X := lt_of_le_of_lt h2 (max_lt htX hMTPBound)
  have hXe : p * T = X := by
    rcases max_choice (p * T) (valueTwo ^ 2) with h | h
    · rw [h] at hx; exact hx
    · rw [h] at hx; exact absurd hx (ne_of_lt hScaledEq7)
  have hc : M ^ 9 * T ^ 2 < X := by
    rcases not_and_or.mp hR with h | h <;> push Not at h
    · have e : M ^ 9 * T ^ 2 = M ^ 8 * (M * T * T) := by
        rw [mul_assoc M, ← sq, ← mul_assoc, ← pow_succ]
      rw [e]
      exact hlt 8 _ (by norm_num) (le_trans (mul_le_mul_left h T) hpT)
    · have e : M ^ 9 * T ^ 2 = M ^ 7 * (M * T) ^ 2 := by
        rw [mul_pow, ← mul_assoc, ← pow_add]
      rw [e]
      exact lt_of_le_of_lt (mul_le_mul_right (pow_le_pow_left' h 2) _)
        (hlt 7 _ (by norm_num) hScaledEq7.le)
  have hpALt : p * A < X := by
    rw [mul_comm]
    exact lt_of_le_of_lt hA (max_lt htX (max_lt (hlt 7 _ (by norm_num) hRatioEq18.le) hc))
  have hpBLt : p * B < X := by
    rw [mul_comm]
    exact lt_of_le_of_lt hB (max_lt htX (max_lt (hlt 7 _ (by norm_num) hScaledEq7.le) hc))
  have h : p * T < X := by
    refine lt_of_le_of_lt (mul_le_mul_right hT p) ?_
    rw [mul_max]
    exact max_lt hpALt hpBLt
  exact absurd hXe (ne_of_lt h)

theorem discriminant_val_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) : scaledDeletedRowMinor D δ ![b 2, b 3, b 0, b 1] 0 = scaledDeletedRowMinor D δ b 2 := by
  simp only [scaledDeletedRowMinor]
  congr 1
  simp only [deletedRowDerivativeMinor, Matrix.det_fin_three]
  simp [Fin.succAbove]
  ring

theorem derivative_val_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) : scaledDeletedRowMinor D δ ![b 3, b 2, b 1, b 0] 0 = - scaledDeletedRowMinor D δ b 3 := by
  simp only [scaledDeletedRowMinor, deletedRowDerivativeMinor, Matrix.det_fin_three]
  simp [Fin.succAbove]
  ring

theorem singular_root_val_eq {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) : scaledDeletedRowMinor D δ ![b 1, b 0, b 3, b 2] 2 = - scaledDeletedRowMinor D δ b 3 := by
  simp only [scaledDeletedRowMinor, deletedRowDerivativeMinor, Matrix.det_fin_three]
  simp [Fin.succAbove]
  ring

theorem singular_root_unique {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (X : Γ)
    (hs : NondegenerateSolution D b) (hMulLe33 : (8 : F) ≠ 0) (ht : w 2 < 1) (hX : X ≠ 0) (hM : firstPairMaxRatio w b < 1)
    (hR : ¬ IsAdmissibleBlock D w δ b) (hx : max (normalizedFirstMinor D w b * normalizedBracketSup D w b) (normalizedCubicMinor D w δ b 2 ^ 2) = X)
    (hn : chartBoundSup D w δ b ≤ w 2 * X) : False := by
  obtain ⟨heq, hNonzero, -, -⟩ := hs
  have hb : ∀ i, w (b i) ≠ 0 := fun i => (Valuation.ne_zero_iff w).mpr (hNonzero i)
  obtain ⟨n, hnA⟩ : ∃ n, maxCoordValuation w b = n := ⟨_, rfl⟩
  obtain ⟨μ, hMu⟩ : ∃ μ, max (w (b 0)) (w (b 1)) = μ := ⟨_, rfl⟩
  have h0 : w (b 0) ≤ μ := hMu ▸ le_max_left _ _
  have h1 : w (b 1) ≤ μ := hMu ▸ le_max_right _ _
  have hBound2 := max_coord_valuation_eq_max_max w b
  rw [hnA, hMu] at hBound2
  have hBaseLe14 : w (b 0) ≤ n := hBound2 ▸ le_max_of_le_left h0
  have hnPos21 : 0 < n := lt_of_lt_of_le (zero_lt_iff.mpr (hb 0)) hBaseLe14
  have hem : firstPairMaxRatio w b = μ / n := by unfold firstPairMaxRatio; rw [hnA, hMu]
  have hμ : μ < n := by
    have h := hM
    rw [hem, div_lt_iff₀ hnPos21, one_mul] at h
    exact h
  have h23 : max (w (b 2)) (w (b 3)) = n := by
    rcases max_choice μ (max (w (b 2)) (w (b 3))) with h | h
    · rw [h] at hBound2; exact absurd hBound2 (ne_of_gt hμ)
    · rw [h] at hBound2; exact hBound2.symm
  have hPowLt8 : ∀ i, w (b i) < n → w (b i ^ 8) < n ^ 8 := fun i h => by
    rw [map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
  have h2n : w (b 2) = n := by
    by_contra hc
    have hl : w (b 2) < n := lt_of_le_of_ne (h23 ▸ le_max_left _ _) hc
    have h3 : w (b 3) = n := by
      rcases max_choice (w (b 2)) (w (b 3)) with h | h
      · rw [h] at h23; exact absurd h23 hc
      · rw [h] at h23; exact h23
    have e : b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8 - b 0 ^ 8 := by linear_combination heq
    have h := congrArg w e
    rw [map_pow, h3] at h
    exact absurd h (ne_of_gt (val_sq_lt_one_of w _ _ _ _ (hPowLt8 1 (lt_of_le_of_lt h1 hμ))
      (hPowLt8 2 hl) (hPowLt8 0 (lt_of_le_of_lt h0 hμ))))
  have hbThree : w (b 3) = n := by
    by_contra hc
    have hl : w (b 3) < n := lt_of_le_of_ne (h23 ▸ le_max_right _ _) hc
    have e : b 2 ^ 8 = b 0 ^ 8 + b 3 ^ 8 - b 1 ^ 8 := by linear_combination -heq
    have h := congrArg w e
    rw [map_pow, h2n] at h
    exact absurd h (ne_of_gt (val_sq_lt_one_of w _ _ _ _ (hPowLt8 0 (lt_of_le_of_lt h0 hμ))
      (hPowLt8 3 hl) (hPowLt8 1 (lt_of_le_of_lt h1 hμ))))
  have hValDivTwo : ∀ (x : F) (k : ℕ), w (x / b 2 ^ k) = w x / n ^ k := fun x k => by
    rw [Valuation.map_div, map_pow, h2n]
  have hValDivThree : ∀ (x : F) (k : ℕ), w (x / b 3 ^ k) = w x / n ^ k := fun x k => by
    rw [Valuation.map_div, map_pow, hbThree]
  have hDivPowLe : ∀ (x : Γ) (k : ℕ), x ≤ μ ^ k → x / n ^ k ≤ (μ / n) ^ k := fun x k h => by
    rw [div_pow, div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_left h _
  have hDivBound6 : ∀ i, w (b i) ≤ μ → w (b i / b 2) ≤ μ / n := fun i h => by
    rw [Valuation.map_div, h2n, div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_left h _
  have hDivBound8 : ∀ i, w (b i) ≤ μ → w (b i / b 3) ≤ μ / n := fun i h => by
    rw [Valuation.map_div, hbThree, div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_left h _
  have hRatioThreeTwoUnit : w (b 3 / b 2) = 1 := by rw [Valuation.map_div, h2n, hbThree, div_self hnPos21.ne']
  have hRatioTwoThreeUnit : w (b 2 / b 3) = 1 := by rw [Valuation.map_div, h2n, hbThree, div_self hnPos21.ne']
  have hT : ∀ i j, w (derivativeBracket D b i j) / n ^ 2 ≤ normalizedBracketSup D w b := fun i j => by
    unfold normalizedBracketSup
    rw [hnA, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_left (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D b q.1 q.2))
      (Finset.mem_univ (i, j))) _
  have hp : w (derivativeBracket D b 0 1) / n ^ 2 = normalizedFirstMinor D w b := by unfold normalizedFirstMinor; rw [hnA]
  have hp' : w (derivativeBracket D b 1 0) / n ^ 2 = normalizedFirstMinor D w b := by
    rw [derivative_bracket_swap, Valuation.map_neg, hp]
  have hScaledEq7 : w (scaledDeletedRowMinor D δ b 2) / n ^ 3 = normalizedCubicMinor D w δ b 2 := by unfold normalizedCubicMinor; rw [hnA]
  have hRatioEq18 : w (scaledDeletedRowMinor D δ b 3) / n ^ 3 = normalizedCubicMinor D w δ b 3 := by unfold normalizedCubicMinor; rw [hnA]
  have hbe : ∀ x y : F, w x ≤ μ → w y ≤ μ → w (x ^ 8 - y ^ 8) / n ^ 8 ≤ (μ / n) ^ 8 :=
    fun x y hx hy => hDivPowLe _ 8 ((Valuation.map_sub w _ _).trans
      (by rw [map_pow, map_pow]; exact max_le (pow_le_pow_left' hx 8) (pow_le_pow_left' hy 8)))
  unfold chartBoundSup at hn
  have hk : ∀ k, chartBound5 D w δ (kleinFourPermute k b) ≤ w 2 * X := fun k =>
    le_trans (Finset.le_sup (f := fun k => chartBound5 D w δ (kleinFourPermute k b)) (Finset.mem_univ k)) hn
  have hbZeroNe : ¬ w (b 0) = n := ne_of_lt (lt_of_le_of_lt h0 hμ)
  have hbOneNe : ¬ w (b 1) = n := ne_of_lt (lt_of_le_of_lt h1 hμ)
  have hMuLeN : μ ≤ n := hμ.le
  have hChartBound : w (b 2 * secondChartExpression D δ b) ≤ w 2 * X := by
    have h := hk 0
    rw [show kleinFourPermute 0 b = b from rfl] at h
    unfold chartBound5 at h
    rw [hnA, ite_cond_eq_false _ _ (eq_false hbZeroNe), ite_cond_eq_true _ _ (eq_true h2n)]
      at h
    rwa [map_mul, h2n]
  have f1 : w (b 3 * secondChartExpression D δ ![b 1, b 0, b 3, b 2]) ≤ w 2 * X := by
    have h := hk 1
    rw [show kleinFourPermute 1 b = ![b 1, b 0, b 3, b 2] from rfl] at h
    have hA : maxCoordValuation w ![b 1, b 0, b 3, b 2] = n := by
      rw [max_coord_valuation_eq_max_max]
      show max (max (w (b 1)) (w (b 0))) (max (w (b 3)) (w (b 2))) = n
      rw [h2n, hbThree, max_self, max_eq_right (max_le (h1.trans hMuLeN) (h0.trans hMuLeN))]
    unfold chartBound5 at h
    rw [hA,
      ite_cond_eq_false _ _ (eq_false (show ¬ w (![b 1, b 0, b 3, b 2] 0) = n from hbOneNe)),
      ite_cond_eq_true _ _ (eq_true (show w (![b 1, b 0, b 3, b 2] 2) = n from hbThree))] at h
    rwa [map_mul, hbThree]
  have f2 : w (b 2 * firstChartExpression D δ ![b 2, b 3, b 0, b 1]) ≤ w 2 * X := by
    have h := hk 2
    rw [show kleinFourPermute 2 b = ![b 2, b 3, b 0, b 1] from rfl] at h
    have hA : maxCoordValuation w ![b 2, b 3, b 0, b 1] = n := by
      rw [max_coord_valuation_eq_max_max]
      show max (max (w (b 2)) (w (b 3))) (max (w (b 0)) (w (b 1))) = n
      rw [h2n, hbThree, max_self, max_eq_left (max_le (h0.trans hMuLeN) (h1.trans hMuLeN))]
    unfold chartBound5 at h
    rw [hA, ite_cond_eq_true _ _ (eq_true (show w (![b 2, b 3, b 0, b 1] 0) = n from h2n))]
      at h
    rwa [map_mul, h2n]
  have hFrameBound : w (b 3 * firstChartExpression D δ ![b 3, b 2, b 1, b 0]) ≤ w 2 * X := by
    have h := hk 3
    rw [show kleinFourPermute 3 b = ![b 3, b 2, b 1, b 0] from rfl] at h
    have hA : maxCoordValuation w ![b 3, b 2, b 1, b 0] = n := by
      rw [max_coord_valuation_eq_max_max]
      show max (max (w (b 3)) (w (b 2))) (max (w (b 1)) (w (b 0))) = n
      rw [h2n, hbThree, max_self, max_eq_left (max_le (h1.trans hMuLeN) (h0.trans hMuLeN))]
    unfold chartBound5 at h
    rw [hA, ite_cond_eq_true _ _ (eq_true (show w (![b 3, b 2, b 1, b 0] 0) = n from hbThree))]
      at h
    rwa [map_mul, hbThree]
  have hb2 := hNonzero 2
  have hThirdNeZero2 := hNonzero 3
  have hChartExpand : b 2 * secondChartExpression D δ b = (b 0 / b 2) ^ 7 * (scaledDeletedRowMinor D δ b 2 / b 2 ^ 3) ^ 2 +
      derivativeBracket D b 1 3 / b 2 ^ 2 * (b 3 / b 2) * (derivativeBracket D b 0 1 / b 2 ^ 2) +
      octicDifference b / b 2 ^ 8 * (b 0 / b 2) * (derivativeBracket D b 1 3 / b 2 ^ 2) ^ 2 := by
    unfold secondChartExpression; field_simp; ring
  have hChartExpandSwap : b 3 * secondChartExpression D δ ![b 1, b 0, b 3, b 2] =
      (b 1 / b 3) ^ 7 * (scaledDeletedRowMinor D δ ![b 1, b 0, b 3, b 2] 2 / b 3 ^ 3) ^ 2 +
      derivativeBracket D b 0 2 / b 3 ^ 2 * (b 2 / b 3) * (derivativeBracket D b 1 0 / b 3 ^ 2) +
      octicDifference ![b 1, b 0, b 3, b 2] / b 3 ^ 8 * (b 1 / b 3) * (derivativeBracket D b 0 2 / b 3 ^ 2) ^ 2 := by
    rw [show secondChartExpression D δ ![b 1, b 0, b 3, b 2] = (b 1 ^ 7 * scaledDeletedRowMinor D δ ![b 1, b 0, b 3, b 2] 2 ^ 2 +
      derivativeBracket D b 0 2 * (b 3 ^ 8 * b 2 * derivativeBracket D b 1 0 + octicDifference ![b 1, b 0, b 3, b 2] * b 1 * derivativeBracket D b 0 2)) /
        b 3 ^ 14 from rfl]
    field_simp; ring
  have hFrameExpand : b 2 * firstChartExpression D δ ![b 2, b 3, b 0, b 1] = (scaledDeletedRowMinor D δ ![b 2, b 3, b 0, b 1] 0 / b 2 ^ 3) ^ 2 +
      b 3 / b 2 * (b 0 / b 2) * (derivativeBracket D b 3 1 / b 2 ^ 2) * (derivativeBracket D b 0 1 / b 2 ^ 2) := by
    rw [show firstChartExpression D δ ![b 2, b 3, b 0, b 1] = (scaledDeletedRowMinor D δ ![b 2, b 3, b 0, b 1] 0 ^ 2 +
      b 3 * b 0 * derivativeBracket D b 3 1 * derivativeBracket D b 0 1) / b 2 ^ 7 from rfl]
    field_simp
  have hFrameExpandRev : b 3 * firstChartExpression D δ ![b 3, b 2, b 1, b 0] = (scaledDeletedRowMinor D δ ![b 3, b 2, b 1, b 0] 0 / b 3 ^ 3) ^ 2 +
      b 2 / b 3 * (b 1 / b 3) * (derivativeBracket D b 2 0 / b 3 ^ 2) * (derivativeBracket D b 1 0 / b 3 ^ 2) := by
    rw [show firstChartExpression D δ ![b 3, b 2, b 1, b 0] = (scaledDeletedRowMinor D δ ![b 3, b 2, b 1, b 0] 0 ^ 2 +
      b 2 * b 1 * derivativeBracket D b 2 0 * derivativeBracket D b 1 0) / b 3 ^ 7 from rfl]
    field_simp
  have e2 : normalizedCubicMinor D w δ b 2 ^ 2 ≤ max (w 2 * X) (μ / n * normalizedBracketSup D w b * normalizedFirstMinor D w b) := by
    have g := val_poly_eval_le w _ _ _ _ f2 hFrameExpand
    rw [map_pow, hValDivTwo, discriminant_val_bound, hScaledEq7] at g
    refine g.trans (max_le_max le_rfl ?_)
    rw [map_mul, map_mul, map_mul, hRatioThreeTwoUnit, one_mul, hValDivTwo, hValDivTwo, hp]
    exact mul_le_mul_left (mul_le_mul' (hDivBound6 0 h0) (hT 3 1)) _
  have hValFactor : normalizedCubicMinor D w δ b 3 ^ 2 ≤ max (w 2 * X) (μ / n * normalizedBracketSup D w b * normalizedFirstMinor D w b) := by
    have g := val_poly_eval_le w _ _ _ _ hFrameBound hFrameExpandRev
    rw [map_pow, hValDivThree, derivative_val_bound, Valuation.map_neg, hRatioEq18] at g
    refine g.trans (max_le_max le_rfl ?_)
    rw [map_mul, map_mul, map_mul, hRatioTwoThreeUnit, one_mul, hValDivThree, hValDivThree, hp']
    exact mul_le_mul_left (mul_le_mul' (hDivBound8 1 h1) (hT 2 0)) _
  have hCombine : ∀ x y z : Γ, x ≤ (μ / n) ^ 8 → y ≤ μ / n → z ≤ normalizedBracketSup D w b →
      x * y * z ^ 2 ≤ (μ / n) ^ 9 * normalizedBracketSup D w b ^ 2 := fun x y z hx hy hz => by
    rw [pow_succ (μ / n) 8]
    exact mul_le_mul' (mul_le_mul' hx hy) (pow_le_pow_left' hz 2)
  have eB : w (derivativeBracket D b 1 3) / n ^ 2 * normalizedFirstMinor D w b ≤ max (w 2 * X)
      (max ((μ / n) ^ 7 * normalizedCubicMinor D w δ b 2 ^ 2) ((μ / n) ^ 9 * normalizedBracketSup D w b ^ 2)) := by
    have g := val_poly_eval_lt w _ _ _ _ _ hChartBound hChartExpand
    rw [map_mul, map_mul, hRatioThreeTwoUnit, mul_one, hValDivTwo, hValDivTwo, hp] at g
    refine g.trans (max_le_max le_rfl (max_le_max ?_ ?_))
    · rw [map_mul, map_pow, map_pow, hValDivTwo, hScaledEq7]
      exact mul_le_mul_left (pow_le_pow_left' (hDivBound6 0 h0) 7) _
    · rw [map_mul, map_mul, map_pow, hValDivTwo]
      exact hCombine _ _ _ (hbe _ _ h0 h1) (hDivBound6 0 h0) (by rw [hValDivTwo]; exact hT 1 3)
  have eA : w (derivativeBracket D b 0 2) / n ^ 2 * normalizedFirstMinor D w b ≤ max (w 2 * X)
      (max ((μ / n) ^ 7 * normalizedCubicMinor D w δ b 3 ^ 2) ((μ / n) ^ 9 * normalizedBracketSup D w b ^ 2)) := by
    have g := val_poly_eval_lt w _ _ _ _ _ f1 hChartExpandSwap
    rw [map_mul, map_mul, hRatioTwoThreeUnit, mul_one, hValDivThree, hValDivThree, hp'] at g
    refine g.trans (max_le_max le_rfl (max_le_max ?_ ?_))
    · rw [map_mul, map_pow, map_pow, hValDivThree, singular_root_val_eq, Valuation.map_neg, hRatioEq18]
      exact mul_le_mul_left (pow_le_pow_left' (hDivBound8 1 h1) 7) _
    · rw [map_mul, map_mul, map_pow, hValDivThree]
      exact hCombine _ _ _ (hbe _ _ h1 h0) (hDivBound8 1 h1) (by rw [hValDivThree]; exact hT 0 2)
  have hTm : normalizedBracketSup D w b ≤ max (w (derivativeBracket D b 0 2) / n ^ 2) (w (derivativeBracket D b 1 3) / n ^ 2) := by
    unfold normalizedBracketSup
    rw [hnA, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, max_mul_mul_right]
    refine mul_le_mul_left (Finset.sup_le fun q _ => ?_) _
    exact root_unique_of_val D w b heq hMulLe33 μ n _ h0 h1 hμ h2n hbThree (le_max_left _ _)
      (le_max_right _ _) q.1 q.2
  unfold IsAdmissibleBlock at hR
  rw [ite_cond_eq_true _ _ (eq_true hM), hem] at hR
  rw [hem] at hM
  exact gamma_chain_mul_lt _ X (μ / n) (normalizedBracketSup D w b) (normalizedFirstMinor D w b) (normalizedCubicMinor D w δ b 2) (normalizedCubicMinor D w δ b 3) _ _ ht
    hM hX hx hR e2 hValFactor eA eB hTm

theorem step_height_bound (translationBound2 : DyadicOcticApproximationBounds) (choiceAxiom : Choice) (nondegeneracy4 : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X) (ho : IsSelectionBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) X) :
    ∀ q, ¬ firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1 := by
  intro q hq
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hζ : S.projectedUnitValuation (algebraMap K F z) = 1 := val_zeta_eq_one _ _ hz'
  have h2 : S.projectedUnitValuation 2 < 1 := by simpa using S.small
  have hMulLe33 : (8 : F) ≠ 0 := by
    have h : algebraMap K F 8 ≠ 0 := (map_ne_zero _).mpr (by norm_num)
    rwa [map_ofNat] at h
  have hex : ∃ q, firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1 := ⟨q, hq⟩
  obtain ⟨hnR, hxi, hCoverEq3⟩ := ho
  unfold selectedPrimaryBoundSquared at hxi
  unfold selectedSecondaryBound at hCoverEq3
  rw [dif_neg hnR, dif_pos hex] at hxi hCoverEq3
  rw [← normalized_bracket_sup_selected_column D S.projectedUnitValuation a z hζ hex.choose] at hxi
  have hFirstPart := (choiceAxiom K F D S.projectedUnitValuation S.δ0 a (algebraMap K F z) h2 S.generatorPencil2 hz' hs hex.choose).1
  exact singular_root_unique D S.projectedUnitValuation S.δ0 _ X hFirstPart hMulLe33 h2 ht.1.1 hex.choose_spec
    (fun h => hnR ⟨_, h⟩) (pow_left_injective (n := 2) (by norm_num) hxi) hCoverEq3

theorem coeff_shift_val_le {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a b E : Fin 4 → F) (hLinearRelation3 : E 0 * a 0 + E 1 * a 1 + E 2 * a 2 + E 3 * a 3 = 0)
    (hDerivRelation2 : E 0 * D (a 0) + E 1 * D (a 1) + E 2 * D (a 2) + E 3 * D (a 3) = 0) (i j : Fin 4) :
    ∃ (s t : F) (k l : Fin 4), (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧
      E i * deletedRowDerivativeMinor D a b j = s * (E j * deletedRowDerivativeMinor D a b i) +
        t * ((E 0 * b 0 + E 1 * b 1 + E 2 * b 2 + E 3 * b 3) * derivativeBracket D a k l) := by
  fin_cases i <;> fin_cases j
  · exact ⟨1, 1, 0, 0, Or.inl rfl, Or.inl rfl, by simp [derivativeBracket]⟩
  · refine ⟨-1, 1, 2, 3, Or.inr rfl, Or.inl rfl, ?_⟩
    simp [deletedRowDerivativeMinor, derivativeBracket, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (-b 2*D (a 3) + b 3*D (a 2)) * hLinearRelation3 + (-a 2*b 3 + a 3*b 2) * hDerivRelation2
  · refine ⟨1, 1, 1, 3, Or.inl rfl, Or.inl rfl, ?_⟩
    simp [deletedRowDerivativeMinor, derivativeBracket, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (-b 1*D (a 3) + b 3*D (a 1)) * hLinearRelation3 + (-a 1*b 3 + a 3*b 1) * hDerivRelation2
  · refine ⟨-1, 1, 1, 2, Or.inr rfl, Or.inl rfl, ?_⟩
    simp [deletedRowDerivativeMinor, derivativeBracket, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (-b 1*D (a 2) + b 2*D (a 1)) * hLinearRelation3 + (-a 1*b 2 + a 2*b 1) * hDerivRelation2
  · refine ⟨-1, 1, 2, 3, Or.inr rfl, Or.inl rfl, ?_⟩
    simp [deletedRowDerivativeMinor, derivativeBracket, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (-b 2*D (a 3) + b 3*D (a 2)) * hLinearRelation3 + (-a 2*b 3 + a 3*b 2) * hDerivRelation2
  · exact ⟨1, 1, 0, 0, Or.inl rfl, Or.inl rfl, by simp [derivativeBracket]⟩
  · refine ⟨-1, -1, 0, 3, Or.inr rfl, Or.inr rfl, ?_⟩
    simp [deletedRowDerivativeMinor, derivativeBracket, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (b 0*D (a 3) - b 3*D (a 0)) * hLinearRelation3 + (a 0*b 3 - a 3*b 0) * hDerivRelation2
  · refine ⟨1, -1, 0, 2, Or.inl rfl, Or.inr rfl, ?_⟩
    simp [deletedRowDerivativeMinor, derivativeBracket, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (b 0*D (a 2) - b 2*D (a 0)) * hLinearRelation3 + (a 0*b 2 - a 2*b 0) * hDerivRelation2
  · refine ⟨1, -1, 1, 3, Or.inl rfl, Or.inr rfl, ?_⟩
    simp [deletedRowDerivativeMinor, derivativeBracket, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (b 1*D (a 3) - b 3*D (a 1)) * hLinearRelation3 + (a 1*b 3 - a 3*b 1) * hDerivRelation2
  · refine ⟨-1, -1, 0, 3, Or.inr rfl, Or.inr rfl, ?_⟩
    simp [deletedRowDerivativeMinor, derivativeBracket, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (b 0*D (a 3) - b 3*D (a 0)) * hLinearRelation3 + (a 0*b 3 - a 3*b 0) * hDerivRelation2
  · exact ⟨1, 1, 0, 0, Or.inl rfl, Or.inl rfl, by simp [derivativeBracket]⟩
  · refine ⟨-1, 1, 0, 1, Or.inr rfl, Or.inl rfl, ?_⟩
    simp [deletedRowDerivativeMinor, derivativeBracket, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (-b 0*D (a 1) + b 1*D (a 0)) * hLinearRelation3 + (-a 0*b 1 + a 1*b 0) * hDerivRelation2
  · refine ⟨-1, 1, 1, 2, Or.inr rfl, Or.inl rfl, ?_⟩
    simp [deletedRowDerivativeMinor, derivativeBracket, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (-b 1*D (a 2) + b 2*D (a 1)) * hLinearRelation3 + (-a 1*b 2 + a 2*b 1) * hDerivRelation2
  · refine ⟨1, 1, 0, 2, Or.inl rfl, Or.inl rfl, ?_⟩
    simp [deletedRowDerivativeMinor, derivativeBracket, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (-b 0*D (a 2) + b 2*D (a 0)) * hLinearRelation3 + (-a 0*b 2 + a 2*b 0) * hDerivRelation2
  · refine ⟨-1, 1, 0, 1, Or.inr rfl, Or.inl rfl, ?_⟩
    simp [deletedRowDerivativeMinor, derivativeBracket, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (-b 0*D (a 1) + b 1*D (a 0)) * hLinearRelation3 + (-a 0*b 1 + a 1*b 0) * hDerivRelation2
  · exact ⟨1, 1, 0, 0, Or.inl rfl, Or.inl rfl, by simp [derivativeBracket]⟩

theorem coeff_shift_val_lt {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (k : Fin 4) :
    ∃ σ : Fin 4 → Fin 4, σ 0 = k ∧ (∀ i, σ (σ i) = i) ∧ kleinFourPermute k a = a ∘ σ ∧
      (scaledDeletedRowMinor D δ (kleinFourPermute k a) 0 = scaledDeletedRowMinor D δ a k ∨ scaledDeletedRowMinor D δ (kleinFourPermute k a) 0 = -scaledDeletedRowMinor D δ a k) := by
  fin_cases k
  · exact ⟨![0, 1, 2, 3], rfl, by decide, by funext i; fin_cases i <;> rfl,
      Or.inl (by simp [kleinFourPermute])⟩
  · refine ⟨![1, 0, 3, 2], rfl, by decide, by funext i; fin_cases i <;> rfl, Or.inr ?_⟩
    simp only [scaledDeletedRowMinor, deletedRowDerivativeMinor, kleinFourPermute, Matrix.det_fin_three, Matrix.of_apply]
    simp [Fin.succAbove]
    ring
  · refine ⟨![2, 3, 0, 1], rfl, by decide, by funext i; fin_cases i <;> rfl, Or.inl ?_⟩
    simp only [scaledDeletedRowMinor, deletedRowDerivativeMinor, kleinFourPermute, Matrix.det_fin_three, Matrix.of_apply]
    simp [Fin.succAbove, swapPairs3]
    left
    ring
  · refine ⟨![3, 2, 1, 0], rfl, by decide, by funext i; fin_cases i <;> rfl, Or.inr ?_⟩
    simp only [scaledDeletedRowMinor, deletedRowDerivativeMinor, kleinFourPermute, Matrix.det_fin_three, Matrix.of_apply]
    simp [Fin.succAbove]
    ring

theorem max_coord_valuation_comp_involution {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (σ : Fin 4 → Fin 4) (hσ : ∀ i, σ (σ i) = i) : maxCoordValuation w (a ∘ σ) = maxCoordValuation w a := by
  unfold maxCoordValuation
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun i => w ((a ∘ σ) i)) (Finset.mem_univ (σ i))
    simpa [hσ] using h

theorem pow_eight_mul_rearrange (N x : Γ) : N ^ 8 * (x * N ^ 2) = N ^ 7 * (x * N ^ 3) := by
  simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem height_root_val_bound (translationBound2 : DyadicOcticApproximationBounds) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (a : Fin 4 → F) (h2 : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ) (hs : NondegenerateSolution D a)
    (hlt : normalizedBracketSup D w a < normalizedCubicMinorSup D w δ a) : normalizedCubicMinorSup D w δ a ^ 2 ≤ chartBoundSup D w δ a := by
  have hCF : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hle : ∀ i, w (a i) ≤ maxCoordValuation w a := fun i =>
    Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i)
  have hMaxNeZero3 : maxCoordValuation w a ≠ 0 := by
    intro h0
    have h := hle 0
    rw [h0] at h
    exact hs.ne 0 ((map_eq_zero w).mp (le_antisymm h zero_le'))
  have hMaxPowPos3 : ∀ n : ℕ, 0 < maxCoordValuation w a ^ n := fun n => zero_lt_iff.mpr (pow_ne_zero n hMaxNeZero3)
  obtain ⟨i0, -, hiMax⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (a i))
  have hMaxAttained2 : w (a i0) = maxCoordValuation w a := hiMax.symm
  obtain ⟨maxIndex6, -, hj0⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (normalizedCubicMinor D w δ a)
  have hMinorVal2 : w (scaledDeletedRowMinor D δ a maxIndex6) = normalizedCubicMinorSup D w δ a * maxCoordValuation w a ^ 3 := by
    have h : normalizedCubicMinorSup D w δ a = normalizedCubicMinor D w δ a maxIndex6 := hj0
    rw [h, normalizedCubicMinor, div_mul_cancel₀ _ (pow_ne_zero 3 hMaxNeZero3)]
  have hComboBound : ∀ k l, w (derivativeBracket D a k l) ≤ normalizedBracketSup D w a * maxCoordValuation w a ^ 2 := by
    intro k l
    rw [normalizedBracketSup, div_mul_cancel₀ _ (pow_ne_zero 2 hMaxNeZero3)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D a q.1 q.2)) (Finset.mem_univ (k, l))
  obtain ⟨E, hE⟩ : ∃ E : Fin 4 → F, E = ![a 0 ^ 7, -a 1 ^ 7, -a 2 ^ 7, a 3 ^ 7] := ⟨_, rfl⟩
  have e0 : E 0 = a 0 ^ 7 := by rw [hE]; rfl
  have e1 : E 1 = -a 1 ^ 7 := by rw [hE]; rfl
  have e2 : E 2 = -a 2 ^ 7 := by rw [hE]; rfl
  have hValFactor : E 3 = a 3 ^ 7 := by rw [hE]; rfl
  have hEVal2 : ∀ i, w (E i) = w (a i) ^ 7 := by
    intro i; fin_cases i <;> simp [e0, e1, e2, hValFactor]
  have hLinearRelation3 : E 0 * a 0 + E 1 * a 1 + E 2 * a 2 + E 3 * a 3 = 0 := by
    rw [e0, e1, e2, hValFactor]; linear_combination hs.eq
  have hDerivRelation2 : E 0 * D (a 0) + E 1 * D (a 1) + E 2 * D (a 2) + E 3 * D (a 3) = 0 := by
    have h := congrArg D hs.eq
    simp only [map_add, Derivation.leibniz_pow, Nat.reduceSub, nsmul_eq_mul, smul_eq_mul,
      Nat.cast_ofNat] at h
    rw [e0, e1, e2, hValFactor]
    have hMulLe33 : (8 : F) * (a 0 ^ 7 * D (a 0) + -a 1 ^ 7 * D (a 1) + -a 2 ^ 7 * D (a 2) +
        a 3 ^ 7 * D (a 3)) = 0 := by linear_combination h
    rcases mul_eq_zero.mp hMulLe33 with h | h
    · norm_num at h
    · exact h
  obtain ⟨Y, hY⟩ : ∃ Y : F, Y = 4 * (a 0 ^ 7 * δ (a 0) + a 3 ^ 7 * δ (a 3) - a 1 ^ 7 * δ (a 1) -
      a 2 ^ 7 * δ (a 2)) := ⟨_, rfl⟩
  have hFourthPowLe2 : ∀ i, w (a i ^ 4) ≤ maxCoordValuation w a ^ 4 := fun i => by
    rw [map_pow]; exact pow_le_pow_left' (hle i) 4
  have hQ : w ((a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) ^ 2 / 2) ≤ maxCoordValuation w a ^ 8 := by
    have hIdentity20 : (a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) ^ 2 / 2 = (a 0 ^ 4 - a 1 ^ 4) *
        (a 0 ^ 4 - a 2 ^ 4) + (a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) * a 3 ^ 4 := by
      rw [div_eq_iff two_ne_zero]; linear_combination (-1 : F) * hs.eq
    rw [hIdentity20]
    have hP := w.map_sub_le (hFourthPowLe2 0) (hFourthPowLe2 1)
    have hR := w.map_sub_le (hFourthPowLe2 0) (hFourthPowLe2 2)
    have hSumLe62 := w.map_sub_le (w.map_sub_le (w.map_add_le (hFourthPowLe2 0) (hFourthPowLe2 3)) (hFourthPowLe2 1)) (hFourthPowLe2 2)
    have hFourthPowBound5 : maxCoordValuation w a ^ 4 * maxCoordValuation w a ^ 4 = maxCoordValuation w a ^ 8 := by rw [← pow_add]
    refine w.map_add_le ?_ ?_
    · rw [map_mul, ← hFourthPowBound5]; exact mul_le_mul' hP hR
    · rw [map_mul, ← hFourthPowBound5]; exact mul_le_mul' hSumLe62 (hFourthPowLe2 3)
  have hYBound2 : w Y ≤ maxCoordValuation w a ^ 8 := by
    have hRelBounds := (translationBound2 K F w δ h2 hap).1 a hs.eq
    have hsplit : Y = (Y + (a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) ^ 2 / 2) -
        (a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) ^ 2 / 2 := by ring
    rw [hsplit]
    refine w.map_sub_le ?_ hQ
    rw [hY]
    exact le_trans hRelBounds (mul_le_of_le_one_left' h2.le)
  obtain ⟨s, t, k, l, hs1, hDeltaLt3, hIdentity20⟩ := coeff_shift_val_le D a (δ ∘ a) E hLinearRelation3 hDerivRelation2 i0 maxIndex6
  have hMinorIdentity : E i0 * scaledDeletedRowMinor D δ a maxIndex6 = s * (E maxIndex6 * scaledDeletedRowMinor D δ a i0) + t * (Y * derivativeBracket D a k l) := by
    simp only [scaledDeletedRowMinor]
    rw [e0, e1, e2, hValFactor] at hIdentity20
    simp only [Function.comp_apply] at hIdentity20
    rw [hY]
    linear_combination 4 * hIdentity20
  have hsVal : w s = 1 := by rcases hs1 with rfl | rfl <;> simp
  have htv : w t = 1 := by rcases hDeltaLt3 with rfl | rfl <;> simp
  have hlhs : w (E i0 * scaledDeletedRowMinor D δ a maxIndex6) = maxCoordValuation w a ^ 7 * (normalizedCubicMinorSup D w δ a * maxCoordValuation w a ^ 3) := by
    rw [map_mul, hEVal2, hMaxAttained2, hMinorVal2]
  have hMinorTermBound : w (t * (Y * derivativeBracket D a k l)) ≤ maxCoordValuation w a ^ 8 * (normalizedBracketSup D w a * maxCoordValuation w a ^ 2) := by
    rw [map_mul, htv, one_mul, map_mul]; exact mul_le_mul' hYBound2 (hComboBound k l)
  have hstrict : maxCoordValuation w a ^ 8 * (normalizedBracketSup D w a * maxCoordValuation w a ^ 2) <
      maxCoordValuation w a ^ 7 * (normalizedCubicMinorSup D w δ a * maxCoordValuation w a ^ 3) := by
    rw [pow_eight_mul_rearrange]
    exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hlt (hMaxPowPos3 3)) (hMaxPowPos3 7)
  have hDiffEq17 : normalizedCubicMinorSup D w δ a * maxCoordValuation w a ^ 3 ≤ w (scaledDeletedRowMinor D δ a i0) := by
    by_contra hcon
    rw [not_le] at hcon
    have h1 : w (s * (E maxIndex6 * scaledDeletedRowMinor D δ a i0)) < maxCoordValuation w a ^ 7 * (normalizedCubicMinorSup D w δ a * maxCoordValuation w a ^ 3) := by
      rw [map_mul, hsVal, one_mul, map_mul, hEVal2]
      calc w (a maxIndex6) ^ 7 * w (scaledDeletedRowMinor D δ a i0) ≤ maxCoordValuation w a ^ 7 * w (scaledDeletedRowMinor D δ a i0) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left' (hle maxIndex6) 7) zero_le'
        _ < maxCoordValuation w a ^ 7 * (normalizedCubicMinorSup D w δ a * maxCoordValuation w a ^ 3) := mul_lt_mul_of_pos_left hcon (hMaxPowPos3 7)
    have h2' := w.map_add (s * (E maxIndex6 * scaledDeletedRowMinor D δ a i0)) (t * (Y * derivativeBracket D a k l))
    rw [← hMinorIdentity, hlhs] at h2'
    exact absurd h2' (not_le.mpr (max_lt h1 (lt_of_le_of_lt hMinorTermBound hstrict)))
  obtain ⟨σ, hSigma, hInvolutive, hPermCoord, hmi⟩ := coeff_shift_val_lt D δ a i0
  have hb : maxCoordValuation w (kleinFourPermute i0 a) = maxCoordValuation w a := by rw [hPermCoord]; exact max_coord_valuation_comp_involution w a σ hInvolutive
  have hBaseLe14 : w (kleinFourPermute i0 a 0) = maxCoordValuation w (kleinFourPermute i0 a) := by
    rw [hb, hPermCoord, Function.comp_apply, hSigma, hMaxAttained2]
  have hCVarLower : normalizedCubicMinorSup D w δ a * maxCoordValuation w a ^ 3 ≤ w (scaledDeletedRowMinor D δ (kleinFourPermute i0 a) 0) := by
    rcases hmi with h | h <;> rw [h]
    · exact hDiffEq17
    · rw [Valuation.map_neg]; exact hDiffEq17
  have hbx : ∀ i, w (kleinFourPermute i0 a i) ≤ maxCoordValuation w a := fun i => by rw [hPermCoord]; exact hle (σ i)
  have hPermutedMinorBound : ∀ x y, w (derivativeBracket D (kleinFourPermute i0 a) x y) ≤ normalizedBracketSup D w a * maxCoordValuation w a ^ 2 := fun x y => by
    rw [hPermCoord]; exact hComboBound (σ x) (σ y)
  have hDivBound7 : w (kleinFourPermute i0 a 1 * kleinFourPermute i0 a 2 * derivativeBracket D (kleinFourPermute i0 a) 1 3 * derivativeBracket D (kleinFourPermute i0 a) 2 3) <
      w (scaledDeletedRowMinor D δ (kleinFourPermute i0 a) 0 ^ 2) := by
    rw [map_pow]
    calc w (kleinFourPermute i0 a 1 * kleinFourPermute i0 a 2 * derivativeBracket D (kleinFourPermute i0 a) 1 3 * derivativeBracket D (kleinFourPermute i0 a) 2 3)
        ≤ maxCoordValuation w a * maxCoordValuation w a * (normalizedBracketSup D w a * maxCoordValuation w a ^ 2) * (normalizedBracketSup D w a * maxCoordValuation w a ^ 2) := by
          simp only [map_mul]
          exact mul_le_mul' (mul_le_mul' (mul_le_mul' (hbx 1) (hbx 2)) (hPermutedMinorBound 1 3)) (hPermutedMinorBound 2 3)
      _ = (normalizedBracketSup D w a * maxCoordValuation w a ^ 3) ^ 2 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ < (normalizedCubicMinorSup D w δ a * maxCoordValuation w a ^ 3) ^ 2 :=
          pow_lt_pow_left₀ (mul_lt_mul_of_pos_right hlt (hMaxPowPos3 3)) zero_le' two_ne_zero
      _ ≤ w (scaledDeletedRowMinor D δ (kleinFourPermute i0 a) 0) ^ 2 := pow_le_pow_left' hCVarLower 2
  have hCVarLe2 : normalizedCubicMinorSup D w δ a ^ 2 ≤ chartBound5 D w δ (kleinFourPermute i0 a) := by
    rw [chartBound5, if_pos hBaseLe14, hb, firstChartExpression, map_div₀, w.map_add_eq_of_lt_left hDivBound7,
      map_pow (w) (kleinFourPermute i0 a 0),
      hBaseLe14, hb, ← mul_div_assoc, le_div_iff₀ (hMaxPowPos3 7)]
    calc normalizedCubicMinorSup D w δ a ^ 2 * maxCoordValuation w a ^ 7 = maxCoordValuation w a * (normalizedCubicMinorSup D w δ a * maxCoordValuation w a ^ 3) ^ 2 := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ maxCoordValuation w a * w (scaledDeletedRowMinor D δ (kleinFourPermute i0 a) 0 ^ 2) := by
          rw [map_pow]; exact mul_le_mul' le_rfl (pow_le_pow_left' hCVarLower 2)
  exact le_trans hCVarLe2 (Finset.le_sup (f := fun k => chartBound5 D w δ (kleinFourPermute k a)) (Finset.mem_univ i0))

theorem step_coeff_bound (translationBound2 : DyadicOcticApproximationBounds) (choiceAxiom : Choice) (nondegeneracy4 : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X) (ho : IsSelectionBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) :
    X ^ 2 = normalizedBracketSup D S.projectedUnitValuation a ^ 4 := by
  have h2 : S.projectedUnitValuation 2 < 1 := by simpa using S.small
  have hR := ho.1
  have hE : ¬ ∃ q, firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1 := fun ⟨q, hq⟩ => hA q hq
  have hxi : selectedPrimaryBoundSquared D S.projectedUnitValuation S.δ0 a (algebraMap K F z) =
      max (normalizedBracketSup D S.projectedUnitValuation a) (normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a) ^ 4 := by
    unfold selectedPrimaryBoundSquared; rw [dif_neg hR, dif_neg hE]
  have hCoverEq3 : selectedSecondaryBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) = chartBoundSup D S.projectedUnitValuation S.δ0 a := by
    unfold selectedSecondaryBound; rw [dif_neg hR, dif_neg hE]
  have hX := ho.2.1
  rw [hxi] at hX
  rcases le_or_gt (normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a) (normalizedBracketSup D S.projectedUnitValuation a) with hle | hlt
  · rw [max_eq_left hle] at hX; exact hX.symm
  · exfalso
    rw [max_eq_right hlt.le] at hX
    have hn := height_root_val_bound translationBound2 D S.projectedUnitValuation S.δ0 a h2 S.generatorPencil2 hs hlt
    have hN := ho.2.2
    rw [hCoverEq3] at hN
    have hj0 : normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le' hlt)
    have hXPos18 : X ≠ 0 := by
      intro h0
      rw [h0, zero_pow two_ne_zero] at hX
      exact hj0 ((pow_eq_zero_iff (by norm_num : (4 : ℕ) ≠ 0)).mp hX)
    have hCVarLt : normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a ^ 2 < X :=
      lt_of_le_of_lt (hn.trans hN) (mul_lt_of_lt_one_left (zero_lt_iff.mpr hXPos18) h2)
    have h4 := pow_lt_pow_left₀ hCVarLt zero_le' two_ne_zero
    rw [← hX, ← pow_mul] at h4
    exact lt_irrefl _ h4

theorem lt_of_dim_lt4 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : size2 γ < size2 γ') :
    γ < γ' := by
  rw [eq_coe_of_add_dim_neg_valuation_order2 h, eq_coe_of_add_dim_neg_valuation_order2 h', WithZero.coe_lt_coe, Multiplicative.ofAdd_lt,
    Prod.Lex.toLex_lt_toLex]
  exact Or.inl hl

theorem lt_of_dim_eq_of_ord_lt {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (ho : secondaryOrder γ = secondaryOrder γ')
    (hlt : γ < γ') : size2 γ < size2 γ' := by
  rcases lt_trichotomy (size2 γ) (size2 γ') with hl | hl | hl
  · exact hl
  · exact absurd (eq_of_dim_eq_of_valuation_order_eq8 h h' hl ho) (ne_of_lt hlt)
  · exact absurd (lt_of_dim_lt4 h' h hl) (lt_asymm hlt)

theorem alg_eval_val_eq {K F : Type} [Field K] [Field F] [Algebra K F]
    (w : Valuation F Γ) (z : K) (hz : z ^ 8 = -1) : w (algebraMap K F z) = 1 := by
  have h1 : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hMulLe33 : w (algebraMap K F z) ^ 8 = 1 := by
    rw [← Valuation.map_pow, h1, Valuation.map_neg, Valuation.map_one]
  rcases lt_trichotomy (w (algebraMap K F z)) 1 with h | h | h
  · exact absurd hMulLe33 (ne_of_lt (pow_lt_one₀ zero_le h (by norm_num)))
  · exact h
  · exact absurd hMulLe33 (ne_of_gt (one_lt_pow₀ h (by norm_num)))

theorem charP_deriv_val_le {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem p K F D) (a : Fin 4 → F) (hs : ∀ i, a i ≠ 0)
    (hO : ∀ i j, S.projectedUnitValuation (a i - a j) < maxCoordValuation S.projectedUnitValuation a) (d : S.Dir) :
    ∃ N : Γ, N ≠ 0 ∧ ∀ i, S.w d (a i) = N := by
  obtain ⟨j, -, hj⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => S.projectedUnitValuation (a i))
  have hj' : maxCoordValuation S.projectedUnitValuation a = S.projectedUnitValuation (a j) := hj
  refine ⟨S.w d (a j), (Valuation.ne_zero_iff _).mpr (hs j), fun i => ?_⟩
  by_cases hij : a i - a j = 0
  · rw [sub_eq_zero.mp hij]
  have h0 : S.projectedUnitValuation (a i - a j) ≠ 0 := (Valuation.ne_zero_iff _).mpr hij
  have hValNeZero20 : S.projectedUnitValuation (a j) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hs j)
  have h1 : S.projectedUnitValuation (a i - a j) < S.projectedUnitValuation (a j) := hj' ▸ hO i j
  have h2 : size2 (S.projectedUnitValuation (a i - a j)) < size2 (S.projectedUnitValuation (a j)) :=
    lt_of_dim_eq_of_ord_lt h0 hValNeZero20 (by rw [S.real2, S.real2]) h1
  have h3 : S.w d (a i - a j) < S.w d (a j) :=
    lt_of_dim_lt4 ((Valuation.ne_zero_iff _).mpr hij)
      ((Valuation.ne_zero_iff _).mpr (hs j)) (by rw [S.size, S.size]; exact h2)
  calc S.w d (a i) = S.w d ((a i - a j) + a j) := by rw [sub_add_cancel]
    _ = S.w d (a j) := Valuation.map_add_eq_of_lt_right _ h3

theorem first_pair_max_ratio_eq_one_of_val_eq {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (N : Γ)
    (hN : N ≠ 0) (hb : ∀ k, w (b k) = N) : firstPairMaxRatio w b = 1 := by
  have hA : maxCoordValuation w b = N := by
    unfold maxCoordValuation
    simp only [hb]
    exact Finset.sup_const Finset.univ_nonempty N
  unfold firstPairMaxRatio
  rw [hA, hb 0, hb 1, max_self]
  exact div_self hN

theorem val_selected_column_eq_of_val_eq {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F)
    (hζ : w ζ = 1) (N : Γ) (ha : ∀ k, w (a k) = N) (q : Fin 3 × Bool) (k : Fin 4) :
    w (selectedColumn a ζ q k) = N := by
  obtain ⟨i, s⟩ := q
  have hf : ∀ k, w (reorderCoordinates ζ i a k) = N := by
    intro k
    fin_cases i <;> fin_cases k <;> simp [reorderCoordinates, ha, hζ]
  cases s <;> fin_cases k <;> simp [selectedColumn, homogeneous_vanish_of_generic, swapPairs3, hf]

theorem step_disc_bound (translationBound2 : DyadicOcticApproximationBounds) (choiceAxiom : Choice) (nondegeneracy4 : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X) (ho : IsSelectionBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) (hB : X ^ 2 = normalizedBracketSup D S.projectedUnitValuation a ^ 4)
    (hO : ∀ i j, S.projectedUnitValuation (a i - a j) < maxCoordValuation S.projectedUnitValuation a) :
    ∀ d q, ¬ firstPairMaxRatio (S.w d) (selectedColumn a (algebraMap K F z) q) < 1 := by
  intro d q
  obtain ⟨N, hN, hw⟩ := charP_deriv_val_le S a hs.ne hO d
  rw [first_pair_max_ratio_eq_one_of_val_eq (S.w d) _ N hN
    (val_selected_column_eq_of_val_eq (S.w d) a _ (alg_eval_val_eq (S.w d) z hz) N hw q)]
  exact lt_irrefl 1

theorem lt_of_dim_lt_right {γ γ' : Γ} (h' : γ' ≠ 0) (hl : size2 γ < size2 γ') : γ < γ' := by
  by_cases h : γ = 0
  · rw [h]; exact zero_lt_iff.mpr h'
  rw [eq_coe_of_add_dim_neg_valuation_order2 h, eq_coe_of_add_dim_neg_valuation_order2 h', WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]
  exact Or.inl hl

theorem le_of_dim_eq_of_ord_le {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (ho : secondaryOrder γ = secondaryOrder γ')
    (hlt : γ < γ') : size2 γ < size2 γ' := by
  rcases lt_trichotomy (size2 γ) (size2 γ') with hl | hl | hl
  · exact hl
  · exact absurd (eq_of_dim_eq_of_valuation_order_eq8 h h' hl ho) (ne_of_lt hlt)
  · exact absurd (lt_of_dim_lt_right h hl) (not_lt_of_gt hlt)

theorem dir_val_eq_max_coord_valuation_of_projected_sub_lt {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (hO : ∀ i j, S.projectedUnitValuation (a i - a j) < maxCoordValuation S.projectedUnitValuation a) (d : S.Dir)
    (i : Fin 4) : S.w d (a i) = maxCoordValuation (S.w d) a := by
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => S.projectedUnitValuation (a i))
  have hk' : maxCoordValuation S.projectedUnitValuation a = S.projectedUnitValuation (a k) := hk
  have hak : a k ≠ 0 := by
    intro h0
    have := hO k k
    rw [hk', h0] at this
    simp at this
  have hj : ∀ j, S.w d (a j) = S.w d (a k) := by
    intro j
    apply Valuation.map_eq_of_sub_lt
    by_cases hz : a j - a k = 0
    · rw [hz, map_zero]; exact zero_lt_iff.mpr (by simpa using hak)
    apply lt_of_dim_lt_right (by simpa using hak)
    rw [S.size, S.size]
    apply le_of_dim_eq_of_ord_le (by simpa using hz) (by simpa using hak)
      (by rw [S.real2, S.real2])
    rw [← hk']; exact hO j k
  have hs : maxCoordValuation (S.w d) a = S.w d (a k) := by
    unfold maxCoordValuation
    simp only [hj]
    exact Finset.sup_const Finset.univ_nonempty _
  rw [hj i, hs]

theorem root_val_le_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (ζ : F) (X : Γ) (ht : Top S a ζ X)
    (hB : X ^ 2 = normalizedBracketSup D S.projectedUnitValuation a ^ 4) (hO : ∀ i j, S.projectedUnitValuation (a i - a j) < maxCoordValuation S.projectedUnitValuation a)
    (hC : ∀ d q, ¬ firstPairMaxRatio (S.w d) (selectedColumn a ζ q) < 1)
    (hR : ∀ d q, ¬ IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a ζ q)) (d : S.Dir) :
    X ^ 2 ≤ normalizedBracketSup D (S.w d) a ^ 4 := by
  have hEqualVal : ∀ i, S.projectedUnitValuation (a i) = maxCoordValuation S.projectedUnitValuation a := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.projectedUnitValuation (a i))
    have hk' : maxCoordValuation S.projectedUnitValuation a = S.projectedUnitValuation (a k) := hk
    intro i
    rw [hk']
    apply Valuation.map_eq_of_sub_lt
    rw [← hk']; exact hO i k
  have hle : ∀ d, normalizedBracketSup D (S.w d) a ≤ normalizedBracketSup D S.projectedUnitValuation a := by
    intro d
    have h1 := ht.1.2.2.2 d
    unfold selectedPrimaryBoundSquared at h1
    rw [dif_neg (fun ⟨q, hq⟩ => hR d q hq), dif_neg (fun ⟨q, hq⟩ => hC d q hq), hB] at h1
    have h2 := le_trans (pow_le_pow_left' (le_max_left _ (normalizedCubicMinorSup D (S.w d) (S.δ d) a)) 4) h1
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp h2
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => S.projectedUnitValuation (derivativeBracket D a q.1 q.2))
  set g := derivativeBracket D a q.1 q.2 / (a q.1 * a q.2) with hg
  have hgBound : ∀ v : Valuation F Γ, (∀ i, v (a i) = maxCoordValuation v a) → v g ≤ normalizedBracketSup D v a := by
    intro v hWitness
    rw [hg, map_div₀, map_mul, hWitness, hWitness, ← pow_two, normalizedBracketSup, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_left (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (derivativeBracket D a q.1 q.2))
      (Finset.mem_univ q)) _
  have hg0 : S.projectedUnitValuation g = normalizedBracketSup D S.projectedUnitValuation a := by
    rw [hg, map_div₀, map_mul, hEqualVal, hEqualVal, ← pow_two, normalizedBracketSup]
    exact congrArg (· / maxCoordValuation S.projectedUnitValuation a ^ 2) hq.symm
  have hY : normalizedBracketSup D S.projectedUnitValuation a ≠ 0 := by
    intro h0
    apply ht.1.1
    have : X ^ 2 = 0 := by rw [hB, h0]; simp
    exact pow_eq_zero_iff (two_ne_zero) |>.mp this
  have hgne : g ≠ 0 := by
    intro h0; apply hY; rw [← hg0, h0, map_zero]
  have hgNe4 : ∀ d, S.w d g ≠ 0 := fun d => by simpa using hgne
  have hOrderNonneg13 : ∀ d, 0 ≤ secondaryOrder (S.w d g) := by
    intro d
    have h1 : S.w d g ≤ normalizedBracketSup D S.projectedUnitValuation a :=
      le_trans (hgBound (S.w d) (dir_val_eq_max_coord_valuation_of_projected_sub_lt S a hO d)) (hle d)
    have h2 := (le_iff_valuation_order_ge_of_dim_eq2 (hgNe4 d) hY (by rw [S.size, hg0])).mp h1
    rw [← hg0, S.real2] at h2
    exact h2
  have heq : S.w d g = normalizedBracketSup D S.projectedUnitValuation a :=
    eq_of_dim_eq_of_valuation_order_eq8 (hgNe4 d) hY (by rw [S.size, hg0]) (by rw [valuation_order_eq_zero_of_forall_nonneg S g hOrderNonneg13 d, ← hg0, S.real2])
  rw [hB]
  apply pow_le_pow_left'
  rw [← heq]
  exact hgBound (S.w d) (dir_val_eq_max_coord_valuation_of_projected_sub_lt S a hO d)

theorem val_mul_const_eq {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F) (t : Γ)
    (h : ∀ i, v (c i) = t) : maxCoordValuation v c = t := by
  unfold maxCoordValuation
  simp only [h]
  exact Finset.sup_const Finset.univ_nonempty _

theorem val_bracket_div_sq_le_normalized_bracket_pair_max {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (a : Fin 4 → F) (z : K) (t : Γ) (hz : v (algebraMap K F z) = 1)
    (ht : ∀ i, v (a i) = t) (q : Fin 3 × Bool) :
    v (![derivativeBracket D a 2 3, derivativeBracket D a 1 3, derivativeBracket D a 1 2] q.1) / t ^ 2 ≤ normalizedBracketPairMax D v (selectedColumn a (algebraMap K F z) q) := by
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have hc : ∀ i, v (selectedColumn a (algebraMap K F z) q i) = t := by
    obtain ⟨i, s⟩ := q
    intro k
    fin_cases i <;> cases s <;> fin_cases k <;>
      simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, map_mul, hz, ht]
  unfold normalizedBracketPairMax
  rw [val_mul_const_eq v _ t hc, div_eq_mul_inv, div_eq_mul_inv]
  apply mul_le_mul_left
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s <;>
    simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, derivativeBracket, hD, Derivation.leibniz]
  all_goals
    have e : a 2 * (algebraMap K F z * D (a 1)) - algebraMap K F z * a 1 * D (a 2) =
        -algebraMap K F z * (a 1 * D (a 2) - a 2 * D (a 1)) := by ring
    rw [e, map_mul, Valuation.map_neg, hz, one_mul]
    simp

theorem choice_root_exists (choiceAxiom : Choice) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K)
    (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X)
    (hB : X ^ 2 = normalizedBracketSup D S.projectedUnitValuation a ^ 4) (d : S.Dir) (q : Fin 3 × Bool)
    (hem : ¬ firstPairMaxRatio (S.w d) (selectedColumn a (algebraMap K F z) q) < 1) (g : F)
    (hg : S.w d g = normalizedBracketSup D S.projectedUnitValuation a) (hgn : S.w d g ≤ normalizedBracketPairMax D (S.w d) (selectedColumn a (algebraMap K F z) q)) :
    ¬ IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) q) := by
  intro hR
  have hR' := hR
  unfold IsAdmissibleBlock at hR'
  rw [if_neg hem] at hR'
  obtain ⟨-, -, hnn, -⟩ := hR'
  have h2 : S.w d 2 < 1 := by
    by_cases hTwoSmall2 : S.w d (2 : F) = 0
    · rw [hTwoSmall2]; exact zero_lt_one
    have h0 : S.projectedUnitValuation (2 : F) < 1 := by simpa using S.small
    have hTwoNeZero7 : (2 : F) ≠ 0 := fun h => hTwoSmall2 (by rw [h, map_zero])
    apply lt_of_dim_lt_right one_ne_zero
    rw [S.size]
    have := le_of_dim_eq_of_ord_le (γ := S.projectedUnitValuation (2 : F)) (γ' := S.projectedUnitValuation 1) (by simpa using hTwoNeZero7)
      (by simp) (by rw [S.real2, S.real2]) (by simpa using h0)
    simpa using this
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hRepresentation10 := (choiceAxiom K F D (S.w d) (S.δ d) a (algebraMap K F z) h2 (S.ap d) hz' hs q).2 hR
  have hb := ht.1.2.2.2 d
  rw [hRepresentation10.1, hB] at hb
  have hz2 : (normalizedBracketPairMax D (S.w d) (selectedColumn a (algebraMap K F z) q) *
      normalizedBracketSup D (S.w d) (selectedColumn a (algebraMap K F z) q)) ^ 2 ≤ primaryBoundSquared D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) q) := by
    unfold primaryBoundSquared
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hFactorNeZero12 : normalizedBracketSup D S.projectedUnitValuation a ≠ 0 := by
    intro h0
    apply ht.1.1
    have : X ^ 2 = 0 := by rw [hB, h0]; simp
    exact (pow_eq_zero_iff two_ne_zero).mp this
  have hY : normalizedBracketSup D S.projectedUnitValuation a ≤ normalizedBracketPairMax D (S.w d) (selectedColumn a (algebraMap K F z) q) := hg ▸ hgn
  have hpos : 0 < normalizedBracketPairMax D (S.w d) (selectedColumn a (algebraMap K F z) q) :=
    lt_of_lt_of_le (zero_lt_iff.mpr hFactorNeZero12) hY
  have hm : normalizedBracketSup D S.projectedUnitValuation a * normalizedBracketSup D S.projectedUnitValuation a <
      normalizedBracketPairMax D (S.w d) (selectedColumn a (algebraMap K F z) q) * normalizedBracketSup D (S.w d) (selectedColumn a (algebraMap K F z) q) :=
    lt_of_le_of_lt (mul_le_mul_left hY _)
      (mul_lt_mul_of_pos_left (lt_of_le_of_lt hY hnn) hpos)
  have hScaledEq7 := pow_lt_pow_left₀ hm zero_le two_ne_zero
  have e : (normalizedBracketSup D S.projectedUnitValuation a * normalizedBracketSup D S.projectedUnitValuation a) ^ 2 = normalizedBracketSup D S.projectedUnitValuation a ^ 4 := by
    rw [← sq, ← pow_mul]
  rw [e] at hScaledEq7
  exact absurd (lt_of_lt_of_le hScaledEq7 (le_trans hz2 hb)) (lt_irrefl _)

theorem val_algebra_map_eq_one_of_pow_eight_eq_neg_one {K F : Type} [Field K] [Field F] [Algebra K F] (v : Valuation F Γ)
    (z : K) (hz : z ^ 8 = -1) : v (algebraMap K F z) = 1 := by
  have hMulLe33 : v (algebraMap K F z) ^ 8 = 1 := by
    rw [← map_pow, ← map_pow, hz, map_neg, map_one, Valuation.map_neg, map_one]
  rcases lt_trichotomy (v (algebraMap K F z)) 1 with h | h | h
  · exact absurd hMulLe33 (ne_of_lt (pow_lt_one₀ zero_le h (by norm_num)))
  · exact h
  · exact absurd hMulLe33 (ne_of_gt (one_lt_pow₀ h (by norm_num)))

theorem choice_root_val_bound (choiceAxiom : Choice) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a)
    (ht : Top S a (algebraMap K F z) X) (hB : X ^ 2 = normalizedBracketSup D S.projectedUnitValuation a ^ 4)
    (hO : ∀ i j, S.projectedUnitValuation (a i - a j) < maxCoordValuation S.projectedUnitValuation a)
    (hC : ∀ d q, ¬ firstPairMaxRatio (S.w d) (selectedColumn a (algebraMap K F z) q) < 1)
    (hL : ∀ d (f : Fin 3), S.w d (![derivativeBracket D a 2 3 / (a 2 * a 3), derivativeBracket D a 1 3 / (a 1 * a 3),
      derivativeBracket D a 1 2 / (a 1 * a 2)] f) = normalizedBracketSup D S.projectedUnitValuation a) :
    ∀ d q, ¬ IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) q) := by
  intro d q
  have ht' := dir_val_eq_max_coord_valuation_of_projected_sub_lt S a hO d
  have hCoeffVal3 := val_bracket_div_sq_le_normalized_bracket_pair_max D (S.w d) a z (maxCoordValuation (S.w d) a) (val_algebra_map_eq_one_of_pow_eight_eq_neg_one _ z hz) ht' q
  refine choice_root_exists choiceAxiom D S a z X hz hs ht hB d q (hC d q) _ (hL d q.1) ?_
  refine le_trans (le_of_eq ?_) hCoeffVal3
  obtain ⟨i, s⟩ := q
  fin_cases i <;> simp [map_div₀, map_mul, ht', sq]

theorem alg_poly_val_ne_zero {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (g : F) (κ : K) (Y : Γ)
    (hκ : S.projectedUnitValuation (algebraMap K F κ) = Y) (hg : S.projectedUnitValuation (g - algebraMap K F κ) < Y) (d : S.Dir) :
    S.w d g = Y := by
  have hY : Y ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hg)
  have hc0 : algebraMap K F κ ≠ 0 := fun h => hY (by rw [← hκ, h, map_zero])
  have hKappaNe : S.w d (algebraMap K F κ) ≠ 0 := by simpa using hc0
  have hcd : S.w d (algebraMap K F κ) = Y := by
    rw [← hκ]
    exact eq_of_dim_eq_of_valuation_order_eq8 hKappaNe (by simpa using hc0) (S.size _ _) (by rw [S.const, S.real2])
  rw [← hcd]
  apply Valuation.map_eq_of_sub_lt
  by_cases hz : g - algebraMap K F κ = 0
  · rw [hz, map_zero]; exact zero_lt_iff.mpr hKappaNe
  apply lt_of_dim_lt_right hKappaNe
  rw [S.size, S.size]
  exact le_of_dim_eq_of_ord_le (by simpa using hz) (by simpa using hc0) (by rw [S.real2, S.real2])
    (hκ ▸ hg)

namespace Proof2

theorem prod_equiv_perm_eq {ι : Type} [Fintype ι] (e : ι ≃ ι) (f : ι → Γ) :
    (Finset.univ.sup fun i => f (e i)) = Finset.univ.sup f := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := f) (Finset.mem_univ (e i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun i => f (e i)) (Finset.mem_univ (e.symm i))
    simpa using h

theorem coeff_val_lt_root {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a c u : Fin 4 → F) (e : Fin 4 ≃ Fin 4)
    (hu : ∀ i, D (u i) = 0) (hw : ∀ i, w (u i) = 1) (hc : ∀ i, c i = u i * a (e i)) :
    maxCoordValuation w c = maxCoordValuation w a ∧ normalizedBracketSup D w c = normalizedBracketSup D w a := by
  have hWitness : ∀ i, w (c i) = w (a (e i)) := fun i => by rw [hc, map_mul, hw, one_mul]
  have hp : ∀ i j, w (derivativeBracket D c i j) = w (derivativeBracket D a (e i) (e j)) := by
    intro i j
    have h : derivativeBracket D c i j = u i * u j * derivativeBracket D a (e i) (e j) := by
      simp only [derivativeBracket, hc, Derivation.leibniz, hu, smul_zero, add_zero, smul_eq_mul]
      ring
    rw [h, map_mul, map_mul, hw, hw, one_mul, one_mul]
  have hn : maxCoordValuation w c = maxCoordValuation w a := by
    unfold maxCoordValuation
    simp only [hWitness]
    exact prod_equiv_perm_eq e (fun i => w (a i))
  refine ⟨hn, ?_⟩
  unfold normalizedBracketSup
  rw [hn]
  congr 1
  simp only [hp]
  exact prod_equiv_perm_eq (e.prodCongr e) (fun q : Fin 4 × Fin 4 => w (derivativeBracket D a q.1 q.2))

theorem coeff_val_le_root {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (z : K) (hz : w (algebraMap K F z) = 1) (q : Fin 3 × Bool) :
    maxCoordValuation w (selectedColumn a (algebraMap K F z) q) = maxCoordValuation w a ∧ normalizedBracketSup D w (selectedColumn a (algebraMap K F z) q) = normalizedBracketSup D w a := by
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have hu1 : ∀ i, D ((1 : Fin 4 → F) i) = 0 := fun i => by simp
  have hw1 : ∀ i, w ((1 : Fin 4 → F) i) = 1 := fun i => by simp
  have hDConst2 : ∀ i, D (![1, algebraMap K F z, 1, algebraMap K F z] i) = 0 := by
    intro i; fin_cases i <;> simp [hD]
  have hwz : ∀ i, w (![1, algebraMap K F z, 1, algebraMap K F z] i) = 1 := by
    intro i; fin_cases i <;> simp [hz]
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s
  · exact coeff_val_lt_root D w a _ 1 ⟨![0, 1, 2, 3], ![0, 1, 2, 3], by decide, by decide⟩
      hu1 hw1 (by intro k; fin_cases k <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3])
  · exact coeff_val_lt_root D w a _ 1 ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩
      hu1 hw1 (by intro k; fin_cases k <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3])
  · exact coeff_val_lt_root D w a _ 1 ⟨![0, 2, 1, 3], ![0, 2, 1, 3], by decide, by decide⟩
      hu1 hw1 (by intro k; fin_cases k <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3])
  · exact coeff_val_lt_root D w a _ 1 ⟨![1, 3, 0, 2], ![2, 0, 3, 1], by decide, by decide⟩
      hu1 hw1 (by intro k; fin_cases k <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3])
  · exact coeff_val_lt_root D w a _ _ ⟨![0, 3, 2, 1], ![0, 3, 2, 1], by decide, by decide⟩
      hDConst2 hwz (by intro k; fin_cases k <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3])
  · exact coeff_val_lt_root D w a _ _ ⟨![2, 1, 0, 3], ![2, 1, 0, 3], by decide, by decide⟩
      hDConst2 hwz (by intro k; fin_cases k <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3])

theorem step_root_bound (translationBound2 : DyadicOcticApproximationBounds) (choiceAxiom : Choice) (nondegeneracy4 : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X) (ho : IsSelectionBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) (hB : X ^ 2 = normalizedBracketSup D S.projectedUnitValuation a ^ 4)
    (hO : ∀ i j, S.projectedUnitValuation (a i - a j) < maxCoordValuation S.projectedUnitValuation a) (hC : ∀ d q, ¬ firstPairMaxRatio (S.w d) (selectedColumn a (algebraMap K F z) q) < 1) :
    S.projectedUnitValuation ((scaledDeletedRowMinor D S.δ0 a 0 / a 0 ^ 3) ^ 2 + (derivativeBracket D a 1 3 / (a 1 * a 3)) * (derivativeBracket D a 2 3 / (a 2 * a 3))) < normalizedBracketSup D S.projectedUnitValuation a ^ 2 := by
  have hNonzero := hs.ne
  have hEqualVal : ∀ i, S.projectedUnitValuation (a i) = maxCoordValuation S.projectedUnitValuation a := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.projectedUnitValuation (a i))
    have hk' : maxCoordValuation S.projectedUnitValuation a = S.projectedUnitValuation (a k) := hk
    intro i
    rw [hk']
    apply Valuation.map_eq_of_sub_lt
    rw [← hk']; exact hO i k
  have hnA : maxCoordValuation S.projectedUnitValuation a ≠ 0 := by rw [← hEqualVal 0]; simpa using hNonzero 0
  have h2 : S.projectedUnitValuation 2 < 1 := by simpa using S.small
  have hXLe : X ≤ normalizedBracketSup D S.projectedUnitValuation a ^ 2 := by
    have h : X ^ 2 ≤ (normalizedBracketSup D S.projectedUnitValuation a ^ 2) ^ 2 := by rw [hB, ← pow_mul]
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp h
  have hY : normalizedBracketSup D S.projectedUnitValuation a ≠ 0 := by
    intro h0
    apply ht.1.1
    have : X ^ 2 = 0 := by rw [hB, h0]; simp
    exact (pow_eq_zero_iff two_ne_zero).mp this
  have hSqPos2 : 0 < normalizedBracketSup D S.projectedUnitValuation a ^ 2 := zero_lt_iff.mpr (pow_ne_zero 2 hY)
  have hCoverEq3 : selectedSecondaryBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) = chartBoundSup D S.projectedUnitValuation S.δ0 a := by
    unfold selectedSecondaryBound
    rw [dif_neg ho.1, dif_neg (fun ⟨q, hq⟩ => hA q hq)]
  have hCVarLe2 : chartBound5 D S.projectedUnitValuation S.δ0 a ≤ chartBoundSup D S.projectedUnitValuation S.δ0 a := by
    unfold chartBoundSup
    exact Finset.le_sup (f := fun k => chartBound5 D S.projectedUnitValuation S.δ0 (kleinFourPermute k a)) (Finset.mem_univ 0)
  have hDecomp : chartBound5 D S.projectedUnitValuation S.δ0 a = maxCoordValuation S.projectedUnitValuation a * S.projectedUnitValuation (firstChartExpression D S.δ0 a) := by
    unfold chartBound5; rw [if_pos (hEqualVal 0)]
  have hProdLt10 : S.projectedUnitValuation (firstChartExpression D S.δ0 a * a 0) < normalizedBracketSup D S.projectedUnitValuation a ^ 2 := by
    rw [map_mul, hEqualVal 0, mul_comm, ← hDecomp]
    calc chartBound5 D S.projectedUnitValuation S.δ0 a ≤ selectedSecondaryBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) := hCoverEq3 ▸ hCVarLe2
      _ ≤ S.projectedUnitValuation 2 * X := ht.2.2.1
      _ ≤ S.projectedUnitValuation 2 * normalizedBracketSup D S.projectedUnitValuation a ^ 2 := mul_le_mul' le_rfl hXLe
      _ < normalizedBracketSup D S.projectedUnitValuation a ^ 2 := mul_lt_of_lt_one_left hSqPos2 h2
  have hComboBound : ∀ i j, S.projectedUnitValuation (derivativeBracket D a i j / (a i * a j)) ≤ normalizedBracketSup D S.projectedUnitValuation a := by
    intro i j
    rw [map_div₀, map_mul, hEqualVal, hEqualVal, ← pow_two, normalizedBracketSup, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul' (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.projectedUnitValuation (derivativeBracket D a q.1 q.2))
      (Finset.mem_univ (i, j))) le_rfl
  have hu : ∀ i, S.projectedUnitValuation (a i / a 0 - 1) < 1 := by
    intro i
    have e : a i / a 0 - 1 = (a i - a 0) / a 0 := by field_simp [hNonzero 0]
    rw [e, map_div₀, hEqualVal 0]
    exact (div_lt_one₀ (zero_lt_iff.mpr hnA)).mpr (hO i 0)
  have hm : ∀ x y : F, S.projectedUnitValuation (x - 1) < 1 → S.projectedUnitValuation (y - 1) < 1 → S.projectedUnitValuation (x * y - 1) < 1 := by
    intro x y hx hy
    have hy1 : S.projectedUnitValuation y = 1 := by
      have := Valuation.map_eq_of_sub_lt S.projectedUnitValuation (by rwa [map_one] : S.projectedUnitValuation (y - 1) < S.projectedUnitValuation 1)
      rwa [map_one] at this
    have e : x * y - 1 = (x - 1) * y + (y - 1) := by ring
    rw [e]
    apply Valuation.map_add_lt _ _ hy
    rw [map_mul, hy1, mul_one]; exact hx
  have hr1 : S.projectedUnitValuation (a 1 * a 2 * a 3 / a 0 ^ 3 - 1) < 1 := by
    have e : a 1 * a 2 * a 3 / a 0 ^ 3 = a 1 / a 0 * (a 2 / a 0) * (a 3 / a 0) := by
      field_simp [hNonzero 0]
    rw [e]; exact hm _ _ (hm _ _ (hu 1) (hu 2)) (hu 3)
  have hValLt : S.projectedUnitValuation (1 - (a 1 * a 2 * a 3 / a 0 ^ 3) ^ 2) < 1 := by
    rw [Valuation.map_sub_swap, sq]; exact hm _ _ hr1 hr1
  have hSqPos3 : S.projectedUnitValuation (derivativeBracket D a 1 3 / (a 1 * a 3) * (derivativeBracket D a 2 3 / (a 2 * a 3)) *
      (1 - (a 1 * a 2 * a 3 / a 0 ^ 3) ^ 2)) < normalizedBracketSup D S.projectedUnitValuation a ^ 2 := by
    rw [map_mul, map_mul]
    calc _ ≤ normalizedBracketSup D S.projectedUnitValuation a * normalizedBracketSup D S.projectedUnitValuation a * S.projectedUnitValuation (1 - (a 1 * a 2 * a 3 / a 0 ^ 3) ^ 2) :=
          mul_le_mul' (mul_le_mul' (hComboBound 1 3) (hComboBound 2 3)) le_rfl
      _ < normalizedBracketSup D S.projectedUnitValuation a * normalizedBracketSup D S.projectedUnitValuation a := mul_lt_of_lt_one_right (by rw [← sq]; exact hSqPos2) hValLt
      _ = normalizedBracketSup D S.projectedUnitValuation a ^ 2 := (sq _).symm
  have e : (scaledDeletedRowMinor D S.δ0 a 0 / a 0 ^ 3) ^ 2 + derivativeBracket D a 1 3 / (a 1 * a 3) * (derivativeBracket D a 2 3 / (a 2 * a 3)) =
      firstChartExpression D S.δ0 a * a 0 + derivativeBracket D a 1 3 / (a 1 * a 3) * (derivativeBracket D a 2 3 / (a 2 * a 3)) *
        (1 - (a 1 * a 2 * a 3 / a 0 ^ 3) ^ 2) := by
    simp only [firstChartExpression]
    field_simp [hNonzero 0, hNonzero 1, hNonzero 2, hNonzero 3]
    ring
  rw [e]
  exact Valuation.map_add_lt _ hProdLt10 hSqPos3

theorem deriv_eval_val_lt {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) :
    scaledDeletedRowMinor D δ b 0 = 4 * (b 1 * D (b 2) * δ (b 3) - b 1 * δ (b 2) * D (b 3) - D (b 1) * b 2 * δ (b 3)
      + D (b 1) * δ (b 2) * b 3 + δ (b 1) * b 2 * D (b 3) - δ (b 1) * D (b 2) * b 3) ∧
    scaledDeletedRowMinor D δ b 1 = 4 * (b 0 * D (b 2) * δ (b 3) - b 0 * δ (b 2) * D (b 3) - D (b 0) * b 2 * δ (b 3)
      + D (b 0) * δ (b 2) * b 3 + δ (b 0) * b 2 * D (b 3) - δ (b 0) * D (b 2) * b 3) ∧
    scaledDeletedRowMinor D δ b 2 = 4 * (b 0 * D (b 1) * δ (b 3) - b 0 * δ (b 1) * D (b 3) - D (b 0) * b 1 * δ (b 3)
      + D (b 0) * δ (b 1) * b 3 + δ (b 0) * b 1 * D (b 3) - δ (b 0) * D (b 1) * b 3) ∧
    scaledDeletedRowMinor D δ b 3 = 4 * (b 0 * D (b 1) * δ (b 2) - b 0 * δ (b 1) * D (b 2) - D (b 0) * b 1 * δ (b 2)
      + D (b 0) * δ (b 1) * b 2 + δ (b 0) * b 1 * D (b 2) - δ (b 0) * D (b 1) * b 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [scaledDeletedRowMinor, deletedRowDerivativeMinor, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply] <;>
    simp [Fin.succAbove] <;> ring_nf

theorem deriv_eval_val_le {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool) (hq : q.1 ≠ 2)
    (k : Fin 4) : ∃ j, scaledDeletedRowMinor D δ (selectedColumn a ζ q) k = scaledDeletedRowMinor D δ a j ∨ scaledDeletedRowMinor D δ (selectedColumn a ζ q) k = -scaledDeletedRowMinor D δ a j := by
  obtain ⟨i, s⟩ := q
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp_all
  have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
  obtain ⟨h0, h1, h2, h3⟩ := deriv_eval_val_lt D δ (selectedColumn a ζ (i, s))
  obtain ⟨hValNeZero18, g1, g2, reduce_last_normalized_ratio_eq_one⟩ := deriv_eval_val_lt D δ a
  rcases hi with rfl | rfl <;> cases s <;> rcases hk with rfl | rfl | rfl | rfl <;>
    simp only [h0, h1, h2, h3] <;>
    simp only [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Bool.false_eq_true, ite_false, ite_true] <;>
    first
    | (refine ⟨0, Or.inl ?_⟩; rw [hValNeZero18] <;> ring1)
    | (refine ⟨0, Or.inr ?_⟩; rw [hValNeZero18] <;> ring1)
    | (refine ⟨1, Or.inl ?_⟩; rw [g1] <;> ring1)
    | (refine ⟨1, Or.inr ?_⟩; rw [g1] <;> ring1)
    | (refine ⟨2, Or.inl ?_⟩; rw [g2] <;> ring1)
    | (refine ⟨2, Or.inr ?_⟩; rw [g2] <;> ring1)
    | (refine ⟨3, Or.inl ?_⟩; rw [reduce_last_normalized_ratio_eq_one] <;> ring1)
    | (refine ⟨3, Or.inr ?_⟩; rw [reduce_last_normalized_ratio_eq_one] <;> ring1)

theorem val_pow_sub_pow_lt {F : Type} [Field F] (v : Valuation F Γ) (x y : F) (t : Γ)
    (hx : v x ≤ t) (hy : v y ≤ t) (hxy : v (x - y) < t) (n : ℕ) (hn : n ≠ 0) :
    v (x ^ n - y ^ n) < t ^ n := by
  rw [← geom_sum₂_mul, map_mul]
  have hs : v (∑ i ∈ Finset.range n, x ^ i * y ^ (n - 1 - i)) ≤ t ^ (n - 1) := by
    apply Valuation.map_sum_le
    intro i hi
    have hi' : i ≤ n - 1 := by have := Finset.mem_range.mp hi; omega
    rw [map_mul, map_pow, map_pow]
    calc v x ^ i * v y ^ (n - 1 - i) ≤ t ^ i * t ^ (n - 1 - i) :=
          mul_le_mul' (pow_le_pow_left' hx i) (pow_le_pow_left' hy _)
      _ = t ^ (n - 1) := by rw [← pow_add]; congr 1; omega
  have ht : t ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hxy)
  calc _ ≤ t ^ (n - 1) * v (x - y) := mul_le_mul' hs le_rfl
    _ < t ^ (n - 1) * t := mul_lt_mul_of_pos_left hxy (zero_lt_iff.mpr (pow_ne_zero _ ht))
    _ = t ^ n := by rw [← pow_succ]; congr 1; omega

theorem alg_eval_val_lt_one {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F)
    (hx : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hd : a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) = a 1 ^ 7 * D (a 1) + a 2 ^ 7 * D (a 2)) :
    a 0 ^ 7 * scaledDeletedRowMinor D δ a 1 - a 1 ^ 7 * scaledDeletedRowMinor D δ a 0 =
      4 * (a 0 ^ 7 * δ (a 0) + a 3 ^ 7 * δ (a 3) - a 1 ^ 7 * δ (a 1) - a 2 ^ 7 * δ (a 2)) *
        derivativeBracket D a 2 3 ∧
    a 0 ^ 7 * scaledDeletedRowMinor D δ a 2 + a 2 ^ 7 * scaledDeletedRowMinor D δ a 0 =
      4 * (a 0 ^ 7 * δ (a 0) + a 3 ^ 7 * δ (a 3) - a 1 ^ 7 * δ (a 1) - a 2 ^ 7 * δ (a 2)) *
        derivativeBracket D a 1 3 ∧
    a 0 ^ 7 * scaledDeletedRowMinor D δ a 3 + a 3 ^ 7 * scaledDeletedRowMinor D δ a 0 =
      4 * (a 0 ^ 7 * δ (a 0) + a 3 ^ 7 * δ (a 3) - a 1 ^ 7 * δ (a 1) - a 2 ^ 7 * δ (a 2)) *
        derivativeBracket D a 1 2 := by
  obtain ⟨hValNeZero18, g1, g2, reduce_last_normalized_ratio_eq_one⟩ := deriv_eval_val_lt D δ a
  refine ⟨?_, ?_, ?_⟩
  · rw [hValNeZero18, g1, derivativeBracket]
    linear_combination (4 * (D (a 2) * δ (a 3) - δ (a 2) * D (a 3))) * hx -
      (4 * (a 2 * δ (a 3) - δ (a 2) * a 3)) * hd
  · rw [hValNeZero18, g2, derivativeBracket]
    linear_combination (4 * (D (a 1) * δ (a 3) - δ (a 1) * D (a 3))) * hx -
      (4 * (a 1 * δ (a 3) - δ (a 1) * a 3)) * hd
  · rw [hValNeZero18, reduce_last_normalized_ratio_eq_one, derivativeBracket]
    linear_combination (4 * (D (a 1) * δ (a 2) - δ (a 1) * D (a 2))) * hx -
      (4 * (a 1 * δ (a 2) - δ (a 1) * a 2)) * hd

theorem val_sub_lt_of_seventh_power_identity {F : Type} [Field F] (v : Valuation F Γ) (x y M M0 η P s : F)
    (N bracketScale : Γ) (hs : s = 1 ∨ s = -1) (hx : v x = N) (hy : v y = N) (hxy : v (y - x) < N)
    (hN : N ≠ 0) (hep : bracketScale ≠ 0) (h2 : v 2 < 1) (hCoordDiffLt : v M0 ≤ bracketScale * N ^ 3) (hη : v η < N ^ 8)
    (hP : v P ≤ bracketScale * N ^ 2) (hIdentity20 : x ^ 7 * M + s * y ^ 7 * M0 = η * P) :
    v (M - M0) < bracketScale * N ^ 3 := by
  have hE : 0 < bracketScale * N ^ 3 := zero_lt_iff.mpr (mul_ne_zero hep (pow_ne_zero _ hN))
  have hBoundPos3 : 0 < bracketScale * N ^ 2 := zero_lt_iff.mpr (mul_ne_zero hep (pow_ne_zero _ hN))
  have hSeventhPos : 0 < N ^ 7 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have hvs : v s = 1 := by rcases hs with rfl | rfl <;> simp
  have e1 : N ^ 8 * (bracketScale * N ^ 2) = N ^ 7 * (bracketScale * N ^ 3) := by
    have a1 : N ^ 8 = N ^ 7 * N := pow_succ N 7
    have a2 : N ^ 3 = N ^ 2 * N := pow_succ N 2
    rw [a1, a2]; ac_rfl
  have hA : v (η * P) < N ^ 7 * (bracketScale * N ^ 3) := by
    rw [map_mul, ← e1]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hP zero_le) (mul_lt_mul_of_pos_right hη hBoundPos3)
  have hB : v (s * (y ^ 7 - x ^ 7) * M0) < N ^ 7 * (bracketScale * N ^ 3) := by
    rw [map_mul, map_mul, hvs, one_mul]
    have hd := val_pow_sub_pow_lt v y x N hy.le hx.le hxy 7 (by norm_num)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hCoordDiffLt zero_le) (mul_lt_mul_of_pos_right hd hE)
  have hC : v (M + s * M0) < bracketScale * N ^ 3 := by
    have e2 : x ^ 7 * (M + s * M0) = η * P - s * (y ^ 7 - x ^ 7) * M0 := by
      rw [← hIdentity20]; ring
    have h3 : v (x ^ 7 * (M + s * M0)) < N ^ 7 * (bracketScale * N ^ 3) := by
      rw [e2]; exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hA hB)
    rw [map_mul, map_pow, hx] at h3
    exact (mul_lt_mul_iff_right₀ hSeventhPos).mp h3
  rcases hs with rfl | rfl
  · have hValFactor : M - M0 = (M + 1 * M0) - 2 * M0 := by ring
    rw [hValFactor]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _)      (max_lt hC ?_)
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left      hCoordDiffLt zero_le) (mul_lt_of_lt_one_left hE h2)
  · have hValFactor : M - M0 = M + -1 * M0 := by ring
    rw [hValFactor]; exact hC

theorem step_val_estimate (translationBound2 : DyadicOcticApproximationBounds) (choiceAxiom : Choice) (nondegeneracy4 : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X) (ho : IsSelectionBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) (hB : X ^ 2 = normalizedBracketSup D S.projectedUnitValuation a ^ 4)
    (hO : ∀ i j, S.projectedUnitValuation (a i - a j) < maxCoordValuation S.projectedUnitValuation a) (hC : ∀ d q, ¬ firstPairMaxRatio (S.w d) (selectedColumn a (algebraMap K F z) q) < 1) :
    ∀ q : Fin 3 × Bool, q.1 ≠ 2 → ∀ k,
      S.projectedUnitValuation (scaledDeletedRowMinor D S.δ0 (selectedColumn a (algebraMap K F z) q) k - scaledDeletedRowMinor D S.δ0 a 0) < normalizedBracketSup D S.projectedUnitValuation a * maxCoordValuation S.projectedUnitValuation a ^ 3 := by
  intro q hq k
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hWitness : ∀ i, S.projectedUnitValuation (a i) = maxCoordValuation S.projectedUnitValuation a := by
    obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.projectedUnitValuation (a i))
    have hm' : maxCoordValuation S.projectedUnitValuation a = S.projectedUnitValuation (a m) := hm
    intro i
    rw [hm']
    apply Valuation.map_eq_of_sub_lt
    rw [← hm']; exact hO i m
  have hN : maxCoordValuation S.projectedUnitValuation a ≠ 0 := by rw [← hWitness 0]; simpa using hs.ne 0
  have hep : normalizedBracketSup D S.projectedUnitValuation a ≠ 0 := by
    intro h0; apply ht.1.1
    have : X ^ 2 = 0 := by rw [hB, h0]; simp
    exact (pow_eq_zero_iff two_ne_zero).mp this
  have hE : 0 < normalizedBracketSup D S.projectedUnitValuation a * maxCoordValuation S.projectedUnitValuation a ^ 3 :=
    zero_lt_iff.mpr (mul_ne_zero hep (pow_ne_zero _ hN))
  have h2 : S.projectedUnitValuation (2 : F) < 1 := by simpa using S.small
  have h2p : 0 < S.projectedUnitValuation (2 : F) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr two_ne_zero)
  have hjm : ∀ j, S.projectedUnitValuation (scaledDeletedRowMinor D S.δ0 a j) ≤ normalizedBracketSup D S.projectedUnitValuation a * maxCoordValuation S.projectedUnitValuation a ^ 3 := by
    have hxi := ho.2.1
    unfold selectedPrimaryBoundSquared at hxi
    rw [dif_neg ho.1, dif_neg (fun ⟨q, hq⟩ => hA q hq), hB] at hxi
    have hmax : max (normalizedBracketSup D S.projectedUnitValuation a) (normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a) ≤ normalizedBracketSup D S.projectedUnitValuation a :=
      (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num : (4 : ℕ) ≠ 0)).mp hxi.le
    intro j
    have hmn : normalizedCubicMinor D S.projectedUnitValuation S.δ0 a j ≤ normalizedBracketSup D S.projectedUnitValuation a :=
      le_trans (Finset.le_sup (f := normalizedCubicMinor D S.projectedUnitValuation S.δ0 a) (Finset.mem_univ j))
        (le_trans (le_max_right _ _) hmax)
    unfold normalizedCubicMinor at hmn
    exact (div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero 3 hN))).mp hmn
  obtain ⟨e, he⟩ : ∃ e : F, e = a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4 := ⟨_, rfl⟩
  have hFourthPowLe2 : ∀ i j, S.projectedUnitValuation (a i ^ 4 - a j ^ 4) < maxCoordValuation S.projectedUnitValuation a ^ 4 := fun i j =>
    val_pow_sub_pow_lt S.projectedUnitValuation _ _ _ (hWitness i).le (hWitness j).le (hO i j) 4 (by norm_num)
  have hPowBound2 : ∀ i, S.projectedUnitValuation (a i ^ 4) ≤ maxCoordValuation S.projectedUnitValuation a ^ 4 := fun i => by rw [map_pow, hWitness]
  have hc : S.projectedUnitValuation (a 1 ^ 4 + a 2 ^ 4 - a 0 ^ 4) ≤ maxCoordValuation S.projectedUnitValuation a ^ 4 :=
    Valuation.map_sub_le _ (Valuation.map_add_le _ (hPowBound2 1) (hPowBound2 2)) (hPowBound2 0)
  have hIdentity20 : e ^ 2 = 2 * -(e * (a 1 ^ 4 + a 2 ^ 4 - a 0 ^ 4) +
      (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4)) := by
    rw [he]; linear_combination hs.eq
  have hSqLt7 : S.projectedUnitValuation e ^ 2 < S.projectedUnitValuation 2 * maxCoordValuation S.projectedUnitValuation a ^ 8 := by
    have hb : S.projectedUnitValuation e ^ 2 ≤ S.projectedUnitValuation 2 * max (S.projectedUnitValuation e * maxCoordValuation S.projectedUnitValuation a ^ 4)
        (S.projectedUnitValuation (a 0 ^ 4 - a 1 ^ 4) * S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4)) := by
      rw [← map_pow, hIdentity20, map_mul, Valuation.map_neg]
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      refine le_trans (Valuation.map_add _ _ _) (max_le_max ?_ (le_of_eq (map_mul _ _ _)))
      rw [map_mul]
      exact mul_le_mul_of_nonneg_left hc zero_le
    have hProdLt9 : S.projectedUnitValuation (a 0 ^ 4 - a 1 ^ 4) * S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) < maxCoordValuation S.projectedUnitValuation a ^ 8 := by
      have := mul_lt_mul'' (hFourthPowLe2 0 1) (hFourthPowLe2 0 2) zero_le zero_le
      rwa [← pow_add] at this
    have hMaxEighthPos : 0 < S.projectedUnitValuation 2 * maxCoordValuation S.projectedUnitValuation a ^ 8 :=
      mul_pos h2p (zero_lt_iff.mpr (pow_ne_zero _ hN))
    rcases le_total (S.projectedUnitValuation e * maxCoordValuation S.projectedUnitValuation a ^ 4)
        (S.projectedUnitValuation (a 0 ^ 4 - a 1 ^ 4) * S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4)) with hm | hm
    · rw [max_eq_right hm] at hb
      exact lt_of_le_of_lt hb (mul_lt_mul_of_pos_left hProdLt9 h2p)
    · rw [max_eq_left hm] at hb
      by_cases he0 : S.projectedUnitValuation e = 0
      · rw [he0, zero_pow two_ne_zero]; exact hMaxEighthPos
      have h1 : S.projectedUnitValuation e ≤ S.projectedUnitValuation 2 * maxCoordValuation S.projectedUnitValuation a ^ 4 := by
        have h3 : S.projectedUnitValuation e * S.projectedUnitValuation e ≤ S.projectedUnitValuation e * (S.projectedUnitValuation 2 * maxCoordValuation S.projectedUnitValuation a ^ 4) := by
          rw [← sq, mul_left_comm]; exact hb
        by_contra hlt
        exact absurd h3
          (not_le.mpr (mul_lt_mul_of_pos_left (not_le.mp hlt) (zero_lt_iff.mpr he0)))
      have hSqSq2 : (S.projectedUnitValuation 2 * maxCoordValuation S.projectedUnitValuation a ^ 4) ^ 2 = S.projectedUnitValuation 2 * (S.projectedUnitValuation 2 * maxCoordValuation S.projectedUnitValuation a ^ 8) := by
        rw [mul_pow, ← pow_mul, sq, mul_assoc]
      calc S.projectedUnitValuation e ^ 2 ≤ (S.projectedUnitValuation 2 * maxCoordValuation S.projectedUnitValuation a ^ 4) ^ 2 := pow_le_pow_left' h1 2
        _ = S.projectedUnitValuation 2 * (S.projectedUnitValuation 2 * maxCoordValuation S.projectedUnitValuation a ^ 8) := hSqSq2
        _ < S.projectedUnitValuation 2 * maxCoordValuation S.projectedUnitValuation a ^ 8 := mul_lt_of_lt_one_left hMaxEighthPos h2
  obtain ⟨η, hη⟩ : ∃ η : F, η = 4 * (a 0 ^ 7 * S.δ0 (a 0) + a 3 ^ 7 * S.δ0 (a 3) -
      a 1 ^ 7 * S.δ0 (a 1) - a 2 ^ 7 * S.δ0 (a 2)) := ⟨_, rfl⟩
  have hR1 := (translationBound2 K F S.projectedUnitValuation S.δ0 h2 S.generatorPencil2).1 a hs.eq
  rw [← hη, ← he] at hR1
  have hEtaLt : S.projectedUnitValuation η < maxCoordValuation S.projectedUnitValuation a ^ 8 := by
    have hsplit : η = (η + e ^ 2 / 2) - e ^ 2 / 2 := by ring
    rw [hsplit]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt hR1
        (mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ hN)) h2)
    · rw [map_div₀, map_pow, div_lt_iff₀ h2p, mul_comm]; exact hSqLt7
  have hd : a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) = a 1 ^ 7 * D (a 1) + a 2 ^ 7 * D (a 2) := by
    have h := congrArg D hs.eq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h
    have hMulLe33 : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ hMulLe33
    norm_num at h
    linear_combination h
  obtain ⟨hEvalLt, hAlphaPow, hOneL⟩ := alg_eval_val_lt_one D S.δ0 a hs.eq hd
  rw [← hη] at hEvalLt hAlphaPow hOneL
  have hComboBound : ∀ r s, S.projectedUnitValuation (derivativeBracket D a r s) ≤ normalizedBracketSup D S.projectedUnitValuation a * maxCoordValuation S.projectedUnitValuation a ^ 2 := by
    intro r s
    unfold normalizedBracketSup
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hN)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.projectedUnitValuation (derivativeBracket D a q.1 q.2))
      (Finset.mem_univ (r, s))
  have hPairMax : ∀ j, S.projectedUnitValuation (scaledDeletedRowMinor D S.δ0 a j - scaledDeletedRowMinor D S.δ0 a 0) < normalizedBracketSup D S.projectedUnitValuation a * maxCoordValuation S.projectedUnitValuation a ^ 3 := by
    intro j
    have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> simp
    rcases hj with rfl | rfl | rfl | rfl
    · rw [sub_self, map_zero]; exact hE
    · exact val_sub_lt_of_seventh_power_identity S.projectedUnitValuation (a 0) (a 1) _ _ _ _ (-1) _ _ (Or.inr rfl) (hWitness 0) (hWitness 1)
        (hO 1 0) hN hep h2 (hjm 0) hEtaLt (hComboBound 2 3) (by rw [← hEvalLt]; ring)
    · exact val_sub_lt_of_seventh_power_identity S.projectedUnitValuation (a 0) (a 2) _ _ _ _ 1 _ _ (Or.inl rfl) (hWitness 0) (hWitness 2)
        (hO 2 0) hN hep h2 (hjm 0) hEtaLt (hComboBound 1 3) (by rw [← hAlphaPow]; ring)
    · exact val_sub_lt_of_seventh_power_identity S.projectedUnitValuation (a 0) (a 3) _ _ _ _ 1 _ _ (Or.inl rfl) (hWitness 0) (hWitness 3)
        (hO 3 0) hN hep h2 (hjm 0) hEtaLt (hComboBound 1 2) (by rw [← hOneL]; ring)
  have hBound158 : ∀ j, S.projectedUnitValuation (scaledDeletedRowMinor D S.δ0 a j - scaledDeletedRowMinor D S.δ0 a 0) < normalizedBracketSup D S.projectedUnitValuation a * maxCoordValuation S.projectedUnitValuation a ^ 3 ∧
      S.projectedUnitValuation (-scaledDeletedRowMinor D S.δ0 a j - scaledDeletedRowMinor D S.δ0 a 0) < normalizedBracketSup D S.projectedUnitValuation a * maxCoordValuation S.projectedUnitValuation a ^ 3 := by
    intro j
    refine ⟨hPairMax j, ?_⟩
    have e1 : -scaledDeletedRowMinor D S.δ0 a j - scaledDeletedRowMinor D S.δ0 a 0 =
        -(scaledDeletedRowMinor D S.δ0 a j - scaledDeletedRowMinor D S.δ0 a 0) - 2 * scaledDeletedRowMinor D S.δ0 a 0 := by ring
    rw [e1]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
    · rw [Valuation.map_neg]; exact hPairMax j
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hjm 0) zero_le)
        (mul_lt_of_lt_one_left hE h2)
  obtain ⟨j, hj | hj⟩ := deriv_eval_val_le D S.δ0 a (algebraMap K F z) q hq k <;> rw [hj]
  exacts [(hBound158 j).1, (hBound158 j).2]

theorem mul_lt_mul_of_le_of_lt {x y A B : Γ} (hx : x ≤ A) (hy : y < B) (hA : 0 < A) :
    x * y < A * B :=
  lt_of_le_of_lt (mul_le_mul' hx le_rfl) (mul_lt_mul_of_pos_left hy hA)

theorem mul_lt_mul_of_lt_of_le4 {x y A B : Γ} (hx : x < A) (hy : y ≤ B) (hB : 0 < B) :
    x * y < A * B :=
  lt_of_le_of_lt (mul_le_mul' le_rfl hy) (mul_lt_mul_of_pos_right hx hB)

theorem lt_one_of_sq_lt_one2 {γ : Γ} (h : γ ^ 2 < 1) : γ < 1 := by
  by_contra hc
  exact absurd h (not_lt.mpr (one_le_pow₀ (not_lt.mp hc)))

theorem val_lt_of_c_lt {F : Type} [Field F] (w : Valuation F Γ) {c : F}
    (hc : w (c - 1) < 1) : w c ≤ 1 := by
  have h := w.map_add (c - 1) 1
  rw [sub_add_cancel, map_one] at h
  exact le_trans h (max_le hc.le le_rfl)

theorem val_le_of_c_le {F : Type} [Field F] (w : Valuation F Γ) {c d : F}
    (hc : w (c - 1) < 1) (hd : w (d - 1) < 1) : w (c * d - 1) < 1 := by
  have e : c * d - 1 = c * (d - 1) + (c - 1) := by ring
  rw [e]
  refine w.map_add_lt ?_ hc
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_mul' (val_lt_of_c_lt w hc) le_rfl) (by rwa [one_mul])

theorem val_pow_sub_one_lt_one {F : Type} [Field F] (w : Valuation F Γ) {c : F}
    (hc : w (c - 1) < 1) (n : ℕ) : w (c ^ n - 1) < 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; exact val_le_of_c_le w ih hc

theorem val_two_case_bound {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1)
    {c : F} (hc : w (c - 1) < 1) : w (-c - 1) < 1 := by
  have e : -c - 1 = -(c - 1) - 2 := by ring
  rw [e]
  exact w.map_sub_lt (by rwa [Valuation.map_neg]) h2

theorem val_ne_of_c_ne {F : Type} [Field F] (w : Valuation F Γ) {c x : F} {E : Γ}
    (hc : w (c - 1) < 1) (hx : w x ≤ E) (hE : E ≠ 0) : w (c * x - x) < E := by
  have e : c * x - x = (c - 1) * x := by ring
  rw [e, map_mul]
  by_cases h0 : w x = 0
  · rw [h0, mul_zero]; exact zero_lt_iff.mpr hE
  · exact lt_of_lt_of_le (by simpa using mul_lt_mul_of_pos_right hc (zero_lt_iff.mpr h0)) hx

theorem val_sq_le_of {F : Type} [Field F] (w : Valuation F Γ) {x y : F} (hy : y ≠ 0)
    (h : w (x - y) < w y) : w (x / y - 1) < 1 := by
  have e : x / y - 1 = (x - y) / y := by field_simp
  rw [e, map_div₀, div_lt_iff₀ (zero_lt_iff.mpr (by simpa using hy)), one_mul]
  exact h

theorem val_two_sq_bound {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {ζ : F}
    (hz : ζ ^ 8 = -1) (h1 : w ζ = 1) : w (ζ - 1) < 1 := by
  have h3 : w (ζ ^ 4 + 1) < 1 := by
    apply lt_one_of_sq_lt_one2
    have e : (ζ ^ 4 + 1) ^ 2 = 2 * ζ ^ 4 := by linear_combination hz
    rw [← map_pow, e, map_mul, map_pow, h1, one_pow, mul_one]
    exact h2
  have h4 : w (ζ ^ 2 + 1) < 1 := by
    apply lt_one_of_sq_lt_one2
    have e : (ζ ^ 2 + 1) ^ 2 = (ζ ^ 4 + 1) + 2 * ζ ^ 2 := by ring
    rw [← map_pow, e]
    refine w.map_add_lt h3 ?_
    rw [map_mul, map_pow, h1, one_pow, mul_one]
    exact h2
  apply lt_one_of_sq_lt_one2
  have e : (ζ - 1) ^ 2 = (ζ ^ 2 + 1) - 2 * ζ := by ring
  rw [← map_pow, e]
  refine w.map_sub_lt h4 ?_
  rw [map_mul, h1, mul_one]
  exact h2

theorem val_delta_lt_one {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsApproximateDerivation2 2 w δ) (h2 : w 2 < 1) (hTwoSmall2 : (2 : F) ≠ 0) : w (δ (-2) / 2 + 1) < 1 := by
  have hTwoValNeZero2 : w (2 : F) ≠ 0 := by simpa using hTwoSmall2
  have e0 : δ 0 = 0 := by simpa using hap.mul 0 0
  have e1 : w (δ 1) ≤ w 2 := by
    have h := hap.mul 1 1
    simp only [Nat.cast_ofNat, mul_one, one_mul, map_one] at h
    have e : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
    rwa [e, Valuation.map_neg] at h
  have hDeltaNeg : w (δ (-1)) ≤ w 2 := by
    have h := hap.add 1 (-1)
    rw [add_neg_cancel, e0] at h
    simp only [Nat.cast_ofNat, map_one, Valuation.map_neg, max_self, mul_one] at h
    have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
    rw [e]
    exact w.map_sub_le (by rwa [Valuation.map_neg]) e1
  have hDeltaTwo : w (δ 2 - 2) ≤ w 2 * w 2 := by simpa using hap.prime
  have hDeltaNegTwo : w (δ (-2) - (-1) * δ 2 - 2 * δ (-1)) ≤ w 2 * w 2 := by
    have h := hap.mul (-1) 2
    simp only [Nat.cast_ofNat, Valuation.map_neg, map_one, one_mul] at h
    rwa [show (-1 : F) * 2 = -2 by ring] at h
  have hsum : w (δ (-2) + 2) ≤ w 2 * w 2 := by
    have e : δ (-2) + 2 = (δ (-2) - (-1) * δ 2 - 2 * δ (-1)) - (δ 2 - 2) + 2 * δ (-1) := by
      ring
    rw [e]
    refine w.map_add_le (w.map_sub_le hDeltaNegTwo hDeltaTwo) ?_
    rw [map_mul]
    exact mul_le_mul' le_rfl hDeltaNeg
  have e : δ (-2) / 2 + 1 = (δ (-2) + 2) / 2 := by field_simp
  rw [e, map_div₀]
  exact lt_of_le_of_lt ((div_le_iff₀ (zero_lt_iff.mpr hTwoValNeZero2)).mpr hsum) h2

theorem height_coeff_val_bound (translationBound2 : DyadicOcticApproximationBounds) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : IsApproximateDerivation2 2 w δ) (hTwoSmall2 : (2 : F) ≠ 0) (ζ : F) (hz : ζ ^ 8 = -1) (h1 : w ζ = 1)
    (hU : w (ζ - 1) < 1) : w (4 * δ ζ - 1) < 1 := by
  have hR := (translationBound2 K F w δ h2 hap).2 ζ hU
  rw [hz, show (-1 : F) - 1 = -2 by norm_num] at hR
  have hValRSq : w (ζ ^ 2 - 1) ≤ 1 := (val_pow_sub_one_lt_one w hU 2).le
  have hMaxLe : max (w (2 * (ζ ^ 2 - 1))) (max (w 4) (w (-2))) ≤ w 2 := by
    refine max_le ?_ (max_le ?_ ?_)
    · rw [map_mul]; exact (mul_le_mul' le_rfl hValRSq).trans_eq (mul_one _)
    · rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
      exact (mul_le_mul' le_rfl h2.le).trans_eq (mul_one _)
    · rw [Valuation.map_neg]
  have hA := val_delta_lt_one w δ hap h2 hTwoSmall2
  have h3 : w (4 * ζ ^ 7 * δ ζ + ζ ^ 4) < 1 := by
    have e : 4 * ζ ^ 7 * δ ζ + ζ ^ 4 =
        (δ (-2) / 2 + 1) - (δ (-2) / 2 - 4 * ζ ^ 7 * δ ζ - (ζ ^ 4 - 1)) := by ring
    rw [e]
    exact w.map_sub_lt hA (lt_of_le_of_lt (le_trans hR hMaxLe) h2)
  have e : 4 * δ ζ - 1 = -ζ * (4 * ζ ^ 7 * δ ζ + ζ ^ 4) + (ζ ^ 5 - 1) := by
    linear_combination (4 * δ ζ) * hz
  rw [e]
  refine w.map_add_lt ?_ (val_pow_sub_one_lt_one w hU 5)
  rw [map_mul, Valuation.map_neg, h1, one_mul]
  exact h3

theorem val_error_term_lt {F : Type} [Field F] (w : Valuation F Γ) {E : Γ} (hE : E ≠ 0)
    (M m m0 c1 c2 midTerm T R : F) (he : M = c1 * m + c2 * midTerm + R) (hc1 : w (c1 - 1) < 1)
    (hSelectEq2 : w (c2 - 1) < 1) (hm : w m ≤ E) (hmm : w (m - m0) < E) (hD : w midTerm ≤ E)
    (hTermLt3 : w (midTerm - T) < E) (hR : w R < E) : w (M - (m0 + T)) < E := by
  have e : M - (m0 + T) = (c1 * m - m) + (m - m0) + (c2 * midTerm - midTerm) + (midTerm - T) + R := by
    rw [he]; ring
  rw [e]
  refine w.map_add_lt (w.map_add_lt (w.map_add_lt (w.map_add_lt ?_ hmm) ?_) hTermLt3) hR
  · exact val_ne_of_c_ne w hc1 hm hE
  · exact val_ne_of_c_ne w hSelectEq2 hD hE

theorem scaled_deleted_row_minor_swap_pairs {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) (k : Fin 4) :
    scaledDeletedRowMinor D δ (swapPairs3 b) k = scaledDeletedRowMinor D δ b (k + 2) := by
  simp only [scaledDeletedRowMinor]
  congr 1
  fin_cases k <;> simp [deletedRowDerivativeMinor, swapPairs3, Matrix.det_fin_three, Fin.succAbove] <;> ring

theorem scaled_deleted_row_minor_reorder_zero {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hD : D ζ = 0) :
    scaledDeletedRowMinor D δ (reorderCoordinates ζ 2 a) 0 = -ζ ^ 2 * scaledDeletedRowMinor D δ a 0 + (-4 * ζ * δ ζ) * (a 2 * derivativeBracket D a 1 3) +
      4 * ζ * ((δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ) * derivativeBracket D a 3 2 +
        (δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ) * derivativeBracket D a 2 1) := by
  simp [scaledDeletedRowMinor, deletedRowDerivativeMinor, reorderCoordinates, derivativeBracket, Matrix.det_fin_three, Fin.succAbove, Derivation.leibniz, hD]
  ring

theorem root_approx_unique {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hD : D ζ = 0) :
    scaledDeletedRowMinor D δ (reorderCoordinates ζ 2 a) 1 = -ζ * scaledDeletedRowMinor D δ a 3 + (4 * δ ζ) * (a 1 * derivativeBracket D a 0 2) +
      4 * ((δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ) * derivativeBracket D a 0 2) := by
  simp [scaledDeletedRowMinor, deletedRowDerivativeMinor, reorderCoordinates, derivativeBracket, Matrix.det_fin_three, Fin.succAbove, Derivation.leibniz, hD]
  ring

theorem scaled_deleted_row_minor_reorder_two {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hD : D ζ = 0) :
    scaledDeletedRowMinor D δ (reorderCoordinates ζ 2 a) 2 = -ζ ^ 2 * scaledDeletedRowMinor D δ a 2 + (4 * ζ * δ ζ) * (a 0 * derivativeBracket D a 1 3) +
      4 * ζ * ((δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ) * derivativeBracket D a 0 3 +
        (δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ) * derivativeBracket D a 1 0) := by
  simp [scaledDeletedRowMinor, deletedRowDerivativeMinor, reorderCoordinates, derivativeBracket, Matrix.det_fin_three, Fin.succAbove, Derivation.leibniz, hD]
  ring

theorem scaled_deleted_row_minor_reorder_three {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hD : D ζ = 0) :
    scaledDeletedRowMinor D δ (reorderCoordinates ζ 2 a) 3 = -ζ * scaledDeletedRowMinor D δ a 1 + (-4 * δ ζ) * (a 3 * derivativeBracket D a 0 2) +
      4 * ((δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ) * derivativeBracket D a 2 0) := by
  simp [scaledDeletedRowMinor, deletedRowDerivativeMinor, reorderCoordinates, derivativeBracket, Matrix.det_fin_three, Fin.succAbove, Derivation.leibniz, hD]
  ring

theorem step_newton_bound (translationBound2 : DyadicOcticApproximationBounds) (choiceAxiom : Choice) (nondegeneracy4 : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X) (ho : IsSelectionBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) (hB : X ^ 2 = normalizedBracketSup D S.projectedUnitValuation a ^ 4)
    (hO : ∀ i j, S.projectedUnitValuation (a i - a j) < maxCoordValuation S.projectedUnitValuation a) (hC : ∀ d q, ¬ firstPairMaxRatio (S.w d) (selectedColumn a (algebraMap K F z) q) < 1)
    (hM : ∀ q : Fin 3 × Bool, q.1 ≠ 2 → ∀ k,
      S.projectedUnitValuation (scaledDeletedRowMinor D S.δ0 (selectedColumn a (algebraMap K F z) q) k - scaledDeletedRowMinor D S.δ0 a 0) < normalizedBracketSup D S.projectedUnitValuation a * maxCoordValuation S.projectedUnitValuation a ^ 3) :
    ∀ s k, S.projectedUnitValuation (scaledDeletedRowMinor D S.δ0 (selectedColumn a (algebraMap K F z) (2, s)) k - (scaledDeletedRowMinor D S.δ0 a 0 + a 0 ^ 3 * (derivativeBracket D a 1 3 / (a 1 * a 3)))) <
      normalizedBracketSup D S.projectedUnitValuation a * maxCoordValuation S.projectedUnitValuation a ^ 3 := by
  have hζ1 : S.projectedUnitValuation (algebraMap K F z) = 1 := val_algebra_map_eq_one_of_pow_eight_eq_neg_one _ z hz
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hDz : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have h2 : S.projectedUnitValuation (2 : F) < 1 := by simpa using S.small
  have hTwoSmall2 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (map_ne_zero _).mpr (by norm_num)
  have h80 : (8 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 8]
    exact (map_ne_zero _).mpr (by norm_num)
  have ha0 := hs.ne 0
  have hNeOne6 := hs.ne 1
  have haTwoNe := hs.ne 2
  have hNeThree := hs.ne 3
  have hEqualVal : ∀ i, S.projectedUnitValuation (a i) = maxCoordValuation S.projectedUnitValuation a := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.projectedUnitValuation (a i))
    have hk' : maxCoordValuation S.projectedUnitValuation a = S.projectedUnitValuation (a k) := hk
    intro i
    rw [hk']
    apply Valuation.map_eq_of_sub_lt
    rw [← hk']; exact hO i k
  have hN : maxCoordValuation S.projectedUnitValuation a ≠ 0 := by rw [← hEqualVal 0]; simpa using ha0
  have hMaxPowPos3 : 0 < maxCoordValuation S.projectedUnitValuation a := zero_lt_iff.mpr hN
  have hComboBound : ∀ i j, S.projectedUnitValuation (derivativeBracket D a i j) ≤ normalizedBracketSup D S.projectedUnitValuation a * maxCoordValuation S.projectedUnitValuation a ^ 2 := by
    intro i j
    rw [normalizedBracketSup, div_mul_cancel₀ _ (pow_ne_zero 2 hN)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.projectedUnitValuation (derivativeBracket D a q.1 q.2))
      (Finset.mem_univ (i, j))
  have hep : normalizedBracketSup D S.projectedUnitValuation a ≠ 0 := by
    intro h0
    have h := hComboBound 0 1
    rw [h0, zero_mul] at h
    exact hs.exists_nondegenerate_index 0 1 (by decide) (by simpa using le_antisymm h zero_le)
  set E := normalizedBracketSup D S.projectedUnitValuation a * maxCoordValuation S.projectedUnitValuation a ^ 3 with hSupEq11
  have hE : E ≠ 0 := mul_ne_zero hep (pow_ne_zero 3 hN)
  have hEPos14 : 0 < E := zero_lt_iff.mpr hE
  have hjm : normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a ≤ normalizedBracketSup D S.projectedUnitValuation a := by
    have h := ht.2.1
    unfold selectedPrimaryBoundSquared at h
    rw [dif_neg ho.1, dif_neg (fun ⟨q, hq⟩ => hA q hq), hB] at h
    have h' := le_trans (pow_le_pow_left' (le_max_right (normalizedBracketSup D S.projectedUnitValuation a) (normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a)) 4) h.le
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp h'
  have hmi : ∀ k, S.projectedUnitValuation (scaledDeletedRowMinor D S.δ0 a k) ≤ E := by
    intro k
    have h1 : normalizedCubicMinor D S.projectedUnitValuation S.δ0 a k ≤ normalizedBracketSup D S.projectedUnitValuation a :=
      le_trans (Finset.le_sup (f := normalizedCubicMinor D S.projectedUnitValuation S.δ0 a) (Finset.mem_univ k)) hjm
    rw [normalizedCubicMinor, div_le_iff₀ (pow_pos hMaxPowPos3 3)] at h1
    exact h1
  have hCoordDiffLt : ∀ k, S.projectedUnitValuation (scaledDeletedRowMinor D S.δ0 a k - scaledDeletedRowMinor D S.δ0 a 0) < E := by
    intro k
    simpa [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates] using hM (0, false) (by decide) k
  have hZNearOne : S.projectedUnitValuation (algebraMap K F z - 1) < 1 := val_two_sq_bound S.projectedUnitValuation h2 hz' hζ1
  have hFourDeltaNearOne : S.projectedUnitValuation (4 * S.δ0 (algebraMap K F z) - 1) < 1 :=
    height_coeff_val_bound translationBound2 (K := K) S.projectedUnitValuation S.δ0 h2 S.generatorPencil2 hTwoSmall2 _ hz' hζ1 hZNearOne
  have hr : ∀ i, S.projectedUnitValuation (a i / a 0 - 1) < 1 := fun i =>
    val_sq_le_of S.projectedUnitValuation ha0 (by rw [hEqualVal 0]; exact hO i 0)
  have hNN : ∀ x : Γ, x ≤ normalizedBracketSup D S.projectedUnitValuation a * maxCoordValuation S.projectedUnitValuation a ^ 2 → maxCoordValuation S.projectedUnitValuation a * x ≤ E := by
    intro x hx
    calc maxCoordValuation S.projectedUnitValuation a * x ≤ maxCoordValuation S.projectedUnitValuation a * (normalizedBracketSup D S.projectedUnitValuation a * maxCoordValuation S.projectedUnitValuation a ^ 2) := mul_le_mul' le_rfl hx
      _ = E := by rw [hSupEq11, mul_left_comm, ← pow_succ']
  have hProdLe37 : ∀ i j l, S.projectedUnitValuation (a i * derivativeBracket D a j l) ≤ E := by
    intro i j l
    rw [map_mul, hEqualVal]
    exact hNN _ (hComboBound j l)
  set T := a 0 ^ 3 * (derivativeBracket D a 1 3 / (a 1 * a 3)) with hT
  have hTLe2 : S.projectedUnitValuation T ≤ E := by
    rw [hT, map_mul, map_pow, map_div₀, map_mul]
    simp only [hEqualVal]
    have h1 : S.projectedUnitValuation (derivativeBracket D a 1 3) / (maxCoordValuation S.projectedUnitValuation a * maxCoordValuation S.projectedUnitValuation a) ≤ normalizedBracketSup D S.projectedUnitValuation a := by
      rw [div_le_iff₀ (zero_lt_iff.mpr (mul_ne_zero hN hN)), ← sq]
      exact hComboBound 1 3
    rw [hSupEq11, mul_comm (normalizedBracketSup D S.projectedUnitValuation a)]
    exact mul_le_mul' le_rfl h1
  have hDiffLt2 : ∀ i, S.projectedUnitValuation (a i * derivativeBracket D a 1 3 - T) < E := by
    intro i
    have e : a i * derivativeBracket D a 1 3 = (a i / a 0 * (a 1 / a 0 * (a 3 / a 0))) * T := by
      rw [hT]; field_simp
    rw [e]
    exact val_ne_of_c_ne S.projectedUnitValuation
      (val_le_of_c_le S.projectedUnitValuation (hr i) (val_le_of_c_le S.projectedUnitValuation (hr 1) (hr 3)))
      hTLe2 hE
  have hSd : a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) - a 1 ^ 7 * D (a 1) - a 2 ^ 7 * D (a 2) = 0 := by
    have h := congrArg D hs.eq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h
    have h' : (8 : F) * (a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) - a 1 ^ 7 * D (a 1) -
        a 2 ^ 7 * D (a 2)) = 0 := by
      norm_num at h
      linear_combination h
    rcases mul_eq_zero.mp h' with h'' | h''
    · exact absurd h'' h80
    · exact h''
  have hW : a 0 ^ 7 * a 1 * a 3 * derivativeBracket D a 0 2 - a 0 ^ 8 * a 2 * derivativeBracket D a 1 3 =
      (a 1 ^ 8 - a 0 ^ 8) * (a 2 * derivativeBracket D a 1 3) - (a 0 ^ 8 - a 2 ^ 8) * (a 1 * derivativeBracket D a 2 3) := by
    simp only [derivativeBracket]
    linear_combination (-(a 1 * a 2 * a 3)) * hSd + (a 1 * a 2 * D (a 3)) * hs.eq
  have hMulLe33 : ∀ i, S.projectedUnitValuation (a i ^ 8 - a 0 ^ 8) < maxCoordValuation S.projectedUnitValuation a ^ 8 := by
    intro i
    have e : a i ^ 8 = (a i / a 0) ^ 8 * a 0 ^ 8 := by field_simp
    rw [e]
    exact val_ne_of_c_ne S.projectedUnitValuation (val_pow_sub_one_lt_one S.projectedUnitValuation (hr i) 8)
      (le_of_eq (by rw [map_pow, hEqualVal])) (pow_ne_zero 8 hN)
  have hCrossLt : S.projectedUnitValuation (a 0 ^ 7 * a 1 * a 3 * derivativeBracket D a 0 2 - a 0 ^ 8 * a 2 * derivativeBracket D a 1 3) <
      maxCoordValuation S.projectedUnitValuation a ^ 8 * E := by
    rw [hW]
    refine S.projectedUnitValuation.map_sub_lt ?_ ?_
    · rw [map_mul]; exact mul_lt_mul_of_lt_of_le4 (hMulLe33 1) (hProdLe37 2 1 3) hEPos14
    · rw [map_mul, Valuation.map_sub_swap]
      exact mul_lt_mul_of_lt_of_le4 (hMulLe33 2) (hProdLe37 1 2 3) hEPos14
  have hMinorApprox : ∀ i, S.projectedUnitValuation (a i * derivativeBracket D a 0 2 - T) < E := by
    intro i
    have e : a i * derivativeBracket D a 0 2 - T =
        a i * (a 0 ^ 7 * a 1 * a 3 * derivativeBracket D a 0 2 - a 0 ^ 8 * a 2 * derivativeBracket D a 1 3) /
          (a 0 ^ 7 * a 1 * a 3) + ((a i / a 0 * (a 2 / a 0)) * T - T) := by
      rw [hT]; field_simp; ring
    rw [e]
    refine S.projectedUnitValuation.map_add_lt ?_ (val_ne_of_c_ne S.projectedUnitValuation
      (val_le_of_c_le S.projectedUnitValuation (hr i) (hr 2)) hTLe2 hE)
    rw [map_div₀, map_mul, map_mul, map_mul, map_pow]
    simp only [hEqualVal]
    rw [div_lt_iff₀ (zero_lt_iff.mpr (by simp [hN]))]
    calc maxCoordValuation S.projectedUnitValuation a * S.projectedUnitValuation (a 0 ^ 7 * a 1 * a 3 * derivativeBracket D a 0 2 - a 0 ^ 8 * a 2 * derivativeBracket D a 1 3)
        < maxCoordValuation S.projectedUnitValuation a * (maxCoordValuation S.projectedUnitValuation a ^ 8 * E) := mul_lt_mul_of_pos_left hCrossLt hMaxPowPos3
      _ = E * (maxCoordValuation S.projectedUnitValuation a ^ 7 * maxCoordValuation S.projectedUnitValuation a * maxCoordValuation S.projectedUnitValuation a) := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hDeltaLinear : ∀ i j l, S.projectedUnitValuation ((S.δ0 (algebraMap K F z * a i) - algebraMap K F z * S.δ0 (a i) -
      a i * S.δ0 (algebraMap K F z)) * derivativeBracket D a j l) ≤ S.projectedUnitValuation 2 * E := by
    intro i j l
    have h := S.generatorPencil2.mul (algebraMap K F z) (a i)
    simp only [Nat.cast_ofNat] at h
    rw [hζ1, one_mul, hEqualVal] at h
    rw [map_mul, hSupEq11]
    calc _ ≤ S.projectedUnitValuation 2 * maxCoordValuation S.projectedUnitValuation a * (normalizedBracketSup D S.projectedUnitValuation a * maxCoordValuation S.projectedUnitValuation a ^ 2) := mul_le_mul' h (hComboBound j l)
      _ = S.projectedUnitValuation 2 * (normalizedBracketSup D S.projectedUnitValuation a * maxCoordValuation S.projectedUnitValuation a ^ 3) := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hFourLeOne : S.projectedUnitValuation (4 : F) ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mul_le_one' h2.le h2.le
  have hFourLt3 : ∀ x : F, S.projectedUnitValuation x ≤ S.projectedUnitValuation 2 * E →
      S.projectedUnitValuation (4 * x) < E ∧ S.projectedUnitValuation (4 * algebraMap K F z * x) < E := by
    intro x hx
    have hx' : S.projectedUnitValuation x < E :=
      lt_of_le_of_lt hx (by simpa using mul_lt_mul_of_pos_right h2 hEPos14)
    constructor
    · rw [map_mul]; exact lt_of_le_of_lt ((mul_le_mul' hFourLeOne le_rfl).trans_eq (one_mul _)) hx'
    · rw [map_mul, map_mul, hζ1, mul_one]
      exact lt_of_le_of_lt ((mul_le_mul' hFourLeOne le_rfl).trans_eq (one_mul _)) hx'
  have hc1 : S.projectedUnitValuation (-algebraMap K F z - 1) < 1 := val_two_case_bound S.projectedUnitValuation h2 hZNearOne
  have hSelectEq2 : S.projectedUnitValuation (-algebraMap K F z ^ 2 - 1) < 1 :=
    val_two_case_bound S.projectedUnitValuation h2 (val_pow_sub_one_lt_one S.projectedUnitValuation hZNearOne 2)
  have hDiffEq17 : ∀ k, S.projectedUnitValuation (scaledDeletedRowMinor D S.δ0 (reorderCoordinates (algebraMap K F z) 2 a) k -
      (scaledDeletedRowMinor D S.δ0 a 0 + T)) < E := by
    intro k
    fin_cases k
    · refine val_error_term_lt S.projectedUnitValuation hE _ _ _ _ _ _ _ _
        (scaled_deleted_row_minor_reorder_zero D S.δ0 a _ hDz) hSelectEq2 ?_ (hmi 0) (hCoordDiffLt 0) (hProdLe37 2 1 3)
        (hDiffLt2 2) (hFourLt3 _ (S.projectedUnitValuation.map_add_le (hDeltaLinear 1 3 2) (hDeltaLinear 3 2 1))).2
      rw [show -4 * algebraMap K F z * S.δ0 (algebraMap K F z) =
        -(algebraMap K F z * (4 * S.δ0 (algebraMap K F z))) by ring]
      exact val_two_case_bound S.projectedUnitValuation h2 (val_le_of_c_le S.projectedUnitValuation hZNearOne hFourDeltaNearOne)
    · exact val_error_term_lt S.projectedUnitValuation hE _ _ _ _ _ _ _ _
        (root_approx_unique D S.δ0 a _ hDz) hc1 hFourDeltaNearOne (hmi 3) (hCoordDiffLt 3) (hProdLe37 1 0 2)
        (hMinorApprox 1) (hFourLt3 _ (hDeltaLinear 1 0 2)).1
    · refine val_error_term_lt S.projectedUnitValuation hE _ _ _ _ _ _ _ _
        (scaled_deleted_row_minor_reorder_two D S.δ0 a _ hDz) hSelectEq2 ?_ (hmi 2) (hCoordDiffLt 2) (hProdLe37 0 1 3)
        (hDiffLt2 0) (hFourLt3 _ (S.projectedUnitValuation.map_add_le (hDeltaLinear 1 0 3) (hDeltaLinear 3 1 0))).2
      rw [show 4 * algebraMap K F z * S.δ0 (algebraMap K F z) =
        algebraMap K F z * (4 * S.δ0 (algebraMap K F z)) by ring]
      exact val_le_of_c_le S.projectedUnitValuation hZNearOne hFourDeltaNearOne
    · refine val_error_term_lt S.projectedUnitValuation hE _ _ _ _ _ _ _ _
        (scaled_deleted_row_minor_reorder_three D S.δ0 a _ hDz) hc1 ?_ (hmi 1) (hCoordDiffLt 1) (hProdLe37 3 0 2)
        (hMinorApprox 3) (hFourLt3 _ (hDeltaLinear 3 2 0)).1
      rw [show -4 * S.δ0 (algebraMap K F z) = -(4 * S.δ0 (algebraMap K F z)) by ring]
      exact val_two_case_bound S.projectedUnitValuation h2 hFourDeltaNearOne
  intro s k
  cases s
  · have hc : selectedColumn a (algebraMap K F z) (2, false) = reorderCoordinates (algebraMap K F z) 2 a := by
      simp [selectedColumn, homogeneous_vanish_of_generic]
    rw [hc]
    exact hDiffEq17 k
  · have hc : selectedColumn a (algebraMap K F z) (2, true) = swapPairs3 (reorderCoordinates (algebraMap K F z) 2 a) := by
      simp [selectedColumn, homogeneous_vanish_of_generic]
    rw [hc, scaled_deleted_row_minor_swap_pairs]
    exact hDiffEq17 (k + 2)

theorem mul_lt_of_le_of_lt_one {x Y e : Γ} (hx : x ≤ Y) (he : e < 1) (hY : Y ≠ 0) :
    x * e < Y := by
  by_cases h0 : x = 0
  · rw [h0, zero_mul]; exact zero_lt_iff.mpr hY
  calc x * e < x * 1 := mul_lt_mul_of_pos_left he (zero_lt_iff.mpr h0)
    _ = x := mul_one x
    _ ≤ Y := hx

theorem val_bound_by_B {F : Type} [Field F] (w : Valuation F Γ) (B : F)
    (hB1 : w B = 1) (h : w (B - 1) < 1) (n : ℕ) : w (B ^ n - 1) < 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show B ^ (n + 1) - 1 = B * (B ^ n - 1) + (B - 1) by ring]
    apply Valuation.map_add_lt _ _ h
    rw [map_mul, hB1, one_mul]
    exact ih

theorem mul_lt_one_of_lt_of_le3 {x y : Γ} (hx : x < 1) (hy : y ≤ 1) : x * y < 1 :=
  lt_of_le_of_lt (mul_le_mul' le_rfl hy) (by rwa [mul_one])

theorem alg_lift_val_eq {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) :
    scaledDeletedRowMinor D δ b 0 = 4 * (b 1 * (D (b 2) * δ (b 3) - δ (b 2) * D (b 3)) -
      D (b 1) * (b 2 * δ (b 3) - δ (b 2) * b 3) + δ (b 1) * (b 2 * D (b 3) - D (b 2) * b 3)) := by
  simp [scaledDeletedRowMinor, deletedRowDerivativeMinor, Matrix.det_fin_three, Fin.succAbove]
  left
  ring


theorem height_root_val_lt (translationBound2 : DyadicOcticApproximationBounds) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : IsApproximateDerivation2 2 w δ) (b : Fin 4 → F) (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (hNonzero : ∀ i, b i ≠ 0) (hbe : b 0 ^ 8 ≠ b 1 ^ 8) (hWitness : ∀ i, w (b i) = maxCoordValuation w b)
    (hB : w (b 2 / b 3 - 1) < 1) (hep : normalizedBracketSup D w b ≠ 0) :
    w (weightedSymbol D δ b + derivativeBracket D b 1 3 / (b 1 * b 3) * (scaledDeletedRowMinor D δ b 0 / (b 1 * b 2 * b 3)) *
      (b 2 ^ 8 / (b 1 ^ 4 * b 3 ^ 4))) < normalizedBracketSup D w b ^ 2 := by
  have h1 := hNonzero 1
  have h2' := hNonzero 2
  have h3 := hNonzero 3
  have hTwoNeZero6 : (2 : F) ≠ 0 := fun h =>
    two_ne_zero (α := K) ((algebraMap K F).injective (by rw [map_ofNat, map_zero]; exact h))
  have hUnitBDef : octicDifference b = b 2 ^ 8 - b 3 ^ 8 := by unfold octicDifference; linear_combination heq
  have hg : octicDifference b / b 3 ^ 8 = (b 2 / b 3) ^ 8 - 1 := by
    rw [div_pow, div_sub_one (pow_ne_zero _ h3), hUnitBDef]
  have hgne : b 2 ^ 8 - b 3 ^ 8 ≠ 0 := by
    rw [← hUnitBDef]; unfold octicDifference; exact sub_ne_zero.mpr hbe
  have hRatioPowSubNe : (b 2 / b 3) ^ 8 - 1 ≠ 0 := by
    rw [← hg, hUnitBDef]; exact div_ne_zero hgne (pow_ne_zero _ h3)
  have key : weightedSymbol D δ b + derivativeBracket D b 1 3 / (b 1 * b 3) * (scaledDeletedRowMinor D δ b 0 / (b 1 * b 2 * b 3)) *
      (b 2 ^ 8 / (b 1 ^ 4 * b 3 ^ 4)) =
      (derivativeBracket D b 1 3 / (b 1 * b 3)) ^ 2 / (b 1 / b 3) ^ 4 *
               (δ ((b 2 / b 3) ^ 8 - 1) / 2 - 4 * (b 2 / b 3) ^ 7 * δ (b 2 / b 3) -
                 ((b 2 / b 3) ^ 4 - 1)) +
        (derivativeBracket D b 1 3 / (b 1 * b 3)) ^ 2 / (b 1 / b 3) ^ 4 * ((b 2 / b 3) ^ 4 - 1) +
        (derivativeBracket D b 1 3 / (b 1 * b 3)) ^ 2 / (b 1 / b 3) ^ 4 *
          (-(4 * (b 2 / b 3) ^ 8 *
            ((δ (b 2) - b 2 / b 3 * δ (b 3) - b 3 * δ (b 2 / b 3)) / b 2))) +
        derivativeBracket D b 1 3 / (b 1 * b 3) * (derivativeBracket D b 2 3 / (b 2 * b 3)) * (b 2 / b 3) ^ 8 /
            (b 1 / b 3) ^ 4 *
          (4 * ((δ (b 1) - b 1 / b 3 * δ (b 3) - b 3 * δ (b 1 / b 3)) / b 1)) := by
    rw [alg_lift_val_eq]
    unfold weightedSymbol symbol lam
    rw [hg, hUnitBDef]
    simp only [derivativeBracket, map_sub, Derivation.map_one_eq_zero, Derivation.leibniz_pow,
      Derivation.leibniz_div, smul_eq_mul, nsmul_eq_mul, sub_zero,
      show (8 : ℕ) - 1 = 7 from rfl, Nat.cast_ofNat]
    generalize δ ((b 2 / b 3) ^ 8 - 1) = dg
    generalize δ (b 2 / b 3) = hMAux
    generalize δ (b 1 / b 3) = quotDeriv
    field_simp
    ring
  rw [key]
  have hNeZero99 : maxCoordValuation w b ≠ 0 := by rw [← hWitness 0]; simpa using hNonzero 0
  have hh : w (b 1 / b 3) = 1 := by rw [map_div₀, hWitness, hWitness, div_self hNeZero99]
  have hRatioValOne3 : w (b 2 / b 3) = 1 := by rw [map_div₀, hWitness, hWitness, div_self hNeZero99]
  have hComboBound : ∀ i j : Fin 4, w (derivativeBracket D b i j / (b i * b j)) ≤ normalizedBracketSup D w b := by
    intro i j
    rw [map_div₀, map_mul, hWitness, hWitness, ← pow_two, normalizedBracketSup, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul' (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D b q.1 q.2))
      (Finset.mem_univ (i, j))) le_rfl
  have hA := hComboBound 1 3
  have hC := hComboBound 2 3
  have hTwoLt : w (2 : F) < 1 := h2
  have twoVal : w (4 : F) < 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mul_lt_one_of_lt_of_le3 hTwoLt (le_of_lt hTwoLt)
  have hmul : ∀ g h : F, w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h) := by
    intro g h
    have := hap.mul g h
    simpa using this
  have he : ∀ i : Fin 4, w ((δ (b i) - b i / b 3 * δ (b 3) - b 3 * δ (b i / b 3)) / b i) ≤ w 2 := by
    intro i
    have hm := hmul (b i / b 3) (b 3)
    rw [div_mul_cancel₀ _ h3, map_div₀, hWitness i, hWitness 3, div_self hNeZero99, one_mul] at hm
    rw [map_div₀, hWitness i, div_eq_mul_inv]
    calc w (δ (b i) - b i / b 3 * δ (b 3) - b 3 * δ (b i / b 3)) * (maxCoordValuation w b)⁻¹
        ≤ w 2 * maxCoordValuation w b * (maxCoordValuation w b)⁻¹ := mul_le_mul' hm le_rfl
      _ = w 2 := mul_inv_cancel_right₀ hNeZero99 _
  have hSqNe : normalizedBracketSup D w b ^ 2 ≠ 0 := pow_ne_zero 2 hep
  have hP1 : w ((derivativeBracket D b 1 3 / (b 1 * b 3)) ^ 2 / (b 1 / b 3) ^ 4) ≤ normalizedBracketSup D w b ^ 2 := by
    rw [map_div₀, map_pow, map_pow, hh, one_pow, div_one]
    exact pow_le_pow_left' hA 2
  have hP2 : w (derivativeBracket D b 1 3 / (b 1 * b 3) * (derivativeBracket D b 2 3 / (b 2 * b 3)) * (b 2 / b 3) ^ 8 /
      (b 1 / b 3) ^ 4) ≤ normalizedBracketSup D w b ^ 2 := by
    rw [map_div₀, map_mul, map_mul, map_pow, map_pow, hh, hRatioValOne3, one_pow, one_pow, div_one,
      mul_one, pow_two]
    exact mul_le_mul' hA hC
  have hR := (translationBound2 K F w δ h2 hap).2 (b 2 / b 3) hB
  have hR1 : w (δ ((b 2 / b 3) ^ 8 - 1) / 2 - 4 * (b 2 / b 3) ^ 7 * δ (b 2 / b 3) -
      ((b 2 / b 3) ^ 4 - 1)) < 1 := by
    refine lt_of_le_of_lt hR (max_lt ?_ (max_lt twoVal ?_))
    · rw [map_mul]
      refine mul_lt_one_of_lt_of_le3 hTwoLt (le_trans (Valuation.map_sub _ _ _) ?_)
      rw [map_pow, hRatioValOne3, one_pow, map_one, max_self]
    · exact val_bound_by_B w _ hRatioValOne3 hB 8
  have hTermLe21 : w (-(4 * (b 2 / b 3) ^ 8 *
      ((δ (b 2) - b 2 / b 3 * δ (b 3) - b 3 * δ (b 2 / b 3)) / b 2))) < 1 := by
    rw [Valuation.map_neg, map_mul, map_mul, map_pow, hRatioValOne3, one_pow, mul_one]
    exact mul_lt_one_of_lt_of_le3 twoVal (le_trans (he 2) (le_of_lt hTwoLt))
  have hSumLe62 : w (4 * ((δ (b 1) - b 1 / b 3 * δ (b 3) - b 3 * δ (b 1 / b 3)) / b 1)) < 1 := by
    rw [map_mul]
    exact mul_lt_one_of_lt_of_le3 twoVal (le_trans (he 1) (le_of_lt hTwoLt))
  refine Valuation.map_add_lt _ (Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ ?_) ?_) ?_
  · rw [map_mul]; exact mul_lt_of_le_of_lt_one hP1 hR1 hSqNe
  · rw [map_mul]
    exact mul_lt_of_le_of_lt_one hP1 (val_bound_by_B w _ hRatioValOne3 hB 4) hSqNe
  · rw [map_mul]; exact mul_lt_of_le_of_lt_one hP1 hTermLe21 hSqNe
  · rw [map_mul]; exact mul_lt_of_le_of_lt_one hP2 hSumLe62 hSqNe

theorem alg_root_dist_lt {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (b : Fin 4 → F) (hn : maxCoordValuation v b ≠ 0)
    (i j : Fin 4) : v (derivativeBracket D b i j) ≤ normalizedBracketSup D v b * maxCoordValuation v b ^ 2 := by
  rw [normalizedBracketSup, div_mul_cancel₀ _ (pow_ne_zero 2 hn)]
  exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (derivativeBracket D b q.1 q.2)) (Finset.mem_univ (i, j))

theorem deleted_row_minor_sub_eq {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ δ' : F → F) (φ : F) (b : Fin 4 → F) (k : Fin 4) :
    deletedRowDerivativeMinor D b (δ ∘ b) k - deletedRowDerivativeMinor D b (δ' ∘ b) k =
      (δ (b (k.succAbove 0)) - δ' (b (k.succAbove 0)) - φ * D (b (k.succAbove 0))) *
          derivativeBracket D b (k.succAbove 1) (k.succAbove 2) -
        (δ (b (k.succAbove 1)) - δ' (b (k.succAbove 1)) - φ * D (b (k.succAbove 1))) *
          derivativeBracket D b (k.succAbove 0) (k.succAbove 2) +
        (δ (b (k.succAbove 2)) - δ' (b (k.succAbove 2)) - φ * D (b (k.succAbove 2))) *
          derivativeBracket D b (k.succAbove 0) (k.succAbove 1) := by
  simp [deletedRowDerivativeMinor, Matrix.det_fin_three, derivativeBracket]
  ring

theorem scaled_identity_expand {F : Type} [Field F] (B l denomBase numScale x1 secondCoord3 firstY y2 φ lowerLeft2 bottomRight2 : F)
    (hB : B ≠ 0) (h1 : denomBase ≠ 0) (h3 : numScale ≠ 0) (h2 : (2 : F) ≠ 0) :
    B * l * ((x1 * bottomRight2 - firstY * lowerLeft2) / (B / numScale ^ 8 * (denomBase / numScale))) / (2 * denomBase ^ 4 * numScale ^ 4) -
      B * l * ((secondCoord3 * bottomRight2 - y2 * lowerLeft2) / (B / numScale ^ 8 * (denomBase / numScale))) / (2 * denomBase ^ 4 * numScale ^ 4) =
      l * ((x1 - secondCoord3 - φ * lowerLeft2) * bottomRight2 - (firstY - y2 - φ * bottomRight2) * lowerLeft2) * numScale ^ 5 / (2 * denomBase ^ 5) := by
  field_simp
  ring

theorem derivation_div_eq_bracket_div_sq {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (h3 : b 3 ≠ 0) :
    D (b 1 / b 3) = derivativeBracket D b 3 1 / b 3 ^ 2 := by
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul, derivativeBracket]
  field_simp

theorem derivation_octic_difference_div_eq {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (h3 : b 3 ≠ 0) :
    D (octicDifference b / b 3 ^ 8) = 8 * (b 0 ^ 7 * derivativeBracket D b 3 0 - b 1 ^ 7 * derivativeBracket D b 3 1) / b 3 ^ 9 := by
  rw [Derivation.leibniz_div]
  simp [octicDifference, Derivation.leibniz_pow, derivativeBracket]
  field_simp
  ring

theorem val_two_by_two_det_lt {F : Type} [Field F] (v : Valuation F Γ) (topLeft2 topRight2 lowerLeft2 bottomRight2 : F)
    (t e ratioFactor boundFactor2 : Γ) (ht : 0 < t) (he : 0 < e) (hG : v topLeft2 ≤ t * boundFactor2) (hH : v topRight2 ≤ t)
    (hDerivLe3 : v bottomRight2 ≤ e) (hDerivBound18 : v lowerLeft2 ≤ ratioFactor * e) (hNormSumLt : boundFactor2 < 1) (hgBound6 : ratioFactor < 1) :
    v (topLeft2 * bottomRight2 - topRight2 * lowerLeft2) < t * e := by
  have hte : 0 < t * e := mul_pos ht he
  apply lt_of_le_of_lt (Valuation.map_sub _ _ _)
  rw [map_mul, map_mul]
  apply max_lt
  · calc v topLeft2 * v bottomRight2 ≤ t * boundFactor2 * e := mul_le_mul' hG hDerivLe3
      _ = boundFactor2 * (t * e) := by rw [mul_comm t boundFactor2, mul_assoc]
      _ < t * e := mul_lt_of_lt_one_left hte hNormSumLt
  · calc v topRight2 * v lowerLeft2 ≤ t * (ratioFactor * e) := mul_le_mul' hH hDerivBound18
      _ = ratioFactor * (t * e) := by rw [mul_left_comm]
      _ < t * e := mul_lt_of_lt_one_left hte hgBound6

theorem ext_poly_sep {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (b : Fin 4 → F) (hNonzero : ∀ i, b i ≠ 0)
    (hWitness : ∀ i, S.projectedUnitValuation (b i) = maxCoordValuation S.projectedUnitValuation b) (hep : normalizedBracketSup D S.projectedUnitValuation b ≠ 0) (hnb : normalizedOcticDifference S.projectedUnitValuation b < 1) :
    (∀ k, S.projectedUnitValuation (scaledDeletedRowMinor D (S.δ d) b k - scaledDeletedRowMinor D S.δ0 b k) < normalizedBracketSup D S.projectedUnitValuation b * maxCoordValuation S.projectedUnitValuation b ^ 3) ∧
    S.projectedUnitValuation (weightedSymbol D (S.δ d) b - weightedSymbol D S.δ0 b) < normalizedBracketSup D S.projectedUnitValuation b ^ 2 := by
  obtain ⟨φ, hφ⟩ := S.compat d
  have hE : ∀ g, S.projectedUnitValuation (S.δ d g - S.δ0 g - φ * D g) ≤ S.projectedUnitValuation 2 * S.projectedUnitValuation g := fun g => by
    have := hφ g
    rwa [Nat.cast_ofNat] at this
  have h2 : S.projectedUnitValuation (2 : F) < 1 := by simpa using S.small
  have hn : maxCoordValuation S.projectedUnitValuation b ≠ 0 := by rw [← hWitness 0]; simpa using hNonzero 0
  have hnpos : 0 < maxCoordValuation S.projectedUnitValuation b := zero_lt_iff.mpr hn
  have hDefectPos : 0 < normalizedBracketSup D S.projectedUnitValuation b := zero_lt_iff.mpr hep
  have hComboBound := alg_root_dist_lt D S.projectedUnitValuation b hn
  constructor
  · intro k
    have e : scaledDeletedRowMinor D (S.δ d) b k - scaledDeletedRowMinor D S.δ0 b k =
        4 * (deletedRowDerivativeMinor D b (S.δ d ∘ b) k - deletedRowDerivativeMinor D b (S.δ0 ∘ b) k) := by
      simp only [scaledDeletedRowMinor]; ring
    rw [e, deleted_row_minor_sub_eq D (S.δ d) S.δ0 φ b k, map_mul]
    have hM : ∀ i j l : Fin 4, S.projectedUnitValuation ((S.δ d (b i) - S.δ0 (b i) - φ * D (b i)) * derivativeBracket D b j l) ≤
        S.projectedUnitValuation 2 * maxCoordValuation S.projectedUnitValuation b * (normalizedBracketSup D S.projectedUnitValuation b * maxCoordValuation S.projectedUnitValuation b ^ 2) := by
      intro i j l
      rw [map_mul]
      exact mul_le_mul' (by rw [← hWitness i]; exact hE _) (hComboBound j l)
    have h4 : S.projectedUnitValuation (4 : F) = S.projectedUnitValuation 2 ^ 2 := by rw [← map_pow]; norm_num
    rw [h4]
    refine lt_of_le_of_lt (mul_le_mul' le_rfl
      (Valuation.map_add_le _ (Valuation.map_sub_le _ (hM _ _ _) (hM _ _ _)) (hM _ _ _))) ?_
    have e2 : S.projectedUnitValuation 2 ^ 2 * (S.projectedUnitValuation 2 * maxCoordValuation S.projectedUnitValuation b * (normalizedBracketSup D S.projectedUnitValuation b * maxCoordValuation S.projectedUnitValuation b ^ 2)) =
        S.projectedUnitValuation 2 ^ 3 * (normalizedBracketSup D S.projectedUnitValuation b * maxCoordValuation S.projectedUnitValuation b ^ 3) := by
      simp only [pow_succ, pow_zero, one_mul]
      ac_rfl
    rw [e2]
    exact mul_lt_of_lt_one_left (mul_pos hDefectPos (pow_pos hnpos 3))
      (pow_lt_one₀ zero_le h2 (by norm_num))
  · by_cases hTwoSmall2 : (2 : F) = 0
    · have z : weightedSymbol D (S.δ d) b = 0 ∧ weightedSymbol D S.δ0 b = 0 := by simp [weightedSymbol, hTwoSmall2]
      rw [z.1, z.2, sub_zero, map_zero]
      exact pow_pos hDefectPos 2
    by_cases hBaseLe14 : octicDifference b = 0
    · have z : weightedSymbol D (S.δ d) b = 0 ∧ weightedSymbol D S.δ0 b = 0 := by simp [weightedSymbol, hBaseLe14]
      rw [z.1, z.2, sub_zero, map_zero]
      exact pow_pos hDefectPos 2
    have h1 := hNonzero 1
    have h3 := hNonzero 3
    have key : weightedSymbol D (S.δ d) b - weightedSymbol D S.δ0 b = _ :=
      scaled_identity_expand (octicDifference b) (lam D b) (b 1) (b 3) (S.δ d (octicDifference b / b 3 ^ 8))
        (S.δ0 (octicDifference b / b 3 ^ 8)) (S.δ d (b 1 / b 3)) (S.δ0 (b 1 / b 3)) φ
        (D (octicDifference b / b 3 ^ 8)) (D (b 1 / b 3)) hBaseLe14 h1 h3 hTwoSmall2
    rw [key, map_div₀, map_mul, map_mul, map_mul, map_pow, map_pow, hWitness 1, hWitness 3,
      mul_div_mul_right _ _ (pow_ne_zero 5 hn)]
    have hTwoPos : 0 < S.projectedUnitValuation (2 : F) := zero_lt_iff.mpr (by simpa using hTwoSmall2)
    rw [div_lt_iff₀ hTwoPos]
    have hLamLe10 : S.projectedUnitValuation (lam D b) ≤ normalizedBracketSup D S.projectedUnitValuation b := by
      rw [lam, map_div₀, map_mul, hWitness 1, hWitness 3, div_le_iff₀ (mul_pos hnpos hnpos), ← sq]
      exact hComboBound 3 1
    have hH : S.projectedUnitValuation (b 1 / b 3) = 1 := by
      rw [map_div₀, hWitness 1, hWitness 3, div_self hn]
    have hG : S.projectedUnitValuation (octicDifference b / b 3 ^ 8) = normalizedOcticDifference S.projectedUnitValuation b := by
      rw [map_div₀, map_pow, hWitness 3, normalizedOcticDifference]
    have hDerivLe3 : S.projectedUnitValuation (D (b 1 / b 3)) ≤ normalizedBracketSup D S.projectedUnitValuation b := by
      rw [derivation_div_eq_bracket_div_sq D b h3, map_div₀, map_pow, hWitness 3,
        div_le_iff₀ (pow_pos hnpos 2)]
      exact hComboBound 3 1
    have hMulLe33 : S.projectedUnitValuation (8 : F) = S.projectedUnitValuation 2 ^ 3 := by rw [← map_pow]; norm_num
    have hDerivBound18 : S.projectedUnitValuation (D (octicDifference b / b 3 ^ 8)) ≤ S.projectedUnitValuation 2 ^ 3 * normalizedBracketSup D S.projectedUnitValuation b := by
      rw [derivation_octic_difference_div_eq D b h3, map_div₀, map_mul, hMulLe33, map_pow, hWitness 3, mul_div_assoc]
      refine mul_le_mul' le_rfl ?_
      rw [div_le_iff₀ (pow_pos hnpos 9)]
      have hq : ∀ i j, S.projectedUnitValuation (b i ^ 7 * derivativeBracket D b 3 j) ≤ normalizedBracketSup D S.projectedUnitValuation b * maxCoordValuation S.projectedUnitValuation b ^ 9 := by
        intro i j
        rw [map_mul, map_pow, hWitness i]
        calc maxCoordValuation S.projectedUnitValuation b ^ 7 * S.projectedUnitValuation (derivativeBracket D b 3 j) ≤ maxCoordValuation S.projectedUnitValuation b ^ 7 * (normalizedBracketSup D S.projectedUnitValuation b * maxCoordValuation S.projectedUnitValuation b ^ 2) :=
              mul_le_mul' le_rfl (hComboBound 3 j)
          _ = normalizedBracketSup D S.projectedUnitValuation b * maxCoordValuation S.projectedUnitValuation b ^ 9 := by
              rw [mul_left_comm, ← pow_add]
      exact Valuation.map_sub_le _ (hq 0 0) (hq 1 1)
    have hY := val_two_by_two_det_lt S.projectedUnitValuation
      (S.δ d (octicDifference b / b 3 ^ 8) - S.δ0 (octicDifference b / b 3 ^ 8) - φ * D (octicDifference b / b 3 ^ 8))
      (S.δ d (b 1 / b 3) - S.δ0 (b 1 / b 3) - φ * D (b 1 / b 3))
      (D (octicDifference b / b 3 ^ 8)) (D (b 1 / b 3)) (S.projectedUnitValuation 2) (normalizedBracketSup D S.projectedUnitValuation b) (S.projectedUnitValuation 2 ^ 3)
      (normalizedOcticDifference S.projectedUnitValuation b) hTwoPos hDefectPos (by rw [← hG]; exact hE _)
      (by have := hE (b 1 / b 3); rwa [hH, mul_one] at this)
      hDerivLe3 hDerivBound18 hnb (pow_lt_one₀ zero_le h2 (by norm_num))
    calc S.projectedUnitValuation (lam D b) * S.projectedUnitValuation _ ≤ normalizedBracketSup D S.projectedUnitValuation b * S.projectedUnitValuation _ := mul_le_mul' hLamLe10 le_rfl
      _ < normalizedBracketSup D S.projectedUnitValuation b * (S.projectedUnitValuation 2 * normalizedBracketSup D S.projectedUnitValuation b) := mul_lt_mul_of_pos_left hY hDefectPos
      _ = normalizedBracketSup D S.projectedUnitValuation b ^ 2 * S.projectedUnitValuation 2 := by rw [sq]; ac_rfl

theorem mul_inv_lt_of_lt_mul2 {x y c : Γ} (hc : c ≠ 0) (h : x < y * c) : x / c < y :=
  (div_lt_iff₀ (zero_lt_iff.mpr hc)).mpr h

theorem lt_of_mul_lt_mul_left_gamma {x y c : Γ} (h : c * x < c * y) : x < y := by
  refine lt_of_not_ge fun h' => absurd h (not_lt.mpr ?_)
  exact mul_le_mul' le_rfl h'

theorem ext_root_val_ne {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (n e : Γ)
    (hn : n ≠ 0) (hWitness : ∀ i, w (b i) = n) (hbe : w (octicDifference b) < n ^ 8)
    (hComboFirstLe : w (derivativeBracket D b 0 1) < e * n ^ 2) (h23 : w (derivativeBracket D b 2 3) < e * n ^ 2)
    (hm : ∀ k, w (scaledDeletedRowMinor D δ b k) < e * n ^ 3) (hep : normalizedBracketSup D w b = e) : IsAdmissibleBlock D w δ b := by
  have hA : maxCoordValuation w b = n := val_mul_const_eq w b n hWitness
  have hA' : maxCoordValuation w (swapPairs3 b) = n :=
    val_mul_const_eq w _ n (fun i => by fin_cases i <;> simp [swapPairs3, hWitness])
  have hem : firstPairMaxRatio w b = 1 := by
    unfold firstPairMaxRatio; rw [hWitness, hWitness, hA, max_self, div_self hn]
  have hNormOne : firstPairMaxRatio w (swapPairs3 b) = 1 := by
    unfold firstPairMaxRatio; rw [hA']; simp [swapPairs3, hWitness, div_self hn]
  unfold IsAdmissibleBlock
  rw [if_neg (by rw [hem]; exact lt_irrefl _)]
  refine ⟨hNormOne, ?_, ?_, ?_⟩
  · unfold normalizedOcticDifference; rw [hA]
    exact mul_inv_lt_of_lt_mul2 (pow_ne_zero _ hn) (by rwa [one_mul])
  · unfold normalizedBracketPairMax; rw [hA, hep]
    exact mul_inv_lt_of_lt_mul2 (pow_ne_zero _ hn) (max_lt hComboFirstLe h23)
  · obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (normalizedCubicMinor D w δ b)
    rw [hep]; unfold normalizedCubicMinorSup; rw [hk]; unfold normalizedCubicMinor; rw [hA]
    exact mul_inv_lt_of_lt_mul2 (pow_ne_zero _ hn) (hm k)


theorem step_singular_bound (translationBound2 : DyadicOcticApproximationBounds) (choiceAxiom : Choice) (nondegeneracy4 : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X) (ho : IsSelectionBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) (hB : X ^ 2 = normalizedBracketSup D S.projectedUnitValuation a ^ 4)
    (hO : ∀ i j, S.projectedUnitValuation (a i - a j) < maxCoordValuation S.projectedUnitValuation a) (hC : ∀ d q, ¬ firstPairMaxRatio (S.w d) (selectedColumn a (algebraMap K F z) q) < 1)
    (hN : S.projectedUnitValuation ((scaledDeletedRowMinor D S.δ0 a 0 / a 0 ^ 3) ^ 2 + (derivativeBracket D a 1 3 / (a 1 * a 3)) * (derivativeBracket D a 2 3 / (a 2 * a 3))) < normalizedBracketSup D S.projectedUnitValuation a ^ 2)
    (hM : ∀ q : Fin 3 × Bool, q.1 ≠ 2 → ∀ k,
      S.projectedUnitValuation (scaledDeletedRowMinor D S.δ0 (selectedColumn a (algebraMap K F z) q) k - scaledDeletedRowMinor D S.δ0 a 0) < normalizedBracketSup D S.projectedUnitValuation a * maxCoordValuation S.projectedUnitValuation a ^ 3)
    (hM2 : ∀ s k, S.projectedUnitValuation (scaledDeletedRowMinor D S.δ0 (selectedColumn a (algebraMap K F z) (2, s)) k - (scaledDeletedRowMinor D S.δ0 a 0 + a 0 ^ 3 * (derivativeBracket D a 1 3 / (a 1 * a 3)))) <
      normalizedBracketSup D S.projectedUnitValuation a * maxCoordValuation S.projectedUnitValuation a ^ 3) :
    S.projectedUnitValuation (derivativeBracket D a 1 3 / (a 1 * a 3)) = normalizedBracketSup D S.projectedUnitValuation a ∧ S.projectedUnitValuation (derivativeBracket D a 2 3 / (a 2 * a 3)) = normalizedBracketSup D S.projectedUnitValuation a ∧ S.projectedUnitValuation ((derivativeBracket D a 1 3 / (a 1 * a 3)) - (derivativeBracket D a 2 3 / (a 2 * a 3))) = normalizedBracketSup D S.projectedUnitValuation a := by
  have hNonzero := hs.ne
  have hWitness : ∀ i, S.projectedUnitValuation (a i) = maxCoordValuation S.projectedUnitValuation a := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.projectedUnitValuation (a i))
    have hk' : maxCoordValuation S.projectedUnitValuation a = S.projectedUnitValuation (a k) := hk
    intro i
    rw [hk']
    apply Valuation.map_eq_of_sub_lt
    rw [← hk']; exact hO i k
  set n := maxCoordValuation S.projectedUnitValuation a with hnDef
  set e := normalizedBracketSup D S.projectedUnitValuation a with heDef2
  set ζ := algebraMap K F z with hZetaDef3
  have hn : n ≠ 0 := by rw [← hWitness 0]; exact (Valuation.ne_zero_iff _).mpr (hNonzero 0)
  have hnp : ∀ k : ℕ, 0 < n ^ k := fun k => zero_lt_iff.mpr (pow_ne_zero _ hn)
  have hzu : S.projectedUnitValuation ζ = 1 := val_algebra_map_eq_one_of_pow_eight_eq_neg_one _ z hz
  have hDerivZeta : D ζ = 0 := D.map_algebraMap z
  have hZetaEighth : ζ ^ 8 = -1 := by rw [hZetaDef3, ← map_pow, hz, map_neg, map_one]
  have h2 : S.projectedUnitValuation (2 : F) < 1 := by simpa using S.small
  have hMulLe33 : (8 : F) ≠ 0 := by
    have : algebraMap K F 8 ≠ 0 := (map_ne_zero _).mpr (by norm_num)
    rwa [map_ofNat] at this
  set l : Fin 4 → F := fun i => D (a i) / a i with hlDef2
  have hComboBound : ∀ i j, derivativeBracket D a i j = (l j - l i) * (a i * a j) := by
    intro i j; simp only [hlDef2, derivativeBracket]; field_simp [hNonzero i, hNonzero j]
  have hX : ∀ i j, derivativeBracket D a i j / (a i * a j) = l j - l i := by
    intro i j; rw [hComboBound, mul_div_cancel_right₀ _ (mul_ne_zero (hNonzero i) (hNonzero j))]
  have hMinorValEq : ∀ i j, S.projectedUnitValuation (derivativeBracket D a i j) = S.projectedUnitValuation (l j - l i) * n ^ 2 := by
    intro i j; rw [hComboBound, map_mul, map_mul, hWitness, hWitness, ← pow_two]
  have hle : ∀ i j, S.projectedUnitValuation (l j - l i) ≤ e := by
    intro i j
    have h := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.projectedUnitValuation (derivativeBracket D a q.1 q.2))
      (Finset.mem_univ (i, j))
    have h' : S.projectedUnitValuation (derivativeBracket D a i j) / n ^ 2 ≤ e := by
      rw [heDef2, normalizedBracketSup]; exact (div_le_div_iff_of_pos_right (hnp 2)).mpr h
    rw [hMinorValEq, mul_div_cancel_right₀ _ (pow_ne_zero _ hn)] at h'
    exact h'
  have hu : ∀ i, S.projectedUnitValuation (a i ^ 8) = n ^ 8 := fun i => by rw [map_pow, hWitness]
  have hdiff : ∀ i j, S.projectedUnitValuation (a i ^ 8 - a j ^ 8) < n ^ 8 := by
    intro i j
    rw [← geom_sum₂_mul, map_mul]
    have hg : S.projectedUnitValuation (∑ k ∈ Finset.range 8, a i ^ k * a j ^ (8 - 1 - k)) ≤ n ^ 7 := by
      apply Valuation.map_sum_le
      intro k hk
      rw [Finset.mem_range] at hk
      rw [map_mul, map_pow, map_pow, hWitness, hWitness, ← pow_add, show k + (8 - 1 - k) = 7 by omega]
    calc _ ≤ n ^ 7 * S.projectedUnitValuation (a i - a j) := mul_le_mul' hg le_rfl
      _ < n ^ 7 * n := mul_lt_mul_of_pos_left (hO i j) (hnp 7)
      _ = n ^ 8 := by rw [← pow_succ]
  have hsum : ∀ i j, S.projectedUnitValuation (a i ^ 8 + a j ^ 8) < n ^ 8 := by
    intro i j
    rw [show a i ^ 8 + a j ^ 8 = 2 * a i ^ 8 - (a i ^ 8 - a j ^ 8) by ring]
    refine Valuation.map_sub_lt _ ?_ (hdiff i j)
    rw [map_mul, hu]
    calc S.projectedUnitValuation 2 * n ^ 8 < 1 * n ^ 8 := mul_lt_mul_of_pos_right h2 (hnp 8)
      _ = n ^ 8 := one_mul _
  have hd : a 0 ^ 8 * l 0 + a 3 ^ 8 * l 3 = a 1 ^ 8 * l 1 + a 2 ^ 8 * l 2 := by
    have h := congrArg D hs.eq
    simp [Derivation.leibniz_pow] at h
    have hl' : ∀ i, a i ^ 8 * l i = a i ^ 7 * D (a i) := by
      intro i; simp only [hlDef2]; field_simp [hNonzero i]
    rw [hl', hl', hl', hl']
    apply mul_left_cancel₀ hMulLe33
    linear_combination h
  have hDiffOne : a 0 ^ 8 * (l 1 - l 0) =
      a 2 ^ 8 * (l 3 - l 2) - (a 0 ^ 8 - a 1 ^ 8) * (l 3 - l 1) := by
    linear_combination (-1 : F) * hd + l 3 * hs.eq
  have hDiffTwo : a 0 ^ 8 * (l 2 - l 0) =
      a 1 ^ 8 * (l 3 - l 1) - (a 0 ^ 8 - a 2 ^ 8) * (l 3 - l 2) := by
    linear_combination (-1 : F) * hd + l 3 * hs.eq
  have hDiffThree : a 0 ^ 8 * (l 3 - l 0) =
      a 2 ^ 8 * (l 1 - l 2) + (a 1 ^ 8 + a 2 ^ 8) * (l 3 - l 1) := by
    linear_combination (-1 : F) * hd + l 3 * hs.eq
  have hcan : ∀ x : F, S.projectedUnitValuation (a 0 ^ 8 * x) < n ^ 8 * e → S.projectedUnitValuation x < e := by
    intro x h; rw [map_mul, hu] at h; exact lt_of_mul_lt_mul_left_gamma h
  rw [hX, hX] at hN ⊢
  rw [show l 3 - l 1 - (l 3 - l 2) = l 2 - l 1 by ring]
  simp only [hX] at hM2
  have hmi : ∀ x : F, S.projectedUnitValuation (x / a 0 ^ 3) < e → S.projectedUnitValuation x < e * n ^ 3 := by
    intro x h
    rw [show x = x / a 0 ^ 3 * a 0 ^ 3 by field_simp [hNonzero 0], map_mul, map_pow, hWitness]
    exact mul_lt_mul_of_pos_right h (hnp 3)
  have hSmallNormalizedMinor : S.projectedUnitValuation (scaledDeletedRowMinor D S.δ0 a 0 / a 0 ^ 3) < e →
      ∀ q : Fin 3 × Bool, q.1 ≠ 2 → ∀ k, S.projectedUnitValuation (scaledDeletedRowMinor D S.δ0 (selectedColumn a ζ q) k) < e * n ^ 3 := by
    intro hAux2 q hq k
    rw [show scaledDeletedRowMinor D S.δ0 (selectedColumn a ζ q) k =
      (scaledDeletedRowMinor D S.δ0 (selectedColumn a ζ q) k - scaledDeletedRowMinor D S.δ0 a 0) + scaledDeletedRowMinor D S.δ0 a 0 by ring]
    exact Valuation.map_add_lt _ (hM q hq k) (hmi _ hAux2)
  have hSmallDiffProduct : S.projectedUnitValuation ((l 3 - l 1) * (l 3 - l 2)) < e ^ 2 →
      S.projectedUnitValuation (scaledDeletedRowMinor D S.δ0 a 0 / a 0 ^ 3) < e := by
    intro hAC
    have h1 : S.projectedUnitValuation ((scaledDeletedRowMinor D S.δ0 a 0 / a 0 ^ 3) ^ 2) < e ^ 2 := by
      rw [show (scaledDeletedRowMinor D S.δ0 a 0 / a 0 ^ 3) ^ 2 = ((scaledDeletedRowMinor D S.δ0 a 0 / a 0 ^ 3) ^ 2 +
        (l 3 - l 1) * (l 3 - l 2)) - (l 3 - l 1) * (l 3 - l 2) by ring]
      exact Valuation.map_sub_lt _ hN hAC
    rw [map_pow] at h1
    exact lt_of_not_ge fun h => absurd h1 (not_lt.mpr (pow_le_pow_left' h 2))
  have hc0 : selectedColumn a ζ (0, false) = a := by simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates]
  have hc1 : selectedColumn a ζ (1, false) = ![a 0, a 2, a 1, a 3] := by simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates]
  have hSelectEq2 : selectedColumn a ζ (2, false) = ![a 0, ζ * a 3, a 2, ζ * a 1] := by simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates]
  refine ⟨le_antisymm (hle 1 3) (not_lt.mp fun hA => ?_),
    le_antisymm (hle 2 3) (not_lt.mp fun hC => ?_),
    le_antisymm (hle 1 2) (not_lt.mp fun hAC => ?_)⟩
  ·
    have heAux16 : 0 < e := lt_of_le_of_lt zero_le hA
    have hm := hSmallNormalizedMinor (hSmallDiffProduct (by
      rw [map_mul, pow_two]
      calc _ ≤ S.projectedUnitValuation (l 3 - l 1) * e := mul_le_mul' le_rfl (hle 2 3)
        _ < e * e := mul_lt_mul_of_pos_right hA heAux16))
    have hDiffTwoZero : S.projectedUnitValuation (l 2 - l 0) < e := by
      apply hcan; rw [hDiffTwo]
      refine Valuation.map_sub_lt _ ?_ ?_
      · rw [map_mul, hu]; exact mul_lt_mul_of_pos_left hA (hnp 8)
      · rw [map_mul]
        calc _ ≤ S.projectedUnitValuation (a 0 ^ 8 - a 2 ^ 8) * e := mul_le_mul' le_rfl (hle 2 3)
          _ < n ^ 8 * e := mul_lt_mul_of_pos_right (hdiff 0 2) heAux16
    refine ho.1 ⟨(1, false), ext_root_val_ne D S.projectedUnitValuation S.δ0 _ n e hn ?_ ?_ ?_ ?_
      (hm (1, false) (by decide)) (coeff_val_le_root D S.projectedUnitValuation a z hzu (1, false)).2⟩
    · rw [hc1]; intro i; fin_cases i <;> simp [hWitness]
    · rw [hc1]; simpa [octicDifference] using hdiff 0 2
    · rw [hc1, show derivativeBracket D ![a 0, a 2, a 1, a 3] 0 1 = derivativeBracket D a 0 2 by simp [derivativeBracket], hMinorValEq]
      exact mul_lt_mul_of_pos_right hDiffTwoZero (hnp 2)
    · rw [hc1, show derivativeBracket D ![a 0, a 2, a 1, a 3] 2 3 = derivativeBracket D a 1 3 by simp [derivativeBracket], hMinorValEq]
      exact mul_lt_mul_of_pos_right hA (hnp 2)
  ·
    have heAux16 : 0 < e := lt_of_le_of_lt zero_le hC
    have hm := hSmallNormalizedMinor (hSmallDiffProduct (by
      rw [map_mul, pow_two]
      calc _ ≤ e * S.projectedUnitValuation (l 3 - l 2) := mul_le_mul' (hle 1 3) le_rfl
        _ < e * e := mul_lt_mul_of_pos_left hC heAux16))
    have hDiffOneZero : S.projectedUnitValuation (l 1 - l 0) < e := by
      apply hcan; rw [hDiffOne]
      refine Valuation.map_sub_lt _ ?_ ?_
      · rw [map_mul, hu]; exact mul_lt_mul_of_pos_left hC (hnp 8)
      · rw [map_mul]
        calc _ ≤ S.projectedUnitValuation (a 0 ^ 8 - a 1 ^ 8) * e := mul_le_mul' le_rfl (hle 1 3)
          _ < n ^ 8 * e := mul_lt_mul_of_pos_right (hdiff 0 1) heAux16
    refine ho.1 ⟨(0, false), ext_root_val_ne D S.projectedUnitValuation S.δ0 _ n e hn ?_ ?_ ?_ ?_
      (hm (0, false) (by decide)) (coeff_val_le_root D S.projectedUnitValuation a z hzu (0, false)).2⟩
    · rw [hc0]; exact hWitness
    · rw [hc0]; simpa [octicDifference] using hdiff 0 1
    · rw [hc0, hMinorValEq]; exact mul_lt_mul_of_pos_right hDiffOneZero (hnp 2)
    · rw [hc0, hMinorValEq]; exact mul_lt_mul_of_pos_right hC (hnp 2)
  ·
    have heAux16 : 0 < e := lt_of_le_of_lt zero_le hAC
    have h21 : S.projectedUnitValuation (l 1 - l 2) < e := by rw [Valuation.map_sub_swap]; exact hAC
    have hDiffThreeZero : S.projectedUnitValuation (l 3 - l 0) < e := by
      apply hcan; rw [hDiffThree]
      refine Valuation.map_add_lt _ ?_ ?_
      · rw [map_mul, hu]; exact mul_lt_mul_of_pos_left h21 (hnp 8)
      · rw [map_mul]
        calc _ ≤ S.projectedUnitValuation (a 1 ^ 8 + a 2 ^ 8) * e := mul_le_mul' le_rfl (hle 1 3)
          _ < n ^ 8 * e := mul_lt_mul_of_pos_right (hsum 1 2) heAux16
    set N := scaledDeletedRowMinor D S.δ0 a 0 / a 0 ^ 3 with hNDef5
    set A := l 3 - l 1 with hADef2
    set C := l 3 - l 2 with hCDef
    have hProdLt9 : S.projectedUnitValuation ((N + A) * (N - A)) < e ^ 2 := by
      rw [show (N + A) * (N - A) = (N ^ 2 + A * C) - (A * (l 2 - l 1) + 2 * (A * C)) by
        rw [hADef2, hCDef]; ring]
      refine Valuation.map_sub_lt _ hN (Valuation.map_add_lt _ ?_ ?_)
      · rw [map_mul, pow_two]
        calc _ ≤ e * S.projectedUnitValuation (l 2 - l 1) := mul_le_mul' (hle 1 3) le_rfl
          _ < e * e := mul_lt_mul_of_pos_left hAC heAux16
      · rw [map_mul, map_mul, pow_two]
        calc _ ≤ S.projectedUnitValuation 2 * (e * e) := mul_le_mul' le_rfl (mul_le_mul' (hle 1 3) (hle 2 3))
          _ < 1 * (e * e) := mul_lt_mul_of_pos_right h2 (mul_pos heAux16 heAux16)
          _ = e * e := one_mul _
    have hSumLt7 : S.projectedUnitValuation (N + A) < e := by
      refine lt_of_not_ge fun hCoeffVal3 => ?_
      have hDiffLt : S.projectedUnitValuation (N - A - (N + A)) < S.projectedUnitValuation (N + A) := by
        rw [show N - A - (N + A) = -(2 * A) by ring, Valuation.map_neg, map_mul]
        calc _ ≤ S.projectedUnitValuation 2 * e := mul_le_mul' le_rfl (hle 1 3)
          _ < 1 * e := mul_lt_mul_of_pos_right h2 heAux16
          _ = e := one_mul _
          _ ≤ _ := hCoeffVal3
      rw [map_mul, Valuation.map_eq_of_sub_lt _ hDiffLt, ← pow_two] at hProdLt9
      exact absurd hProdLt9 (not_lt.mpr (pow_le_pow_left' hCoeffVal3 2))
    have hm0 : S.projectedUnitValuation (scaledDeletedRowMinor D S.δ0 a 0 + a 0 ^ 3 * A) < e * n ^ 3 := by
      apply hmi
      rw [show (scaledDeletedRowMinor D S.δ0 a 0 + a 0 ^ 3 * A) / a 0 ^ 3 = N + A by
        rw [hNDef5]; field_simp [hNonzero 0]]
      exact hSumLt7
    refine ho.1 ⟨(2, false), ext_root_val_ne D S.projectedUnitValuation S.δ0 _ n e hn ?_ ?_ ?_ ?_
      ?_ (coeff_val_le_root D S.projectedUnitValuation a z hzu (2, false)).2⟩
    · rw [hSelectEq2]; intro i; fin_cases i <;> simp [hWitness, hzu]
    · rw [hSelectEq2]; simpa [octicDifference, mul_pow, hZetaEighth] using hsum 0 3
    · rw [hSelectEq2, show derivativeBracket D ![a 0, ζ * a 3, a 2, ζ * a 1] 0 1 = ζ * derivativeBracket D a 0 3 by
        simp [derivativeBracket, hDerivZeta]; ring, map_mul, hzu, one_mul, hMinorValEq]
      exact mul_lt_mul_of_pos_right hDiffThreeZero (hnp 2)
    · rw [hSelectEq2, show derivativeBracket D ![a 0, ζ * a 3, a 2, ζ * a 1] 2 3 = ζ * derivativeBracket D a 2 1 by
        simp [derivativeBracket, hDerivZeta]; ring, map_mul, hzu, one_mul, hMinorValEq]
      exact mul_lt_mul_of_pos_right h21 (hnp 2)
    · intro k
      rw [show scaledDeletedRowMinor D S.δ0 (selectedColumn a ζ (2, false)) k = (scaledDeletedRowMinor D S.δ0 (selectedColumn a ζ (2, false)) k -
        (scaledDeletedRowMinor D S.δ0 a 0 + a 0 ^ 3 * A)) + (scaledDeletedRowMinor D S.δ0 a 0 + a 0 ^ 3 * A) by ring]
      exact Valuation.map_add_lt _ (hM2 false k) hm0

theorem charZero_deriv_ne_zero {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a : Fin 4 → F) (hs : NondegenerateSolution D a) :
    a 0 ^ 8 * (derivativeBracket D a 0 3 / (a 0 * a 3)) =
      a 1 ^ 8 * (derivativeBracket D a 1 3 / (a 1 * a 3)) + a 2 ^ 8 * (derivativeBracket D a 2 3 / (a 2 * a 3)) := by
  have hMulLe33 : (8 : F) ≠ 0 := by
    have := (algebraMap K F).injective.ne (show (8 : K) ≠ 0 by norm_num)
    rwa [map_ofNat, map_zero] at this
  have e := congrArg D hs.eq
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at e
  norm_num at e
  have e' : a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) = a 1 ^ 7 * D (a 1) + a 2 ^ 7 * D (a 2) := by
    apply mul_left_cancel₀ hMulLe33
    linear_combination e
  have h0 := hs.ne 0
  have h1 := hs.ne 1
  have h2 := hs.ne 2
  have h3 := hs.ne 3
  unfold derivativeBracket
  field_simp
  linear_combination D (a 3) * hs.eq - a 3 * e'

theorem step_coeff_estimate (translationBound2 : DyadicOcticApproximationBounds) (choiceAxiom : Choice) (nondegeneracy4 : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X) (ho : IsSelectionBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) (hB : X ^ 2 = normalizedBracketSup D S.projectedUnitValuation a ^ 4)
    (hO : ∀ i j, S.projectedUnitValuation (a i - a j) < maxCoordValuation S.projectedUnitValuation a) (hC : ∀ d q, ¬ firstPairMaxRatio (S.w d) (selectedColumn a (algebraMap K F z) q) < 1)
    (hF : S.projectedUnitValuation (derivativeBracket D a 1 3 / (a 1 * a 3)) = normalizedBracketSup D S.projectedUnitValuation a ∧ S.projectedUnitValuation (derivativeBracket D a 2 3 / (a 2 * a 3)) = normalizedBracketSup D S.projectedUnitValuation a ∧ S.projectedUnitValuation ((derivativeBracket D a 1 3 / (a 1 * a 3)) - (derivativeBracket D a 2 3 / (a 2 * a 3))) = normalizedBracketSup D S.projectedUnitValuation a) :
    ∀ d, normalizedBracketSup D (S.w d) a = max (S.w d (derivativeBracket D a 1 3 / (a 1 * a 3))) (S.w d (derivativeBracket D a 2 3 / (a 2 * a 3))) := by
  intro d
  have hN : ∀ i, S.w d (a i) = maxCoordValuation (S.w d) a := dir_val_eq_max_coord_valuation_of_projected_sub_lt S a hO d
  have hMaxNeZero3 : maxCoordValuation (S.w d) a ≠ 0 := by rw [← hN 0]; simpa using hs.ne 0
  have hMaxEighthPos : 0 < maxCoordValuation (S.w d) a ^ 8 := zero_lt_iff.mpr (pow_ne_zero 8 hMaxNeZero3)
  have hL : ∀ i, S.w d (derivativeBracket D a i 3 / (a i * a 3)) ≤
      max (S.w d (derivativeBracket D a 1 3 / (a 1 * a 3))) (S.w d (derivativeBracket D a 2 3 / (a 2 * a 3))) := by
    intro i
    fin_cases i
    · show S.w d (derivativeBracket D a 0 3 / (a 0 * a 3)) ≤ _
      have hr := congrArg (S.w d) (charZero_deriv_ne_zero D a hs)
      rw [map_mul, map_pow, hN] at hr
      apply le_of_mul_le_mul_left _ hMaxEighthPos
      rw [hr, ← max_mul_mul_left]
      refine le_trans (Valuation.map_add _ _ _) (max_le_max ?_ ?_) <;>
        rw [map_mul, map_pow, hN]
    · exact le_max_left _ _
    · exact le_max_right _ _
    · have : derivativeBracket D a 3 3 = 0 := by unfold derivativeBracket; ring
      simp [this]
  have hComboBound : ∀ i j, S.w d (derivativeBracket D a i j) =
      S.w d (derivativeBracket D a i 3 / (a i * a 3) - derivativeBracket D a j 3 / (a j * a 3)) * maxCoordValuation (S.w d) a ^ 2 := by
    intro i j
    have h3 := hs.ne 3
    have hi := hs.ne i
    have hj := hs.ne j
    have : derivativeBracket D a i j = (derivativeBracket D a i 3 / (a i * a 3) - derivativeBracket D a j 3 / (a j * a 3)) * (a i * a j) := by
      unfold derivativeBracket
      field_simp
      ring
    rw [this, map_mul, map_mul, hN, hN, sq]
  have hDiagZero : derivativeBracket D a 3 3 / (a 3 * a 3) = 0 := by unfold derivativeBracket; simp
  unfold normalizedBracketSup
  have hsup : (Finset.univ.sup fun q : Fin 4 × Fin 4 => S.w d (derivativeBracket D a q.1 q.2)) =
      max (S.w d (derivativeBracket D a 1 3 / (a 1 * a 3))) (S.w d (derivativeBracket D a 2 3 / (a 2 * a 3))) *
        maxCoordValuation (S.w d) a ^ 2 := by
    apply le_antisymm
    · apply Finset.sup_le
      intro q _
      rw [hComboBound]
      exact mul_le_mul_left (le_trans (Valuation.map_sub _ _ _) (max_le (hL _) (hL _))) _
    · rw [← max_mul_mul_right]
      apply max_le
      · have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (derivativeBracket D a q.1 q.2))
          (Finset.mem_univ ((1, 3) : Fin 4 × Fin 4))
        rwa [hComboBound, hDiagZero, sub_zero] at this
      · have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (derivativeBracket D a q.1 q.2))
          (Finset.mem_univ ((2, 3) : Fin 4 × Fin 4))
        rwa [hComboBound, hDiagZero, sub_zero] at this
  rw [hsup, mul_div_cancel_right₀ _ (pow_ne_zero 2 hMaxNeZero3)]

theorem val_quartic_coeff_le {F : Type} [Field F] (v : Valuation F Γ) (a : Fin 4 → F)
    (hWitness : ∀ i, v (a i) = maxCoordValuation v a) (hComboFirstLe : v (a 0 - a 1) < maxCoordValuation v a) : normalizedOcticDifference v a < 1 := by
  have hpos : 0 < maxCoordValuation v a := lt_of_le_of_lt zero_le hComboFirstLe
  have e : octicDifference a = (a 0 - a 1) * ((a 0 + a 1) * (a 0 ^ 2 + a 1 ^ 2) * (a 0 ^ 4 + a 1 ^ 4)) := by
    unfold octicDifference; ring
  have h1 : v (a 0 + a 1) ≤ maxCoordValuation v a := v.map_add_le (le_of_eq (hWitness 0)) (le_of_eq (hWitness 1))
  have h2 : v (a 0 ^ 2 + a 1 ^ 2) ≤ maxCoordValuation v a ^ 2 :=
    v.map_add_le (by rw [map_pow, hWitness]) (by rw [map_pow, hWitness])
  have h4 : v (a 0 ^ 4 + a 1 ^ 4) ≤ maxCoordValuation v a ^ 4 :=
    v.map_add_le (by rw [map_pow, hWitness]) (by rw [map_pow, hWitness])
  have hr : v ((a 0 + a 1) * (a 0 ^ 2 + a 1 ^ 2) * (a 0 ^ 4 + a 1 ^ 4)) ≤ maxCoordValuation v a ^ 7 := by
    rw [map_mul, map_mul]
    calc _ ≤ maxCoordValuation v a * maxCoordValuation v a ^ 2 * maxCoordValuation v a ^ 4 := mul_le_mul' (mul_le_mul' h1 h2) h4
      _ = maxCoordValuation v a ^ 7 := by rw [← pow_succ', ← pow_add]
  have hb : v (octicDifference a) < maxCoordValuation v a ^ 8 := by
    rw [e, map_mul]
    calc _ ≤ v (a 0 - a 1) * maxCoordValuation v a ^ 7 := mul_le_mul' le_rfl hr
      _ < maxCoordValuation v a * maxCoordValuation v a ^ 7 := mul_lt_mul_of_pos_right hComboFirstLe (pow_pos hpos 7)
      _ = maxCoordValuation v a ^ 8 := (pow_succ' _ 7).symm
  unfold normalizedOcticDifference
  exact (div_lt_one₀ (pow_pos hpos 8)).mpr hb

theorem val_bracket_div_mul_le_normalized_bracket_sup {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (a : Fin 4 → F) (hWitness : ∀ i, v (a i) = maxCoordValuation v a)
    (i j : Fin 4) : v (derivativeBracket D a i j / (a i * a j)) ≤ normalizedBracketSup D v a := by
  rw [map_div₀, map_mul, hWitness, hWitness, ← pow_two, normalizedBracketSup, div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_left (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (derivativeBracket D a q.1 q.2))
    (Finset.mem_univ (i, j))) _


theorem step_error_bound (translationBound2 : DyadicOcticApproximationBounds) (choiceAxiom : Choice) (nondegeneracy4 : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X) (ho : IsSelectionBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) (hB : X ^ 2 = normalizedBracketSup D S.projectedUnitValuation a ^ 4)
    (hO : ∀ i j, S.projectedUnitValuation (a i - a j) < maxCoordValuation S.projectedUnitValuation a) (hC : ∀ d q, ¬ firstPairMaxRatio (S.w d) (selectedColumn a (algebraMap K F z) q) < 1) :
    ∀ d, (∀ q, ¬ IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) q)) → S.w d ((scaledDeletedRowMinor D S.δ0 a 0 / a 0 ^ 3) * ((scaledDeletedRowMinor D S.δ0 a 0 / a 0 ^ 3) - (derivativeBracket D a 1 3 / (a 1 * a 3)))) ≤ normalizedBracketSup D S.projectedUnitValuation a ^ 2 ∧ S.w d ((scaledDeletedRowMinor D S.δ0 a 0 / a 0 ^ 3) * ((scaledDeletedRowMinor D S.δ0 a 0 / a 0 ^ 3) - (derivativeBracket D a 2 3 / (a 2 * a 3)))) ≤ normalizedBracketSup D S.projectedUnitValuation a ^ 2 := by
  intro d hR
  have hEqualVal : ∀ i, S.projectedUnitValuation (a i) = maxCoordValuation S.projectedUnitValuation a := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.projectedUnitValuation (a i))
    have hk' : maxCoordValuation S.projectedUnitValuation a = S.projectedUnitValuation (a k) := hk
    intro i
    rw [hk']
    apply Valuation.map_eq_of_sub_lt
    rw [← hk']; exact hO i k
  have htop := dir_val_eq_max_coord_valuation_of_projected_sub_lt S a hO d
  have hle : normalizedBracketSup D (S.w d) a ≤ normalizedBracketSup D S.projectedUnitValuation a ∧ normalizedCubicMinorSup D (S.w d) (S.δ d) a ≤ normalizedBracketSup D S.projectedUnitValuation a := by
    have h1 := ht.1.2.2.2 d
    unfold selectedPrimaryBoundSquared at h1
    rw [dif_neg (fun ⟨q, hq⟩ => hR q hq), dif_neg (fun ⟨q, hq⟩ => hC d q hq), hB] at h1
    have h2 := (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp h1
    exact ⟨le_trans (le_max_left _ _) h2, le_trans (le_max_right _ _) h2⟩
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => S.projectedUnitValuation (derivativeBracket D a q.1 q.2))
  have hg0 : S.projectedUnitValuation (derivativeBracket D a q.1 q.2 / (a q.1 * a q.2)) = normalizedBracketSup D S.projectedUnitValuation a := by
    rw [map_div₀, map_mul, hEqualVal, hEqualVal, ← pow_two, normalizedBracketSup]
    exact congrArg (· / maxCoordValuation S.projectedUnitValuation a ^ 2) hq.symm
  have hY : normalizedBracketSup D S.projectedUnitValuation a ≠ 0 := by
    intro h0
    apply ht.1.1
    have : X ^ 2 = 0 := by rw [hB, h0]; simp
    exact pow_eq_zero_iff (two_ne_zero) |>.mp this
  have hnA : 0 < maxCoordValuation S.projectedUnitValuation a := lt_of_le_of_lt zero_le (hO 0 0)
  have hnb := val_quartic_coeff_le S.projectedUnitValuation a hEqualVal (hO 0 1)
  have hF := (ext_poly_sep S d a hs.ne hEqualVal hY hnb).1 0
  have hDeltaQuotLt : S.projectedUnitValuation ((scaledDeletedRowMinor D (S.δ d) a 0 - scaledDeletedRowMinor D S.δ0 a 0) / a 0 ^ 3) < normalizedBracketSup D S.projectedUnitValuation a := by
    rw [map_div₀, map_pow, hEqualVal]
    exact (div_lt_iff₀ (pow_pos hnA 3)).mpr hF
  have hE : S.w d ((scaledDeletedRowMinor D (S.δ d) a 0 - scaledDeletedRowMinor D S.δ0 a 0) / a 0 ^ 3) ≤ normalizedBracketSup D S.projectedUnitValuation a := by
    by_cases hz : (scaledDeletedRowMinor D (S.δ d) a 0 - scaledDeletedRowMinor D S.δ0 a 0) / a 0 ^ 3 = 0
    · rw [hz, map_zero]; exact zero_le
    apply le_of_lt
    apply lt_of_dim_lt_right hY
    rw [S.size]
    apply le_of_dim_eq_of_ord_le (by simpa using hz) hY
      (by rw [← hg0, S.real2, S.real2]) hDeltaQuotLt
  have hm1 : S.w d (scaledDeletedRowMinor D (S.δ d) a 0 / a 0 ^ 3) ≤ normalizedBracketSup D S.projectedUnitValuation a := by
    refine le_trans ?_ hle.2
    rw [map_div₀, map_pow, htop]
    exact Finset.le_sup (f := normalizedCubicMinor D (S.w d) (S.δ d) a) (Finset.mem_univ 0)
  have hn : S.w d (scaledDeletedRowMinor D S.δ0 a 0 / a 0 ^ 3) ≤ normalizedBracketSup D S.projectedUnitValuation a := by
    have e : scaledDeletedRowMinor D S.δ0 a 0 / a 0 ^ 3 = scaledDeletedRowMinor D (S.δ d) a 0 / a 0 ^ 3 -
        (scaledDeletedRowMinor D (S.δ d) a 0 - scaledDeletedRowMinor D S.δ0 a 0) / a 0 ^ 3 := by ring
    rw [e]
    exact le_trans (Valuation.map_sub _ _ _) (max_le hm1 hE)
  have hfin : ∀ y : F, S.w d y ≤ normalizedBracketSup D S.projectedUnitValuation a →
      S.w d ((scaledDeletedRowMinor D S.δ0 a 0 / a 0 ^ 3) * ((scaledDeletedRowMinor D S.δ0 a 0 / a 0 ^ 3) - y)) ≤
        normalizedBracketSup D S.projectedUnitValuation a ^ 2 := by
    intro y hy
    rw [map_mul, pow_two]
    exact mul_le_mul' hn (le_trans (Valuation.map_sub _ _ _) (max_le hn hy))
  exact ⟨hfin _ (le_trans (val_bracket_div_mul_le_normalized_bracket_sup D (S.w d) a htop 1 3) hle.1),
    hfin _ (le_trans (val_bracket_div_mul_le_normalized_bracket_sup D (S.w d) a htop 2 3) hle.1)⟩

theorem ext_coeff_mem {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (g h : F) (Y : Γ) (hY : S.projectedUnitValuation h = Y)
    (hgh : S.projectedUnitValuation g < Y) (d : S.Dir) : S.w d g < Y := by
  subst hY
  have hh : S.projectedUnitValuation h ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hgh)
  by_cases hg : g = 0
  · rw [hg, map_zero]; exact zero_lt_iff.mpr hh
  apply lt_of_dim_lt_right hh
  rw [S.size]
  exact le_of_dim_eq_of_ord_le (by simpa using hg) hh (by rw [S.real2, S.real2]) hgh

theorem val_le_N_pow {F : Type} [Field F] (w : Valuation F Γ) (N P Q : F) (Y : Γ)
    (hPQ : w P < w Q) (h1 : w P * w Q ≤ Y) (h2 : w (Q * N) ≤ Y) (h3 : w (N ^ 2) ≤ Y) :
    w (N * (N - P)) ≤ Y ∧ w (N * (N - Q)) ≤ Y := by
  rw [map_mul] at h2
  rw [map_pow, sq] at h3
  constructor
  · rw [map_mul]
    refine le_trans (mul_le_mul_right (Valuation.map_sub w N P) _) ?_
    rw [mul_max]
    refine max_le h3 ?_
    rcases le_or_gt (w N) (w Q) with h | h
    · calc w N * w P ≤ w Q * w P := mul_le_mul_left h _
        _ = w P * w Q := mul_comm _ _
        _ ≤ Y := h1
    · exact le_trans (mul_le_mul_right (le_of_lt (lt_trans hPQ h)) _) h3
  · rw [map_mul]
    refine le_trans (mul_le_mul_right (Valuation.map_sub w N Q) _) ?_
    rw [mul_max]
    exact max_le h3 (by rw [mul_comm]; exact h2)

theorem ext_poly_eval_zero {K F : Type} [Field K] [Field F] [Algebra K F]
    (v : Valuation F Γ) (a : Fin 4 → F) (z : K) (t : Γ) (hz : v (algebraMap K F z) = 1)
    (ht : ∀ i, v (a i) = t) (q : Fin 3 × Bool) (k : Fin 4) :
    v (selectedColumn a (algebraMap K F z) q k) = t := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s <;> fin_cases k <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, map_mul, hz, ht]

theorem quartic_eval_zeta_eq {F : Type} [Field F] (a : Fin 4 → F) (ζ : F)
    (q : Fin 3 × Bool) (hq : q.1 ≠ 2) (k : Fin 4) : ∃ j, selectedColumn a ζ q k = a j := by
  obtain ⟨i, s⟩ := q
  fin_cases i
  · cases s <;> fin_cases k <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]
  · cases s <;> fin_cases k <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]
  · exact absurd rfl hq

theorem ext_root_val_unique {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (a : Fin 4 → F) (z : K) (t : Γ)
    (hz : v (algebraMap K F z) = 1) (ht : ∀ i, v (a i) = t) (q : Fin 3 × Bool)
    (hq : q.1 ≠ 2) :
    (v (derivativeBracket D a 2 3 / (a 2 * a 3)) ≤ normalizedBracketPairMax D v (selectedColumn a (algebraMap K F z) q) ∧
      (derivativeBracket D (selectedColumn a (algebraMap K F z) q) 1 3 /
               (selectedColumn a (algebraMap K F z) q 1 * selectedColumn a (algebraMap K F z) q 3) =
               derivativeBracket D a 1 3 / (a 1 * a 3) ∨
        derivativeBracket D (selectedColumn a (algebraMap K F z) q) 1 3 /
          (selectedColumn a (algebraMap K F z) q 1 * selectedColumn a (algebraMap K F z) q 3) =
          -(derivativeBracket D a 1 3 / (a 1 * a 3)))) ∨
    (v (derivativeBracket D a 1 3 / (a 1 * a 3)) ≤ normalizedBracketPairMax D v (selectedColumn a (algebraMap K F z) q) ∧
      (derivativeBracket D (selectedColumn a (algebraMap K F z) q) 1 3 /
               (selectedColumn a (algebraMap K F z) q 1 * selectedColumn a (algebraMap K F z) q 3) =
               derivativeBracket D a 2 3 / (a 2 * a 3) ∨
        derivativeBracket D (selectedColumn a (algebraMap K F z) q) 1 3 /
          (selectedColumn a (algebraMap K F z) q 1 * selectedColumn a (algebraMap K F z) q 3) =
          -(derivativeBracket D a 2 3 / (a 2 * a 3)))) := by
  have hCoeffVal3 := val_bracket_div_sq_le_normalized_bracket_pair_max D v a z t hz ht q
  have e : ∀ i j, v (derivativeBracket D a i j / (a i * a j)) = v (derivativeBracket D a i j) / t ^ 2 := by
    intro i j; rw [map_div₀, map_mul, ht, ht, sq]
  obtain ⟨i, s⟩ := q
  fin_cases i
  · left
    refine ⟨by rw [e]; simpa using hCoeffVal3, ?_⟩
    cases s
    · left; simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, derivativeBracket]
    · right; simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, derivativeBracket]; ring
  · right
    refine ⟨by rw [e]; simpa using hCoeffVal3, ?_⟩
    cases s
    · left; simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, derivativeBracket]
    · right; simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, derivativeBracket]; ring
  · exact absurd rfl hq

theorem lambda_coeff_identity {F : Type} [Field F] (la m m0 a0 c1 c2 thirdCoeff : F) (ha0 : a0 ≠ 0)
    (h1 : c1 ≠ 0) (h2 : c2 ≠ 0) (h3 : thirdCoeff ≠ 0) :
    la * (m / (c1 * c2 * thirdCoeff)) * (c2 ^ 8 / (c1 ^ 4 * thirdCoeff ^ 4)) =
      la * ((c2 / c1) ^ 4 * (c2 / thirdCoeff) ^ 4 * (a0 / c1) * (a0 / c2) * (a0 / thirdCoeff)) * (m0 / a0 ^ 3) +
        la * ((c2 / c1) ^ 4 * (c2 / thirdCoeff) ^ 4 * (a0 / c1) * (a0 / c2) * (a0 / thirdCoeff)) *
          ((m - m0) / a0 ^ 3) := by
  field_simp
  ring

theorem step_unique_root (translationBound2 : DyadicOcticApproximationBounds) (choiceAxiom : Choice) (nondegeneracy4 : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X) (ho : IsSelectionBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) (hB : X ^ 2 = normalizedBracketSup D S.projectedUnitValuation a ^ 4)
    (hO : ∀ i j, S.projectedUnitValuation (a i - a j) < maxCoordValuation S.projectedUnitValuation a) (hC : ∀ d q, ¬ firstPairMaxRatio (S.w d) (selectedColumn a (algebraMap K F z) q) < 1)
    (hN : S.projectedUnitValuation ((scaledDeletedRowMinor D S.δ0 a 0 / a 0 ^ 3) ^ 2 + (derivativeBracket D a 1 3 / (a 1 * a 3)) * (derivativeBracket D a 2 3 / (a 2 * a 3))) < normalizedBracketSup D S.projectedUnitValuation a ^ 2)
    (hM : ∀ q : Fin 3 × Bool, q.1 ≠ 2 → ∀ k,
      S.projectedUnitValuation (scaledDeletedRowMinor D S.δ0 (selectedColumn a (algebraMap K F z) q) k - scaledDeletedRowMinor D S.δ0 a 0) < normalizedBracketSup D S.projectedUnitValuation a * maxCoordValuation S.projectedUnitValuation a ^ 3)
    (hF : S.projectedUnitValuation (derivativeBracket D a 1 3 / (a 1 * a 3)) = normalizedBracketSup D S.projectedUnitValuation a ∧ S.projectedUnitValuation (derivativeBracket D a 2 3 / (a 2 * a 3)) = normalizedBracketSup D S.projectedUnitValuation a ∧ S.projectedUnitValuation ((derivativeBracket D a 1 3 / (a 1 * a 3)) - (derivativeBracket D a 2 3 / (a 2 * a 3))) = normalizedBracketSup D S.projectedUnitValuation a)
    (hE : ∀ d, normalizedBracketSup D (S.w d) a = max (S.w d (derivativeBracket D a 1 3 / (a 1 * a 3))) (S.w d (derivativeBracket D a 2 3 / (a 2 * a 3)))) :
    ∀ d (q : Fin 3 × Bool), q.1 ≠ 2 → IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) q) → S.w d ((scaledDeletedRowMinor D S.δ0 a 0 / a 0 ^ 3) * ((scaledDeletedRowMinor D S.δ0 a 0 / a 0 ^ 3) - (derivativeBracket D a 1 3 / (a 1 * a 3)))) ≤ normalizedBracketSup D S.projectedUnitValuation a ^ 2 ∧ S.w d ((scaledDeletedRowMinor D S.δ0 a 0 / a 0 ^ 3) * ((scaledDeletedRowMinor D S.δ0 a 0 / a 0 ^ 3) - (derivativeBracket D a 2 3 / (a 2 * a 3)))) ≤ normalizedBracketSup D S.projectedUnitValuation a ^ 2 := by
  intro d q hq hR
  have hEqualVal : ∀ i, S.projectedUnitValuation (a i) = maxCoordValuation S.projectedUnitValuation a := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.projectedUnitValuation (a i))
    have hk' : maxCoordValuation S.projectedUnitValuation a = S.projectedUnitValuation (a k) := hk
    intro i
    rw [hk']
    apply Valuation.map_eq_of_sub_lt
    rw [← hk']; exact hO i k
  have htd := dir_val_eq_max_coord_valuation_of_projected_sub_lt S a hO d
  have hu0 := val_algebra_map_eq_one_of_pow_eight_eq_neg_one S.projectedUnitValuation z hz
  have hud := val_algebra_map_eq_one_of_pow_eight_eq_neg_one (S.w d) z hz
  have h2 : S.w d 2 < 1 := by
    by_cases hTwoSmall2 : S.w d (2 : F) = 0
    · rw [hTwoSmall2]; exact zero_lt_one
    have h0 : S.projectedUnitValuation (2 : F) < 1 := by simpa using S.small
    have hTwoNeZero7 : (2 : F) ≠ 0 := fun h => hTwoSmall2 (by rw [h, map_zero])
    apply lt_of_dim_lt_right one_ne_zero
    rw [S.size]
    have := le_of_dim_eq_of_ord_le (γ := S.projectedUnitValuation (2 : F)) (γ' := S.projectedUnitValuation 1) (by simpa using hTwoNeZero7)
      (by simp) (by rw [S.real2, S.real2]) (by simpa using h0)
    simpa using this
  have hTwoSmall2 : S.projectedUnitValuation (2 : F) < 1 := by simpa using S.small
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hRepresentation10 := choiceAxiom K F D (S.w d) (S.δ d) a (algebraMap K F z) h2 (S.ap d) hz' hs q
  have hValSpec := ext_root_val_unique D (S.w d) a z (maxCoordValuation (S.w d) a) hud htd q hq
  have hRel := quartic_eval_zeta_eq a (algebraMap K F z) q hq
  have hc0 := ext_poly_eval_zero S.projectedUnitValuation a z (maxCoordValuation S.projectedUnitValuation a) hu0 hEqualVal q
  have hcd := ext_poly_eval_zero (S.w d) a z (maxCoordValuation (S.w d) a) hud htd q
  have hSecond := (coeff_val_le_root D (S.w d) a z hud q).2
  have hFactorNeZero10 := (coeff_val_le_root D S.projectedUnitValuation a z hu0 q).2
  have hCoordDiffLt := hM q hq 0
  have hxb := ht.1.2.2.2 d
  set ζ := algebraMap K F z with hζ
  set c := selectedColumn a ζ q with hcAux
  set t0 := maxCoordValuation S.projectedUnitValuation a with hNeZero99
  set t := maxCoordValuation (S.w d) a with hTMul
  set e0 := normalizedBracketSup D S.projectedUnitValuation a with he0
  set A := derivativeBracket D a 1 3 / (a 1 * a 3) with hA
  set C := derivativeBracket D a 2 3 / (a 2 * a 3) with hCEq
  set N := scaledDeletedRowMinor D S.δ0 a 0 / a 0 ^ 3 with hNDef17
  have hDc : NondegenerateSolution D c := hRepresentation10.1
  have hNormCZero : maxCoordValuation S.projectedUnitValuation c = t0 := val_mul_const_eq _ _ _ hc0
  have hNormCd : maxCoordValuation (S.w d) c = t := val_mul_const_eq _ _ _ hcd
  have htZeroNe : t0 ≠ 0 := by rw [← hEqualVal 0]; simpa using hs.ne 0
  have htNe : t ≠ 0 := by rw [← htd 0]; simpa using hs.ne 0
  have heNeZero2 : e0 ≠ 0 := by
    intro h0
    apply ht.1.1
    have : X ^ 2 = 0 := by rw [hB, h0]; simp
    exact (pow_eq_zero_iff two_ne_zero).mp this
  have hzb : primaryBoundSquared D (S.w d) (S.δ d) c ≤ (e0 ^ 2) ^ 2 := by
    rw [← pow_mul, ← hB, ← (hRepresentation10.2 hR).1]; exact hxb
  have hR' := hR
  unfold IsAdmissibleBlock at hR'
  rw [if_neg (hC d q)] at hR'
  obtain ⟨-, hnb, hnn, -⟩ := hR'
  have hem : firstPairMaxRatio (S.w d) c = 1 := by
    unfold firstPairMaxRatio; rw [hcd, hcd, max_self, hNormCd]; exact div_self htNe
  have hSqLeD : (normalizedBracketPairMax D (S.w d) c * normalizedBracketSup D (S.w d) c) ^ 2 ≤ primaryBoundSquared D (S.w d) (S.δ d) c := by
    unfold primaryBoundSquared; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hSymbolSqLePrimary : S.w d (weightedSymbol D (S.δ d) c) ^ 2 ≤ primaryBoundSquared D (S.w d) (S.δ d) c := by
    unfold primaryBoundSquared
    rw [if_pos (by rw [hem, one_pow]; exact hnb)]
    exact le_max_right _ _
  have sq_le : ∀ x y : Γ, x ^ 2 ≤ y ^ 2 → x ≤ y := fun x y h =>
    (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp h
  have hProdLe : normalizedBracketPairMax D (S.w d) c * normalizedBracketSup D (S.w d) c ≤ e0 ^ 2 := sq_le _ _ (le_trans hSqLeD hzb)
  have hSymbolLe : S.w d (weightedSymbol D (S.δ d) c) ≤ e0 ^ 2 := sq_le _ _ (le_trans hSymbolSqLePrimary hzb)
  have hFactorMax : normalizedBracketSup D (S.w d) c = max (S.w d A) (S.w d C) := by rw [hSecond]; exact hE d
  have hY : S.projectedUnitValuation (A * A) = e0 ^ 2 := by rw [map_mul, hF.1, sq]
  set la := derivativeBracket D c 1 3 / (c 1 * c 3) with hla
  obtain ⟨P, Q, hPQ, hQVal, hSignCases⟩ : ∃ P Q : F, ((P = C ∧ Q = A) ∨ (P = A ∧ Q = C)) ∧
      S.w d P ≤ normalizedBracketPairMax D (S.w d) c ∧ (la = Q ∨ la = -Q) := by
    rcases hValSpec with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨C, A, Or.inl ⟨rfl, rfl⟩, h1, h2⟩
    · exact ⟨A, C, Or.inr ⟨rfl, rfl⟩, h1, h2⟩
  have hValEq77 : S.projectedUnitValuation Q = e0 := by
    rcases hPQ with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact hF.1
    · exact hF.2.1
  have hLaVal2 : S.projectedUnitValuation la = e0 := by
    rcases hSignCases with h | h <;> rw [h]
    · exact hValEq77
    · rw [Valuation.map_neg]; exact hValEq77
  have hLaQ : S.w d la = S.w d Q := by
    rcases hSignCases with h | h <;> rw [h]
    rw [Valuation.map_neg]
  have hmax : max (S.w d A) (S.w d C) = max (S.w d P) (S.w d Q) := by
    rcases hPQ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact max_comm _ _
    · rfl
  have hlt : S.w d P < S.w d Q := by
    have h := lt_of_le_of_lt hQVal hnn
    rw [hFactorMax, hmax] at h
    rcases max_choice (S.w d P) (S.w d Q) with hm | hm
    · rw [hm] at h; exact absurd h (lt_irrefl _)
    · rw [hm] at h; exact h
  have hPQProductLe : S.w d P * S.w d Q ≤ e0 ^ 2 := by
    refine le_trans (mul_le_mul' hQVal ?_) hProdLe
    rw [hFactorMax, hmax]; exact le_max_right _ _
  have hN2 : S.w d (N ^ 2) ≤ e0 ^ 2 := by
    have hNormEq42 := ext_coeff_mem S _ (A * A) _ hY hN d
    have hAC : S.w d (A * C) = S.w d P * S.w d Q := by
      rw [map_mul]
      rcases hPQ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact mul_comm _ _
      · rfl
    have e : N ^ 2 = (N ^ 2 + A * C) - A * C := by ring
    rw [e]
    refine le_trans (Valuation.map_sub _ _ _) (max_le (le_of_lt hNormEq42) ?_)
    rw [hAC]; exact hPQProductLe
  have hdiff : ∀ j k, S.projectedUnitValuation (c j - c k) < t0 := by
    intro j k
    obtain ⟨j', hj⟩ := hRel j
    obtain ⟨k', hk⟩ := hRel k
    rw [hj, hk]; exact hO j' k'
  have hValEqMax3 : ∀ i, S.projectedUnitValuation (c i) = maxCoordValuation S.projectedUnitValuation c := fun i => by rw [hNormCZero, hc0]
  have hBaseDefectNe : normalizedBracketSup D S.projectedUnitValuation c ≠ 0 := by rw [hFactorNeZero10]; exact heNeZero2
  have hRatioClose : S.projectedUnitValuation (c 2 / c 3 - 1) < 1 := by
    have e : c 2 / c 3 - 1 = (c 2 - c 3) / c 3 := by rw [sub_div, div_self (hDc.ne 3)]
    rw [e, map_div₀, hc0 3, div_lt_one₀ (zero_lt_iff.mpr htZeroNe)]
    exact hdiff 2 3
  have hRatioLt7 : normalizedOcticDifference S.projectedUnitValuation c < 1 := by
    unfold normalizedOcticDifference octicDifference
    rw [hNormCZero, div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero _ htZeroNe)), ← geom_sum₂_mul, map_mul]
    calc _ ≤ t0 ^ 7 * S.projectedUnitValuation (c 0 - c 1) := by
          apply mul_le_mul_left ?_ _
          apply Valuation.map_sum_le
          intro i hi
          rw [map_mul, map_pow, map_pow, hc0, hc0, ← pow_add]
          rw [Finset.mem_range] at hi
          exact le_of_eq (congrArg _ (by omega))
      _ < t0 ^ 7 * t0 := mul_lt_mul_of_pos_left (hdiff 0 1) (zero_lt_iff.mpr (pow_ne_zero _ htZeroNe))
      _ = t0 ^ 8 := (pow_succ t0 7).symm
  have hDE := height_root_val_lt translationBound2 D S.projectedUnitValuation S.δ0 hTwoSmall2 S.generatorPencil2 c hDc.eq hDc.ne hDc.off.1 hValEqMax3 hRatioClose
    hBaseDefectNe
  have hDF := (ext_poly_sep S d c hDc.ne hValEqMax3 hBaseDefectNe hRatioLt7).2
  rw [hFactorNeZero10] at hDE hDF
  set hNotBothLt2 := la * (scaledDeletedRowMinor D S.δ0 c 0 / (c 1 * c 2 * c 3)) * (c 2 ^ 8 / (c 1 ^ 4 * c 3 ^ 4)) with hFactorNeZero11
  have hg2 : S.projectedUnitValuation (weightedSymbol D (S.δ d) c + hNotBothLt2) < e0 ^ 2 := by
    have e : weightedSymbol D (S.δ d) c + hNotBothLt2 =
        (weightedSymbol D (S.δ d) c - weightedSymbol D S.δ0 c) + (weightedSymbol D S.δ0 c + hNotBothLt2) := by ring
    rw [e]; exact Valuation.map_add_lt _ hDF hDE
  have hPlaceBound10 : S.w d hNotBothLt2 ≤ e0 ^ 2 := by
    have hBound := ext_coeff_mem S _ (A * A) _ hY hg2 d
    have e : hNotBothLt2 = (weightedSymbol D (S.δ d) c + hNotBothLt2) - weightedSymbol D (S.δ d) c := by ring
    rw [e]; exact le_trans (Valuation.map_sub _ _ _) (max_le (le_of_lt hBound) hSymbolLe)
  set U := (c 2 / c 1) ^ 4 * (c 2 / c 3) ^ 4 * (a 0 / c 1) * (a 0 / c 2) * (a 0 / c 3) with hU
  set E := la * U * ((scaledDeletedRowMinor D S.δ0 c 0 - scaledDeletedRowMinor D S.δ0 a 0) / a 0 ^ 3) with hSupEq11
  have hScaleInv : ∀ (v : Valuation F Γ) (s : Γ), s ≠ 0 → (∀ k, v (c k) = s) → v (a 0) = s →
      v U = 1 := by
    intro v s hs0 hcs haZero
    simp only [hU, map_mul, map_pow, map_div₀, hcs, haZero, div_self hs0, one_pow, mul_one]
  have key : hNotBothLt2 = la * U * N + E :=
    lambda_coeff_identity la _ _ (a 0) (c 1) (c 2) (c 3) (hs.ne 0) (hDc.ne 1) (hDc.ne 2) (hDc.ne 3)
  have hDeltaQuotLt : S.projectedUnitValuation E < e0 ^ 2 := by
    rw [hSupEq11, map_mul, map_mul, hScaleInv S.projectedUnitValuation t0 htZeroNe hc0 (hEqualVal 0), mul_one, hLaVal2, sq]
    apply mul_lt_mul_of_pos_left _ (zero_lt_iff.mpr heNeZero2)
    rw [map_div₀, map_pow, hEqualVal 0, div_lt_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ htZeroNe))]
    exact hCoordDiffLt
  have hQNLe : S.w d (Q * N) ≤ e0 ^ 2 := by
    have hDerivRelation2 := ext_coeff_mem S E (A * A) _ hY hDeltaQuotLt d
    have h : S.w d (la * U * N) ≤ e0 ^ 2 := by
      have e : la * U * N = hNotBothLt2 - E := by rw [key]; ring
      rw [e]; exact le_trans (Valuation.map_sub _ _ _) (max_le hPlaceBound10 (le_of_lt hDerivRelation2))
    rwa [map_mul, map_mul, hScaleInv (S.w d) t htNe hcd (htd 0), mul_one, hLaQ, ← map_mul] at h
  have hfin := val_le_N_pow (S.w d) N P Q (e0 ^ 2) hlt hPQProductLe hQNLe hN2
  rcases hPQ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hfin.2, hfin.1⟩
  · exact hfin

namespace Auxiliary26

theorem val_delta_le_one {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : IsApproximateDerivation2 2 w δ)
    (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    w (δ (g / h) / (g / h) - (δ g / g - δ h / h)) ≤ w 2 := by
  have hm := hap.mul (g / h) h
  rw [div_mul_cancel₀ g hh, map_div₀, div_mul_cancel₀ _ ((map_ne_zero w).mpr hh)] at hm
  have hgNe : w g ≠ 0 := (map_ne_zero w).mpr hg
  have key : δ (g / h) / (g / h) - (δ g / g - δ h / h) =
      -((δ g - g / h * δ h - h * δ (g / h)) / g) := by
    field_simp
    ring
  rw [key, Valuation.map_neg, map_div₀, div_le_iff₀ (zero_lt_iff.mpr hgNe)]
  simpa using hm

theorem ext_deriv_val_eq {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) (hNonzero : ∀ i, c i ≠ 0) :
    4 * symbol D δ (c 2 / c 3) (c 1 / c 3) * (c 1 * c 2 * c 3) - scaledDeletedRowMinor D δ c 0 =
      4 * (c 1 * c 2 * c 3) *
        ((δ (c 2 / c 3) / (c 2 / c 3) - (δ (c 2) / c 2 - δ (c 3) / c 3)) *
            (derivativeBracket D c 3 1 / (c 1 * c 3)) -
          (δ (c 1 / c 3) / (c 1 / c 3) - (δ (c 1) / c 1 - δ (c 3) / c 3)) *
            (derivativeBracket D c 3 2 / (c 2 * c 3))) := by
  have h1 := hNonzero 1
  have h2 := hNonzero 2
  have h3 := hNonzero 3
  have hSuccAboveZero : (Fin.succAbove (0 : Fin 4) 0) = 1 := rfl
  have hSuccAboveOne : (Fin.succAbove (0 : Fin 4) 1) = 2 := rfl
  have hSuccAboveTwo : (Fin.succAbove (0 : Fin 4) 2) = 3 := rfl
  simp only [scaledDeletedRowMinor, deletedRowDerivativeMinor, symbol, derivativeBracket, Derivation.leibniz_div, smul_eq_mul, Matrix.det_fin_three,
    Matrix.of_apply, Function.comp_apply, hSuccAboveZero, hSuccAboveOne, hSuccAboveTwo, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  field_simp
  ring

theorem ext_deriv_val_ne {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F)
    (hc : ∀ i, w (c i) = maxCoordValuation w c) (i j : Fin 4) :
    w (derivativeBracket D c i j / (c j * c i)) ≤ normalizedBracketSup D w c := by
  have hle : w (derivativeBracket D c i j) ≤ Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D c q.1 q.2) :=
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D c q.1 q.2)) (Finset.mem_univ (i, j))
  rw [normalizedBracketSup, Valuation.map_div, Valuation.map_mul, hc, hc, ← sq, div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul' hle le_rfl

theorem ext_deriv_val_lt {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : IsApproximateDerivation2 2 w δ) (c : Fin 4 → F) (hNonzero : ∀ i, c i ≠ 0)
    (hc : ∀ i, w (c i) = maxCoordValuation w c) :
    w (4 * symbol D δ (c 2 / c 3) (c 1 / c 3) * (c 1 * c 2 * c 3) - scaledDeletedRowMinor D δ c 0) ≤
      w 8 * normalizedBracketSup D w c * maxCoordValuation w c ^ 3 := by
  have hA := val_delta_le_one w δ hap (c 2) (c 3) (hNonzero 2) (hNonzero 3)
  have hB := val_delta_le_one w δ hap (c 1) (c 3) (hNonzero 1) (hNonzero 3)
  have hX1 := ext_deriv_val_ne D w c hc 3 1
  have hX2 := ext_deriv_val_ne D w c hc 3 2
  have hP : w (c 1 * c 2 * c 3) = maxCoordValuation w c ^ 3 := by
    rw [Valuation.map_mul, Valuation.map_mul, hc, hc, hc, pow_three, mul_assoc]
  have hMulLe33 : w 8 = w 4 * w 2 := by
    rw [← Valuation.map_mul]; norm_num
  rw [ext_deriv_val_eq D δ c hNonzero, Valuation.map_mul, Valuation.map_mul, hP]
  have hS : w ((δ (c 2 / c 3) / (c 2 / c 3) - (δ (c 2) / c 2 - δ (c 3) / c 3)) *
            (derivativeBracket D c 3 1 / (c 1 * c 3)) -
          (δ (c 1 / c 3) / (c 1 / c 3) - (δ (c 1) / c 1 - δ (c 3) / c 3)) *
            (derivativeBracket D c 3 2 / (c 2 * c 3))) ≤ w 2 * normalizedBracketSup D w c := by
    apply Valuation.map_sub_le
    · rw [Valuation.map_mul]; exact mul_le_mul' hA hX1
    · rw [Valuation.map_mul]; exact mul_le_mul' hB hX2
  calc w 4 * maxCoordValuation w c ^ 3 * _ ≤ w 4 * maxCoordValuation w c ^ 3 * (w 2 * normalizedBracketSup D w c) := mul_le_mul' le_rfl hS
    _ = w 8 * normalizedBracketSup D w c * maxCoordValuation w c ^ 3 := by rw [hMulLe33]; ac_rfl

theorem symbol_pow_eight_sub_one_eq {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (hMulLe33 : (8 : F) ≠ 0) (h0 : δ 0 = 0) (B h : F)
    (hB : B ≠ 0) (hh : h ≠ 0) :
    (B ^ 8 - 1) * symbol D δ (B ^ 8 - 1) h / 2 =
      4 * B ^ 8 * symbol D δ B h + (δ (B ^ 8 - 1) / 2 - 4 * B ^ 7 * δ B) * (D h / h) := by
  have hD : D (B ^ 8 - 1) = 8 * B ^ 7 * D B := by
    rw [map_sub, Derivation.leibniz_pow, Derivation.map_one_eq_zero]
    simp [nsmul_eq_mul, smul_eq_mul]
    ring
  have h2 : (2 : F) ≠ 0 := by
    intro h2
    apply hMulLe33
    rw [show (8 : F) = 2 * 4 by norm_num, h2, zero_mul]
  by_cases hg : B ^ 8 - 1 = 0
  · have hDerivZero21 : D B = 0 := by
      have h7 : (8 : F) * B ^ 7 ≠ 0 := mul_ne_zero hMulLe33 (pow_ne_zero _ hB)
      have : 8 * B ^ 7 * D B = 0 := by rw [← hD, hg, map_zero]
      exact (mul_eq_zero.mp this).resolve_left h7
    rw [hg, h0]
    unfold symbol
    rw [hDerivZero21]
    field_simp
    ring
  · unfold symbol
    rw [hD]
    field_simp
    ring

theorem weighted_symbol_eq_of_octic_relation {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) (hMulLe33 : (8 : F) ≠ 0) (h0 : δ 0 = 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hNonzero : ∀ i, c i ≠ 0) :
    weightedSymbol D δ c = (c 3 / c 1) ^ 4 * lam D c * (4 * (c 2 / c 3) ^ 8 * symbol D δ (c 2 / c 3) (c 1 / c 3) +
      (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3)) * lam D c) := by
  have h1 := hNonzero 1
  have h2 := hNonzero 2
  have h3 := hNonzero 3
  have hbe : octicDifference c = c 3 ^ 8 * ((c 2 / c 3) ^ 8 - 1) := by
    unfold octicDifference
    field_simp
    linear_combination heq
  have hLamLe10 : lam D c = D (c 1 / c 3) / (c 1 / c 3) := by
    unfold lam derivativeBracket
    rw [Derivation.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
  have key := symbol_pow_eight_sub_one_eq D δ hMulLe33 h0 (c 2 / c 3) (c 1 / c 3)
    (div_ne_zero h2 h3) (div_ne_zero h1 h3)
  rw [← hLamLe10] at key
  rw [← key]
  unfold weightedSymbol
  rw [hbe, mul_div_cancel_left₀ _ (pow_ne_zero 8 h3)]
  field_simp

theorem val_natCast_le_one2 {F : Type} [Field F] (w : Valuation F Γ) (n : ℕ) :
    w (n : F) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact w.map_add_le ih (le_of_eq w.map_one)

theorem val_nat_mul_pow_le_pow_seven {F : Type} [Field F] (w : Valuation F Γ) (x : F)
    (hx : 1 ≤ w x) (n k : ℕ) (hk : k ≤ 7) : w ((n : F) * x ^ k) ≤ w x ^ 7 := by
  rw [w.map_mul, w.map_pow]
  calc w (n : F) * w x ^ k ≤ 1 * w x ^ k :=
        mul_le_mul_of_nonneg_right (val_natCast_le_one2 w n) zero_le'
    _ = w x ^ k := one_mul _
    _ ≤ w x ^ 7 := pow_le_pow_right₀ hx hk

theorem val_sub_one_lt_one_of_pow_eight_sub_one_lt {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (B : F)
    (hB : w (B ^ 8 - 1) < 1) : w (B - 1) < 1 := by
  by_contra hx'
  have hx := not_lt.mp hx'
  set x := B - 1 with hxDef
  have hIdentity20 : x ^ 8 = (B ^ 8 - 1) - 2 * ((4 : ℕ) * x ^ 7 + (14 : ℕ) * x ^ 6 + (28 : ℕ) * x ^ 5
      + (35 : ℕ) * x ^ 4 + (28 : ℕ) * x ^ 3 + (14 : ℕ) * x ^ 2 + (4 : ℕ) * x ^ 1) := by
    rw [hxDef]; push_cast; ring
  have hpos : 0 < w x := lt_of_lt_of_le zero_lt_one hx
  have h7 : 0 < w x ^ 7 := pow_pos hpos 7
  have hQ : w ((4 : ℕ) * x ^ 7 + (14 : ℕ) * x ^ 6 + (28 : ℕ) * x ^ 5 + (35 : ℕ) * x ^ 4
      + (28 : ℕ) * x ^ 3 + (14 : ℕ) * x ^ 2 + (4 : ℕ) * x ^ 1) ≤ w x ^ 7 := by
    have t := val_nat_mul_pow_le_pow_seven w x hx
    refine w.map_add_le (w.map_add_le (w.map_add_le (w.map_add_le (w.map_add_le
      (w.map_add_le (t _ _ (by norm_num)) (t _ _ (by norm_num))) (t _ _ (by norm_num)))
      (t _ _ (by norm_num))) (t _ _ (by norm_num))) (t _ _ (by norm_num))) (t _ _ (by norm_num))
  have hPowSevenLe : w x ^ 7 ≤ w x ^ 8 := pow_le_pow_right₀ hx (by norm_num)
  have hOneLe : 1 ≤ w x ^ 8 := one_le_pow₀ hx
  have hPolyBound : w (2 * ((4 : ℕ) * x ^ 7 + (14 : ℕ) * x ^ 6 + (28 : ℕ) * x ^ 5 + (35 : ℕ) * x ^ 4
      + (28 : ℕ) * x ^ 3 + (14 : ℕ) * x ^ 2 + (4 : ℕ) * x ^ 1)) < w x ^ 8 := by
    rw [w.map_mul]
    calc _ ≤ w 2 * w x ^ 7 := mul_le_mul_of_nonneg_left hQ zero_le'
      _ < w x ^ 7 := mul_lt_of_lt_one_left h7 h2
      _ ≤ w x ^ 8 := hPowSevenLe
  have hlt : w (x ^ 8) < w x ^ 8 := by
    rw [hIdentity20]
    exact w.map_sub_lt (lt_of_lt_of_le hB hOneLe) hPolyBound
  rw [w.map_pow] at hlt
  exact lt_irrefl _ hlt

theorem val_two_lt_one {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (hTwoSmall2 : (2 : F) ≠ 0)
    (B u : F) (T : Γ) (hB1 : w (B - 1) < 1)
    (hr : w (u - (B ^ 4 - 1)) ≤ max (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1)))) :
    (w u * T ^ 2) ^ 2 ≤
      max (T ^ 4 * w (B ^ 8 - 1) ^ 2 / max (w (B ^ 8 - 1)) (w 4)) ((w 2 * T ^ 2) ^ 2) := by
  have hB : w B = 1 := by
    have := w.map_one_add_of_lt hB1
    rwa [add_sub_cancel] at this
  have hPowSub : ∀ k : ℕ, w (B ^ k - 1) ≤ 1 := fun k => by
    refine (w.map_sub _ _).trans (max_le ?_ ?_) <;> simp [hB]
  have h4 : w 4 = w 2 ^ 2 := by
    rw [show (4 : F) = 2 ^ 2 by norm_num, w.map_pow]
  set valueTwo := w 2 with hScaledEq7
  set s := w (B ^ 2 - 1) with hs
  set t := w (B ^ 4 - 1) with ht
  set n := w (B ^ 8 - 1) with hn
  have hs1 : s ≤ 1 := hPowSub 2
  have hnt : n ≤ t := by
    have e : B ^ 8 - 1 = (B ^ 4 - 1) * (B ^ 4 + 1) := by ring
    have hFourthAddLe : w (B ^ 4 + 1) ≤ 1 := by
      refine (w.map_add _ _).trans (max_le ?_ ?_) <;> simp [hB]
    rw [hn, e, w.map_mul]
    simpa using mul_le_mul_right hFourthAddLe t
  have hRhoLe : valueTwo ≤ 1 := h2.le
  have hTwoB : w (2 * (B ^ 2 - 1)) ≤ valueTwo := by
    rw [w.map_mul]; simpa using mul_le_mul_right hs1 valueTwo
  have hFourLe3 : w 4 ≤ valueTwo := by
    rw [h4, pow_two]; simpa using mul_le_mul_right hRhoLe valueTwo
  have hu : w u ≤ max (w (u - (B ^ 4 - 1))) t := by
    have := w.map_add (u - (B ^ 4 - 1)) (B ^ 4 - 1)
    rwa [sub_add_cancel] at this
  rcases le_or_gt t valueTwo with hc | hc
  · have hum : w u ≤ valueTwo :=
      hu.trans (max_le (hr.trans (max_le hTwoB (max_le hFourLe3 (hnt.trans hc)))) hc)
    refine le_max_of_le_right ?_
    exact pow_le_pow_left' (mul_le_mul_left hum _) 2
  · have hNeZero99 : t ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le' hc)
    have htSq : t ^ 2 ≤ n := by
      have e : (B ^ 4 - 1) ^ 2 = (B ^ 8 - 1) - 2 * (B ^ 4 - 1) := by ring
      have h1 : t ^ 2 ≤ max n (valueTwo * t) := by
        have := w.map_sub (B ^ 8 - 1) (2 * (B ^ 4 - 1))
        rwa [← e, w.map_pow, w.map_mul] at this
      rcases le_max_iff.mp h1 with h | h
      · exact h
      · exfalso
        have h' := mul_le_mul_left h t⁻¹
        rw [pow_two, mul_inv_cancel_right₀ hNeZero99, mul_inv_cancel_right₀ hNeZero99] at h'
        exact absurd h' (not_le.mpr hc)
    have hnPos21 : n ≠ 0 := by
      intro h0; rw [h0] at htSq
      exact hNeZero99 (pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm htSq zero_le'))
    have hmax : max n (w 4) = n := by
      refine max_eq_left ?_
      rw [h4]; exact (pow_le_pow_left' hc.le 2).trans htSq
    have hut : w u ≤ t :=
      hu.trans (max_le (hr.trans (max_le (hTwoB.trans hc.le)
        (max_le (hFourLe3.trans hc.le) hnt))) le_rfl)
    refine le_max_of_le_left ?_
    rw [hmax, pow_two n, ← mul_assoc, mul_div_cancel_right₀ _ hnPos21]
    calc (w u * T ^ 2) ^ 2 ≤ (t * T ^ 2) ^ 2 := pow_le_pow_left' (mul_le_mul_left hut _) 2
      _ = T ^ 4 * t ^ 2 := by rw [mul_pow, ← pow_mul]; exact mul_comm _ _
      _ ≤ T ^ 4 * n := mul_le_mul_right htSq _

theorem charZero_root_simple {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (n : ℕ) (hn : n ≠ 0) : (n : F) ≠ 0 := by
  intro h
  have h' : algebraMap K F (n : K) = algebraMap K F 0 := by rw [map_natCast, map_zero, h]
  exact (Nat.cast_ne_zero.mpr hn) ((algebraMap K F).injective h')

theorem mul_inv_le_of_le_mul {x y t : Γ} (ht : t ≠ 0) (h : x ≤ t * y) : x / t ≤ y := by
  rw [div_le_iff₀ (zero_lt_iff.mpr ht), mul_comm]
  exact h

theorem val_half_le {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) :
    w 8 ≤ w 2 := by
  have e : (8 : F) = 2 * (2 * 2) := by norm_num
  rw [e, map_mul, map_mul]
  exact mul_le_of_le_one_right' (mul_le_one' h2.le h2.le)

theorem height_disc_bound (translationBound2 : DyadicOcticApproximationBounds) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F)
    (h2 : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (hNonzero : ∀ i, c i ≠ 0) (hc : ∀ i, w (c i) = maxCoordValuation w c) (hb : normalizedOcticDifference w c < 1) :
    (w (lam D c * scaledDeletedRowMinor D δ c 0) / maxCoordValuation w c ^ 3) ^ 2 ≤ max (primaryBoundSquared D w δ c) ((w 2 * normalizedBracketSup D w c ^ 2) ^ 2) := by
  have hMulLe33 : (8 : F) ≠ 0 := by
    exact_mod_cast charZero_root_simple (K := K) (F := F) 8 (by norm_num)
  have hTwoSmall2 : (2 : F) ≠ 0 := by
    exact_mod_cast charZero_root_simple (K := K) (F := F) 2 (by norm_num)
  have h0 : δ 0 = 0 := by simpa using hap.add 0 0
  have hMaxNeZero3 : maxCoordValuation w c ≠ 0 := by rw [← hc 0]; exact (map_ne_zero w).mpr (hNonzero 0)
  have hRatioValOne2 : ∀ i j, w (c i / c j) = 1 := fun i j => by rw [map_div₀, hc, hc, div_self hMaxNeZero3]
  have hwB : w (c 2 / c 3) = 1 := hRatioValOne2 2 3
  have hRatioOne : w (c 3 / c 1) = 1 := hRatioValOne2 3 1
  have hTripleVal : w (c 1 * c 2 * c 3) = maxCoordValuation w c ^ 3 := by rw [map_mul, map_mul, hc, hc, hc, pow_three']
  have hbe : octicDifference c = c 3 ^ 8 * ((c 2 / c 3) ^ 8 - 1) := by
    rw [octicDifference, mul_sub, mul_one, ← mul_pow, mul_div_cancel₀ _ (hNonzero 3)]
    linear_combination heq
  have hnb : normalizedOcticDifference w c = w ((c 2 / c 3) ^ 8 - 1) := by
    rw [normalizedOcticDifference, hbe, map_mul, map_pow, hc 3, mul_comm, mul_div_assoc, div_self (pow_ne_zero 8 hMaxNeZero3),
      mul_one]
  have hem : firstPairMaxRatio w c = 1 := by rw [firstPairMaxRatio, hc, hc, max_self, div_self hMaxNeZero3]
  have hL : w (lam D c) ≤ normalizedBracketSup D w c := by
    rw [lam, map_div₀, map_mul, hc, hc, ← pow_two, normalizedBracketSup, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_left (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D c q.1 q.2))
      (Finset.mem_univ (3, 1))) _
  have hValMul8 : w (weightedSymbol D δ c) ^ 2 ≤ primaryBoundSquared D w δ c := by
    rw [primaryBoundSquared, if_pos (by rw [hem, one_pow]; exact hb)]
    exact le_max_right _ _
  have hz2 : octicPairingBoundTerm D w c ≤ primaryBoundSquared D w δ c := by
    rw [primaryBoundSquared]
    exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hpos : octicPairingBoundTerm D w c =
      normalizedBracketSup D w c ^ 4 * w ((c 2 / c 3) ^ 8 - 1) ^ 2 / max (w ((c 2 / c 3) ^ 8 - 1)) (w 4) := by
    rw [octicPairingBoundTerm, hem, hnb]
    simp only [one_pow, one_mul, mul_one]
  have hB1 := val_sub_one_lt_one_of_pow_eight_sub_one_lt w h2 (c 2 / c 3) (by rw [← hnb]; exact hb)
  have hr := (translationBound2 K F w δ h2 hap).2 (c 2 / c 3) hB1
  have hE := val_two_lt_one w h2 hTwoSmall2 (c 2 / c 3) _ (normalizedBracketSup D w c) hB1 hr
  have hC := weighted_symbol_eq_of_octic_relation D δ c hMulLe33 h0 heq hNonzero
  have hP3 := ext_deriv_val_lt D w δ hap c hNonzero hc
  have hP : w (weightedSymbol D δ c) =
      w (lam D c * (4 * (c 2 / c 3) ^ 8 * symbol D δ (c 2 / c 3) (c 1 / c 3) +
        (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3)) * lam D c)) := by
    rw [hC, map_mul, map_mul, map_mul, map_pow, hRatioOne, one_pow, one_mul]
  have hDiffEq17 : (c 2 / c 3) ^ 8 * (lam D c * scaledDeletedRowMinor D δ c 0) =
      c 1 * c 2 * c 3 * (lam D c * (4 * (c 2 / c 3) ^ 8 * symbol D δ (c 2 / c 3) (c 1 / c 3) +
        (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3)) * lam D c) -
        (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3)) * lam D c ^ 2) -
      (c 2 / c 3) ^ 8 * lam D c *
        (4 * symbol D δ (c 2 / c 3) (c 1 / c 3) * (c 1 * c 2 * c 3) - scaledDeletedRowMinor D δ c 0) := by
    ring
  have hx : w ((c 2 / c 3) ^ 8 * (lam D c * scaledDeletedRowMinor D δ c 0)) = w (lam D c * scaledDeletedRowMinor D δ c 0) := by
    rw [map_mul, map_pow, hwB, one_pow, one_mul]
  have h1 : w (lam D c * scaledDeletedRowMinor D δ c 0) ≤ max (maxCoordValuation w c ^ 3 * max (w (weightedSymbol D δ c))
      (w (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3)) * normalizedBracketSup D w c ^ 2))
      (normalizedBracketSup D w c * (w 8 * normalizedBracketSup D w c * maxCoordValuation w c ^ 3)) := by
    rw [← hx, hDiffEq17]
    refine le_trans (Valuation.map_sub _ _ _) (max_le_max ?_ ?_)
    · rw [map_mul, hTripleVal, hP]
      refine mul_le_mul_right (le_trans (Valuation.map_sub _ _ _) (max_le_max le_rfl ?_)) _
      rw [map_mul, map_pow]
      exact mul_le_mul_right (pow_le_pow_left' hL 2) _
    · rw [map_mul, map_mul, map_pow, hwB, one_pow, one_mul]
      exact mul_le_mul' hL hP3
  have hY : w (lam D c * scaledDeletedRowMinor D δ c 0) ≤ maxCoordValuation w c ^ 3 * max (w (weightedSymbol D δ c))
      (max (w (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3)) * normalizedBracketSup D w c ^ 2)
        (w 2 * normalizedBracketSup D w c ^ 2)) := by
    refine le_trans h1 (max_le ?_ ?_)
    · exact mul_le_mul_right (max_le_max le_rfl (le_max_left _ _)) _
    · have e : normalizedBracketSup D w c * (w 8 * normalizedBracketSup D w c * maxCoordValuation w c ^ 3) = maxCoordValuation w c ^ 3 * (w 8 * normalizedBracketSup D w c ^ 2) := by
        rw [pow_two]; ac_rfl
      rw [e]
      refine mul_le_mul_right (le_trans ?_ (le_trans (le_max_right _ _) (le_max_right _ _))) _
      exact mul_le_mul_left (val_half_le w h2) _
  refine le_trans (pow_le_pow_left' (mul_inv_le_of_le_mul (pow_ne_zero 3 hMaxNeZero3) hY) 2) ?_
  rcases max_choice (w (weightedSymbol D δ c))
      (max (w (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3)) * normalizedBracketSup D w c ^ 2)
        (w 2 * normalizedBracketSup D w c ^ 2)) with h | h <;> rw [h]
  · exact le_trans hValMul8 (le_max_left _ _)
  · rcases max_choice
        (w (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3)) * normalizedBracketSup D w c ^ 2)
        (w 2 * normalizedBracketSup D w c ^ 2) with h' | h' <;> rw [h']
    · exact le_trans hE (max_le_max (by rw [← hpos]; exact hz2) le_rfl)
    · exact le_max_right _ _

theorem ext_eval_val_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (g : F) (Y : Γ) (hY : Y ≠ 0)
    (hg : S.projectedUnitValuation g = Y) : S.w d 2 * S.w d g ^ 2 < Y ^ 2 := by
  have hg0 : g ≠ 0 := fun h => hY (by rw [← hg, h, map_zero])
  have hSqPos2 : Y ^ 2 ≠ 0 := pow_ne_zero 2 hY
  rw [← map_pow, ← map_mul]
  by_cases h0 : S.w d (2 * g ^ 2) = 0
  · rw [h0]; exact zero_lt_iff.mpr hSqPos2
  have hTwoNeZero7 : (2 : F) * g ^ 2 ≠ 0 := fun h => h0 (by rw [h, map_zero])
  have hDivPowLe : S.projectedUnitValuation (2 : F) < 1 := by simpa using S.small
  have hgp : S.projectedUnitValuation (g ^ 2) ≠ 0 := by simpa using pow_ne_zero 2 hg0
  apply lt_of_dim_lt_right hSqPos2
  rw [S.size]
  have e : Y ^ 2 = S.projectedUnitValuation (g ^ 2) := by rw [map_pow, hg]
  rw [e]
  apply le_of_dim_eq_of_ord_le (by simpa using hTwoNeZero7) hgp (by rw [S.real2, S.real2])
  rw [map_mul]
  calc S.projectedUnitValuation 2 * S.projectedUnitValuation (g ^ 2) < 1 * S.projectedUnitValuation (g ^ 2) :=
        mul_lt_mul_of_pos_right hDivPowLe (zero_lt_iff.mpr hgp)
    _ = S.projectedUnitValuation (g ^ 2) := one_mul _


theorem step_deriv_bound (translationBound2 : DyadicOcticApproximationBounds) (choiceAxiom : Choice) (nondegeneracy4 : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X) (ho : IsSelectionBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) (hB : X ^ 2 = normalizedBracketSup D S.projectedUnitValuation a ^ 4)
    (hO : ∀ i j, S.projectedUnitValuation (a i - a j) < maxCoordValuation S.projectedUnitValuation a) (hC : ∀ d q, ¬ firstPairMaxRatio (S.w d) (selectedColumn a (algebraMap K F z) q) < 1)
    (hF : S.projectedUnitValuation (derivativeBracket D a 1 3 / (a 1 * a 3)) = normalizedBracketSup D S.projectedUnitValuation a ∧ S.projectedUnitValuation (derivativeBracket D a 2 3 / (a 2 * a 3)) = normalizedBracketSup D S.projectedUnitValuation a ∧ S.projectedUnitValuation ((derivativeBracket D a 1 3 / (a 1 * a 3)) - (derivativeBracket D a 2 3 / (a 2 * a 3))) = normalizedBracketSup D S.projectedUnitValuation a)
    (hE : ∀ d, normalizedBracketSup D (S.w d) a = max (S.w d (derivativeBracket D a 1 3 / (a 1 * a 3))) (S.w d (derivativeBracket D a 2 3 / (a 2 * a 3)))) :
    ∀ d s, IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (2, s)) →
      S.w d (derivativeBracket D a 1 3 / (a 1 * a 3) * scaledDeletedRowMinor D (S.δ d) (selectedColumn a (algebraMap K F z) (2, s)) 0) ≤
        normalizedBracketSup D S.projectedUnitValuation a ^ 2 * maxCoordValuation (S.w d) a ^ 3 := by
  intro d s hR
  have hζ1 : S.w d (algebraMap K F z) = 1 := val_algebra_map_eq_one_of_pow_eight_eq_neg_one _ z hz
  have h2 : S.w d 2 < 1 := by
    by_cases hTwoSmall2 : S.w d (2 : F) = 0
    · rw [hTwoSmall2]; exact zero_lt_one
    have h0 : S.projectedUnitValuation (2 : F) < 1 := by simpa using S.small
    have hTwoNeZero7 : (2 : F) ≠ 0 := fun h => hTwoSmall2 (by rw [h, map_zero])
    apply lt_of_dim_lt_right one_ne_zero
    rw [S.size]
    have := le_of_dim_eq_of_ord_le (γ := S.projectedUnitValuation (2 : F)) (γ' := S.projectedUnitValuation 1) (by simpa using hTwoNeZero7)
      (by simp) (by rw [S.real2, S.real2]) (by simpa using h0)
    simpa using this
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hRepresentation10 := choiceAxiom K F D (S.w d) (S.δ d) a (algebraMap K F z) h2 (S.ap d) hz' hs (2, s)
  have hxi := (hRepresentation10.2 hR).1
  have htop := dir_val_eq_max_coord_valuation_of_projected_sub_lt S a hO d
  have hSelectVal : ∀ i, S.w d (selectedColumn a (algebraMap K F z) (2, s) i) = maxCoordValuation (S.w d) a := by
    intro i
    fin_cases i <;> cases s <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, map_mul, hζ1, htop]
  have hnc : maxCoordValuation (S.w d) (selectedColumn a (algebraMap K F z) (2, s)) = maxCoordValuation (S.w d) a :=
    val_mul_const_eq _ _ _ hSelectVal
  have hDA := coeff_val_le_root D (S.w d) a z hζ1 (2, s)
  have hb : normalizedOcticDifference (S.w d) (selectedColumn a (algebraMap K F z) (2, s)) < 1 := by
    have hR' := hR
    unfold IsAdmissibleBlock at hR'
    rw [if_neg (hC d (2, s))] at hR'
    exact hR'.2.1
  have hF' := height_disc_bound translationBound2 D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (2, s)) h2
    (S.ap d) hRepresentation10.1.eq hRepresentation10.1.ne (fun i => by rw [hSelectVal, hnc]) hb
  have hLamLe10 : S.w d (lam D (selectedColumn a (algebraMap K F z) (2, s)) *
      scaledDeletedRowMinor D (S.δ d) (selectedColumn a (algebraMap K F z) (2, s)) 0) =
      S.w d (derivativeBracket D a 1 3 / (a 1 * a 3) * scaledDeletedRowMinor D (S.δ d) (selectedColumn a (algebraMap K F z) (2, s)) 0) := by
    have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
    have hZetaNeZero5 : algebraMap K F z ≠ 0 := fun h => by
      rw [h, map_zero] at hζ1; exact zero_ne_one hζ1
    have hNeOne6 := hs.ne 1
    have hNeThree := hs.ne 3
    cases s
    · have e : lam D (selectedColumn a (algebraMap K F z) (2, false)) = derivativeBracket D a 1 3 / (a 1 * a 3) := by
        simp only [lam, selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, derivativeBracket]
        simp [Derivation.leibniz, hD]
        field_simp
      rw [e]
    · have e : lam D (selectedColumn a (algebraMap K F z) (2, true)) = -(derivativeBracket D a 1 3 / (a 1 * a 3)) := by
        simp only [lam, selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, derivativeBracket]
        simp [Derivation.leibniz, hD]
        field_simp
        ring
      rw [e, neg_mul, Valuation.map_neg]
  rw [hLamLe10, hnc, hDA.2, ← hxi] at hF'
  have hX := ht.1.2.2.2 d
  rw [hB] at hX
  have hFactorNeZero10 : normalizedBracketSup D S.projectedUnitValuation a ≠ 0 := by
    intro h0
    apply ht.1.1
    have : X ^ 2 = 0 := by rw [hB, h0]; simp
    exact (pow_eq_zero_iff two_ne_zero).mp this
  have hlt : S.w d 2 * normalizedBracketSup D (S.w d) a ^ 2 < normalizedBracketSup D S.projectedUnitValuation a ^ 2 := by
    rw [hE d]
    rcases max_choice (S.w d (derivativeBracket D a 1 3 / (a 1 * a 3))) (S.w d (derivativeBracket D a 2 3 / (a 2 * a 3)))
      with hm | hm
    · rw [hm]; exact ext_eval_val_bound S d _ _ hFactorNeZero10 hF.1
    · rw [hm]; exact ext_eval_val_bound S d _ _ hFactorNeZero10 hF.2.1
  have hSqSq2 : (normalizedBracketSup D S.projectedUnitValuation a ^ 2) ^ 2 = normalizedBracketSup D S.projectedUnitValuation a ^ 4 := by rw [← pow_mul]
  have hsq : (S.w d 2 * normalizedBracketSup D (S.w d) a ^ 2) ^ 2 ≤ normalizedBracketSup D S.projectedUnitValuation a ^ 4 := by
    rw [← hSqSq2]; exact pow_le_pow_left' (le_of_lt hlt) 2
  have hk : (S.w d (derivativeBracket D a 1 3 / (a 1 * a 3) * scaledDeletedRowMinor D (S.δ d) (selectedColumn a (algebraMap K F z) (2, s)) 0) /
      maxCoordValuation (S.w d) a ^ 3) ^ 2 ≤ (normalizedBracketSup D S.projectedUnitValuation a ^ 2) ^ 2 := by
    rw [hSqSq2]; exact le_trans hF' (max_le hX hsq)
  have hkLe2 := (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp hk
  have hnPos21 : maxCoordValuation (S.w d) a ^ 3 ≠ 0 :=
    pow_ne_zero 3 (by rw [← htop 0]; simpa using hs.ne 0)
  calc _ = S.w d (derivativeBracket D a 1 3 / (a 1 * a 3) * scaledDeletedRowMinor D (S.δ d) (selectedColumn a (algebraMap K F z) (2, s)) 0) /
        maxCoordValuation (S.w d) a ^ 3 * maxCoordValuation (S.w d) a ^ 3 := (div_mul_cancel₀ _ hnPos21).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hkLe2 zero_le

theorem dim_coe_eq_fst2 (u : Multiplicative (ℝ ×ₗ ℤ)) :
    size2 (u : Γ) = (ofLex (Multiplicative.toAdd u)).1 := by
  simp [size2]

theorem dim_div4 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    size2 (γ * γ') = size2 γ + size2 γ' := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  rw [← WithZero.coe_mul, dim_coe_eq_fst2, dim_coe_eq_fst2,
    dim_coe_eq_fst2, toAdd_mul, ofLex_add, Prod.fst_add]

theorem dim_pow8 {γ : Γ} (h : γ ≠ 0) (n : ℕ) : size2 (γ ^ n) = n * size2 γ := by
  induction n with
  | zero =>
    rw [pow_zero, ← WithZero.coe_one, dim_coe_eq_fst2]
    simp
  | succ n ih =>
    rw [pow_succ, dim_div4 (pow_ne_zero _ h) h, ih]
    push_cast
    ring

theorem scaled_deleted_row_minor_zero_sub_eq {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ δ' : F → F) (b : Fin 4 → F) (φ : F) :
    scaledDeletedRowMinor D δ b 0 - scaledDeletedRowMinor D δ' b 0 = 4 * ((δ (b 1) - δ' (b 1) - φ * D (b 1)) * derivativeBracket D b 2 3 -
      (δ (b 2) - δ' (b 2) - φ * D (b 2)) * derivativeBracket D b 1 3 +
      (δ (b 3) - δ' (b 3) - φ * D (b 3)) * derivativeBracket D b 1 2) := by
  simp [scaledDeletedRowMinor, deletedRowDerivativeMinor, Matrix.det_fin_three, derivativeBracket, Fin.succAbove]
  ring

theorem step_sum_bound (translationBound2 : DyadicOcticApproximationBounds) (choiceAxiom : Choice) (nondegeneracy4 : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X) (ho : IsSelectionBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) (hB : X ^ 2 = normalizedBracketSup D S.projectedUnitValuation a ^ 4)
    (hO : ∀ i j, S.projectedUnitValuation (a i - a j) < maxCoordValuation S.projectedUnitValuation a) (hC : ∀ d q, ¬ firstPairMaxRatio (S.w d) (selectedColumn a (algebraMap K F z) q) < 1)
    (hF : S.projectedUnitValuation (derivativeBracket D a 1 3 / (a 1 * a 3)) = normalizedBracketSup D S.projectedUnitValuation a ∧ S.projectedUnitValuation (derivativeBracket D a 2 3 / (a 2 * a 3)) = normalizedBracketSup D S.projectedUnitValuation a ∧ S.projectedUnitValuation ((derivativeBracket D a 1 3 / (a 1 * a 3)) - (derivativeBracket D a 2 3 / (a 2 * a 3))) = normalizedBracketSup D S.projectedUnitValuation a)
    (hE : ∀ d, normalizedBracketSup D (S.w d) a = max (S.w d (derivativeBracket D a 1 3 / (a 1 * a 3))) (S.w d (derivativeBracket D a 2 3 / (a 2 * a 3)))) :
    ∀ d s, S.w d (derivativeBracket D a 1 3 / (a 1 * a 3) * (scaledDeletedRowMinor D (S.δ d) (selectedColumn a (algebraMap K F z) (2, s)) 0 -
      scaledDeletedRowMinor D S.δ0 (selectedColumn a (algebraMap K F z) (2, s)) 0)) < normalizedBracketSup D S.projectedUnitValuation a ^ 2 * maxCoordValuation (S.w d) a ^ 3 := by
  intro d s
  have hu0 : S.projectedUnitValuation (algebraMap K F z) = 1 := val_algebra_map_eq_one_of_pow_eight_eq_neg_one _ z hz
  obtain ⟨hnA, hep⟩ := coeff_val_le_root D S.projectedUnitValuation a z hu0 (2, s)
  obtain ⟨φ, hφ⟩ := S.compat d
  have hEqualVal : ∀ i, S.projectedUnitValuation (a i) = maxCoordValuation S.projectedUnitValuation a := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.projectedUnitValuation (a i))
    have hk' : maxCoordValuation S.projectedUnitValuation a = S.projectedUnitValuation (a k) := hk
    intro i
    rw [hk']
    apply Valuation.map_eq_of_sub_lt
    rw [← hk']; exact hO i k
  set c := selectedColumn a (algebraMap K F z) (2, s) with hc
  set g := derivativeBracket D a 1 3 / (a 1 * a 3) with hg
  have hSelectVal : ∀ i, S.projectedUnitValuation (c i) = maxCoordValuation S.projectedUnitValuation a := by
    intro i
    cases s <;> fin_cases i <;> simp [hc, selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, map_mul, hu0, hEqualVal]
  have hnz : maxCoordValuation S.projectedUnitValuation a ≠ 0 := by rw [← hEqualVal 0]; simpa using hs.ne 0
  have hg0 : g ≠ 0 :=
    div_ne_zero (hs.exists_nondegenerate_index 1 3 (by decide)) (mul_ne_zero (hs.ne 1) (hs.ne 3))
  have hGVal2 : normalizedBracketSup D S.projectedUnitValuation a ≠ 0 := by rw [← hF.1]; simpa using hg0
  have hComboBound : ∀ j k, S.projectedUnitValuation (derivativeBracket D c j k) ≤ normalizedBracketSup D S.projectedUnitValuation a * maxCoordValuation S.projectedUnitValuation a ^ 2 := by
    intro j k
    have h1 : S.projectedUnitValuation (derivativeBracket D c j k) ≤
        Finset.univ.sup (fun q : Fin 4 × Fin 4 => S.projectedUnitValuation (derivativeBracket D c q.1 q.2)) :=
      Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.projectedUnitValuation (derivativeBracket D c q.1 q.2)) (Finset.mem_univ (j, k))
    have h2 : Finset.univ.sup (fun q : Fin 4 × Fin 4 => S.projectedUnitValuation (derivativeBracket D c q.1 q.2)) =
        normalizedBracketSup D S.projectedUnitValuation c * maxCoordValuation S.projectedUnitValuation c ^ 2 := by
      rw [normalizedBracketSup, div_mul_cancel₀ _ (pow_ne_zero _ (by rw [hnA]; exact hnz))]
    rw [h2, hep, hnA] at h1
    exact h1
  have h2 : S.projectedUnitValuation (2 : F) < 1 := by simpa using S.small
  have he : ∀ i, S.projectedUnitValuation (S.δ d (c i) - S.δ0 (c i) - φ * D (c i)) ≤ S.projectedUnitValuation 2 * maxCoordValuation S.projectedUnitValuation a := by
    intro i
    have := hφ (c i)
    rw [hSelectVal i] at this
    simpa using this
  have hComboTermBound : ∀ i j k, S.projectedUnitValuation ((S.δ d (c i) - S.δ0 (c i) - φ * D (c i)) * derivativeBracket D c j k) ≤
      S.projectedUnitValuation 2 * maxCoordValuation S.projectedUnitValuation a * (normalizedBracketSup D S.projectedUnitValuation a * maxCoordValuation S.projectedUnitValuation a ^ 2) := by
    intro i j k
    rw [map_mul]
    exact mul_le_mul' (he i) (hComboBound j k)
  have hdiff : S.projectedUnitValuation (scaledDeletedRowMinor D (S.δ d) c 0 - scaledDeletedRowMinor D S.δ0 c 0) ≤
      S.projectedUnitValuation 4 * (S.projectedUnitValuation 2 * maxCoordValuation S.projectedUnitValuation a * (normalizedBracketSup D S.projectedUnitValuation a * maxCoordValuation S.projectedUnitValuation a ^ 2)) := by
    rw [scaled_deleted_row_minor_zero_sub_eq D (S.δ d) S.δ0 c φ, map_mul]
    refine mul_le_mul' le_rfl ?_
    exact Valuation.map_add_le _ (Valuation.map_sub_le _ (hComboTermBound 1 2 3) (hComboTermBound 2 1 3)) (hComboTermBound 3 1 2)
  set y := g ^ 2 * a 0 ^ 3 with hy
  have hwy : S.projectedUnitValuation y = normalizedBracketSup D S.projectedUnitValuation a ^ 2 * maxCoordValuation S.projectedUnitValuation a ^ 3 := by
    rw [hy, map_mul, map_pow, map_pow, hF.1, hEqualVal]
  have hy0 : S.projectedUnitValuation y ≠ 0 := by
    rw [hwy]; exact mul_ne_zero (pow_ne_zero _ hGVal2) (pow_ne_zero _ hnz)
  have hMulLe33 : S.projectedUnitValuation (8 : F) = S.projectedUnitValuation 4 * S.projectedUnitValuation 2 := by rw [← map_mul]; norm_num
  have hEightSmall : S.projectedUnitValuation (8 : F) < 1 := by
    have e : (8 : F) = 2 ^ 3 := by norm_num
    rw [e, map_pow]
    exact pow_lt_one₀ zero_le h2 (by norm_num)
  have hValLt31 : S.projectedUnitValuation (g * (scaledDeletedRowMinor D (S.δ d) c 0 - scaledDeletedRowMinor D S.δ0 c 0)) < S.projectedUnitValuation y := by
    rw [map_mul, hF.1]
    calc normalizedBracketSup D S.projectedUnitValuation a * S.projectedUnitValuation (scaledDeletedRowMinor D (S.δ d) c 0 - scaledDeletedRowMinor D S.δ0 c 0)
        ≤ normalizedBracketSup D S.projectedUnitValuation a * (S.projectedUnitValuation 4 * (S.projectedUnitValuation 2 * maxCoordValuation S.projectedUnitValuation a * (normalizedBracketSup D S.projectedUnitValuation a * maxCoordValuation S.projectedUnitValuation a ^ 2))) :=
          mul_le_mul' le_rfl hdiff
      _ = S.projectedUnitValuation (8 : F) * S.projectedUnitValuation y := by
          rw [hMulLe33, hwy]
          simp only [pow_succ, pow_zero, one_mul]
          ac_rfl
      _ < S.projectedUnitValuation y := mul_lt_of_lt_one_left (zero_lt_iff.mpr hy0) hEightSmall
  have hnd : S.w d (a 0) = maxCoordValuation (S.w d) a := dir_val_eq_max_coord_valuation_of_projected_sub_lt S a hO d 0
  have hNormANeZero : maxCoordValuation (S.w d) a ≠ 0 := by rw [← hnd]; simpa using hs.ne 0
  have hDiffNeZero2 : normalizedBracketSup D S.projectedUnitValuation a ^ 2 * maxCoordValuation (S.w d) a ^ 3 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hGVal2) (pow_ne_zero _ hNormANeZero)
  by_cases hx : g * (scaledDeletedRowMinor D (S.δ d) c 0 - scaledDeletedRowMinor D S.δ0 c 0) = 0
  · rw [hx, map_zero]; exact zero_lt_iff.mpr hDiffNeZero2
  apply lt_of_dim_lt_right hDiffNeZero2
  rw [S.size]
  have hl := le_of_dim_eq_of_ord_le (by simpa using hx) hy0 (by rw [S.real2, S.real2]) hValLt31
  have hlg : size2 (maxCoordValuation (S.w d) a) = size2 (maxCoordValuation S.projectedUnitValuation a) := by rw [← hnd, ← hEqualVal 0, S.size]
  rw [hwy, dim_div4 (pow_ne_zero _ hGVal2) (pow_ne_zero _ hnz),
    dim_pow8 hnz, ← hlg, ← dim_pow8 hNormANeZero,
    ← dim_div4 (pow_ne_zero _ hGVal2) (pow_ne_zero _ hNormANeZero)] at hl
  exact hl

theorem step_prod_bound (translationBound2 : DyadicOcticApproximationBounds) (choiceAxiom : Choice) (nondegeneracy4 : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X) (ho : IsSelectionBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) (hB : X ^ 2 = normalizedBracketSup D S.projectedUnitValuation a ^ 4)
    (hO : ∀ i j, S.projectedUnitValuation (a i - a j) < maxCoordValuation S.projectedUnitValuation a) (hC : ∀ d q, ¬ firstPairMaxRatio (S.w d) (selectedColumn a (algebraMap K F z) q) < 1)
    (hF : S.projectedUnitValuation (derivativeBracket D a 1 3 / (a 1 * a 3)) = normalizedBracketSup D S.projectedUnitValuation a ∧ S.projectedUnitValuation (derivativeBracket D a 2 3 / (a 2 * a 3)) = normalizedBracketSup D S.projectedUnitValuation a ∧ S.projectedUnitValuation ((derivativeBracket D a 1 3 / (a 1 * a 3)) - (derivativeBracket D a 2 3 / (a 2 * a 3))) = normalizedBracketSup D S.projectedUnitValuation a)
    (hE : ∀ d, normalizedBracketSup D (S.w d) a = max (S.w d (derivativeBracket D a 1 3 / (a 1 * a 3))) (S.w d (derivativeBracket D a 2 3 / (a 2 * a 3))))
    (hM2 : ∀ s k, S.projectedUnitValuation (scaledDeletedRowMinor D S.δ0 (selectedColumn a (algebraMap K F z) (2, s)) k - (scaledDeletedRowMinor D S.δ0 a 0 + a 0 ^ 3 * (derivativeBracket D a 1 3 / (a 1 * a 3)))) <
      normalizedBracketSup D S.projectedUnitValuation a * maxCoordValuation S.projectedUnitValuation a ^ 3)
    (hK : ∀ d s, IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (2, s)) →
      S.w d (derivativeBracket D a 1 3 / (a 1 * a 3) * scaledDeletedRowMinor D (S.δ d) (selectedColumn a (algebraMap K F z) (2, s)) 0) ≤
        normalizedBracketSup D S.projectedUnitValuation a ^ 2 * maxCoordValuation (S.w d) a ^ 3)
    (hK' : ∀ d s, S.w d (derivativeBracket D a 1 3 / (a 1 * a 3) * (scaledDeletedRowMinor D (S.δ d) (selectedColumn a (algebraMap K F z) (2, s)) 0 -
      scaledDeletedRowMinor D S.δ0 (selectedColumn a (algebraMap K F z) (2, s)) 0)) < normalizedBracketSup D S.projectedUnitValuation a ^ 2 * maxCoordValuation (S.w d) a ^ 3) :
    ∀ d s, IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (2, s)) →
      S.w d (derivativeBracket D a 1 3 / (a 1 * a 3) * (scaledDeletedRowMinor D S.δ0 a 0 / a 0 ^ 3 + derivativeBracket D a 1 3 / (a 1 * a 3))) ≤
        normalizedBracketSup D S.projectedUnitValuation a ^ 2 := by
  intro d s hR
  set A := derivativeBracket D a 1 3 / (a 1 * a 3) with hADef2
  set c := selectedColumn a (algebraMap K F z) (2, s) with hcDef
  have hFactorNeZero12 : normalizedBracketSup D S.projectedUnitValuation a ≠ 0 := by
    intro h0
    apply ht.1.1
    have : X ^ 2 = 0 := by rw [hB, h0]; simp
    exact (pow_eq_zero_iff two_ne_zero).mp this
  have hEqualVal : ∀ i, S.projectedUnitValuation (a i) = maxCoordValuation S.projectedUnitValuation a := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.projectedUnitValuation (a i))
    have hk' : maxCoordValuation S.projectedUnitValuation a = S.projectedUnitValuation (a k) := hk
    intro i
    rw [hk']
    apply Valuation.map_eq_of_sub_lt
    rw [← hk']; exact hO i k
  have hNormNe2 : maxCoordValuation S.projectedUnitValuation a ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le (hO 0 0))
  have ha0 : a 0 ≠ 0 := fun h => hNormNe2 (by rw [← hEqualVal 0, h, map_zero])
  have hValZero10 : S.w d (a 0) = maxCoordValuation (S.w d) a := dir_val_eq_max_coord_valuation_of_projected_sub_lt S a hO d 0
  have hNormNe : maxCoordValuation (S.w d) a ≠ 0 := by rw [← hValZero10]; simpa using ha0
  have h1 : S.w d (A * scaledDeletedRowMinor D S.δ0 c 0) ≤ normalizedBracketSup D S.projectedUnitValuation a ^ 2 * maxCoordValuation (S.w d) a ^ 3 := by
    have e : A * scaledDeletedRowMinor D S.δ0 c 0 =
        A * scaledDeletedRowMinor D (S.δ d) c 0 - A * (scaledDeletedRowMinor D (S.δ d) c 0 - scaledDeletedRowMinor D S.δ0 c 0) := by ring
    rw [e]
    exact le_trans (Valuation.map_sub _ _ _) (max_le (hK d s hR) (le_of_lt (hK' d s)))
  have h2 : S.w d (A * (scaledDeletedRowMinor D S.δ0 c 0 - (scaledDeletedRowMinor D S.δ0 a 0 + a 0 ^ 3 * A))) <
      normalizedBracketSup D S.projectedUnitValuation a ^ 2 * maxCoordValuation (S.w d) a ^ 3 := by
    have hw0 : S.projectedUnitValuation (A * (scaledDeletedRowMinor D S.δ0 c 0 - (scaledDeletedRowMinor D S.δ0 a 0 + a 0 ^ 3 * A))) <
        normalizedBracketSup D S.projectedUnitValuation a ^ 2 * maxCoordValuation S.projectedUnitValuation a ^ 3 := by
      rw [map_mul, hF.1]
      calc normalizedBracketSup D S.projectedUnitValuation a * S.projectedUnitValuation (scaledDeletedRowMinor D S.δ0 c 0 - (scaledDeletedRowMinor D S.δ0 a 0 + a 0 ^ 3 * A))
          < normalizedBracketSup D S.projectedUnitValuation a * (normalizedBracketSup D S.projectedUnitValuation a * maxCoordValuation S.projectedUnitValuation a ^ 3) :=
            mul_lt_mul_of_pos_left (hM2 s 0) (zero_lt_iff.mpr hFactorNeZero12)
        _ = normalizedBracketSup D S.projectedUnitValuation a ^ 2 * maxCoordValuation S.projectedUnitValuation a ^ 3 := by rw [← mul_assoc, ← sq]
    obtain ⟨κ, hκ⟩ := S.scale A
    have hKappaVal4 : S.projectedUnitValuation (algebraMap K F κ) = normalizedBracketSup D S.projectedUnitValuation a := hκ.symm.trans hF.1
    have hKappaNe2 : algebraMap K F κ ≠ 0 := fun h => hFactorNeZero12 (by rw [← hKappaVal4, h, map_zero])
    have hKappaVal : S.w d (algebraMap K F κ) = normalizedBracketSup D S.projectedUnitValuation a := by
      rw [← hKappaVal4]
      exact eq_of_dim_eq_of_valuation_order_eq8 (by simpa using hKappaNe2) (by simpa using hKappaNe2) (S.size _ _)
        (by rw [S.const, S.real2])
    have hProdNe2 : algebraMap K F κ ^ 2 * a 0 ^ 3 ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hKappaNe2) (pow_ne_zero _ ha0)
    have hDerivRelation2 : S.w d (algebraMap K F κ ^ 2 * a 0 ^ 3) = normalizedBracketSup D S.projectedUnitValuation a ^ 2 * maxCoordValuation (S.w d) a ^ 3 := by
      rw [map_mul, map_pow, map_pow, hKappaVal, hValZero10]
    have hDeltaQuotLt : S.projectedUnitValuation (algebraMap K F κ ^ 2 * a 0 ^ 3) = normalizedBracketSup D S.projectedUnitValuation a ^ 2 * maxCoordValuation S.projectedUnitValuation a ^ 3 := by
      rw [map_mul, map_pow, map_pow, hKappaVal4, hEqualVal 0]
    rw [← hDerivRelation2]
    by_cases hProdZero9 : A * (scaledDeletedRowMinor D S.δ0 c 0 - (scaledDeletedRowMinor D S.δ0 a 0 + a 0 ^ 3 * A)) = 0
    · rw [hProdZero9, map_zero]; exact zero_lt_iff.mpr (by simpa using hProdNe2)
    apply lt_of_dim_lt_right (by simpa using hProdNe2)
    rw [S.size, S.size]
    exact le_of_dim_eq_of_ord_le (by simpa using hProdZero9) (by simpa using hProdNe2) (by rw [S.real2, S.real2])
      (hDeltaQuotLt ▸ hw0)
  have h3 : S.w d (A * (scaledDeletedRowMinor D S.δ0 a 0 + a 0 ^ 3 * A)) ≤ normalizedBracketSup D S.projectedUnitValuation a ^ 2 * maxCoordValuation (S.w d) a ^ 3 := by
    have e : A * (scaledDeletedRowMinor D S.δ0 a 0 + a 0 ^ 3 * A) =
        A * scaledDeletedRowMinor D S.δ0 c 0 - A * (scaledDeletedRowMinor D S.δ0 c 0 - (scaledDeletedRowMinor D S.δ0 a 0 + a 0 ^ 3 * A)) := by ring
    rw [e]
    exact le_trans (Valuation.map_sub _ _ _) (max_le h1 (le_of_lt h2))
  have e : A * (scaledDeletedRowMinor D S.δ0 a 0 / a 0 ^ 3 + A) = A * (scaledDeletedRowMinor D S.δ0 a 0 + a 0 ^ 3 * A) / a 0 ^ 3 := by
    field_simp
  rw [e, map_div₀, map_pow, hValZero10]
  exact (div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hNormNe))).mpr h3

theorem dim_mul6 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    size2 (γ * γ') = size2 γ + size2 γ' := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  rw [← WithZero.coe_mul]
  simp only [size2, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul]
  rfl

theorem dim_one7 : size2 (1 : Γ) = 0 := by
  have h := dim_mul6 (one_ne_zero : (1 : Γ) ≠ 0) one_ne_zero
  rw [mul_one] at h
  linarith

theorem step_root_unique (translationBound2 : DyadicOcticApproximationBounds) (choiceAxiom : Choice) (nondegeneracy4 : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X) (ho : IsSelectionBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) (hB : X ^ 2 = normalizedBracketSup D S.projectedUnitValuation a ^ 4)
    (hO : ∀ i j, S.projectedUnitValuation (a i - a j) < maxCoordValuation S.projectedUnitValuation a) (hC : ∀ d q, ¬ firstPairMaxRatio (S.w d) (selectedColumn a (algebraMap K F z) q) < 1)
    (hF : S.projectedUnitValuation (derivativeBracket D a 1 3 / (a 1 * a 3)) = normalizedBracketSup D S.projectedUnitValuation a ∧ S.projectedUnitValuation (derivativeBracket D a 2 3 / (a 2 * a 3)) = normalizedBracketSup D S.projectedUnitValuation a ∧ S.projectedUnitValuation ((derivativeBracket D a 1 3 / (a 1 * a 3)) - (derivativeBracket D a 2 3 / (a 2 * a 3))) = normalizedBracketSup D S.projectedUnitValuation a)
    (hE : ∀ d, normalizedBracketSup D (S.w d) a = max (S.w d (derivativeBracket D a 1 3 / (a 1 * a 3))) (S.w d (derivativeBracket D a 2 3 / (a 2 * a 3)))) :
    ∀ d s, IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (2, s)) →
      S.w d (derivativeBracket D a 1 3 / (a 1 * a 3) - derivativeBracket D a 2 3 / (a 2 * a 3)) *
          max (S.w d (derivativeBracket D a 1 3 / (a 1 * a 3))) (S.w d (derivativeBracket D a 2 3 / (a 2 * a 3))) ≤ normalizedBracketSup D S.projectedUnitValuation a ^ 2 ∧
        S.w d 2 * max (S.w d (derivativeBracket D a 1 3 / (a 1 * a 3))) (S.w d (derivativeBracket D a 2 3 / (a 2 * a 3))) ^ 2 <
          normalizedBracketSup D S.projectedUnitValuation a ^ 2 := by
  intro d s hR
  have hY : normalizedBracketSup D S.projectedUnitValuation a ≠ 0 := by
    intro h0
    apply ht.1.1
    have : X ^ 2 = 0 := by rw [hB, h0]; simp
    exact (pow_eq_zero_iff two_ne_zero).mp this
  have ht' := dir_val_eq_max_coord_valuation_of_projected_sub_lt S a hO d
  have hu := val_algebra_map_eq_one_of_pow_eight_eq_neg_one (S.w d) z hz
  have h2 : S.w d 2 < 1 := by
    by_cases hTwoSmall2 : S.w d (2 : F) = 0
    · rw [hTwoSmall2]; exact zero_lt_one
    have h0 : S.projectedUnitValuation (2 : F) < 1 := by simpa using S.small
    have hTwoNeZero7 : (2 : F) ≠ 0 := fun h => hTwoSmall2 (by rw [h, map_zero])
    apply lt_of_dim_lt_right one_ne_zero
    rw [S.size]
    have := le_of_dim_eq_of_ord_le (γ := S.projectedUnitValuation (2 : F)) (γ' := S.projectedUnitValuation 1) (by simpa using hTwoNeZero7)
      (by simp) (by rw [S.real2, S.real2]) (by simpa using h0)
    simpa using this
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hRepresentation10 := (choiceAxiom K F D (S.w d) (S.δ d) a (algebraMap K F z) h2 (S.ap d) hz' hs (2, s)).2 hR
  have hb := ht.1.2.2.2 d
  rw [hRepresentation10.1, hB] at hb
  have hz2 : (normalizedBracketPairMax D (S.w d) (selectedColumn a (algebraMap K F z) (2, s)) *
      normalizedBracketSup D (S.w d) (selectedColumn a (algebraMap K F z) (2, s))) ^ 2 ≤
      primaryBoundSquared D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (2, s)) := by
    unfold primaryBoundSquared
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hnn : normalizedBracketPairMax D (S.w d) (selectedColumn a (algebraMap K F z) (2, s)) *
      normalizedBracketSup D (S.w d) (selectedColumn a (algebraMap K F z) (2, s)) ≤ normalizedBracketSup D S.projectedUnitValuation a ^ 2 := by
    have h4 : (normalizedBracketPairMax D (S.w d) (selectedColumn a (algebraMap K F z) (2, s)) *
        normalizedBracketSup D (S.w d) (selectedColumn a (algebraMap K F z) (2, s))) ^ 2 ≤ (normalizedBracketSup D S.projectedUnitValuation a ^ 2) ^ 2 := by
      rw [← pow_mul]; exact le_trans hz2 hb
    exact (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h4
  have hCoeffVal3 := val_bracket_div_sq_le_normalized_bracket_pair_max D (S.w d) a z (maxCoordValuation (S.w d) a) hu ht' (2, s)
  have hNonzero := hs.ne
  have e : derivativeBracket D a 1 3 / (a 1 * a 3) - derivativeBracket D a 2 3 / (a 2 * a 3) = derivativeBracket D a 1 2 / (a 1 * a 2) := by
    have h1 := hNonzero 1
    have h2' := hNonzero 2
    have h3 := hNonzero 3
    simp only [derivativeBracket]
    field_simp
    ring
  have hAC : S.w d (derivativeBracket D a 1 3 / (a 1 * a 3) - derivativeBracket D a 2 3 / (a 2 * a 3)) ≤
      normalizedBracketPairMax D (S.w d) (selectedColumn a (algebraMap K F z) (2, s)) := by
    rw [e, map_div₀, map_mul, ht', ht', ← sq]
    simpa using hCoeffVal3
  have hep : normalizedBracketSup D (S.w d) (selectedColumn a (algebraMap K F z) (2, s)) =
      max (S.w d (derivativeBracket D a 1 3 / (a 1 * a 3))) (S.w d (derivativeBracket D a 2 3 / (a 2 * a 3))) := by
    rw [(coeff_val_le_root D (S.w d) a z hu (2, s)).2, hE d]
  constructor
  · rw [← hep]
    exact le_trans (mul_le_mul_left hAC _) hnn
  · set M := max (S.w d (derivativeBracket D a 1 3 / (a 1 * a 3))) (S.w d (derivativeBracket D a 2 3 / (a 2 * a 3))) with hMDef
    have hRatioNeZero3 : derivativeBracket D a 1 3 / (a 1 * a 3) ≠ 0 := by
      intro h0; apply hY; rw [← hF.1, h0, map_zero]
    have hCoordDiffLt : M ≠ 0 := by
      intro h0
      have : S.w d (derivativeBracket D a 1 3 / (a 1 * a 3)) ≤ 0 := h0 ▸ le_max_left _ _
      exact hRatioNeZero3 ((S.w d).zero_iff.mp (le_antisymm this zero_le))
    have hDimEq : size2 M = size2 (normalizedBracketSup D S.projectedUnitValuation a) := by
      rcases max_choice (S.w d (derivativeBracket D a 1 3 / (a 1 * a 3))) (S.w d (derivativeBracket D a 2 3 / (a 2 * a 3)))
        with h | h
      · rw [hMDef, h, S.size, hF.1]
      · rw [hMDef, h, S.size, hF.2.1]
    by_cases hTwoSmall2 : (2 : F) = 0
    · rw [hTwoSmall2, map_zero, zero_mul]
      exact zero_lt_iff.mpr (pow_ne_zero 2 hY)
    have hTwoValNeZero2 : S.w d (2 : F) ≠ 0 := by simpa using hTwoSmall2
    have hDimNeg : size2 (S.w d 2) < 0 := by
      rw [S.size, ← dim_one7]
      have h0 : S.projectedUnitValuation (2 : F) < 1 := by simpa using S.small
      have := le_of_dim_eq_of_ord_le (γ := S.projectedUnitValuation (2 : F)) (γ' := S.projectedUnitValuation 1) (by simpa using hTwoSmall2)
        (by simp) (by rw [S.real2, S.real2]) (by simpa using h0)
      simpa using this
    apply lt_of_dim_lt_right (pow_ne_zero 2 hY)
    rw [sq, sq, dim_mul6 hTwoValNeZero2 (mul_ne_zero hCoordDiffLt hCoordDiffLt),
      dim_mul6 hCoordDiffLt hCoordDiffLt, dim_mul6 hY hY, hDimEq]
    linarith

theorem ext_val_lt_of_ne {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) :
    ∃ g : F, normalizedBracketSup D S.projectedUnitValuation a ^ 2 = S.projectedUnitValuation g := by
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => S.projectedUnitValuation (derivativeBracket D a q.1 q.2))
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => S.projectedUnitValuation (a i))
  have hk' : maxCoordValuation S.projectedUnitValuation a = S.projectedUnitValuation (a k) := hk
  refine ⟨(derivativeBracket D a q.1 q.2 / a k ^ 2) ^ 2, ?_⟩
  have he : normalizedBracketSup D S.projectedUnitValuation a = S.projectedUnitValuation (derivativeBracket D a q.1 q.2) / maxCoordValuation S.projectedUnitValuation a ^ 2 := by
    unfold normalizedBracketSup; rw [hq]
  rw [he, hk', map_pow, map_div₀, map_pow]

theorem ext_val_le_of_ne {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (hN : S.projectedUnitValuation ((scaledDeletedRowMinor D S.δ0 a 0 / a 0 ^ 3) ^ 2 + (derivativeBracket D a 1 3 / (a 1 * a 3)) * (derivativeBracket D a 2 3 / (a 2 * a 3))) < normalizedBracketSup D S.projectedUnitValuation a ^ 2) :
    ∀ d, S.w d ((scaledDeletedRowMinor D S.δ0 a 0 / a 0 ^ 3) ^ 2 + (derivativeBracket D a 1 3 / (a 1 * a 3)) * (derivativeBracket D a 2 3 / (a 2 * a 3))) <
      normalizedBracketSup D S.projectedUnitValuation a ^ 2 := by
  intro d
  obtain ⟨g, hg⟩ := ext_val_lt_of_ne S a
  have hpos : 0 < normalizedBracketSup D S.projectedUnitValuation a ^ 2 := lt_of_le_of_lt zero_le hN
  have hg0 : S.projectedUnitValuation g ≠ 0 := by rw [← hg]; exact ne_of_gt hpos
  by_cases hx : (scaledDeletedRowMinor D S.δ0 a 0 / a 0 ^ 3) ^ 2 +
      (derivativeBracket D a 1 3 / (a 1 * a 3)) * (derivativeBracket D a 2 3 / (a 2 * a 3)) = 0
  · rw [hx, map_zero]; exact hpos
  rw [hg] at hN ⊢
  apply lt_of_dim_lt_right hg0
  rw [S.size]
  exact le_of_dim_eq_of_ord_le (by simpa using hx) hg0 (by rw [S.real2, S.real2]) hN

theorem val_bound_by_A {F : Type} [Field F] (w : Valuation F Γ) (A C N : F) (e : Γ)
    (hAN : w (A * (N + A)) ≤ e ^ 2) (hAC : w (A - C) * max (w A) (w C) ≤ e ^ 2)
    (hSumACSmall : w (N ^ 2 + A * C) < e ^ 2) (h2 : w 2 * max (w A) (w C) ^ 2 < e ^ 2) :
    w (N * (N - A)) ≤ e ^ 2 ∧ w (N * (N - C)) ≤ e ^ 2 := by
  set v := max (w A) (w C) with hvDef
  have hUltraThree : ∀ x y z : F, w (x - y - z) ≤ max (max (w x) (w y)) (w z) := fun x y z =>
    le_trans (w.map_sub _ _) (max_le_max (w.map_sub _ _) le_rfl)
  by_cases hWitness : v ≤ e
  · have ha : w A ≤ e := le_trans (le_max_left _ _) hWitness
    have hc : w C ≤ e := le_trans (le_max_right _ _) hWitness
    have hACLe : w (A * C) ≤ e ^ 2 := by
      rw [w.map_mul, sq]; exact mul_le_mul' ha hc
    have hN2 : w N ^ 2 ≤ e ^ 2 := by
      have h : N ^ 2 = (N ^ 2 + A * C) - A * C := by ring
      rw [← w.map_pow, h]
      exact le_trans (w.map_sub _ _) (max_le hSumACSmall.le hACLe)
    have hn : w N ≤ e := (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).1 hN2
    constructor
    · rw [w.map_mul, sq]
      exact mul_le_mul' hn (le_trans (w.map_sub _ _) (max_le hn ha))
    · rw [w.map_mul, sq]
      exact mul_le_mul' hn (le_trans (w.map_sub _ _) (max_le hn hc))
  · have hv' : e < v := lt_of_not_ge hWitness
    have hE : e ^ 2 < v ^ 2 := pow_lt_pow_left₀ hv' zero_le two_ne_zero
    have hsub : w (A - C) < v := by
      by_contra h
      rw [not_lt] at h
      have : v * v ≤ e ^ 2 := le_trans (mul_le_mul_of_nonneg_right h zero_le) hAC
      rw [← sq] at this
      exact absurd hE (not_lt.2 this)
    have hac : w A = v ∧ w C = v := by
      rcases lt_trichotomy (w A) (w C) with h | h | h
      · have h1 : w (A - C) = w C := w.map_sub_eq_of_lt_right h
        have h2 : v = w C := max_eq_right h.le
        rw [h1, ← h2] at hsub; exact absurd hsub (lt_irrefl _)
      · exact ⟨by rw [hvDef, h, max_self], by rw [hvDef, h, max_self]⟩
      · have h1 : w (A - C) = w A := w.map_sub_eq_of_lt_left h
        have h2 : v = w A := max_eq_left h.le
        rw [h1, ← h2] at hsub; exact absurd hsub (lt_irrefl _)
    obtain ⟨ha, hc⟩ := hac
    have hACEqSq : w (A * C) = v ^ 2 := by rw [w.map_mul, ha, hc, sq]
    have hN2 : w N ^ 2 = v ^ 2 := by
      have h : N ^ 2 = (N ^ 2 + A * C) - A * C := by ring
      rw [← w.map_pow, h, w.map_sub_eq_of_lt_right (by rw [hACEqSq]; exact lt_trans hSumACSmall hE), hACEqSq]
    have hN : w N = v := le_antisymm
      ((pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).1 hN2.le)
      ((pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).1 hN2.ge)
    have hSumLt7 : w (N * (N + A)) ≤ e ^ 2 := by
      rw [w.map_mul, hN, ← ha, ← w.map_mul]; exact hAN
    have h2' : ∀ X : F, w X = v → w (2 * N * X) < e ^ 2 := by
      intro X hX
      rw [w.map_mul, w.map_mul, hN, hX, mul_assoc, ← sq]; exact h2
    constructor
    · have h : N * (N - A) = N * (N + A) - 2 * N * A := by ring
      rw [h]
      exact le_trans (w.map_sub _ _) (max_le hSumLt7 (h2' A ha).le)
    · have h : N * (N - C) = N * (N + A) - N * (A - C) - 2 * N * C := by ring
      have hm : w (N * (A - C)) ≤ e ^ 2 := by
        rw [w.map_mul, hN, mul_comm]; exact hAC
      rw [h]
      exact le_trans (hUltraThree _ _ _) (max_le (max_le hSumLt7 hm) (h2' C hc).le)

end Auxiliary26

theorem step_final_estimate (translationBound2 : DyadicOcticApproximationBounds) (choiceAxiom : Choice) (nondegeneracy4 : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X) (ho : IsSelectionBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) (hB : X ^ 2 = normalizedBracketSup D S.projectedUnitValuation a ^ 4)
    (hO : ∀ i j, S.projectedUnitValuation (a i - a j) < maxCoordValuation S.projectedUnitValuation a) (hC : ∀ d q, ¬ firstPairMaxRatio (S.w d) (selectedColumn a (algebraMap K F z) q) < 1)
    (hN : S.projectedUnitValuation ((scaledDeletedRowMinor D S.δ0 a 0 / a 0 ^ 3) ^ 2 + (derivativeBracket D a 1 3 / (a 1 * a 3)) * (derivativeBracket D a 2 3 / (a 2 * a 3))) < normalizedBracketSup D S.projectedUnitValuation a ^ 2)
    (hM2 : ∀ s k, S.projectedUnitValuation (scaledDeletedRowMinor D S.δ0 (selectedColumn a (algebraMap K F z) (2, s)) k - (scaledDeletedRowMinor D S.δ0 a 0 + a 0 ^ 3 * (derivativeBracket D a 1 3 / (a 1 * a 3)))) <
      normalizedBracketSup D S.projectedUnitValuation a * maxCoordValuation S.projectedUnitValuation a ^ 3)
    (hF : S.projectedUnitValuation (derivativeBracket D a 1 3 / (a 1 * a 3)) = normalizedBracketSup D S.projectedUnitValuation a ∧ S.projectedUnitValuation (derivativeBracket D a 2 3 / (a 2 * a 3)) = normalizedBracketSup D S.projectedUnitValuation a ∧ S.projectedUnitValuation ((derivativeBracket D a 1 3 / (a 1 * a 3)) - (derivativeBracket D a 2 3 / (a 2 * a 3))) = normalizedBracketSup D S.projectedUnitValuation a)
    (hE : ∀ d, normalizedBracketSup D (S.w d) a = max (S.w d (derivativeBracket D a 1 3 / (a 1 * a 3))) (S.w d (derivativeBracket D a 2 3 / (a 2 * a 3)))) :
    ∀ d s, IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (2, s)) → S.w d ((scaledDeletedRowMinor D S.δ0 a 0 / a 0 ^ 3) * ((scaledDeletedRowMinor D S.δ0 a 0 / a 0 ^ 3) - (derivativeBracket D a 1 3 / (a 1 * a 3)))) ≤ normalizedBracketSup D S.projectedUnitValuation a ^ 2 ∧ S.w d ((scaledDeletedRowMinor D S.δ0 a 0 / a 0 ^ 3) * ((scaledDeletedRowMinor D S.δ0 a 0 / a 0 ^ 3) - (derivativeBracket D a 2 3 / (a 2 * a 3)))) ≤ normalizedBracketSup D S.projectedUnitValuation a ^ 2 := by
  intro d s hR
  obtain ⟨h1, h2⟩ := Auxiliary26.step_root_unique translationBound2 choiceAxiom nondegeneracy4 D S a z X hz hs ht ho hA hB
    hO hC hF hE d s hR
  exact Auxiliary26.val_bound_by_A (S.w d) _ _ _ _
    (Auxiliary26.step_prod_bound translationBound2 choiceAxiom nondegeneracy4 D S a z X hz hs ht ho hA hB hO hC hF hE hM2
      (Auxiliary26.step_deriv_bound translationBound2 choiceAxiom nondegeneracy4 D S a z X hz hs ht ho hA hB hO hC hF hE)
      (Auxiliary26.step_sum_bound translationBound2 choiceAxiom nondegeneracy4 D S a z X hz hs ht ho hA hB hO hC hF hE)
      d s hR)
    h1 (Auxiliary26.ext_val_le_of_ne S a hN d) h2

theorem eq_of_sq_eq2 {x y : Γ} (h : x ^ 2 = y ^ 2) : x = y :=
  (pow_left_strictMonoOn₀ (M₀ := Γ) two_ne_zero).injOn (by simp) (by simp) h

theorem le_of_dim_lt {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : size2 γ < size2 γ') :
    γ < γ' := by
  rw [eq_coe_of_add_dim_neg_valuation_order2 h, eq_coe_of_add_dim_neg_valuation_order2 h', WithZero.coe_lt_coe, Multiplicative.ofAdd_lt,
    Prod.Lex.toLex_lt_toLex]
  exact Or.inl hl

theorem charP_root_val_lt {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem p K F D) {g h : F} (hh : h ≠ 0)
    (hlt : S.projectedUnitValuation g < S.projectedUnitValuation h) (d : S.Dir) : S.w d g < S.w d h := by
  have hd : S.w d h ≠ 0 := (S.w d).ne_zero_iff.mpr hh
  by_cases hg : g = 0
  · rw [hg, map_zero]
    exact lt_of_le_of_ne zero_le' (Ne.symm hd)
  have h0 : S.projectedUnitValuation h ≠ 0 := S.projectedUnitValuation.ne_zero_iff.mpr hh
  have hValNeZero18 : S.projectedUnitValuation g ≠ 0 := S.projectedUnitValuation.ne_zero_iff.mpr hg
  have hl : size2 (S.projectedUnitValuation g) < size2 (S.projectedUnitValuation h) := by
    by_contra H
    rcases (not_lt.mp H).lt_or_eq with H | H
    · exact absurd hlt (not_lt.mpr (le_of_dim_lt h0 hValNeZero18 H).le)
    · exact absurd hlt (by rw [eq_of_dim_eq_of_valuation_order_eq8 h0 hValNeZero18 H (by rw [S.real2, S.real2])]; exact lt_irrefl _)
  exact le_of_dim_lt ((S.w d).ne_zero_iff.mpr hg) hd
    (by rw [S.size, S.size]; exact hl)

theorem dir_val_eq_projected_of_forall_le {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem p K F D) {g : F} (hg : g ≠ 0)
    (hle : ∀ d, S.w d g ≤ S.projectedUnitValuation g) (d : S.Dir) : S.w d g = S.projectedUnitValuation g :=
  charP_root_val_eq S (S.projectedUnitValuation g) (S.projectedUnitValuation.ne_zero_iff.mpr hg) (S.real2 g) (fun d => S.w d g)
    (fun d => (S.w d).ne_zero_iff.mpr hg) hle (fun d => S.size d g) g hg rfl
    (fun _ => le_rfl) d

theorem val_two_mul_lt_of_le {F : Type} [Field F] (v : Valuation F Γ) (h2 : v 2 < 1)
    {x : F} {b : Γ} (hb : 0 < b) (hx : v x ≤ b) : v (2 * x) < b := by
  rw [map_mul]
  calc v 2 * v x ≤ v 2 * b := mul_le_mul_of_nonneg_left hx zero_le'
    _ < 1 * b := mul_lt_mul_of_pos_right h2 hb
    _ = b := one_mul b

theorem val_add_eq_of_val_sq_add_mul_lt {F : Type} [Field F] (v : Valuation F Γ) (h2 : v 2 < 1)
    {N X Y : F} {e : Γ} (he : 0 < e) (hX : v X = e) (hY : v Y = e) (hXY : v (X - Y) = e)
    (hN : v (N ^ 2 + X * Y) < e ^ 2) (hNe : v N = e) : v (Y + N) = e := by
  have hle : v (Y + N) ≤ e := (Valuation.map_add _ _ _).trans (by rw [hY, hNe, max_self])
  refine le_antisymm hle (not_lt.mp fun hlt => ?_)
  have hNYLe : v (N - Y) ≤ e := (Valuation.map_sub _ _ _).trans (by rw [hY, hNe, max_self])
  have hProdLt9 : v ((Y + N) * (N - Y)) < e ^ 2 := by
    rw [map_mul, sq]
    exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hlt hNYLe zero_le' he
  have hIdentity20 : Y * (Y + X) = (N ^ 2 + X * Y) - (Y + N) * (N - Y) := by ring
  have hDivPowLe : v (Y * (Y + X)) < e ^ 2 := by
    rw [hIdentity20]; exact Valuation.map_sub_lt _ hN hProdLt9
  have hYX : v (Y + X) < e := by
    by_contra H
    rw [map_mul, hY, sq] at hDivPowLe
    exact absurd hDivPowLe (not_lt.mpr (mul_le_mul_of_nonneg_left (not_lt.mp H) zero_le'))
  have hXYEq : X - Y = (Y + X) - 2 * Y := by ring
  have : v (X - Y) < e := by
    rw [hXYEq]; exact Valuation.map_sub_lt _ hYX (val_two_mul_lt_of_le v h2 he hY.le)
  rw [hXY] at this
  exact lt_irrefl _ this

theorem val_two_inv_lt {F : Type} [Field F] (v : Valuation F Γ) (h2 : v 2 < 1)
    {N A C : F} {e : Γ} (hA : v A = e) (hC : v C = e) (hAC : v (A - C) = e)
    (hN : v (N ^ 2 + A * C) < e ^ 2) :
    v N = e ∧ v (N * (N - A)) = e ^ 2 ∧ v (N * (N - C)) = e ^ 2 ∧
      v (N * (N - A) + N * (N - C)) = e ^ 2 ∧ v (N ^ 2 * (N ^ 2 - A * C)) < e ^ 4 := by
  have he : e ≠ 0 := by
    rintro rfl
    simp at hN
  have he0 : 0 < e := lt_of_le_of_ne zero_le' (Ne.symm he)
  have hSqLt7 : 0 < e ^ 2 := pow_pos he0 2
  have hValACEq : v (A * C) = e ^ 2 := by rw [map_mul, hA, hC, sq]
  have hN2 : v (N ^ 2) = e ^ 2 := by
    have hIdentity20 : N ^ 2 = (N ^ 2 + A * C) - A * C := by ring
    rw [hIdentity20, Valuation.map_sub_eq_of_lt_right _ (by rw [hValACEq]; exact hN), hValACEq]
  have hNe : v N = e := eq_of_sq_eq2 (by rw [← map_pow, hN2])
  have hCN : v (C + N) = e := val_add_eq_of_val_sq_add_mul_lt v h2 he0 hA hC hAC hN hNe
  have hAN : v (A + N) = e := by
    refine val_add_eq_of_val_sq_add_mul_lt v h2 he0 hC hA ?_ (by rw [mul_comm]; exact hN) hNe
    rw [Valuation.map_sub_swap]; exact hAC
  have hs1 : v (N * (N - A)) = e ^ 2 := by
    have hIdentity20 : N * (N - A) = (N ^ 2 + A * C) - A * (C + N) := by ring
    have hWitness : v (A * (C + N)) = e ^ 2 := by rw [map_mul, hA, hCN, sq]
    rw [hIdentity20, Valuation.map_sub_eq_of_lt_right _ (by rw [hWitness]; exact hN), hWitness]
  have hDivBound6 : v (N * (N - C)) = e ^ 2 := by
    have hIdentity20 : N * (N - C) = (N ^ 2 + A * C) - C * (A + N) := by ring
    have hWitness : v (C * (A + N)) = e ^ 2 := by rw [map_mul, hC, hAN, sq]
    rw [hIdentity20, Valuation.map_sub_eq_of_lt_right _ (by rw [hWitness]; exact hN), hWitness]
  have ht : v (N * (N - A) + N * (N - C)) = e ^ 2 := by
    have hIdentity20 : N * (N - A) + N * (N - C) = N * ((A - C) + 2 * (N - A)) := by ring
    have hSumLt7 : v (N - A) ≤ e := (Valuation.map_sub _ _ _).trans (by rw [hA, hNe, max_self])
    rw [hIdentity20, map_mul, Valuation.map_add_eq_of_lt_left _
      (by rw [hAC]; exact val_two_mul_lt_of_le v h2 he0 hSumLt7), hNe, hAC, sq]
  have hDivPowLe : v (N ^ 2 - A * C) < e ^ 2 := by
    have hIdentity20 : N ^ 2 - A * C = (N ^ 2 + A * C) - 2 * (A * C) := by ring
    rw [hIdentity20]
    exact Valuation.map_sub_lt _ hN (val_two_mul_lt_of_le v h2 hSqLt7 hValACEq.le)
  refine ⟨hNe, hs1, hDivBound6, ht, ?_⟩
  rw [map_mul, hN2, show e ^ 4 = e ^ 2 * e ^ 2 by rw [← pow_add]]
  exact mul_lt_mul_of_pos_left hDivPowLe hSqLt7

theorem charP_frobenius_val {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem p K F D) (h2 : S.projectedUnitValuation 2 < 1) {N A C : F} {e : Γ}
    (hA : S.projectedUnitValuation A = e) (hC : S.projectedUnitValuation C = e) (hAC : S.projectedUnitValuation (A - C) = e)
    (hN : S.projectedUnitValuation (N ^ 2 + A * C) < e ^ 2)
    (hS : ∀ d, S.w d (N * (N - A)) ≤ e ^ 2 ∧ S.w d (N * (N - C)) ≤ e ^ 2) (d : S.Dir) :
    S.w d A = e ∧ S.w d C = e ∧ S.w d (A - C) = e := by
  obtain ⟨hNe, h1, h2', ht, hDivPowLe⟩ := val_two_inv_lt S.projectedUnitValuation h2 hA hC hAC hN
  have he : e ≠ 0 := by
    rintro rfl
    simp at hN
  have he0 : 0 < e := lt_of_le_of_ne zero_le' (Ne.symm he)
  have hMaxNeZero3 : N ≠ 0 := S.projectedUnitValuation.ne_zero_iff.mp (by rw [hNe]; exact he)
  have hNonzero : ∀ {g : F}, S.projectedUnitValuation g = e ^ 2 → g ≠ 0 := fun hg =>
    S.projectedUnitValuation.ne_zero_iff.mp (by rw [hg]; exact pow_ne_zero 2 he)
  have hs1 : ∀ d, S.w d (N * (N - A)) = e ^ 2 := fun d => by
    rw [← h1]; exact dir_val_eq_projected_of_forall_le S (hNonzero h1) (fun d => by rw [h1]; exact (hS d).1) d
  have hDivBound6 : ∀ d, S.w d (N * (N - C)) = e ^ 2 := fun d => by
    rw [← h2']; exact dir_val_eq_projected_of_forall_le S (hNonzero h2') (fun d => by rw [h2']; exact (hS d).2) d
  have hst : ∀ d, S.w d (N * (N - A) + N * (N - C)) = e ^ 2 := fun d => by
    rw [← ht]
    refine dir_val_eq_projected_of_forall_le S (hNonzero ht) (fun d => ?_) d
    rw [ht]
    exact (Valuation.map_add _ _ _).trans (by rw [hs1, hDivBound6, max_self])
  have hpr : ∀ d, S.w d (N * (N - A) * (N * (N - C))) = e ^ 4 := fun d => by
    rw [map_mul, hs1, hDivBound6, ← pow_add]
  have hNormEq42 : ∀ d, S.w d N = e := fun d => by
    have hlt : S.w d (N ^ 2 * (N ^ 2 - A * C)) < S.w d (N * (N - A) * (N * (N - C))) :=
      charP_root_val_lt S (hNonzero h1 |> fun h => mul_ne_zero h (hNonzero h2'))
        (by rw [map_mul S.projectedUnitValuation (N * (N - A)), h1, h2', ← pow_add]; exact hDivPowLe) d
    have hIdentity20 : (N * (N - A) + N * (N - C)) * N ^ 2 =
        N * (N - A) * (N * (N - C)) + N ^ 2 * (N ^ 2 - A * C) := by ring
    have hWitness := congrArg (S.w d) hIdentity20
    rw [Valuation.map_add_eq_of_lt_left _ hlt, hpr, map_mul, hst,
      show e ^ 4 = e ^ 2 * e ^ 2 by rw [← pow_add]] at hWitness
    exact eq_of_sq_eq2 (by rw [← map_pow]; exact mul_left_cancel₀ (pow_ne_zero 2 he) hWitness)
  have hq : ∀ d {s : F}, S.w d s ≤ e ^ 2 → S.w d (s * N⁻¹) ≤ e := fun d s hs => by
    rw [map_mul, map_inv₀, hNormEq42]
    calc S.w d s * e⁻¹ ≤ e ^ 2 * e⁻¹ := mul_le_mul_of_nonneg_right hs zero_le'
      _ = e := by rw [sq, mul_assoc, mul_inv_cancel₀ he, mul_one]
  have hALe : ∀ d, S.w d A ≤ S.projectedUnitValuation A := fun d => by
    have hIdentity20 : A = N - N * (N - A) * N⁻¹ := by field_simp; ring
    rw [hA, hIdentity20]
    exact (Valuation.map_sub _ _ _).trans (max_le (hNormEq42 d).le (hq d (hs1 d).le))
  have hCLe : ∀ d, S.w d C ≤ S.projectedUnitValuation C := fun d => by
    have hIdentity20 : C = N - N * (N - C) * N⁻¹ := by field_simp; ring
    rw [hC, hIdentity20]
    exact (Valuation.map_sub _ _ _).trans (max_le (hNormEq42 d).le (hq d (hDivBound6 d).le))
  have hProdLe37 : ∀ d, S.w d (A - C) ≤ S.projectedUnitValuation (A - C) := fun d => by
    have hIdentity20 : A - C = (N * (N - C) - N * (N - A)) * N⁻¹ := by field_simp; ring
    rw [hAC, hIdentity20]
    exact hq d ((Valuation.map_sub _ _ _).trans (by rw [hs1, hDivBound6, max_self]))
  have n0 : ∀ {g : F}, S.projectedUnitValuation g = e → g ≠ 0 := fun hg =>
    S.projectedUnitValuation.ne_zero_iff.mp (by rw [hg]; exact he)
  exact ⟨(dir_val_eq_projected_of_forall_le S (n0 hA) hALe d).trans hA,
    (dir_val_eq_projected_of_forall_le S (n0 hC) hCLe d).trans hC,
    (dir_val_eq_projected_of_forall_le S (n0 hAC) hProdLe37 d).trans hAC⟩

theorem step_frob_bound (translationBound2 : DyadicOcticApproximationBounds) (choiceAxiom : Choice) (nondegeneracy4 : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X) (ho : IsSelectionBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) (hB : X ^ 2 = normalizedBracketSup D S.projectedUnitValuation a ^ 4)
    (hO : ∀ i j, S.projectedUnitValuation (a i - a j) < maxCoordValuation S.projectedUnitValuation a) (hC : ∀ d q, ¬ firstPairMaxRatio (S.w d) (selectedColumn a (algebraMap K F z) q) < 1)
    (hN : S.projectedUnitValuation ((scaledDeletedRowMinor D S.δ0 a 0 / a 0 ^ 3) ^ 2 + (derivativeBracket D a 1 3 / (a 1 * a 3)) * (derivativeBracket D a 2 3 / (a 2 * a 3))) < normalizedBracketSup D S.projectedUnitValuation a ^ 2)
    (hF : S.projectedUnitValuation (derivativeBracket D a 1 3 / (a 1 * a 3)) = normalizedBracketSup D S.projectedUnitValuation a ∧ S.projectedUnitValuation (derivativeBracket D a 2 3 / (a 2 * a 3)) = normalizedBracketSup D S.projectedUnitValuation a ∧ S.projectedUnitValuation ((derivativeBracket D a 1 3 / (a 1 * a 3)) - (derivativeBracket D a 2 3 / (a 2 * a 3))) = normalizedBracketSup D S.projectedUnitValuation a)
    (hS : ∀ d, S.w d ((scaledDeletedRowMinor D S.δ0 a 0 / a 0 ^ 3) * ((scaledDeletedRowMinor D S.δ0 a 0 / a 0 ^ 3) - (derivativeBracket D a 1 3 / (a 1 * a 3)))) ≤ normalizedBracketSup D S.projectedUnitValuation a ^ 2 ∧ S.w d ((scaledDeletedRowMinor D S.δ0 a 0 / a 0 ^ 3) * ((scaledDeletedRowMinor D S.δ0 a 0 / a 0 ^ 3) - (derivativeBracket D a 2 3 / (a 2 * a 3)))) ≤ normalizedBracketSup D S.projectedUnitValuation a ^ 2) :
    ∀ d (f : Fin 3), S.w d (![derivativeBracket D a 2 3 / (a 2 * a 3), derivativeBracket D a 1 3 / (a 1 * a 3), derivativeBracket D a 1 2 / (a 1 * a 2)] f) = normalizedBracketSup D S.projectedUnitValuation a := by
  have h2 : S.projectedUnitValuation 2 < 1 := by simpa using S.small
  have hm := charP_frobenius_val S h2 hF.1 hF.2.1 hF.2.2 hN hS
  have h12 : derivativeBracket D a 1 2 / (a 1 * a 2) =
      derivativeBracket D a 1 3 / (a 1 * a 3) - derivativeBracket D a 2 3 / (a 2 * a 3) := by
    have := hs.ne 1
    have := hs.ne 2
    have := hs.ne 3
    simp only [derivativeBracket]
    field_simp
    ring
  intro d f
  fin_cases f
  · exact (hm d).2.1
  · exact (hm d).1
  · show S.w d (derivativeBracket D a 1 2 / (a 1 * a 2)) = _
    rw [h12]
    exact (hm d).2.2

end Proof2

theorem step_char_bound (translationBound2 : DyadicOcticApproximationBounds) (choiceAxiom : Choice) (nondegeneracy4 : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X) (ho : IsSelectionBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) (hB : X ^ 2 = normalizedBracketSup D S.projectedUnitValuation a ^ 4)
    (hO : ∀ i j, S.projectedUnitValuation (a i - a j) < maxCoordValuation S.projectedUnitValuation a) (hC : ∀ d q, ¬ firstPairMaxRatio (S.w d) (selectedColumn a (algebraMap K F z) q) < 1) :
    ∀ d, (∀ q, ¬ IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) q)) ∧ X ^ 2 ≤ normalizedBracketSup D (S.w d) a ^ 4 := by
  have hN := Proof2.step_root_bound translationBound2 choiceAxiom nondegeneracy4 D S a z X hz hs ht ho hA hB hO hC
  have hM := Proof2.step_val_estimate translationBound2 choiceAxiom nondegeneracy4 D S a z X hz hs ht ho hA hB hO hC
  have hM2 := Proof2.step_newton_bound translationBound2 choiceAxiom nondegeneracy4 D S a z X hz hs ht ho hA hB hO hC hM
  have hF := Proof2.step_singular_bound translationBound2 choiceAxiom nondegeneracy4 D S a z X hz hs ht ho hA hB hO hC hN hM hM2
  have hE := Proof2.step_coeff_estimate translationBound2 choiceAxiom nondegeneracy4 D S a z X hz hs ht ho hA hB hO hC hF
  have hS : ∀ d, S.w d ((scaledDeletedRowMinor D S.δ0 a 0 / a 0 ^ 3) * ((scaledDeletedRowMinor D S.δ0 a 0 / a 0 ^ 3) - (derivativeBracket D a 1 3 / (a 1 * a 3)))) ≤ normalizedBracketSup D S.projectedUnitValuation a ^ 2 ∧
      S.w d ((scaledDeletedRowMinor D S.δ0 a 0 / a 0 ^ 3) * ((scaledDeletedRowMinor D S.δ0 a 0 / a 0 ^ 3) - (derivativeBracket D a 2 3 / (a 2 * a 3)))) ≤ normalizedBracketSup D S.projectedUnitValuation a ^ 2 := by
    intro d
    by_cases h : ∃ q, IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) q)
    · obtain ⟨⟨i, s⟩, hq⟩ := h
      by_cases hi : i = 2
      · subst hi
        exact Proof2.step_final_estimate translationBound2 choiceAxiom nondegeneracy4 D S a z X hz hs ht ho hA hB hO hC hN hM2 hF hE d s hq
      · exact Proof2.step_unique_root translationBound2 choiceAxiom nondegeneracy4 D S a z X hz hs ht ho hA hB hO hC hN hM hF hE d (i, s) hi hq
    · exact Proof2.step_error_bound translationBound2 choiceAxiom nondegeneracy4 D S a z X hz hs ht ho hA hB hO hC d (fun q hq => h ⟨q, hq⟩)
  have hL := Proof2.step_frob_bound translationBound2 choiceAxiom nondegeneracy4 D S a z X hz hs ht ho hA hB hO hC hN hF hS
  have hR := choice_root_val_bound choiceAxiom D S a z X hz hs ht hB hO hC hL
  exact fun d => ⟨hR d, root_val_le_bound S a _ X ht hB hO hC hR d⟩

theorem charP_poly_sep {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem p K F D) (g : F) (hg : g ≠ 0)
    (hd : ∀ d, S.w d g ≤ S.projectedUnitValuation g) :
    ∃ κ : K, S.projectedUnitValuation (algebraMap K F κ) = S.projectedUnitValuation g ∧ S.projectedUnitValuation (g - algebraMap K F κ) < S.projectedUnitValuation g := by
  obtain ⟨c, hc⟩ := S.scale g
  have hg0 : S.projectedUnitValuation g ≠ 0 := by simpa using hg
  have hC : algebraMap K F c ≠ 0 := by
    intro h
    rw [h, map_zero] at hc
    exact hg0 hc
  have hcNe : S.projectedUnitValuation (algebraMap K F c) ≠ 0 := by simpa using hC
  have hcConst : ∀ d, S.w d (algebraMap K F c) = S.projectedUnitValuation (algebraMap K F c) := fun d =>
    eq_of_dim_eq_of_valuation_order_eq8 (by simpa using hC) hcNe (S.size d _) (by rw [S.const d c, S.real2])
  have hpos : 0 < S.projectedUnitValuation (algebraMap K F c) := zero_lt_iff.mpr hcNe
  obtain ⟨c', hc'⟩ := S.regular (g / algebraMap K F c) fun d => by
    rw [map_div₀, hcConst, ← hc, div_le_one₀ (by rw [hc]; exact hpos)]
    exact hd d
  have h1 : S.projectedUnitValuation (g / algebraMap K F c) = 1 := by
    rw [map_div₀, ← hc, div_self hg0]
  have h2 : S.projectedUnitValuation (algebraMap K F c') = 1 := by
    have e : algebraMap K F c' =
        g / algebraMap K F c - (g / algebraMap K F c - algebraMap K F c') := by ring
    rw [e, Valuation.map_sub_eq_of_lt_left _ (by rw [h1]; exact hc'), h1]
  refine ⟨c * c', ?_, ?_⟩
  · rw [map_mul, map_mul, h2, mul_one, hc]
  · have e : g - algebraMap K F (c * c') =
        (g / algebraMap K F c - algebraMap K F c') * algebraMap K F c := by
      rw [map_mul]; field_simp
    rw [e, map_mul, hc]
    exact mul_lt_of_lt_one_left hpos hc'

theorem ext_poly_eval_ne {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (hN : maxCoordValuation S.projectedUnitValuation a ≠ 0)
    (hP : S.projectedUnitValuation (a 0 ^ 4 - a 1 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4)
    (hR : S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4)
    (hQ : S.projectedUnitValuation (a 1 ^ 4 - a 2 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4)
    (hd : ∀ d, S.w d ((a 0 ^ 4 - a 1 ^ 4) / (a 0 ^ 4 - a 2 ^ 4)) ≤ 1) :
    ∃ c : K, S.projectedUnitValuation (algebraMap K F c) = 1 ∧ S.projectedUnitValuation (algebraMap K F c - 1) = 1 ∧
      S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4 ∧
      S.projectedUnitValuation ((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) <
        maxCoordValuation S.projectedUnitValuation a ^ 4 := by
  have hMaxFourthNeZero : maxCoordValuation S.projectedUnitValuation a ^ 4 ≠ 0 := pow_ne_zero _ hN
  have hDiffNeZero2 : a 0 ^ 4 - a 2 ^ 4 ≠ 0 := by
    intro h; rw [h, map_zero] at hR; exact hMaxFourthNeZero hR.symm
  have hP0 : a 0 ^ 4 - a 1 ^ 4 ≠ 0 := by
    intro h; rw [h, map_zero] at hP; exact hMaxFourthNeZero hP.symm
  set g := (a 0 ^ 4 - a 1 ^ 4) / (a 0 ^ 4 - a 2 ^ 4) with hgDef
  have hg1 : S.projectedUnitValuation g = 1 := by rw [hgDef, map_div₀, hP, hR, div_self hMaxFourthNeZero]
  obtain ⟨κ, hκ, hKappaPow⟩ := charP_poly_sep S g (div_ne_zero hP0 hDiffNeZero2)
    (fun d => by rw [hg1]; exact hd d)
  rw [hg1] at hκ hKappaPow
  have hgSubOne : S.projectedUnitValuation (g - 1) = 1 := by
    have e : g - 1 = -(a 1 ^ 4 - a 2 ^ 4) / (a 0 ^ 4 - a 2 ^ 4) := by
      rw [hgDef]; field_simp; ring
    rw [e, map_div₀, Valuation.map_neg, hQ, hR, div_self hMaxFourthNeZero]
  refine ⟨κ, hκ, ?_, hR, ?_⟩
  · have e : algebraMap K F κ - 1 = -(g - algebraMap K F κ) + (g - 1) := by ring
    rw [e, Valuation.map_add_eq_of_lt_right _ (by rw [Valuation.map_neg, hgSubOne]; exact hKappaPow),
      hgSubOne]
  · have e : (a 0 ^ 4 - a 1 ^ 4) - algebraMap K F κ * (a 0 ^ 4 - a 2 ^ 4) =
        (g - algebraMap K F κ) * (a 0 ^ 4 - a 2 ^ 4) := by
      rw [hgDef]; field_simp
    rw [e, map_mul, hR]
    exact mul_lt_of_lt_one_left (zero_lt_iff.mpr hMaxFourthNeZero) hKappaPow

theorem ext_poly_eval_val {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (hs : NondegenerateSolution D a)
    (h : ∀ i j, i ≠ j → S.projectedUnitValuation (a i) = maxCoordValuation S.projectedUnitValuation a → S.projectedUnitValuation (a j) = maxCoordValuation S.projectedUnitValuation a →
      S.projectedUnitValuation (derivativeBracket D a i j / (a i * a j)) = normalizedBracketSup D S.projectedUnitValuation a ∧
      ∀ d, S.w d (derivativeBracket D a i j / (a i * a j)) ≤ normalizedBracketSup D S.projectedUnitValuation a) :
    ∀ i j, i ≠ j → S.projectedUnitValuation (a i) = maxCoordValuation S.projectedUnitValuation a → S.projectedUnitValuation (a j) = maxCoordValuation S.projectedUnitValuation a → ∃ κ : K,
      S.projectedUnitValuation (algebraMap K F κ) = normalizedBracketSup D S.projectedUnitValuation a ∧
      S.projectedUnitValuation (derivativeBracket D a i j / (a i * a j) - algebraMap K F κ) < normalizedBracketSup D S.projectedUnitValuation a := by
  intro i j hij hi hj
  obtain ⟨h0, hd⟩ := h i j hij hi hj
  have hNonzero : derivativeBracket D a i j / (a i * a j) ≠ 0 :=
    div_ne_zero (hs.exists_nondegenerate_index i j hij) (mul_ne_zero (hs.ne i) (hs.ne j))
  obtain ⟨κ, hκ, hKappaPow⟩ := charP_poly_sep S _ hNonzero (fun d => by rw [h0]; exact hd d)
  exact ⟨κ, hκ.trans h0, h0 ▸ hKappaPow⟩

namespace Construction13

theorem first_pair_max_eq_max_coord_valuation_of_not_ratio_lt {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (h : ¬ firstPairMaxRatio w c < 1) : max (w (c 0)) (w (c 1)) = maxCoordValuation w c := by
  have hle : max (w (c 0)) (w (c 1)) ≤ maxCoordValuation w c :=
    max_le (Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 0))
      (Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 1))
  by_cases h0 : maxCoordValuation w c = 0
  · exfalso
    apply h
    simp only [firstPairMaxRatio, h0, div_zero]
    exact zero_lt_one
  · refine le_antisymm hle ?_
    have h1 := not_lt.mp h
    unfold firstPairMaxRatio at h1
    exact (one_le_div₀ (zero_lt_iff.mpr h0)).mp h1

theorem max_coord_valuation_eq_max_max2 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    maxCoordValuation w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  simp only [maxCoordValuation]
  rw [show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} from by decide]
  simp [Finset.sup_insert, max_assoc]

theorem val_zeta_pow_eq {F : Type} [Field F] (w : Valuation F Γ) (ζ : F)
    (h : ζ ^ 8 = -1) : w ζ = 1 := by
  have hMulLe33 : w ζ ^ 8 = 1 ^ 8 := by rw [← map_pow, h, Valuation.map_neg, map_one, one_pow]
  exact (pow_left_inj₀ zero_le zero_le (by norm_num)).mp hMulLe33

theorem step_zeta_bound (translationBound2 : DyadicOcticApproximationBounds) (choiceAxiom : Choice) (nondegeneracy4 : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X)
    (ho : IsSelectionBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) (hB : X ^ 2 = normalizedBracketSup D S.projectedUnitValuation a ^ 4)
    (hO : ¬ ∀ i j, S.projectedUnitValuation (a i - a j) < maxCoordValuation S.projectedUnitValuation a) :
    (∀ i j, i ≠ j → max (S.projectedUnitValuation (a i)) (S.projectedUnitValuation (a j)) = maxCoordValuation S.projectedUnitValuation a) ∧
    X = normalizedBracketSup D S.projectedUnitValuation a ^ 2 ∧ normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a ≤ normalizedBracketSup D S.projectedUnitValuation a ∧
    ∀ k, chartBound5 D S.projectedUnitValuation S.δ0 (kleinFourPermute k a) ≤ S.projectedUnitValuation 2 * normalizedBracketSup D S.projectedUnitValuation a ^ 2 := by
  set ζ := algebraMap K F z with hζ
  have hu : S.projectedUnitValuation ζ = 1 :=
    val_zeta_pow_eq S.projectedUnitValuation ζ (by rw [hζ, ← map_pow, hz, map_neg, map_one])
  have hA' : ¬ ∃ q, firstPairMaxRatio S.projectedUnitValuation (selectedColumn a ζ q) < 1 := fun ⟨q, hq⟩ => hA q hq
  have hq : ∀ q, max (S.projectedUnitValuation (selectedColumn a ζ q 0)) (S.projectedUnitValuation (selectedColumn a ζ q 1)) = maxCoordValuation S.projectedUnitValuation (selectedColumn a ζ q) :=
    fun q => first_pair_max_eq_max_coord_valuation_of_not_ratio_lt S.projectedUnitValuation _ (hA q)
  have key : ∀ q, maxCoordValuation S.projectedUnitValuation a ≤ max (S.projectedUnitValuation (selectedColumn a ζ q 0)) (S.projectedUnitValuation (selectedColumn a ζ q 1)) := by
    intro q
    rw [hq q, max_coord_valuation_eq_max_max2 S.projectedUnitValuation a, max_coord_valuation_eq_max_max2 S.projectedUnitValuation (selectedColumn a ζ q)]
    rcases q with ⟨i, s⟩
    simp only [max_le_iff]
    fin_cases i <;> cases s <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, hu, le_max_iff]
  have hle : ∀ i j, max (S.projectedUnitValuation (a i)) (S.projectedUnitValuation (a j)) ≤ maxCoordValuation S.projectedUnitValuation a := fun i j =>
    max_le (Finset.le_sup (f := fun i => S.projectedUnitValuation (a i)) (Finset.mem_univ i))
      (Finset.le_sup (f := fun i => S.projectedUnitValuation (a i)) (Finset.mem_univ j))
  have hMaxLeFirstPair : maxCoordValuation S.projectedUnitValuation a ≤ max (S.projectedUnitValuation (a 0)) (S.projectedUnitValuation (a 1)) := by
    simpa [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, hu] using key (0, false)
  have hMaxLeLastPair : maxCoordValuation S.projectedUnitValuation a ≤ max (S.projectedUnitValuation (a 2)) (S.projectedUnitValuation (a 3)) := by
    simpa [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, hu] using key (0, true)
  have hMaxLeFirstThird : maxCoordValuation S.projectedUnitValuation a ≤ max (S.projectedUnitValuation (a 0)) (S.projectedUnitValuation (a 2)) := by
    simpa [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, hu] using key (1, false)
  have hNormMaxOneThree : maxCoordValuation S.projectedUnitValuation a ≤ max (S.projectedUnitValuation (a 1)) (S.projectedUnitValuation (a 3)) := by
    simpa [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, hu] using key (1, true)
  have hNormMaxZeroThree : maxCoordValuation S.projectedUnitValuation a ≤ max (S.projectedUnitValuation (a 0)) (S.projectedUnitValuation (a 3)) := by
    simpa [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, hu] using key (2, false)
  have hNormMaxTwoOne : maxCoordValuation S.projectedUnitValuation a ≤ max (S.projectedUnitValuation (a 2)) (S.projectedUnitValuation (a 1)) := by
    simpa [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, hu] using key (2, true)
  have hX : X = normalizedBracketSup D S.projectedUnitValuation a ^ 2 :=
    (pow_left_inj₀ zero_le zero_le two_ne_zero).mp (by rw [hB, ← pow_mul])
  have hxi : selectedPrimaryBoundSquared D S.projectedUnitValuation S.δ0 a ζ = max (normalizedBracketSup D S.projectedUnitValuation a) (normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a) ^ 4 := by
    unfold selectedPrimaryBoundSquared
    rw [dite_eq_right ho.1, dite_eq_right hA']
  have hmax : max (normalizedBracketSup D S.projectedUnitValuation a) (normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a) = normalizedBracketSup D S.projectedUnitValuation a :=
    (pow_left_inj₀ zero_le zero_le (by norm_num : (4 : ℕ) ≠ 0)).mp (by rw [← hxi, ho.2.1, hB])
  have hCoverEq3 : selectedSecondaryBound D S.projectedUnitValuation S.δ0 a ζ = chartBoundSup D S.projectedUnitValuation S.δ0 a := by
    unfold selectedSecondaryBound
    rw [dite_eq_right ho.1, dite_eq_right hA']
  have hjm : normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a ≤ normalizedBracketSup D S.projectedUnitValuation a := by
    rw [← hmax]
    exact le_max_right _ _
  have hij : ∀ i j, i ≠ j → maxCoordValuation S.projectedUnitValuation a ≤ max (S.projectedUnitValuation (a i)) (S.projectedUnitValuation (a j)) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first
      | exact absurd rfl hij
      | exact hMaxLeFirstPair | exact hMaxLeLastPair | exact hMaxLeFirstThird | exact hNormMaxOneThree | exact hNormMaxZeroThree | exact hNormMaxTwoOne
      | exact hMaxLeFirstPair.trans_eq (max_comm _ _) | exact hMaxLeLastPair.trans_eq (max_comm _ _)
      | exact hMaxLeFirstThird.trans_eq (max_comm _ _) | exact hNormMaxOneThree.trans_eq (max_comm _ _)
      | exact hNormMaxZeroThree.trans_eq (max_comm _ _) | exact hNormMaxTwoOne.trans_eq (max_comm _ _)
  refine ⟨fun i j h => le_antisymm (hle i j) (hij i j h), hX, hjm, fun k => ?_⟩
  calc chartBound5 D S.projectedUnitValuation S.δ0 (kleinFourPermute k a) ≤ chartBoundSup D S.projectedUnitValuation S.δ0 a :=
          Finset.le_sup (f := fun k => chartBound5 D S.projectedUnitValuation S.δ0 (kleinFourPermute k a)) (Finset.mem_univ k)
      _ = selectedSecondaryBound D S.projectedUnitValuation S.δ0 a ζ := hCoverEq3.symm
      _ ≤ S.projectedUnitValuation 2 * X := ho.2.2
      _ = S.projectedUnitValuation 2 * normalizedBracketSup D S.projectedUnitValuation a ^ 2 := by rw [hX]

theorem ext_zeta_val_eq {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (n m h P R q g : F)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (hD : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2))
    (hP : P = b 0 ^ 4 - b 1 ^ 4) (hR : R = b 0 ^ 4 - b 2 ^ 4) (hq : q = derivativeBracket D b 1 3)
    (hg : g = h + P * R) (hm : b 0 ^ 7 * m = h * q - b 2 ^ 7 * n) :
    b 2 ^ 6 * (n * R + P * (b 2 * q)) ^ 2 =
      2 * (-(b 2 ^ 10 * b 0 ^ 4 * n ^ 2) + b 2 ^ 6 * n * R * P * (b 2 * q) +
        h * q * b 2 ^ 7 * n + P * R * g * q ^ 2 + q ^ 2 * P * b 0 ^ 4 * (P * b 2 ^ 4 - b 0 ^ 8)) -
      q ^ 2 * g ^ 2 + b 0 ^ 8 * b 2 ^ 6 * (n ^ 2 + b 2 * q * (b 1 * derivativeBracket D b 2 3)) +
      b 0 ^ 14 * (m ^ 2 + b 3 * b 0 * derivativeBracket D b 3 1 * derivativeBracket D b 0 1) := by
  have e1 : b 0 ^ 14 * m ^ 2 = (h * q - b 2 ^ 7 * n) ^ 2 := by rw [← hm]; ring
  rw [show b 0 ^ 14 * (m ^ 2 + b 3 * b 0 * derivativeBracket D b 3 1 * derivativeBracket D b 0 1) =
    b 0 ^ 14 * m ^ 2 + b 0 ^ 14 * (b 3 * b 0 * derivativeBracket D b 3 1 * derivativeBracket D b 0 1) by ring, e1]
  subst hP hR hq hg
  simp only [derivativeBracket]
  linear_combination
    (b 0 ^ 8 * b 1 * (b 1 * D (b 3) - b 3 * D (b 1)) * D (b 3)) * heq -
    (b 0 ^ 8 * b 1 * (b 1 * D (b 3) - b 3 * D (b 1)) * b 3) * hD

theorem charZero_disc_ne_zero {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) (n m h : F) (N E : Γ)
    (hb : ∀ i, w (b i) = N) (hq : w (derivativeBracket D b 1 3) ≤ E * N ^ 2) (hn : w n ≤ E * N ^ 3)
    (h2 : w 2 < 1) (hE : E ≠ 0) (hN : N ≠ 0)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (hD : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2))
    (hm : b 0 ^ 7 * m = h * derivativeBracket D b 1 3 - b 2 ^ 7 * n)
    (hR : w (h + (b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4) ^ 2 / 2) ≤ w 2 * N ^ 8)
    (hRatioNeZero3 : w (n ^ 2 + b 2 * derivativeBracket D b 1 3 * (b 1 * derivativeBracket D b 2 3)) ≤ w 2 * (E ^ 2 * N ^ 6))
    (hA2 : w (m ^ 2 + b 3 * b 0 * derivativeBracket D b 3 1 * derivativeBracket D b 0 1) ≤ w 2 * (E ^ 2 * N ^ 6)) :
    w (n * (b 0 ^ 4 - b 2 ^ 4) - (b 0 ^ 4 - b 1 ^ 4) * (b 2 * derivativeBracket D b 1 3)) < E * N ^ 7 := by
  obtain ⟨P, hP⟩ : ∃ P, P = b 0 ^ 4 - b 1 ^ 4 := ⟨_, rfl⟩
  obtain ⟨R, hR'⟩ : ∃ R, R = b 0 ^ 4 - b 2 ^ 4 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4 := ⟨_, rfl⟩
  obtain ⟨q, hq'⟩ : ∃ q, q = derivativeBracket D b 1 3 := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = h + P * R := ⟨_, rfl⟩
  have hIdentity20 := ext_zeta_val_eq D b n m h P R q g heq hD hP hR' hq' hg (by rw [hm, hq'])
  rw [← hP, ← hR', ← hq']
  rw [← he] at hR
  rw [← hq'] at hq hRatioNeZero3
  have hTwoLeOne2 : w 2 ≤ 1 := h2.le
  have h4 : ∀ i, w (b i ^ 4) = N ^ 4 := fun i => by rw [map_pow, hb]
  have hPb : w P ≤ N ^ 4 := by rw [hP]; exact Valuation.map_sub_le _ (h4 0).le (h4 1).le
  have hRb : w R ≤ N ^ 4 := by rw [hR']; exact Valuation.map_sub_le _ (h4 0).le (h4 2).le
  have hPR : w (P * R) ≤ N ^ 8 := by
    rw [map_mul]
    calc w P * w R ≤ N ^ 4 * N ^ 4 := mul_le_mul' hPb hRb
      _ = N ^ 8 := by rw [← pow_add]
  have hI1 : e ^ 2 = 2 * (P * R + e * b 3 ^ 4) := by
    rw [he, hP, hR']; linear_combination (-1 : F) * heq
  have hee : w e ^ 2 = w 2 * w (P * R + e * b 3 ^ 4) := by rw [← map_pow, hI1, map_mul]
  have heLe : w e ≤ N ^ 4 := by
    by_contra hlt
    rw [not_le] at hlt
    have hpos : 0 < w e := lt_of_le_of_lt zero_le' hlt
    have h1 : w (P * R + e * b 3 ^ 4) ≤ w e * N ^ 4 := by
      apply Valuation.map_add_le
      · calc w (P * R) ≤ N ^ 8 := hPR
          _ = N ^ 4 * N ^ 4 := by rw [← pow_add]
          _ ≤ w e * N ^ 4 := mul_le_mul' hlt.le le_rfl
      · rw [map_mul, h4]
    have h3 : w e * w e ≤ (w 2 * N ^ 4) * w e := by
      calc w e * w e = w e ^ 2 := by rw [sq]
        _ = w 2 * w (P * R + e * b 3 ^ 4) := hee
        _ ≤ w 2 * (w e * N ^ 4) := mul_le_mul' le_rfl h1
        _ = (w 2 * N ^ 4) * w e := by rw [mul_comm (w e), mul_assoc]
    have h5 : w e ≤ w 2 * N ^ 4 := le_of_mul_le_mul_right h3 hpos
    have hPowBound44 : w 2 * N ^ 4 < N ^ 4 :=
      mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ hN)) h2
    exact absurd (lt_of_le_of_lt h5 hPowBound44) (not_lt.mpr hlt.le)
  have hSqLt7 : w e ^ 2 ≤ w 2 * N ^ 8 := by
    rw [hee]
    refine mul_le_mul' le_rfl (Valuation.map_add_le _ hPR ?_)
    rw [map_mul, h4]
    calc w e * N ^ 4 ≤ N ^ 4 * N ^ 4 := mul_le_mul' heLe le_rfl
      _ = N ^ 8 := by rw [← pow_add]
  have hgExpand : g = (h + e ^ 2 / 2) - e * b 3 ^ 4 := by
    rw [hg, hI1]; ring
  have hgBound6 : w g ≤ N ^ 8 := by
    rw [hgExpand]
    refine Valuation.map_sub_le _ (le_trans hR ?_) ?_
    · calc w 2 * N ^ 8 ≤ 1 * N ^ 8 := mul_le_mul' hTwoLeOne2 le_rfl
        _ = N ^ 8 := one_mul _
    · rw [map_mul, h4]
      calc w e * N ^ 4 ≤ N ^ 4 * N ^ 4 := mul_le_mul' heLe le_rfl
        _ = N ^ 8 := by rw [← pow_add]
  have hg2 : w g ^ 2 ≤ w 2 * N ^ 16 := by
    have hle : w g ≤ max (w (h + e ^ 2 / 2)) (w (e * b 3 ^ 4)) := by
      rw [hgExpand]; exact Valuation.map_sub _ _ _
    rcases le_total (w (h + e ^ 2 / 2)) (w (e * b 3 ^ 4)) with hab | hab
    · rw [max_eq_right hab, map_mul, h4] at hle
      calc w g ^ 2 ≤ (w e * N ^ 4) ^ 2 := pow_le_pow_left' hle 2
        _ = w e ^ 2 * N ^ 8 := by rw [mul_pow, ← pow_mul]
        _ ≤ (w 2 * N ^ 8) * N ^ 8 := mul_le_mul' hSqLt7 le_rfl
        _ = w 2 * N ^ 16 := by rw [mul_assoc, ← pow_add]
    · rw [max_eq_left hab] at hle
      calc w g ^ 2 ≤ (w 2 * N ^ 8) ^ 2 := pow_le_pow_left' (le_trans hle hR) 2
        _ = w 2 * (w 2 * N ^ 16) := by
          rw [mul_pow, sq, mul_assoc, ← pow_mul]
        _ ≤ 1 * (w 2 * N ^ 16) := mul_le_mul' hTwoLeOne2 le_rfl
        _ = w 2 * N ^ 16 := one_mul _
  have hhLe : w h ≤ N ^ 8 := by
    have : h = g - P * R := by rw [hg]; ring
    rw [this]; exact Valuation.map_sub_le _ hgBound6 hPR
  have hB : ∀ y : F, w y ≤ E ^ 2 * N ^ 20 → w (2 * y) ≤ w 2 * (E ^ 2 * N ^ 20) :=
    fun y hy => by rw [map_mul]; exact mul_le_mul' le_rfl hy
  have t1 : w (b 2 ^ 10 * b 0 ^ 4 * n ^ 2) ≤ E ^ 2 * N ^ 20 := by
    simp only [map_mul, map_pow, hb]
    calc N ^ 10 * N ^ 4 * w n ^ 2 ≤ N ^ 10 * N ^ 4 * (E * N ^ 3) ^ 2 :=
          mul_le_mul' le_rfl (pow_le_pow_left' hn 2)
      _ = E ^ 2 * N ^ 20 := by simp only [pow_succ, pow_zero, one_mul, mul_pow]; ac_rfl
  have t2 : w (b 2 ^ 6 * n * R * P * (b 2 * q)) ≤ E ^ 2 * N ^ 20 := by
    simp only [map_mul, map_pow, hb]
    calc N ^ 6 * w n * w R * w P * (N * w q) ≤
          N ^ 6 * (E * N ^ 3) * N ^ 4 * N ^ 4 * (N * (E * N ^ 2)) := by
          gcongr
      _ = E ^ 2 * N ^ 20 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hTermLe20 : w (h * q * b 2 ^ 7 * n) ≤ E ^ 2 * N ^ 20 := by
    simp only [map_mul, map_pow, hb]
    calc w h * w q * N ^ 7 * w n ≤ N ^ 8 * (E * N ^ 2) * N ^ 7 * (E * N ^ 3) := by
          gcongr
      _ = E ^ 2 * N ^ 20 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hTermLe19 : w (P * R * g * q ^ 2) ≤ E ^ 2 * N ^ 20 := by
    simp only [map_mul, map_pow]
    calc w P * w R * w g * w q ^ 2 ≤ N ^ 4 * N ^ 4 * N ^ 8 * (E * N ^ 2) ^ 2 := by
          gcongr
      _ = E ^ 2 * N ^ 20 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hPDiff : w (P * b 2 ^ 4 - b 0 ^ 8) ≤ N ^ 8 := by
    refine Valuation.map_sub_le _ ?_ ?_
    · rw [map_mul, h4]
      calc w P * N ^ 4 ≤ N ^ 4 * N ^ 4 := mul_le_mul' hPb le_rfl
        _ = N ^ 8 := by rw [← pow_add]
    · rw [map_pow, hb]
  have hBoundLe21 : w (q ^ 2 * P * b 0 ^ 4 * (P * b 2 ^ 4 - b 0 ^ 8)) ≤ E ^ 2 * N ^ 20 := by
    rw [map_mul, map_mul, map_mul, map_pow, h4]
    calc w q ^ 2 * w P * N ^ 4 * w (P * b 2 ^ 4 - b 0 ^ 8) ≤
          (E * N ^ 2) ^ 2 * N ^ 4 * N ^ 4 * N ^ 8 := by
          gcongr
      _ = E ^ 2 * N ^ 20 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hB2 := hB _ (Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _
    (Valuation.map_add_le _ (by rw [Valuation.map_neg]; exact t1) t2) hTermLe20) hTermLe19) hBoundLe21)
  have hSqLe : w (q ^ 2 * g ^ 2) ≤ w 2 * (E ^ 2 * N ^ 20) := by
    simp only [map_mul, map_pow]
    calc w q ^ 2 * w g ^ 2 ≤ (E * N ^ 2) ^ 2 * (w 2 * N ^ 16) :=
          mul_le_mul' (pow_le_pow_left' hq 2) hg2
      _ = w 2 * (E ^ 2 * N ^ 20) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hNTermBound : w (b 0 ^ 8 * b 2 ^ 6 * (n ^ 2 + b 2 * q * (b 1 * derivativeBracket D b 2 3))) ≤
      w 2 * (E ^ 2 * N ^ 20) := by
    rw [map_mul, map_mul, map_pow, map_pow, hb, hb]
    calc N ^ 8 * N ^ 6 * w (n ^ 2 + b 2 * q * (b 1 * derivativeBracket D b 2 3)) ≤
          N ^ 8 * N ^ 6 * (w 2 * (E ^ 2 * N ^ 6)) := mul_le_mul' le_rfl hRatioNeZero3
      _ = w 2 * (E ^ 2 * N ^ 20) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hMTermBound : w (b 0 ^ 14 * (m ^ 2 + b 3 * b 0 * derivativeBracket D b 3 1 * derivativeBracket D b 0 1)) ≤
      w 2 * (E ^ 2 * N ^ 20) := by
    rw [map_mul, map_pow, hb]
    calc N ^ 14 * w (m ^ 2 + b 3 * b 0 * derivativeBracket D b 3 1 * derivativeBracket D b 0 1) ≤
          N ^ 14 * (w 2 * (E ^ 2 * N ^ 6)) := mul_le_mul' le_rfl hA2
      _ = w 2 * (E ^ 2 * N ^ 20) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hBound158 : w (b 2 ^ 6 * (n * R + P * (b 2 * q)) ^ 2) ≤ w 2 * (E ^ 2 * N ^ 20) := by
    rw [hIdentity20]
    exact Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_sub_le _ hB2 hSqLe) hNTermBound) hMTermBound
  have hT : w (n * R + P * (b 2 * q)) ^ 2 ≤ w 2 * (E ^ 2 * N ^ 14) := by
    rw [map_mul, map_pow, map_pow, hb] at hBound158
    have hPowBound44 : N ^ 6 * w (n * R + P * (b 2 * q)) ^ 2 ≤ N ^ 6 * (w 2 * (E ^ 2 * N ^ 14)) := by
      calc _ ≤ w 2 * (E ^ 2 * N ^ 20) := hBound158
        _ = N ^ 6 * (w 2 * (E ^ 2 * N ^ 14)) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    exact le_of_mul_le_mul_left hPowBound44 (zero_lt_iff.mpr (pow_ne_zero _ hN))
  have hXPos18 : E * N ^ 7 ≠ 0 := mul_ne_zero hE (pow_ne_zero _ hN)
  have hT' : w (n * R + P * (b 2 * q)) < E * N ^ 7 := by
    refine lt_of_pow_lt_pow_left₀ 2 zero_le' (lt_of_le_of_lt hT ?_)
    have hNonzero : E ^ 2 * N ^ 14 ≠ 0 := by
      rw [show E ^ 2 * N ^ 14 = (E * N ^ 7) ^ 2 by rw [mul_pow, ← pow_mul]]
      exact pow_ne_zero _ hXPos18
    calc w 2 * (E ^ 2 * N ^ 14) < E ^ 2 * N ^ 14 :=
          mul_lt_of_lt_one_left (zero_lt_iff.mpr hNonzero) h2
      _ = (E * N ^ 7) ^ 2 := by rw [mul_pow, ← pow_mul]
  have hProdLt3 : w (2 * (P * (b 2 * q))) < E * N ^ 7 := by
    simp only [map_mul]
    rw [hb]
    calc w 2 * (w P * (N * w q)) ≤ w 2 * (N ^ 4 * (N * (E * N ^ 2))) := by gcongr
      _ = w 2 * (E * N ^ 7) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ < E * N ^ 7 := mul_lt_of_lt_one_left (zero_lt_iff.mpr hXPos18) h2
  have hsplit : n * R - P * (b 2 * q) = (n * R + P * (b 2 * q)) - 2 * (P * (b 2 * q)) := by ring
  rw [hsplit]
  exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hT' hProdLt3)

theorem charZero_sep_poly {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2) := by
  have h1 := congrArg D heq
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h1
  have hMulLe33 : (8 : F) ≠ 0 := by norm_num
  apply mul_left_cancel₀ hMulLe33
  norm_num at h1
  linear_combination h1

theorem ext_poly_coeff_val {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) :
    deletedRowDerivativeMinor D b (δ ∘ b) 0 =
      δ (b 1) * derivativeBracket D b 2 3 - δ (b 2) * derivativeBracket D b 1 3 + δ (b 3) * derivativeBracket D b 1 2 := by
  simp only [deletedRowDerivativeMinor, derivativeBracket, Matrix.det_fin_three, Matrix.of_apply]
  simp [Fin.succAbove, Function.comp]
  ring

theorem ext_poly_lead_val {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) :
    deletedRowDerivativeMinor D b (δ ∘ b) 2 =
      δ (b 0) * derivativeBracket D b 1 3 - δ (b 1) * derivativeBracket D b 0 3 + δ (b 3) * derivativeBracket D b 0 1 := by
  simp only [deletedRowDerivativeMinor, derivativeBracket, Matrix.det_fin_three, Matrix.of_apply]
  simp [Fin.succAbove, Function.comp]
  ring

theorem ext_root_mul_val {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) :
    scaledDeletedRowMinor D δ (swapPairs3 b) 0 = scaledDeletedRowMinor D δ b 2 := by
  have e : deletedRowDerivativeMinor D (swapPairs3 b) (δ ∘ swapPairs3 b) 0 = deletedRowDerivativeMinor D b (δ ∘ b) 2 := by
    simp only [deletedRowDerivativeMinor, swapPairs3, Matrix.det_fin_three, Matrix.of_apply]
    simp [Fin.succAbove, Function.comp]
    ring
  show 4 * deletedRowDerivativeMinor D (swapPairs3 b) (δ ∘ swapPairs3 b) 0 = 4 * deletedRowDerivativeMinor D b (δ ∘ b) 2
  rw [e]

theorem ext_root_add_val {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (hD : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2)) :
    b 0 ^ 7 * scaledDeletedRowMinor D δ b 2 = 4 * (b 0 ^ 7 * δ (b 0) + b 3 ^ 7 * δ (b 3) - b 1 ^ 7 * δ (b 1) -
      b 2 ^ 7 * δ (b 2)) * derivativeBracket D b 1 3 - b 2 ^ 7 * scaledDeletedRowMinor D δ b 0 := by
  show b 0 ^ 7 * (4 * deletedRowDerivativeMinor D b (δ ∘ b) 2) = _ - b 2 ^ 7 * (4 * deletedRowDerivativeMinor D b (δ ∘ b) 0)
  rw [ext_poly_coeff_val, ext_poly_lead_val]
  simp only [derivativeBracket]
  linear_combination (-4 * δ (b 1) * D (b 3) + 4 * δ (b 3) * D (b 1)) * heq +
    (4 * δ (b 1) * b 3 - 4 * δ (b 3) * b 1) * hD

theorem ext_root_sub_val {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (k : Fin 4) :
    ∃ j, scaledDeletedRowMinor D δ (kleinFourPermute k a) 0 = scaledDeletedRowMinor D δ a j ∨ scaledDeletedRowMinor D δ (kleinFourPermute k a) 0 = -scaledDeletedRowMinor D δ a j := by
  fin_cases k
  · exact ⟨0, Or.inl rfl⟩
  · refine ⟨1, Or.inr ?_⟩
    have e : deletedRowDerivativeMinor D (kleinFourPermute 1 a) (δ ∘ kleinFourPermute 1 a) 0 = -deletedRowDerivativeMinor D a (δ ∘ a) 1 := by
      simp only [deletedRowDerivativeMinor, kleinFourPermute, Matrix.det_fin_three, Matrix.of_apply]
      simp [Fin.succAbove, Function.comp]
      ring
    show 4 * deletedRowDerivativeMinor D (kleinFourPermute 1 a) (δ ∘ kleinFourPermute 1 a) 0 = -(4 * deletedRowDerivativeMinor D a (δ ∘ a) 1)
    rw [e]; ring
  · exact ⟨2, Or.inl (ext_root_mul_val D δ a)⟩
  · refine ⟨3, Or.inr ?_⟩
    have e : deletedRowDerivativeMinor D (kleinFourPermute 3 a) (δ ∘ kleinFourPermute 3 a) 0 = -deletedRowDerivativeMinor D a (δ ∘ a) 3 := by
      simp only [deletedRowDerivativeMinor, kleinFourPermute, Matrix.det_fin_three, Matrix.of_apply]
      simp [Fin.succAbove, Function.comp]
      ring
    show 4 * deletedRowDerivativeMinor D (kleinFourPermute 3 a) (δ ∘ kleinFourPermute 3 a) 0 = -(4 * deletedRowDerivativeMinor D a (δ ∘ a) 3)
    rw [e]; ring

theorem ext_root_sq_val {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (N E : Γ)
    (hN : N ≠ 0) (hBaseLe14 : w (b 0) = N) (hnA : maxCoordValuation w b = N) (h : chartBound5 D w δ b ≤ w 2 * E ^ 2) :
    w (scaledDeletedRowMinor D δ b 0 ^ 2 + b 1 * b 2 * derivativeBracket D b 1 3 * derivativeBracket D b 2 3) ≤ w 2 * (E ^ 2 * N ^ 6) := by
  rw [chartBound5, if_pos (by rw [hnA, hBaseLe14]), hnA, firstChartExpression, map_div₀, map_pow, hBaseLe14] at h
  have hSeventhPos : N ^ 7 ≠ 0 := pow_ne_zero _ hN
  have hPowSplit19 : N ^ 7 = N * N ^ 6 := by rw [← pow_succ']
  have key : N * (w (scaledDeletedRowMinor D δ b 0 ^ 2 + b 1 * b 2 * derivativeBracket D b 1 3 * derivativeBracket D b 2 3) / N ^ 7) * N ^ 6 =
      w (scaledDeletedRowMinor D δ b 0 ^ 2 + b 1 * b 2 * derivativeBracket D b 1 3 * derivativeBracket D b 2 3) := by
    rw [mul_comm N, mul_assoc, ← hPowSplit19, div_mul_cancel₀ _ hSeventhPos]
  rw [← key, ← mul_assoc]
  exact mul_le_mul' h le_rfl

theorem step_sq_bound (translationBound2 : DyadicOcticApproximationBounds) (choiceAxiom : Choice) (nondegeneracy4 : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X)
    (ho : IsSelectionBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) (hB : X ^ 2 = normalizedBracketSup D S.projectedUnitValuation a ^ 4)
    (hO : ¬ ∀ i j, S.projectedUnitValuation (a i - a j) < maxCoordValuation S.projectedUnitValuation a)
    (hPairMax : ∀ i j, i ≠ j → max (S.projectedUnitValuation (a i)) (S.projectedUnitValuation (a j)) = maxCoordValuation S.projectedUnitValuation a)
    (hX : X = normalizedBracketSup D S.projectedUnitValuation a ^ 2) (hjm : normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a ≤ normalizedBracketSup D S.projectedUnitValuation a)
    (hCVarLe2 : ∀ k, chartBound5 D S.projectedUnitValuation S.δ0 (kleinFourPermute k a) ≤ S.projectedUnitValuation 2 * normalizedBracketSup D S.projectedUnitValuation a ^ 2)
    (hBound158 : ∀ i, S.projectedUnitValuation (a i) = maxCoordValuation S.projectedUnitValuation a) :
    ∀ k, S.projectedUnitValuation (scaledDeletedRowMinor D S.δ0 (kleinFourPermute k a) 0 ^ 2 +
      (kleinFourPermute k a 2 * derivativeBracket D (kleinFourPermute k a) 1 3) * (kleinFourPermute k a 1 * derivativeBracket D (kleinFourPermute k a) 2 3)) <
        normalizedBracketSup D S.projectedUnitValuation a ^ 2 * maxCoordValuation S.projectedUnitValuation a ^ 6 ∧
    S.projectedUnitValuation (scaledDeletedRowMinor D S.δ0 (kleinFourPermute k a) 0 * (kleinFourPermute k a 0 ^ 4 - kleinFourPermute k a 2 ^ 4) -
      (kleinFourPermute k a 0 ^ 4 - kleinFourPermute k a 1 ^ 4) * (kleinFourPermute k a 2 * derivativeBracket D (kleinFourPermute k a) 1 3)) <
        normalizedBracketSup D S.projectedUnitValuation a * maxCoordValuation S.projectedUnitValuation a ^ 7 := by
  intro k
  have hCF : CharZero F := ⟨fun x y hxy => by
    have h' : algebraMap K F (x : K) = algebraMap K F (y : K) := by simpa using hxy
    exact Nat.cast_injective ((algebraMap K F).injective h')⟩
  have hMaxNeZero3 : maxCoordValuation S.projectedUnitValuation a ≠ 0 := by
    rw [← hBound158 0]; exact (Valuation.ne_zero_iff _).mpr (hs.ne 0)
  have hPermCoord : ∀ k i, ∃ j, kleinFourPermute k a i = a j := by
    intro k i
    fin_cases k <;> fin_cases i
    all_goals
      first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩
  have hPermVal2 : ∀ k i, S.projectedUnitValuation (kleinFourPermute k a i) = maxCoordValuation S.projectedUnitValuation a := fun k i => by
    obtain ⟨j, hj⟩ := hPermCoord k i; rw [hj, hBound158]
  have hPermNorm : ∀ k, maxCoordValuation S.projectedUnitValuation (kleinFourPermute k a) = maxCoordValuation S.projectedUnitValuation a := by
    intro k
    show Finset.univ.sup (fun i => S.projectedUnitValuation (kleinFourPermute k a i)) = _
    rw [show (fun i => S.projectedUnitValuation (kleinFourPermute k a i)) = fun _ => maxCoordValuation S.projectedUnitValuation a from funext (hPermVal2 k)]
    exact Finset.sup_const Finset.univ_nonempty _
  have hsup : (Finset.univ.sup fun q : Fin 4 × Fin 4 => S.projectedUnitValuation (derivativeBracket D a q.1 q.2)) =
      normalizedBracketSup D S.projectedUnitValuation a * maxCoordValuation S.projectedUnitValuation a ^ 2 := by
    rw [normalizedBracketSup, div_mul_cancel₀ _ (pow_ne_zero _ hMaxNeZero3)]
  have hComboBound : ∀ i j, S.projectedUnitValuation (derivativeBracket D a i j) ≤ normalizedBracketSup D S.projectedUnitValuation a * maxCoordValuation S.projectedUnitValuation a ^ 2 := fun i j => by
    rw [← hsup]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.projectedUnitValuation (derivativeBracket D a q.1 q.2))
      (Finset.mem_univ (i, j))
  have hDeltaQuotLt : normalizedBracketSup D S.projectedUnitValuation a ≠ 0 := by
    intro h0
    have h1 := hComboBound 0 1
    rw [h0, zero_mul, le_zero_iff, Valuation.zero_iff] at h1
    exact hs.exists_nondegenerate_index 0 1 (by decide) h1
  have hmi : ∀ j, S.projectedUnitValuation (scaledDeletedRowMinor D S.δ0 a j) ≤ normalizedBracketSup D S.projectedUnitValuation a * maxCoordValuation S.projectedUnitValuation a ^ 3 := fun j => by
    have h1 : normalizedCubicMinor D S.projectedUnitValuation S.δ0 a j ≤ normalizedBracketSup D S.projectedUnitValuation a :=
      le_trans (Finset.le_sup (f := normalizedCubicMinor D S.projectedUnitValuation S.δ0 a) (Finset.mem_univ j)) hjm
    have h2 : S.projectedUnitValuation (scaledDeletedRowMinor D S.δ0 a j) = normalizedCubicMinor D S.projectedUnitValuation S.δ0 a j * maxCoordValuation S.projectedUnitValuation a ^ 3 := by
      rw [normalizedCubicMinor, div_mul_cancel₀ _ (pow_ne_zero _ hMaxNeZero3)]
    rw [h2]; exact mul_le_mul' h1 le_rfl
  have hFermatPerm : ∀ k, kleinFourPermute k a 0 ^ 8 + kleinFourPermute k a 3 ^ 8 = kleinFourPermute k a 1 ^ 8 + kleinFourPermute k a 2 ^ 8 := by
    intro k
    have e := hs.eq
    fin_cases k
    · exact e
    · show a 1 ^ 8 + a 2 ^ 8 = a 0 ^ 8 + a 3 ^ 8
      linear_combination (-1 : F) * e
    · show a 2 ^ 8 + a 1 ^ 8 = a 3 ^ 8 + a 0 ^ 8
      linear_combination (-1 : F) * e
    · show a 3 ^ 8 + a 0 ^ 8 = a 2 ^ 8 + a 1 ^ 8
      linear_combination e
  have hPermExists : ∀ k, ∃ k', kleinFourPermute k' a = swapPairs3 (kleinFourPermute k a) := by
    intro k
    fin_cases k
    · exact ⟨2, by funext i; fin_cases i <;> rfl⟩
    · exact ⟨3, by funext i; fin_cases i <;> rfl⟩
    · exact ⟨0, by funext i; fin_cases i <;> rfl⟩
    · exact ⟨1, by funext i; fin_cases i <;> rfl⟩
  have h2 : S.projectedUnitValuation 2 < 1 := by simpa using S.small
  obtain ⟨k', hk'⟩ := hPermExists k
  have hRatioNeZero3 := ext_root_sq_val D S.projectedUnitValuation S.δ0 (kleinFourPermute k a) _ _ hMaxNeZero3 (hPermVal2 k 0) (hPermNorm k) (hCVarLe2 k)
  have hA2 := ext_root_sq_val D S.projectedUnitValuation S.δ0 (swapPairs3 (kleinFourPermute k a)) _ _ hMaxNeZero3
    (by rw [← hk']; exact hPermVal2 k' 0) (by rw [← hk']; exact hPermNorm k')
    (by rw [← hk']; exact hCVarLe2 k')
  rw [ext_root_mul_val] at hA2
  have hMinorVal : S.projectedUnitValuation (scaledDeletedRowMinor D S.δ0 (kleinFourPermute k a) 2 ^ 2 + kleinFourPermute k a 3 * kleinFourPermute k a 0 *
      derivativeBracket D (kleinFourPermute k a) 3 1 * derivativeBracket D (kleinFourPermute k a) 0 1) ≤
      S.projectedUnitValuation 2 * (normalizedBracketSup D S.projectedUnitValuation a ^ 2 * maxCoordValuation S.projectedUnitValuation a ^ 6) := hA2
  have hCoeffAux16 : S.projectedUnitValuation (scaledDeletedRowMinor D S.δ0 (kleinFourPermute k a) 0 ^ 2 +
      kleinFourPermute k a 2 * derivativeBracket D (kleinFourPermute k a) 1 3 * (kleinFourPermute k a 1 * derivativeBracket D (kleinFourPermute k a) 2 3)) ≤
      S.projectedUnitValuation 2 * (normalizedBracketSup D S.projectedUnitValuation a ^ 2 * maxCoordValuation S.projectedUnitValuation a ^ 6) := by
    rw [show scaledDeletedRowMinor D S.δ0 (kleinFourPermute k a) 0 ^ 2 +
      kleinFourPermute k a 2 * derivativeBracket D (kleinFourPermute k a) 1 3 * (kleinFourPermute k a 1 * derivativeBracket D (kleinFourPermute k a) 2 3) =
      scaledDeletedRowMinor D S.δ0 (kleinFourPermute k a) 0 ^ 2 + kleinFourPermute k a 1 * kleinFourPermute k a 2 * derivativeBracket D (kleinFourPermute k a) 1 3 *
        derivativeBracket D (kleinFourPermute k a) 2 3 by ring]
    exact hRatioNeZero3
  have hq : S.projectedUnitValuation (derivativeBracket D (kleinFourPermute k a) 1 3) ≤ normalizedBracketSup D S.projectedUnitValuation a * maxCoordValuation S.projectedUnitValuation a ^ 2 := by
    obtain ⟨j, hj⟩ := hPermCoord k 1
    obtain ⟨j', hj'⟩ := hPermCoord k 3
    rw [show derivativeBracket D (kleinFourPermute k a) 1 3 = derivativeBracket D a j j' by simp only [derivativeBracket, hj, hj']]
    exact hComboBound j j'
  have hn : S.projectedUnitValuation (scaledDeletedRowMinor D S.δ0 (kleinFourPermute k a) 0) ≤ normalizedBracketSup D S.projectedUnitValuation a * maxCoordValuation S.projectedUnitValuation a ^ 3 := by
    obtain ⟨j, hj | hj⟩ := ext_root_sub_val D S.δ0 a k
    · rw [hj]; exact hmi j
    · rw [hj, Valuation.map_neg]; exact hmi j
  have hR := (translationBound2 K F S.projectedUnitValuation S.δ0 h2 S.generatorPencil2).1 (kleinFourPermute k a) (hFermatPerm k)
  rw [hPermNorm k] at hR
  have hD := charZero_sep_poly D (kleinFourPermute k a) (hFermatPerm k)
  refine ⟨?_, ?_⟩
  · exact lt_of_le_of_lt hCoeffAux16 (mul_lt_of_lt_one_left (zero_lt_iff.mpr
      (mul_ne_zero (pow_ne_zero 2 hDeltaQuotLt) (pow_ne_zero 6 hMaxNeZero3))) h2)
  · exact charZero_disc_ne_zero D S.projectedUnitValuation (kleinFourPermute k a) _ _ _ _ _ (hPermVal2 k) hq hn h2 hDeltaQuotLt hMaxNeZero3
      (hFermatPerm k) hD (ext_root_add_val D S.δ0 (kleinFourPermute k a) (hFermatPerm k) hD) hR hCoeffAux16 hMinorVal

theorem char_two_sum_sq_eq {k : Type} [Field k] (h2 : (2 : k) = 0)
    (x1 secondCoord3 thirdCoord2 auxTerm7 hBound03 auxCoeff3 crossTerm4 u v : k) (hx1 : x1 ≠ 0) (hx2 : secondCoord3 ≠ 0)
    (heq : 1 + thirdCoord2 ^ 8 - x1 ^ 8 - secondCoord3 ^ 8 = 0)
    (hCoordRelation6 : hBound03 - (x1 ^ 7 * auxCoeff3 + secondCoord3 ^ 7 * crossTerm4) = 0)
    (hRelation61 : crossTerm4 - secondCoord3 * hBound03 + thirdCoord2 * auxTerm7 = 0)
    (hSqLt6 : u ^ 2 + secondCoord3 * auxCoeff3 * (x1 * crossTerm4) = 0)
    (hBoundPos3 : u * (1 - secondCoord3 ^ 4) - (1 - x1 ^ 4) * (secondCoord3 * auxCoeff3) = 0)
    (hOneLeE : v ^ 2 + thirdCoord2 * auxTerm7 * -crossTerm4 = 0)
    (hEBound6 : v * (x1 ^ 4 - thirdCoord2 ^ 4) - (x1 ^ 4 - 1) * (thirdCoord2 * auxTerm7) = 0) :
    u * (1 - x1 ^ 4) - (1 - secondCoord3 ^ 4) * (x1 * crossTerm4) = 0 := by
  by_cases hq : auxCoeff3 = 0
  · subst hq
    have hu : u = 0 := by
      have h : u ^ 2 = 0 := by linear_combination hSqLt6
      exact (pow_eq_zero_iff two_ne_zero).mp h
    have hA : thirdCoord2 * auxTerm7 = (secondCoord3 ^ 8 - 1) * crossTerm4 := by linear_combination hRelation61 + secondCoord3 * hCoordRelation6
    have hB : v = crossTerm4 * (1 - secondCoord3 ^ 4) := by
      have h : (v - crossTerm4 * (1 - secondCoord3 ^ 4)) ^ 2 = 0 := by
        linear_combination hOneLeE + crossTerm4 * hA + crossTerm4 * (secondCoord3 ^ 4 - 1) * (crossTerm4 * secondCoord3 ^ 4 + v) * h2
      linear_combination (pow_eq_zero_iff two_ne_zero).mp h
    have hC : x1 ^ 4 - thirdCoord2 ^ 4 = 1 - secondCoord3 ^ 4 := by
      have h : (x1 ^ 4 - thirdCoord2 ^ 4 - (1 - secondCoord3 ^ 4)) ^ 2 = 0 := by
        linear_combination -heq + (x1 ^ 4 * secondCoord3 ^ 4 - x1 ^ 4 * thirdCoord2 ^ 4 - x1 ^ 4 - secondCoord3 ^ 4 * thirdCoord2 ^ 4
          - secondCoord3 ^ 4 + thirdCoord2 ^ 8 + thirdCoord2 ^ 4 + 1) * h2
      linear_combination (pow_eq_zero_iff two_ne_zero).mp h
    have hD : x1 ^ 4 * (crossTerm4 * (1 - secondCoord3 ^ 4) ^ 2) = 0 := by
      linear_combination -(hEBound6 - v * hC - (1 - secondCoord3 ^ 4) * hB + (x1 ^ 4 - 1) * hA)
        - crossTerm4 * (x1 ^ 4 - secondCoord3 ^ 4) * (secondCoord3 ^ 4 - 1) * h2
    have hE : crossTerm4 * (1 - secondCoord3 ^ 4) = 0 := by
      have h3 : crossTerm4 * (1 - secondCoord3 ^ 4) ^ 2 = 0 := (mul_eq_zero.mp hD).resolve_left (pow_ne_zero _ hx1)
      have h4 : (crossTerm4 * (1 - secondCoord3 ^ 4)) ^ 2 = 0 := by linear_combination crossTerm4 * h3
      exact (pow_eq_zero_iff two_ne_zero).mp h4
    linear_combination (1 - x1 ^ 4) * hu - x1 * hE
  · have h : secondCoord3 * auxCoeff3 * (u * (1 - x1 ^ 4) - (1 - secondCoord3 ^ 4) * (x1 * crossTerm4)) = 0 := by
      linear_combination u * hBoundPos3 - (1 - secondCoord3 ^ 4) * hSqLt6 - auxCoeff3 * u * secondCoord3 * (x1 ^ 4 - 1) * h2
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hx2 hq)

theorem val_y_sq_le {F : Type} [Field F] (w : Valuation F Γ) (y : w.valuationSubring) :
    IsLocalRing.residue w.valuationSubring y = 0 ↔ w (y : F) < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  exact (Valuation.isEquiv_valuation_valuationSubring w).lt_one_iff_lt_one.symm

theorem val_y_sq_lt {F : Type} [Field F] (w : Valuation F Γ) (y : w.valuationSubring)
    (h : w (y : F) = 1) : IsLocalRing.residue w.valuationSubring y ≠ 0 := by
  rw [IsLocalRing.residue_ne_zero_iff_isUnit, ValuationSubring.valuation_eq_one_iff]
  exact (Valuation.isEquiv_valuation_valuationSubring w).eq_one_iff_eq_one.1 h

theorem val_x_cube_le {F : Type} [Field F] (w : Valuation F Γ) (x : F) (h : w x ≤ 1) :
    ∃ y : w.valuationSubring, (y : F) = x :=
  ⟨⟨x, (Valuation.mem_valuationSubring_iff w x).2 h⟩, rfl⟩

theorem val_two_mul_le {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1)
    (x0 x1 secondCoord3 thirdCoord2 comboSecond pairFirst pairSecond comboLast m0 m1 e : F) (hx0 : x0 ≠ 0) (he : e ≠ 0)
    (hx1 : w x1 = w x0) (hx2 : w secondCoord3 = w x0) (hx3 : w thirdCoord2 = w x0)
    (hSwap12 : w comboSecond ≤ w e) (hPairLe4 : w pairFirst ≤ w e) (hThirdLe3 : w pairSecond ≤ w e) (hComboLe3 : w comboLast ≤ w e)
    (heq : x0 ^ 8 + thirdCoord2 ^ 8 = x1 ^ 8 + secondCoord3 ^ 8)
    (hCoordRelation6 : x0 ^ 7 * pairFirst = x1 ^ 7 * pairSecond + secondCoord3 ^ 7 * comboLast)
    (hRelation61 : x0 * comboLast - secondCoord3 * pairFirst + thirdCoord2 * comboSecond = 0)
    (hSqLt6 : w (m0 ^ 2 + secondCoord3 * pairSecond * (x1 * comboLast)) < (w e * w x0) ^ 2)
    (hBoundPos3 : w (m0 * (x0 ^ 4 - secondCoord3 ^ 4) - (x0 ^ 4 - x1 ^ 4) * (secondCoord3 * pairSecond)) < w e * w x0 ^ 5)
    (hOneLeE : w (m1 ^ 2 + thirdCoord2 * comboSecond * (x0 * -comboLast)) < (w e * w x0) ^ 2)
    (hEBound6 : w (m1 * (x1 ^ 4 - thirdCoord2 ^ 4) - (x1 ^ 4 - x0 ^ 4) * (thirdCoord2 * comboSecond)) < w e * w x0 ^ 5) :
    w (m0 * (x0 ^ 4 - x1 ^ 4) - (x0 ^ 4 - secondCoord3 ^ 4) * (x1 * comboLast)) < w e * w x0 ^ 5 := by
  have hw0 : w x0 ≠ 0 := (Valuation.ne_zero_iff w).2 hx0
  have hwe : w e ≠ 0 := (Valuation.ne_zero_iff w).2 he
  have hex : e * x0 ≠ 0 := mul_ne_zero he hx0
  have hValMul : w (e * x0) = w e * w x0 := Valuation.map_mul w _ _
  have hmb : ∀ m q : F, w (m ^ 2 + q) < (w e * w x0) ^ 2 → w q ≤ (w e * w x0) ^ 2 →
      w m ≤ w (e * x0) := by
    intro m q h1 hSumLt8
    have h3 : w (m ^ 2) ≤ (w e * w x0) ^ 2 := by
      rw [show m ^ 2 = (m ^ 2 + q) - q by ring]
      exact Valuation.map_sub_le w h1.le hSumLt8
    rw [Valuation.map_pow] at h3
    rw [hValMul]
    exact le_of_pow_le_pow_left₀ two_ne_zero zero_le h3
  have hProdLe36 : w (secondCoord3 * pairSecond * (x1 * comboLast)) ≤ (w e * w x0) ^ 2 := by
    simp only [Valuation.map_mul, hx1, hx2]
    calc _ ≤ w x0 * w e * (w x0 * w e) :=
          mul_le_mul' (mul_le_mul' le_rfl hThirdLe3) (mul_le_mul' le_rfl hComboLe3)
      _ = (w e * w x0) ^ 2 := by rw [sq]; ac_rfl
  have hProdLe38 : w (thirdCoord2 * comboSecond * (x0 * -comboLast)) ≤ (w e * w x0) ^ 2 := by
    simp only [Valuation.map_mul, Valuation.map_neg, hx3]
    calc _ ≤ w x0 * w e * (w x0 * w e) :=
          mul_le_mul' (mul_le_mul' le_rfl hSwap12) (mul_le_mul' le_rfl hComboLe3)
      _ = (w e * w x0) ^ 2 := by rw [sq]; ac_rfl
  have hl : ∀ x c : F, c ≠ 0 → w x ≤ w c → w (x / c) ≤ 1 := fun x c hc h => by
    rw [Valuation.map_div]
    exact (div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hc))).2 h
  have hd : ∀ x c : F, c ≠ 0 → x = x / c * c := fun x c hc => (div_mul_cancel₀ x hc).symm
  obtain ⟨ratioOne, hValLe43⟩ := val_x_cube_le w (x1 / x0) (hl _ _ hx0 hx1.le)
  obtain ⟨ratioTwo, hSqPos2⟩ := val_x_cube_le w (secondCoord3 / x0) (hl _ _ hx0 hx2.le)
  obtain ⟨ratioThree, hRatioThree⟩ := val_x_cube_le w (thirdCoord2 / x0) (hl _ _ hx0 hx3.le)
  obtain ⟨ratio02, hRatioE⟩ := val_x_cube_le w (comboSecond / e) (hl _ _ he hSwap12)
  obtain ⟨ratio03, hRatio03⟩ := val_x_cube_le w (pairFirst / e) (hl _ _ he hPairLe4)
  obtain ⟨Scale2, hRatio13⟩ := val_x_cube_le w (pairSecond / e) (hl _ _ he hThirdLe3)
  obtain ⟨ratio23, hRatioAlt⟩ := val_x_cube_le w (comboLast / e) (hl _ _ he hComboLe3)
  obtain ⟨U, hU⟩ := val_x_cube_le w (m0 / (e * x0)) (hl _ _ hex (hmb m0 _ hSqLt6 hProdLe36))
  obtain ⟨V, hV⟩ := val_x_cube_le w (m1 / (e * x0)) (hl _ _ hex (hmb m1 _ hOneLeE hProdLe38))
  have hxOneMul : x1 = (ratioOne : F) * x0 := by rw [hValLe43]; exact hd _ _ hx0
  have hxTwoMul : secondCoord3 = (ratioTwo : F) * x0 := by rw [hSqPos2]; exact hd _ _ hx0
  have hxThreeMul : thirdCoord2 = (ratioThree : F) * x0 := by rw [hRatioThree]; exact hd _ _ hx0
  have hPair02Mul : comboSecond = (ratio02 : F) * e := by rw [hRatioE]; exact hd _ _ he
  have hPair03Mul : pairFirst = (ratio03 : F) * e := by rw [hRatio03]; exact hd _ _ he
  have hPair13Mul : pairSecond = (Scale2 : F) * e := by rw [hRatio13]; exact hd _ _ he
  have hPair23Mul : comboLast = (ratio23 : F) * e := by rw [hRatioAlt]; exact hd _ _ he
  have hmZero : m0 = (U : F) * (e * x0) := by rw [hU]; exact hd _ _ hex
  have hmOne : m1 = (V : F) * (e * x0) := by rw [hV]; exact hd _ _ hex
  have hu1 : ∀ (Y : w.valuationSubring) (x : F), (Y : F) = x / x0 → w x = w x0 →
      IsLocalRing.residue w.valuationSubring Y ≠ 0 := by
    intro Y x hY hx
    apply val_y_sq_lt
    rw [hY, Valuation.map_div, hx, div_self hw0]
  have hDivPowLe : ∀ (P s E : F) (c : Γ), P * s = E → w E < c → w s = c → w P < 1 := by
    intro P s E c h h' hs
    rw [← h, Valuation.map_mul, hs] at h'
    exact lt_one_of_mul_lt_left h'
  have hz : ∀ (P s E : F), P * s = E → E = 0 → s ≠ 0 → w P < 1 := by
    intro P s E h h0 hs
    have hP : P = 0 := by rw [h0] at h; exact (mul_eq_zero.mp h).resolve_right hs
    rw [hP, Valuation.map_zero]
    exact zero_lt_one
  have hr : ∀ y : w.valuationSubring, w (y : F) < 1 →
      IsLocalRing.residue w.valuationSubring y = 0 := fun y h => (val_y_sq_le w y).2 h
  have hProdNe : x0 * e ≠ 0 := mul_ne_zero hx0 he
  have r1 := hr (1 + ratioThree ^ 8 - ratioOne ^ 8 - ratioTwo ^ 8) (by
    push_cast
    exact hz _ (x0 ^ 8) _ (by simp only [hxOneMul, hxTwoMul, hxThreeMul]; ring) (sub_eq_zero.2 heq)
      (pow_ne_zero _ hx0))
  have r2 := hr (ratio03 - (ratioOne ^ 7 * Scale2 + ratioTwo ^ 7 * ratio23)) (by
    push_cast
    exact hz _ (x0 ^ 7 * e) _ (by simp only [hxOneMul, hxTwoMul, hPair03Mul, hPair13Mul, hPair23Mul]; ring)
      (sub_eq_zero.2 hCoordRelation6) (mul_ne_zero (pow_ne_zero _ hx0) he))
  have hDeltaEDef := hr (ratio23 - ratioTwo * ratio03 + ratioThree * ratio02) (by
    push_cast
    exact hz _ (x0 * e) _ (by simp only [hxTwoMul, hxThreeMul, hPair02Mul, hPair03Mul, hPair23Mul]; ring) hRelation61 hProdNe)
  have hErrSumEq := hr (U ^ 2 + ratioTwo * Scale2 * (ratioOne * ratio23)) (by
    push_cast
    exact hDivPowLe _ ((e * x0) ^ 2) _ _ (by simp only [hmZero, hxOneMul, hxTwoMul, hPair13Mul, hPair23Mul]; ring) hSqLt6
      (by rw [Valuation.map_pow, hValMul]))
  have hDeltaDenomDef := hr (U * (1 - ratioTwo ^ 4) - (1 - ratioOne ^ 4) * (ratioTwo * Scale2)) (by
    push_cast
    exact hDivPowLe _ (e * x0 ^ 5) _ _ (by simp only [hmZero, hxOneMul, hxTwoMul, hPair13Mul]; ring) hBoundPos3
      (by rw [Valuation.map_mul, Valuation.map_pow]))
  have hRelV := hr (V ^ 2 + ratioThree * ratio02 * -ratio23) (by
    push_cast
    exact hDivPowLe _ ((e * x0) ^ 2) _ _ (by simp only [hmOne, hxThreeMul, hPair02Mul, hPair23Mul]; ring) hOneLeE
      (by rw [Valuation.map_pow, hValMul]))
  have hRelMix := hr (V * (ratioOne ^ 4 - ratioThree ^ 4) - (ratioOne ^ 4 - 1) * (ratioThree * ratio02)) (by
    push_cast
    exact hDivPowLe _ (e * x0 ^ 5) _ _ (by simp only [hmOne, hxOneMul, hxThreeMul, hPair02Mul]; ring) hEBound6
      (by rw [Valuation.map_mul, Valuation.map_pow]))
  have hTwoMem := hr (1 + 1) (by
    rw [show (((1 + 1 : w.valuationSubring)) : F) = 2 by push_cast; ring]
    exact h2)
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_neg] at r1 r2 hDeltaEDef hErrSumEq hDeltaDenomDef hRelV hRelMix hTwoMem
  have key := char_two_sum_sq_eq (by linear_combination hTwoMem)
    (IsLocalRing.residue w.valuationSubring ratioOne) (IsLocalRing.residue w.valuationSubring ratioTwo)
    (IsLocalRing.residue w.valuationSubring ratioThree) (IsLocalRing.residue w.valuationSubring ratio02)
    (IsLocalRing.residue w.valuationSubring ratio03) (IsLocalRing.residue w.valuationSubring Scale2)
    (IsLocalRing.residue w.valuationSubring ratio23) (IsLocalRing.residue w.valuationSubring U)
    (IsLocalRing.residue w.valuationSubring V)
    (hu1 ratioOne x1 hValLe43 hx1) (hu1 ratioTwo secondCoord3 hSqPos2 hx2) (by linear_combination r1) (by linear_combination r2)
    (by linear_combination hDeltaEDef) (by linear_combination hErrSumEq) (by linear_combination hDeltaDenomDef)
    (by linear_combination hRelV) (by linear_combination hRelMix)
  have hT : w ((U * (1 - ratioOne ^ 4) - (1 - ratioTwo ^ 4) * (ratioOne * ratio23) : w.valuationSubring) : F) < 1 :=
    (val_y_sq_le w _).1 (by
      simp only [map_sub, map_mul, map_pow, map_one]
      linear_combination key)
  push_cast at hT
  have hfac : m0 * (x0 ^ 4 - x1 ^ 4) - (x0 ^ 4 - secondCoord3 ^ 4) * (x1 * comboLast) =
      ((U : F) * (1 - ratioOne ^ 4) - (1 - ratioTwo ^ 4) * (ratioOne * ratio23)) * (e * x0 ^ 5) := by
    simp only [hmZero, hxOneMul, hxTwoMul, hPair23Mul]; ring
  rw [hfac, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow]
  calc _ < 1 * (w e * w x0 ^ 5) :=
        mul_lt_mul_of_pos_right hT (zero_lt_iff.2 (mul_ne_zero hwe (pow_ne_zero _ hw0)))
    _ = w e * w x0 ^ 5 := one_mul _

theorem step_two_adic_bound (translationBound2 : DyadicOcticApproximationBounds) (choiceAxiom : Choice) (nondegeneracy4 : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X)
    (ho : IsSelectionBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) (hB : X ^ 2 = normalizedBracketSup D S.projectedUnitValuation a ^ 4)
    (hO : ¬ ∀ i j, S.projectedUnitValuation (a i - a j) < maxCoordValuation S.projectedUnitValuation a)
    (hPairMax : ∀ i j, i ≠ j → max (S.projectedUnitValuation (a i)) (S.projectedUnitValuation (a j)) = maxCoordValuation S.projectedUnitValuation a)
    (hX : X = normalizedBracketSup D S.projectedUnitValuation a ^ 2) (hjm : normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a ≤ normalizedBracketSup D S.projectedUnitValuation a)
    (hCVarLe2 : ∀ k, chartBound5 D S.projectedUnitValuation S.δ0 (kleinFourPermute k a) ≤ S.projectedUnitValuation 2 * normalizedBracketSup D S.projectedUnitValuation a ^ 2)
    (hBound158 : ∀ i, S.projectedUnitValuation (a i) = maxCoordValuation S.projectedUnitValuation a) :
    ∀ k, S.projectedUnitValuation (scaledDeletedRowMinor D S.δ0 (kleinFourPermute k a) 0 * (kleinFourPermute k a 0 ^ 4 - kleinFourPermute k a 1 ^ 4) -
      (kleinFourPermute k a 0 ^ 4 - kleinFourPermute k a 2 ^ 4) * (kleinFourPermute k a 1 * derivativeBracket D (kleinFourPermute k a) 2 3)) <
        normalizedBracketSup D S.projectedUnitValuation a * maxCoordValuation S.projectedUnitValuation a ^ 7 := by
  intro k
  have h2 : S.projectedUnitValuation 2 < 1 := by simpa using S.small
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hnA : maxCoordValuation S.projectedUnitValuation a ≠ 0 := by rw [← hBound158 0]; exact (Valuation.ne_zero_iff _).2 (hs.ne 0)
  have hPermIdx : ∀ k' i, ∃ j, kleinFourPermute k' a i = a j := by
    intro k' i
    fin_cases k' <;> fin_cases i <;> simp [kleinFourPermute, swapPairs3]
  have hk : ∃ k', kleinFourPermute k' a = kleinFourPermute 1 (kleinFourPermute k a) := by
    fin_cases k
    · exact ⟨1, by funext i; fin_cases i <;> simp [kleinFourPermute, swapPairs3]⟩
    · exact ⟨0, by funext i; fin_cases i <;> simp [kleinFourPermute, swapPairs3]⟩
    · exact ⟨3, by funext i; fin_cases i <;> simp [kleinFourPermute, swapPairs3]⟩
    · exact ⟨2, by funext i; fin_cases i <;> simp [kleinFourPermute, swapPairs3]⟩
  have hOcticEq : kleinFourPermute k a 0 ^ 8 + kleinFourPermute k a 3 ^ 8 = kleinFourPermute k a 1 ^ 8 + kleinFourPermute k a 2 ^ 8 := by
    have h := hs.eq
    fin_cases k <;> simp [kleinFourPermute, swapPairs3] <;>
      first | linear_combination h | linear_combination -h
  have hDerivPerm : kleinFourPermute k a 0 ^ 7 * D (kleinFourPermute k a 0) + kleinFourPermute k a 3 ^ 7 * D (kleinFourPermute k a 3) =
      kleinFourPermute k a 1 ^ 7 * D (kleinFourPermute k a 1) + kleinFourPermute k a 2 ^ 7 * D (kleinFourPermute k a 2) := by
    have h := congrArg D hOcticEq
    simp [Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h
    have hMulLe33 : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ hMulLe33
    linear_combination h
  have hPermComboEq : kleinFourPermute k a 0 ^ 7 * derivativeBracket D (kleinFourPermute k a) 0 3 =
      kleinFourPermute k a 1 ^ 7 * derivativeBracket D (kleinFourPermute k a) 1 3 + kleinFourPermute k a 2 ^ 7 * derivativeBracket D (kleinFourPermute k a) 2 3 := by
    simp only [derivativeBracket]
    linear_combination D (kleinFourPermute k a 3) * hOcticEq - kleinFourPermute k a 3 * hDerivPerm
  have hPermComboRelation : kleinFourPermute k a 0 * derivativeBracket D (kleinFourPermute k a) 2 3 - kleinFourPermute k a 2 * derivativeBracket D (kleinFourPermute k a) 0 3 +
      kleinFourPermute k a 3 * derivativeBracket D (kleinFourPermute k a) 0 2 = 0 := by
    simp only [derivativeBracket]; ring
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => S.projectedUnitValuation (derivativeBracket D a q.1 q.2))
  have hq' : Finset.univ.sup (fun q : Fin 4 × Fin 4 => S.projectedUnitValuation (derivativeBracket D a q.1 q.2)) =
      S.projectedUnitValuation (derivativeBracket D a q.1 q.2) := hq
  have hle : ∀ i j, S.projectedUnitValuation (derivativeBracket D a i j) ≤ S.projectedUnitValuation (derivativeBracket D a q.1 q.2) := by
    intro i j
    rw [← hq']
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.projectedUnitValuation (derivativeBracket D a q.1 q.2))
      (Finset.mem_univ (i, j))
  have hep : normalizedBracketSup D S.projectedUnitValuation a * maxCoordValuation S.projectedUnitValuation a ^ 2 = S.projectedUnitValuation (derivativeBracket D a q.1 q.2) := by
    rw [← hq']
    exact div_mul_cancel₀ _ (pow_ne_zero _ hnA)
  have he : derivativeBracket D a q.1 q.2 ≠ 0 := by
    intro h0
    have hComboFirstLe := hle 0 1
    rw [h0, Valuation.map_zero] at hComboFirstLe
    exact hs.exists_nondegenerate_index 0 1 (by decide) ((Valuation.zero_iff _).1 (le_antisymm hComboFirstLe zero_le))
  have hwb : ∀ i, S.projectedUnitValuation (kleinFourPermute k a i) = maxCoordValuation S.projectedUnitValuation a := fun i => by
    obtain ⟨j, hj⟩ := hPermIdx k i
    rw [hj, hBound158]
  have hBaseLe14 : kleinFourPermute k a 0 ≠ 0 := (Valuation.ne_zero_iff _).1 (by rw [hwb 0]; exact hnA)
  have hComboBound : ∀ i j, S.projectedUnitValuation (derivativeBracket D (kleinFourPermute k a) i j) ≤ S.projectedUnitValuation (derivativeBracket D a q.1 q.2) := by
    intro i j
    obtain ⟨i', hi⟩ := hPermIdx k i
    obtain ⟨j', hj⟩ := hPermIdx k j
    have h : derivativeBracket D (kleinFourPermute k a) i j = derivativeBracket D a i' j' := by simp only [derivativeBracket, hi, hj]
    rw [h]
    exact hle i' j'
  have hc1 : normalizedBracketSup D S.projectedUnitValuation a ^ 2 * maxCoordValuation S.projectedUnitValuation a ^ 6 =
      (S.projectedUnitValuation (derivativeBracket D a q.1 q.2) * S.projectedUnitValuation (kleinFourPermute k a 0)) ^ 2 := by
    rw [← hep, hwb 0]
    simp only [pow_succ, pow_zero, one_mul]
    ac_rfl
  have hSelectEq2 : normalizedBracketSup D S.projectedUnitValuation a * maxCoordValuation S.projectedUnitValuation a ^ 7 =
      S.projectedUnitValuation (derivativeBracket D a q.1 q.2) * S.projectedUnitValuation (kleinFourPermute k a 0) ^ 5 := by
    rw [← hep, hwb 0]
    simp only [pow_succ, pow_zero, one_mul]
    ac_rfl
  have hStepSq := step_sq_bound translationBound2 choiceAxiom nondegeneracy4 D S a z X hz hs ht ho hA hB hO hPairMax hX hjm hCVarLe2 hBound158
  obtain ⟨k', hk'⟩ := hk
  have H0 := hStepSq k
  have H1 := hStepSq k'
  rw [hk'] at H1
  have hMinorPerm : S.projectedUnitValuation (scaledDeletedRowMinor D S.δ0 (kleinFourPermute 1 (kleinFourPermute k a)) 0 ^ 2 +
      kleinFourPermute k a 3 * derivativeBracket D (kleinFourPermute k a) 0 2 * (kleinFourPermute k a 0 * derivativeBracket D (kleinFourPermute k a) 3 2)) <
        normalizedBracketSup D S.projectedUnitValuation a ^ 2 * maxCoordValuation S.projectedUnitValuation a ^ 6 := H1.1
  have hMinorMix : S.projectedUnitValuation (scaledDeletedRowMinor D S.δ0 (kleinFourPermute 1 (kleinFourPermute k a)) 0 * (kleinFourPermute k a 1 ^ 4 - kleinFourPermute k a 3 ^ 4) -
      (kleinFourPermute k a 1 ^ 4 - kleinFourPermute k a 0 ^ 4) * (kleinFourPermute k a 3 * derivativeBracket D (kleinFourPermute k a) 0 2)) <
        normalizedBracketSup D S.projectedUnitValuation a * maxCoordValuation S.projectedUnitValuation a ^ 7 := H1.2
  rw [show derivativeBracket D (kleinFourPermute k a) 3 2 = -derivativeBracket D (kleinFourPermute k a) 2 3 by simp only [derivativeBracket]; ring] at hMinorPerm
  rw [hc1] at hMinorPerm
  rw [hSelectEq2] at hMinorMix
  have hFirst2 := H0.1
  have hSecondBound13 := H0.2
  rw [hc1] at hFirst2
  rw [hSelectEq2] at hSecondBound13
  have hfin := val_two_mul_le S.projectedUnitValuation h2 (kleinFourPermute k a 0) (kleinFourPermute k a 1) (kleinFourPermute k a 2)
    (kleinFourPermute k a 3) (derivativeBracket D (kleinFourPermute k a) 0 2) (derivativeBracket D (kleinFourPermute k a) 0 3) (derivativeBracket D (kleinFourPermute k a) 1 3)
    (derivativeBracket D (kleinFourPermute k a) 2 3) (scaledDeletedRowMinor D S.δ0 (kleinFourPermute k a) 0) (scaledDeletedRowMinor D S.δ0 (kleinFourPermute 1 (kleinFourPermute k a)) 0)
    (derivativeBracket D a q.1 q.2) hBaseLe14 he (by rw [hwb, hwb]) (by rw [hwb, hwb]) (by rw [hwb, hwb])
    (hComboBound 0 2) (hComboBound 0 3) (hComboBound 1 3) (hComboBound 2 3) hOcticEq hPermComboEq hPermComboRelation hFirst2 hSecondBound13 hMinorPerm hMinorMix
  rw [← hSelectEq2] at hfin
  exact hfin

theorem val_le_N_of_coeff {F : Type} [Field F] (w : Valuation F Γ) {N : Γ} {x y : F}
    (hx : w x = N) (hy : w y < N) : w (y ^ 8) < w (x ^ 8) ∧ w (x ^ 8) = N ^ 8 := by
  rw [map_pow, map_pow, hx]
  exact ⟨pow_lt_pow_left₀ hy zero_le (by norm_num), rfl⟩

theorem val_quartic_sub_eq_of_le_val_octic_sub {F : Type} [Field F] (w : Valuation F Γ) {N : Γ} (hN : N ≠ 0)
    {x y : F} (hx : w x ≤ N) (hy : w y ≤ N) (h : N ^ 8 ≤ w (x ^ 8 - y ^ 8)) :
    w (x ^ 4 - y ^ 4) = N ^ 4 := by
  have hFourthVal : w (x ^ 4) ≤ N ^ 4 := by rw [map_pow]; exact pow_le_pow_left₀ zero_le hx 4
  have hyPowLe : w (y ^ 4) ≤ N ^ 4 := by rw [map_pow]; exact pow_le_pow_left₀ zero_le hy 4
  have hs : w (x ^ 4 - y ^ 4) ≤ N ^ 4 := (Valuation.map_sub _ _ _).trans (max_le hFourthVal hyPowLe)
  have ha : w (x ^ 4 + y ^ 4) ≤ N ^ 4 := (Valuation.map_add _ _ _).trans (max_le hFourthVal hyPowLe)
  refine le_antisymm hs (not_lt.mp fun hlt => ?_)
  have e : x ^ 8 - y ^ 8 = (x ^ 4 - y ^ 4) * (x ^ 4 + y ^ 4) := by ring
  rw [e, map_mul] at h
  have hMaxFourthNeZero : 0 < N ^ 4 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have hPowLt8 : w (x ^ 4 - y ^ 4) * w (x ^ 4 + y ^ 4) < N ^ 8 :=
    calc _ ≤ w (x ^ 4 - y ^ 4) * N ^ 4 := mul_le_mul' le_rfl ha
      _ < N ^ 4 * N ^ 4 := mul_lt_mul_of_pos_right hlt hMaxFourthNeZero
      _ = N ^ 8 := by rw [← pow_add]
  exact absurd h (not_le.mpr hPowLt8)

theorem val_quartic_sub_eq_of_le_val_octic_add {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {N : Γ}
    (hN : N ≠ 0) {x y : F} (hx : w x ≤ N) (hy : w y ≤ N) (h : N ^ 8 ≤ w (x ^ 8 + y ^ 8)) :
    w (x ^ 4 - y ^ 4) = N ^ 4 := by
  have hFourthVal : w (x ^ 4) ≤ N ^ 4 := by rw [map_pow]; exact pow_le_pow_left₀ zero_le hx 4
  have hyPowLe : w (y ^ 4) ≤ N ^ 4 := by rw [map_pow]; exact pow_le_pow_left₀ zero_le hy 4
  have hs : w (x ^ 4 - y ^ 4) ≤ N ^ 4 := (Valuation.map_sub _ _ _).trans (max_le hFourthVal hyPowLe)
  refine le_antisymm hs (not_lt.mp fun hlt => ?_)
  have e : x ^ 8 + y ^ 8 = (x ^ 4 - y ^ 4) ^ 2 + 2 * (x ^ 4 * y ^ 4) := by ring
  have hMaxEighthPos : 0 < N ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have h1 : w ((x ^ 4 - y ^ 4) ^ 2) < N ^ 8 := by
    rw [map_pow]
    calc _ < (N ^ 4) ^ 2 := pow_lt_pow_left₀ hlt zero_le (by norm_num)
      _ = N ^ 8 := by rw [← pow_mul]
  have h3 : w (2 * (x ^ 4 * y ^ 4)) < N ^ 8 := by
    rw [map_mul, map_mul]
    calc _ ≤ w 2 * (N ^ 4 * N ^ 4) := mul_le_mul' le_rfl (mul_le_mul' hFourthVal hyPowLe)
      _ = w 2 * N ^ 8 := by rw [← pow_add]
      _ < N ^ 8 := mul_lt_of_lt_one_left hMaxEighthPos h2
  have hPowLt8 := (Valuation.map_add w _ _).trans_lt (max_lt h1 h3)
  rw [← e] at hPowLt8
  exact absurd h (not_le.mpr hPowLt8)

theorem step_scaling_bound (translationBound2 : DyadicOcticApproximationBounds) (choiceAxiom : Choice) (nondegeneracy4 : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X)
    (ho : IsSelectionBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) (hB : X ^ 2 = normalizedBracketSup D S.projectedUnitValuation a ^ 4)
    (hO : ¬ ∀ i j, S.projectedUnitValuation (a i - a j) < maxCoordValuation S.projectedUnitValuation a)
    (hPairMax : ∀ i j, i ≠ j → max (S.projectedUnitValuation (a i)) (S.projectedUnitValuation (a j)) = maxCoordValuation S.projectedUnitValuation a)
    (hX : X = normalizedBracketSup D S.projectedUnitValuation a ^ 2) (hjm : normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a ≤ normalizedBracketSup D S.projectedUnitValuation a)
    (hCVarLe2 : ∀ k, chartBound5 D S.projectedUnitValuation S.δ0 (kleinFourPermute k a) ≤ S.projectedUnitValuation 2 * normalizedBracketSup D S.projectedUnitValuation a ^ 2)
    (hk : ∃ k, S.projectedUnitValuation (a k) < maxCoordValuation S.projectedUnitValuation a) :
    S.projectedUnitValuation (a 0 ^ 4 - a 1 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4 ∧ S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4 ∧
      S.projectedUnitValuation (a 1 ^ 4 - a 2 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4 := by
  have h2 : S.projectedUnitValuation 2 < 1 := by exact_mod_cast S.small
  obtain ⟨k, hk⟩ := hk
  have hNormOthers : ∀ i, i ≠ k → S.projectedUnitValuation (a i) = maxCoordValuation S.projectedUnitValuation a := fun i hi => by
    have h := hPairMax i k hi
    rcases le_total (S.projectedUnitValuation (a k)) (S.projectedUnitValuation (a i)) with hki | hik
    · rwa [max_eq_left hki] at h
    · rw [max_eq_right hik] at h; exact absurd h hk.ne
  have hle : ∀ i, S.projectedUnitValuation (a i) ≤ maxCoordValuation S.projectedUnitValuation a := fun i =>
    Finset.le_sup (f := fun i => S.projectedUnitValuation (a i)) (Finset.mem_univ i)
  have hN : maxCoordValuation S.projectedUnitValuation a ≠ 0 := by
    obtain ⟨i, hi⟩ := exists_ne k
    rw [← hNormOthers i hi]; simpa using hs.ne i
  have hOthers := fun i (hi : i ≠ k) => val_le_N_of_coeff S.projectedUnitValuation (hNormOthers i hi) hk
  have sub := fun i j => val_quartic_sub_eq_of_le_val_octic_sub S.projectedUnitValuation hN (hle i) (hle j)
  have add := fun i j => val_quartic_sub_eq_of_le_val_octic_add S.projectedUnitValuation h2 hN (hle i) (hle j)
  have hEighthDiffEq2 : a 0 ^ 8 - a 1 ^ 8 = a 2 ^ 8 - a 3 ^ 8 := by linear_combination hs.eq
  have hEighthDiffEq : a 0 ^ 8 - a 2 ^ 8 = a 1 ^ 8 - a 3 ^ 8 := by linear_combination hs.eq
  have hSuccAboveTwo : a 1 ^ 8 + a 2 ^ 8 = a 0 ^ 8 + a 3 ^ 8 := by linear_combination (-1 : F) * hs.eq
  have hFinCases2 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
  rcases hFinCases2 with rfl | rfl | rfl | rfl
  · have hReductionOne2 := hOthers 1 (by decide); have hReductionTwo := hOthers 2 (by decide); have hReductionThree := hOthers 3 (by decide)
    refine ⟨sub 0 1 ?_, sub 0 2 ?_, add 1 2 ?_⟩
    · exact ((Valuation.map_sub_eq_of_lt_right _ hReductionOne2.1).trans hReductionOne2.2).ge
    · exact ((Valuation.map_sub_eq_of_lt_right _ hReductionTwo.1).trans hReductionTwo.2).ge
    · rw [hSuccAboveTwo]; exact ((Valuation.map_add_eq_of_lt_right _ hReductionThree.1).trans hReductionThree.2).ge
  · have hReduceFirst := hOthers 0 (by decide); have hReductionTwo := hOthers 2 (by decide); have hReductionThree := hOthers 3 (by decide)
    refine ⟨sub 0 1 ?_, sub 0 2 ?_, sub 1 2 ?_⟩
    · exact ((Valuation.map_sub_eq_of_lt_left _ hReduceFirst.1).trans hReduceFirst.2).ge
    · rw [hEighthDiffEq]; exact ((Valuation.map_sub_eq_of_lt_right _ hReductionThree.1).trans hReductionThree.2).ge
    · exact ((Valuation.map_sub_eq_of_lt_right _ hReductionTwo.1).trans hReductionTwo.2).ge
  · have hReduceFirst := hOthers 0 (by decide); have hReductionOne2 := hOthers 1 (by decide); have hReductionThree := hOthers 3 (by decide)
    refine ⟨sub 0 1 ?_, sub 0 2 ?_, sub 1 2 ?_⟩
    · rw [hEighthDiffEq2]; exact ((Valuation.map_sub_eq_of_lt_right _ hReductionThree.1).trans hReductionThree.2).ge
    · exact ((Valuation.map_sub_eq_of_lt_left _ hReduceFirst.1).trans hReduceFirst.2).ge
    · exact ((Valuation.map_sub_eq_of_lt_left _ hReductionOne2.1).trans hReductionOne2.2).ge
  · have hReduceFirst := hOthers 0 (by decide); have hReductionOne2 := hOthers 1 (by decide); have hReductionTwo := hOthers 2 (by decide)
    refine ⟨sub 0 1 ?_, sub 0 2 ?_, add 1 2 ?_⟩
    · rw [hEighthDiffEq2]; exact ((Valuation.map_sub_eq_of_lt_left _ hReductionTwo.1).trans hReductionTwo.2).ge
    · rw [hEighthDiffEq]; exact ((Valuation.map_sub_eq_of_lt_left _ hReductionOne2.1).trans hReductionOne2.2).ge
    · rw [hSuccAboveTwo]; exact ((Valuation.map_add_eq_of_lt_left _ hReduceFirst.1).trans hReduceFirst.2).ge

theorem val_two_sub_le {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1)
    (x y : F) (N : Γ) (hx : w x ≤ N) (hy : w y ≤ N) (h : w (x ^ 2 - y ^ 2) < N ^ 2) :
    w (x - y) < N := by
  by_contra hc
  push_neg at hc
  have heq : w (x - y) = N :=
    le_antisymm (le_trans (Valuation.map_sub _ _ _) (max_le hx hy)) hc
  have hN : N ≠ 0 := by
    rintro rfl
    simp at h
  have hMaxNeZero3 : 0 < N := zero_lt_iff.mpr hN
  have e : x ^ 2 - y ^ 2 = (x - y) ^ 2 + 2 * y * (x - y) := by ring
  have hs : w (2 * y * (x - y)) < w ((x - y) ^ 2) := by
    rw [map_mul, map_mul, map_pow, heq, sq]
    calc w 2 * w y * N ≤ w 2 * N * N :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy zero_le') zero_le'
      _ < N * N := mul_lt_mul_of_pos_right (mul_lt_of_lt_one_left hMaxNeZero3 h2) hMaxNeZero3
  rw [e, Valuation.map_add_eq_of_lt_left _ hs, map_pow, heq] at h
  exact lt_irrefl _ h

theorem val_two_sub_lt {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1)
    (x y : F) (N : Γ) (hx : w x ≤ N) (hy : w y ≤ N) (h : w (x ^ 4 - y ^ 4) < N ^ 4) :
    w (x - y) < N := by
  have hx2 : w (x ^ 2) ≤ N ^ 2 := by rw [map_pow]; exact pow_le_pow_left₀ zero_le' hx 2
  have hy2 : w (y ^ 2) ≤ N ^ 2 := by rw [map_pow]; exact pow_le_pow_left₀ zero_le' hy 2
  have e1 : (x ^ 2) ^ 2 - (y ^ 2) ^ 2 = x ^ 4 - y ^ 4 := by ring
  have e2 : (N ^ 2) ^ 2 = N ^ 4 := by rw [← pow_mul]
  refine val_two_sub_le w h2 x y N hx hy ?_
  exact val_two_sub_le w h2 (x ^ 2) (y ^ 2) (N ^ 2) hx2 hy2 (by rw [e1, e2]; exact h)

theorem val_pow_n_le {F : Type} [Field F] (w : Valuation F Γ) (n P R A C : F)
    (M Q : Γ) (hM : 0 < M) (hn : w n ≤ M) (hA : w A ≤ M) (hP : w P < Q) (hR : w R = Q)
    (h1 : w (n ^ 2 + A * C) < M ^ 2) (h3 : w (n * P - R * C) < M * Q) :
    w C < M ∧ w n < M := by
  have hnPLt : w (n * P) < M * Q := by
    rw [map_mul]
    calc w n * w P ≤ M * w P := mul_le_mul_of_nonneg_right hn zero_le'
      _ < M * Q := mul_lt_mul_of_pos_left hP hM
  have hRCLt : w (R * C) < M * Q := by
    have e : R * C = n * P - (n * P - R * C) := by ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hnPLt h3)
  have hC : w C < M := by
    by_contra hc
    push_neg at hc
    rw [map_mul, hR, mul_comm] at hRCLt
    exact absurd hRCLt (not_lt.mpr (mul_le_mul_of_nonneg_right hc zero_le'))
  have hAC : w (A * C) < M ^ 2 := by
    rw [map_mul, sq]
    calc w A * w C ≤ M * w C := mul_le_mul_of_nonneg_right hA zero_le'
      _ < M * M := mul_lt_mul_of_pos_left hC hM
  have hn2 : w (n ^ 2) < M ^ 2 := by
    have e : n ^ 2 = (n ^ 2 + A * C) - A * C := by ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h1 hAC)
  rw [map_pow] at hn2
  exact ⟨hC, lt_of_pow_lt_pow_left₀ 2 hM.le hn2⟩

theorem max_coord_valuation_eq_of_val_eq {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (N : Γ)
    (h : ∀ i, w (b i) = N) : maxCoordValuation w b = N := by
  unfold maxCoordValuation
  apply le_antisymm (Finset.sup_le fun i _ => (h i).le)
  rw [← h 0]
  exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0)

theorem ext_scaled_root_val {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (σ : Fin 4 → Fin 4)
    (hσ : ∀ x, σ (σ x) = x) : maxCoordValuation w (a ∘ σ) = maxCoordValuation w a ∧ normalizedBracketSup D w (a ∘ σ) = normalizedBracketSup D w a := by
  have hn : maxCoordValuation w (a ∘ σ) = maxCoordValuation w a := by
    unfold maxCoordValuation
    apply le_antisymm
    · exact Finset.sup_le fun i _ =>
        Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ (σ i))
    · refine Finset.sup_le fun i _ => ?_
      have := Finset.le_sup (f := fun i => w ((a ∘ σ) i)) (Finset.mem_univ (σ i))
      simpa [hσ] using this
  refine ⟨hn, ?_⟩
  unfold normalizedBracketSup
  rw [hn]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun q _ => Finset.le_sup (f := fun q : Fin 4 × Fin 4 =>
      w (derivativeBracket D a q.1 q.2)) (Finset.mem_univ (σ q.1, σ q.2))
  · refine Finset.sup_le fun q _ => ?_
    have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D (a ∘ σ) q.1 q.2))
      (Finset.mem_univ (σ q.1, σ q.2))
    simpa [derivativeBracket, hσ] using this

theorem ext_scaled_coeff_val {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (k : Fin 4) :
    w (scaledDeletedRowMinor D δ (kleinFourPermute k a) 0) = w (scaledDeletedRowMinor D δ a k) := by
  have key : scaledDeletedRowMinor D δ (kleinFourPermute k a) 0 = scaledDeletedRowMinor D δ a k ∨ scaledDeletedRowMinor D δ (kleinFourPermute k a) 0 = -scaledDeletedRowMinor D δ a k := by
    fin_cases k <;>
      first
      | (left; rfl)
      | (left; unfold scaledDeletedRowMinor; congr 1
         simp [deletedRowDerivativeMinor, Matrix.det_fin_three, kleinFourPermute, swapPairs3, Fin.succAbove] <;> ring1)
      | (right; unfold scaledDeletedRowMinor; rw [← mul_neg]; congr 1
         simp [deletedRowDerivativeMinor, Matrix.det_fin_three, kleinFourPermute, swapPairs3, Fin.succAbove] <;> ring1)
  rcases key with h | h <;> rw [h]
  rw [Valuation.map_neg]

theorem ext_scaled_eval_val {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (k : Fin 4) :
    w (scaledDeletedRowMinor D δ (a ∘ ![0, 2, 1, 3]) k) = w (scaledDeletedRowMinor D δ a (![0, 2, 1, 3] k)) := by
  have key : scaledDeletedRowMinor D δ (a ∘ ![0, 2, 1, 3]) k = scaledDeletedRowMinor D δ a (![0, 2, 1, 3] k) ∨
      scaledDeletedRowMinor D δ (a ∘ ![0, 2, 1, 3]) k = -scaledDeletedRowMinor D δ a (![0, 2, 1, 3] k) := by
    fin_cases k <;>
      first
      | (left; simp [scaledDeletedRowMinor, deletedRowDerivativeMinor, Matrix.det_fin_three, Fin.succAbove] <;> ring1)
      | (right; simp [scaledDeletedRowMinor, deletedRowDerivativeMinor, Matrix.det_fin_three, Fin.succAbove] <;> ring1)
  rcases key with h | h <;> rw [h]
  rw [Valuation.map_neg]

theorem ext_scaled_deriv_val {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (E N : Γ)
    (hE : 0 < E) (hN : 0 < N) (hb : ∀ i, w (b i) = N)
    (hComboBound : ∀ i j, w (derivativeBracket D b i j) ≤ E * N ^ 2) (hn : w (scaledDeletedRowMinor D δ b 0) ≤ E * N ^ 3)
    (h1 : w (scaledDeletedRowMinor D δ b 0 ^ 2 + (b 2 * derivativeBracket D b 1 3) * (b 1 * derivativeBracket D b 2 3)) < E ^ 2 * N ^ 6)
    (h2 : w (scaledDeletedRowMinor D δ b 0 * (b 0 ^ 4 - b 2 ^ 4) - (b 0 ^ 4 - b 1 ^ 4) * (b 2 * derivativeBracket D b 1 3)) <
      E * N ^ 7)
    (h3 : w (scaledDeletedRowMinor D δ b 0 * (b 0 ^ 4 - b 1 ^ 4) - (b 0 ^ 4 - b 2 ^ 4) * (b 1 * derivativeBracket D b 2 3)) <
      E * N ^ 7) :
    (w (b 0 ^ 4 - b 1 ^ 4) < N ^ 4 → w (b 0 ^ 4 - b 2 ^ 4) = N ^ 4 →
      w (derivativeBracket D b 2 3) < E * N ^ 2 ∧ w (scaledDeletedRowMinor D δ b 0) < E * N ^ 3) ∧
    (w (b 0 ^ 4 - b 2 ^ 4) < N ^ 4 → w (b 0 ^ 4 - b 1 ^ 4) = N ^ 4 →
      w (derivativeBracket D b 1 3) < E * N ^ 2 ∧ w (scaledDeletedRowMinor D δ b 0) < E * N ^ 3) := by
  have hM : 0 < E * N ^ 3 := mul_pos hE (pow_pos hN 3)
  have hSqEq : E ^ 2 * N ^ 6 = (E * N ^ 3) ^ 2 := by rw [mul_pow, ← pow_mul]
  have hSplitPowSeven : E * N ^ 7 = E * N ^ 3 * N ^ 4 := by rw [mul_assoc, ← pow_add]
  have hValFactor : E * N ^ 3 = N * (E * N ^ 2) := by rw [mul_left_comm, ← pow_succ']
  have hx : ∀ i j k, w (b i * derivativeBracket D b j k) ≤ E * N ^ 3 := by
    intro i j k
    rw [map_mul, hb i, hValFactor]
    exact mul_le_mul_of_nonneg_left (hComboBound j k) zero_le'
  have hDivBound7 : ∀ i (x : F), w (b i * x) < E * N ^ 3 → w x < E * N ^ 2 := by
    intro i x hx'
    rw [map_mul, hb i, hValFactor] at hx'
    by_contra hc
    push_neg at hc
    exact absurd hx' (not_lt.mpr (mul_le_mul_of_nonneg_left hc zero_le'))
  rw [hSqEq] at h1
  rw [hSplitPowSeven] at h2 h3
  refine ⟨fun hP hR => ?_, fun hR hP => ?_⟩
  · obtain ⟨hC, hn'⟩ := val_pow_n_le w _ _ _ _ _ _ _ hM hn (hx 2 1 3) hP hR h1 h3
    exact ⟨hDivBound7 1 _ hC, hn'⟩
  · have hSumLt8 : w (scaledDeletedRowMinor D δ b 0 ^ 2 + (b 1 * derivativeBracket D b 2 3) * (b 2 * derivativeBracket D b 1 3)) <
        (E * N ^ 3) ^ 2 := by
      rw [mul_comm (b 1 * _)]
      exact h1
    obtain ⟨hC, hn'⟩ := val_pow_n_le w _ _ _ _ _ _ _ hM hn (hx 1 2 3) hR hP hSumLt8 h2
    exact ⟨hDivBound7 2 _ hC, hn'⟩

theorem ext_scaled_disc_val {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (E N : Γ)
    (hE : 0 < E) (hN : 0 < N) (hb : ∀ i, w (b i) = N) (hep : E ≤ normalizedBracketSup D w b)
    (hbe : w (b 0 ^ 8 - b 1 ^ 8) < N ^ 8) (hComboFirstLe : w (derivativeBracket D b 0 1) < E * N ^ 2)
    (h23 : w (derivativeBracket D b 2 3) < E * N ^ 2) (hmi : ∀ k, w (scaledDeletedRowMinor D δ b k) < E * N ^ 3) :
    IsAdmissibleBlock D w δ b := by
  have hnA : maxCoordValuation w b = N := max_coord_valuation_eq_of_val_eq w b N hb
  have hem : firstPairMaxRatio w b = 1 := by
    rw [firstPairMaxRatio, hnA, hb 0, hb 1, max_self, div_self hN.ne']
  unfold IsAdmissibleBlock
  rw [if_neg (by rw [hem]; exact lt_irrefl 1)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hx : ∀ i, w (swapPairs3 b i) = N := by
      intro i
      fin_cases i <;> simp [swapPairs3, hb]
    rw [firstPairMaxRatio, max_coord_valuation_eq_of_val_eq w _ N hx, hx 0, hx 1, max_self, div_self hN.ne']
  · rw [normalizedOcticDifference, octicDifference, hnA, div_lt_iff₀ (pow_pos hN 8), one_mul]
    exact hbe
  · refine lt_of_lt_of_le ?_ hep
    rw [normalizedBracketPairMax, hnA, div_lt_iff₀ (pow_pos hN 2)]
    exact max_lt hComboFirstLe h23
  · refine lt_of_lt_of_le ?_ hep
    unfold normalizedCubicMinorSup
    rw [Finset.sup_lt_iff (by simpa using hE)]
    intro k _
    rw [normalizedCubicMinor, hnA, div_lt_iff₀ (pow_pos hN 3)]
    exact hmi k

theorem step_scaled_bound (translationBound2 : DyadicOcticApproximationBounds) (choiceAxiom : Choice) (nondegeneracy4 : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X)
    (ho : IsSelectionBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) (hB : X ^ 2 = normalizedBracketSup D S.projectedUnitValuation a ^ 4)
    (hO : ¬ ∀ i j, S.projectedUnitValuation (a i - a j) < maxCoordValuation S.projectedUnitValuation a)
    (hPairMax : ∀ i j, i ≠ j → max (S.projectedUnitValuation (a i)) (S.projectedUnitValuation (a j)) = maxCoordValuation S.projectedUnitValuation a)
    (hX : X = normalizedBracketSup D S.projectedUnitValuation a ^ 2) (hjm : normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a ≤ normalizedBracketSup D S.projectedUnitValuation a)
    (hCVarLe2 : ∀ k, chartBound5 D S.projectedUnitValuation S.δ0 (kleinFourPermute k a) ≤ S.projectedUnitValuation 2 * normalizedBracketSup D S.projectedUnitValuation a ^ 2)
    (hBound158 : ∀ i, S.projectedUnitValuation (a i) = maxCoordValuation S.projectedUnitValuation a)
    (hrAux8 : ∀ k, S.projectedUnitValuation (scaledDeletedRowMinor D S.δ0 (kleinFourPermute k a) 0 ^ 2 +
        (kleinFourPermute k a 2 * derivativeBracket D (kleinFourPermute k a) 1 3) * (kleinFourPermute k a 1 * derivativeBracket D (kleinFourPermute k a) 2 3)) <
          normalizedBracketSup D S.projectedUnitValuation a ^ 2 * maxCoordValuation S.projectedUnitValuation a ^ 6 ∧
      S.projectedUnitValuation (scaledDeletedRowMinor D S.δ0 (kleinFourPermute k a) 0 * (kleinFourPermute k a 0 ^ 4 - kleinFourPermute k a 2 ^ 4) -
        (kleinFourPermute k a 0 ^ 4 - kleinFourPermute k a 1 ^ 4) * (kleinFourPermute k a 2 * derivativeBracket D (kleinFourPermute k a) 1 3)) <
          normalizedBracketSup D S.projectedUnitValuation a * maxCoordValuation S.projectedUnitValuation a ^ 7)
    (hStepBound31 : ∀ k, S.projectedUnitValuation (scaledDeletedRowMinor D S.δ0 (kleinFourPermute k a) 0 * (kleinFourPermute k a 0 ^ 4 - kleinFourPermute k a 1 ^ 4) -
        (kleinFourPermute k a 0 ^ 4 - kleinFourPermute k a 2 ^ 4) * (kleinFourPermute k a 1 * derivativeBracket D (kleinFourPermute k a) 2 3)) <
          normalizedBracketSup D S.projectedUnitValuation a * maxCoordValuation S.projectedUnitValuation a ^ 7) :
    S.projectedUnitValuation (a 0 ^ 4 - a 1 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4 ∧ S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4 := by
  obtain ⟨N, hNormEq42⟩ : ∃ N, maxCoordValuation S.projectedUnitValuation a = N := ⟨_, rfl⟩
  obtain ⟨E, hDerivRelation2⟩ : ∃ E, normalizedBracketSup D S.projectedUnitValuation a = E := ⟨_, rfl⟩
  rw [hNormEq42] at hBound158 hO hrAux8 hStepBound31 ⊢
  rw [hDerivRelation2] at hjm hrAux8 hStepBound31
  have h2 : S.projectedUnitValuation 2 < 1 := by simpa using S.small
  have hMaxNeZero3 : N ≠ 0 := by
    rw [← hBound158 0]
    simpa using hs.ne 0
  have hN : 0 < N := zero_lt_iff.mpr hMaxNeZero3
  have hComboBound : ∀ i j, S.projectedUnitValuation (derivativeBracket D a i j) ≤ E * N ^ 2 := by
    intro i j
    rw [← hDerivRelation2, normalizedBracketSup, hNormEq42, div_mul_cancel₀ _ (pow_ne_zero _ hMaxNeZero3)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.projectedUnitValuation (derivativeBracket D a q.1 q.2))
      (Finset.mem_univ (i, j))
  have hEPos14 : 0 < E := by
    have hComboFirstLe : S.projectedUnitValuation (derivativeBracket D a 0 1) ≠ 0 := by simpa using hs.exists_nondegenerate_index 0 1 (by decide)
    refine zero_lt_iff.mpr fun hE => hComboFirstLe (le_antisymm ?_ zero_le')
    simpa [hE] using hComboBound 0 1
  have hmi : ∀ k, S.projectedUnitValuation (scaledDeletedRowMinor D S.δ0 a k) ≤ E * N ^ 3 := by
    intro k
    have := le_trans (Finset.le_sup (f := normalizedCubicMinor D S.projectedUnitValuation S.δ0 a) (Finset.mem_univ k)) hjm
    rwa [normalizedCubicMinor, hNormEq42, div_le_iff₀ (pow_pos hN 3)] at this
  have hFourthVal2 : ∀ i, S.projectedUnitValuation (a i ^ 4) = N ^ 4 := fun i => by rw [map_pow, hBound158]
  have hle : ∀ i j, S.projectedUnitValuation (a i ^ 4 - a j ^ 4) ≤ N ^ 4 := fun i j =>
    le_trans (Valuation.map_sub _ _ _) (max_le (hFourthVal2 i).le (hFourthVal2 j).le)
  have hMulLe33 : ∀ i j, S.projectedUnitValuation (a i ^ 4 - a j ^ 4) < N ^ 4 → S.projectedUnitValuation (a i ^ 8 - a j ^ 8) < N ^ 8 := by
    intro i j h
    have e : a i ^ 8 - a j ^ 8 = (a i ^ 4 - a j ^ 4) * (a i ^ 4 + a j ^ 4) := by ring
    have hs' : S.projectedUnitValuation (a i ^ 4 + a j ^ 4) ≤ N ^ 4 :=
      le_trans (Valuation.map_add _ _ _) (max_le (hFourthVal2 i).le (hFourthVal2 j).le)
    rw [e, map_mul, show N ^ 8 = N ^ 4 * N ^ 4 by rw [← pow_add]]
    calc _ ≤ S.projectedUnitValuation (a i ^ 4 - a j ^ 4) * N ^ 4 := mul_le_mul_of_nonneg_left hs' zero_le'
      _ < N ^ 4 * N ^ 4 := mul_lt_mul_of_pos_right h (pow_pos hN 4)
  have h4 : ∀ i j, S.projectedUnitValuation (a i ^ 8 - a j ^ 8) < N ^ 8 → S.projectedUnitValuation (a i ^ 4 - a j ^ 4) < N ^ 4 := by
    intro i j h
    refine val_two_sub_le S.projectedUnitValuation h2 _ _ (N ^ 4) (hFourthVal2 i).le (hFourthVal2 j).le ?_
    have e1 : ∀ x : F, (x ^ 4) ^ 2 = x ^ 8 := fun x => by ring
    rw [e1, e1, ← pow_mul]
    exact h
  have h1 : ∀ i j, S.projectedUnitValuation (a i ^ 4 - a j ^ 4) < N ^ 4 → S.projectedUnitValuation (a i - a j) < N := fun i j h =>
    val_two_sub_lt S.projectedUnitValuation h2 _ _ N (hBound158 i).le (hBound158 j).le h
  have hNotBoth : ¬ (S.projectedUnitValuation (a 0 ^ 4 - a 1 ^ 4) < N ^ 4 ∧ S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) < N ^ 4) := by
    rintro ⟨hP, hR⟩
    apply hO
    have hThreeZeroLt : S.projectedUnitValuation (a 3 ^ 4 - a 0 ^ 4) < N ^ 4 := by
      apply h4
      have e : a 3 ^ 8 - a 0 ^ 8 = -(a 0 ^ 8 - a 1 ^ 8) - (a 0 ^ 8 - a 2 ^ 8) := by
        linear_combination hs.eq
      rw [e]
      refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ (hMulLe33 0 2 hR))
      rw [Valuation.map_neg]
      exact hMulLe33 0 1 hP
    have hd : ∀ i, S.projectedUnitValuation (a i - a 0) < N := by
      intro i
      fin_cases i
      · simpa using hN
      · rw [Valuation.map_sub_swap]
        exact h1 0 1 hP
      · rw [Valuation.map_sub_swap]
        exact h1 0 2 hR
      · exact h1 3 0 hThreeZeroLt
    intro i j
    have e : a i - a j = (a i - a 0) - (a j - a 0) := by ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (hd i) (hd j))
  have hPermEq : ∀ k, ∃ σ : Fin 4 → Fin 4, kleinFourPermute k a = a ∘ σ := by
    intro k
    fin_cases k
    · exact ⟨id, rfl⟩
    · exact ⟨![1, 0, 3, 2], by funext i; fin_cases i <;> rfl⟩
    · exact ⟨![2, 3, 0, 1], by funext i; fin_cases i <;> rfl⟩
    · exact ⟨![3, 2, 1, 0], by funext i; fin_cases i <;> rfl⟩
  have hI := fun k => ext_scaled_deriv_val D S.projectedUnitValuation S.δ0 (kleinFourPermute k a) E N hEPos14 hN
    (by obtain ⟨σ, hσ⟩ := hPermEq k; rw [hσ]; exact fun i => hBound158 (σ i))
    (by obtain ⟨σ, hσ⟩ := hPermEq k; rw [hσ]; exact fun i j => hComboBound (σ i) (σ j))
    (by rw [ext_scaled_coeff_val]; exact hmi k) (hrAux8 k).1 (hrAux8 k).2 (hStepBound31 k)
  have hPf : S.projectedUnitValuation (a 0 ^ 4 - a 1 ^ 4) = N ^ 4 := by
    by_contra hNonzero
    have hP := lt_of_le_of_ne (hle 0 1) hNonzero
    have hR : S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) = N ^ 4 := by
      by_contra hne'
      exact hNotBoth ⟨hP, lt_of_le_of_ne (hle 0 2) hne'⟩
    have h23 : S.projectedUnitValuation (a 2 ^ 4 - a 3 ^ 4) < N ^ 4 := by
      apply h4
      have e : a 2 ^ 8 - a 3 ^ 8 = a 0 ^ 8 - a 1 ^ 8 := by linear_combination -hs.eq
      rw [e]
      exact hMulLe33 0 1 hP
    have h13 : S.projectedUnitValuation (a 1 ^ 4 - a 3 ^ 4) = N ^ 4 := by
      have e : a 1 ^ 4 - a 3 ^ 4 =
          (a 0 ^ 4 - a 2 ^ 4) + (-(a 0 ^ 4 - a 1 ^ 4) + (a 2 ^ 4 - a 3 ^ 4)) := by ring
      rw [e, Valuation.map_add_eq_of_lt_left _ ?_, hR]
      rw [hR]
      exact lt_of_le_of_lt (Valuation.map_add _ _ _)
        (max_lt (by rw [Valuation.map_neg]; exact hP) h23)
    obtain ⟨q0, m0⟩ := (hI 0).1 hP hR
    obtain ⟨-, m1⟩ := (hI 1).1
      (by show S.projectedUnitValuation (a 1 ^ 4 - a 0 ^ 4) < N ^ 4; rw [Valuation.map_sub_swap]; exact hP)
      (by show S.projectedUnitValuation (a 1 ^ 4 - a 3 ^ 4) = N ^ 4; exact h13)
    obtain ⟨hFirstTwoThree, valueTwo⟩ := (hI 2).1
      (by show S.projectedUnitValuation (a 2 ^ 4 - a 3 ^ 4) < N ^ 4; exact h23)
      (by show S.projectedUnitValuation (a 2 ^ 4 - a 0 ^ 4) = N ^ 4; rw [Valuation.map_sub_swap]; exact hR)
    obtain ⟨-, hMulPair2⟩ := (hI 3).1
      (by show S.projectedUnitValuation (a 3 ^ 4 - a 2 ^ 4) < N ^ 4; rw [Valuation.map_sub_swap]; exact h23)
      (by show S.projectedUnitValuation (a 3 ^ 4 - a 1 ^ 4) = N ^ 4; rw [Valuation.map_sub_swap]; exact h13)
    rw [ext_scaled_coeff_val] at m0 m1 valueTwo hMulPair2
    have comboLast : S.projectedUnitValuation (derivativeBracket D a 2 3) < E * N ^ 2 := q0
    have hComboFirstLt : S.projectedUnitValuation (derivativeBracket D a 0 1) < E * N ^ 2 := hFirstTwoThree
    apply ho.1
    refine ⟨(0, false), ?_⟩
    have hch : selectedColumn a (algebraMap K F z) (0, false) = a := rfl
    rw [hch]
    refine ext_scaled_disc_val D S.projectedUnitValuation S.δ0 a E N hEPos14 hN hBound158 hDerivRelation2.ge (hMulLe33 0 1 hP) hComboFirstLt comboLast ?_
    intro k
    fin_cases k
    exacts [m0, m1, valueTwo, hMulPair2]
  have hDiffZeroTwo : S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) = N ^ 4 := by
    by_contra hNonzero
    have hR := lt_of_le_of_ne (hle 0 2) hNonzero
    have h31 : S.projectedUnitValuation (a 3 ^ 4 - a 1 ^ 4) < N ^ 4 := by
      apply h4
      have e : a 3 ^ 8 - a 1 ^ 8 = -(a 0 ^ 8 - a 2 ^ 8) := by linear_combination hs.eq
      rw [e, Valuation.map_neg]
      exact hMulLe33 0 2 hR
    have h23 : S.projectedUnitValuation (a 2 ^ 4 - a 3 ^ 4) = N ^ 4 := by
      have e : a 2 ^ 4 - a 3 ^ 4 =
          (a 0 ^ 4 - a 1 ^ 4) + (-(a 0 ^ 4 - a 2 ^ 4) - (a 3 ^ 4 - a 1 ^ 4)) := by ring
      rw [e, Valuation.map_add_eq_of_lt_left _ ?_, hPf]
      rw [hPf]
      exact lt_of_le_of_lt (Valuation.map_sub _ _ _)
        (max_lt (by rw [Valuation.map_neg]; exact hR) h31)
    obtain ⟨q0, m0⟩ := (hI 0).2 hR hPf
    obtain ⟨hFirstOneThree, m1⟩ := (hI 1).2
      (by show S.projectedUnitValuation (a 1 ^ 4 - a 3 ^ 4) < N ^ 4; rw [Valuation.map_sub_swap]; exact h31)
      (by show S.projectedUnitValuation (a 1 ^ 4 - a 0 ^ 4) = N ^ 4; rw [Valuation.map_sub_swap]; exact hPf)
    obtain ⟨-, valueTwo⟩ := (hI 2).2
      (by show S.projectedUnitValuation (a 2 ^ 4 - a 0 ^ 4) < N ^ 4; rw [Valuation.map_sub_swap]; exact hR)
      (by show S.projectedUnitValuation (a 2 ^ 4 - a 3 ^ 4) = N ^ 4; exact h23)
    obtain ⟨-, hMulPair2⟩ := (hI 3).2
      (by show S.projectedUnitValuation (a 3 ^ 4 - a 1 ^ 4) < N ^ 4; exact h31)
      (by show S.projectedUnitValuation (a 3 ^ 4 - a 2 ^ 4) = N ^ 4; rw [Valuation.map_sub_swap]; exact h23)
    rw [ext_scaled_coeff_val] at m0 m1 valueTwo hMulPair2
    have hm : ∀ k, S.projectedUnitValuation (scaledDeletedRowMinor D S.δ0 a k) < E * N ^ 3 := by
      intro k
      fin_cases k
      exacts [m0, m1, valueTwo, hMulPair2]
    have pairSecond : S.projectedUnitValuation (derivativeBracket D a 1 3) < E * N ^ 2 := q0
    have comboSecond : S.projectedUnitValuation (derivativeBracket D a 0 2) < E * N ^ 2 := hFirstOneThree
    apply ho.1
    refine ⟨(1, false), ?_⟩
    have hch : selectedColumn a (algebraMap K F z) (1, false) = a ∘ ![0, 2, 1, 3] := by
      funext i
      fin_cases i <;> rfl
    rw [hch]
    have hσ : ∀ x : Fin 4, (![0, 2, 1, 3] : Fin 4 → Fin 4) (![0, 2, 1, 3] x) = x := by decide
    obtain ⟨-, hep⟩ := ext_scaled_root_val D S.projectedUnitValuation a _ hσ
    refine ext_scaled_disc_val D S.projectedUnitValuation S.δ0 _ E N hEPos14 hN (fun i => hBound158 _) (hep.trans hDerivRelation2).ge
      (by show S.projectedUnitValuation (a 0 ^ 8 - a 2 ^ 8) < N ^ 8; exact hMulLe33 0 2 hR) comboSecond pairSecond ?_
    intro k
    rw [ext_scaled_eval_val]
    exact hm _
  exact ⟨hPf, hDiffZeroTwo⟩

theorem mul_lt_mul_bound_left {x y X Y : Γ} (hx : x ≤ X) (hy : y < Y) (hX : X ≠ 0) :
    x * y < X * Y :=
  lt_of_le_of_lt (mul_le_mul' hx le_rfl) (mul_lt_mul_of_pos_left hy (zero_lt_iff.2 hX))

theorem max_coord_valuation_eq_of_val_eq2 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) (N : Γ)
    (h : ∀ i, w (c i) = N) : maxCoordValuation w c = N := by
  unfold maxCoordValuation
  simp only [h]
  exact Finset.sup_const Finset.univ_nonempty N

theorem first_pair_max_ratio_eq_one_of_val_eq2 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) (N : Γ)
    (h : ∀ i, w (c i) = N) (hN : N ≠ 0) : firstPairMaxRatio w c = 1 := by
  unfold firstPairMaxRatio
  rw [max_coord_valuation_eq_of_val_eq2 w c N h, h 0, h 1, max_self, div_self hN]

theorem ext_eval_lt_one {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (hN : maxCoordValuation w a ≠ 0) (i j : Fin 4) :
    w (derivativeBracket D a i j) ≤ normalizedBracketSup D w a * maxCoordValuation w a ^ 2 := by
  unfold normalizedBracketSup
  rw [div_mul_cancel₀ _ (pow_ne_zero 2 hN)]
  exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D a q.1 q.2)) (Finset.mem_univ (i, j))

theorem ext_eval_le_one {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (Y : Γ) (hN : maxCoordValuation w a ≠ 0)
    (h : ∀ i j, w (derivativeBracket D a i j) ≤ Y * maxCoordValuation w a ^ 2) : normalizedBracketSup D w a ≤ Y := by
  unfold normalizedBracketSup
  rw [div_le_iff₀ (zero_lt_iff.2 (pow_ne_zero 2 hN))]
  exact Finset.sup_le fun q _ => h q.1 q.2

theorem val_bracket_le_normalized_bracket_sup_mul_sq {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a c : Fin 4 → F) (hN : maxCoordValuation w a ≠ 0)
    (hc : ∀ i, ∃ j, c i = a j) (i j : Fin 4) :
    w (derivativeBracket D c i j) ≤ normalizedBracketSup D w a * maxCoordValuation w a ^ 2 := by
  obtain ⟨i', hi⟩ := hc i
  obtain ⟨j', hj⟩ := hc j
  have e : derivativeBracket D c i j = derivativeBracket D a i' j' := by simp only [derivativeBracket, hi, hj]
  rw [e]
  exact ext_eval_lt_one D w a hN i' j'

theorem quartic_coeff_swap_eq {F : Type} [Field F] (a : Fin 4 → F) (k i : Fin 4) :
    ∃ j, kleinFourPermute k a i = a j := by
  fin_cases k <;> fin_cases i <;> simp [kleinFourPermute, swapPairs3]

theorem ext_coeff_swap_val {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a c : Fin 4 → F) (σ : Fin 4 → Fin 4) (hc : ∀ i, D (c i) = 0)
    (i j : Fin 4) :
    derivativeBracket D (fun k => c k * a (σ k)) i j = c i * c j * derivativeBracket D a (σ i) (σ j) := by
  simp only [derivativeBracket, Derivation.leibniz, hc, smul_eq_mul, mul_zero, add_zero]
  ring

theorem val_x_add_le {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N E : Γ)
    (hx : w x = N) (hy : w y ≤ E * N ^ 2) : w (x * y) ≤ E * N ^ 3 := by
  rw [map_mul, hx]
  calc N * w y ≤ N * (E * N ^ 2) := mul_le_mul' le_rfl hy
    _ = E * N ^ 3 := by rw [mul_left_comm, ← pow_succ']

theorem val_x_add_lt {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N E : Γ)
    (hE : E ≠ 0) (hN : N ≠ 0) (hx : w x ≤ E * N ^ 2) (hy : w y < N) :
    w (x * y) < E * N ^ 3 := by
  rw [map_mul, show E * N ^ 3 = E * N ^ 2 * N by rw [mul_assoc, ← pow_succ]]
  exact mul_lt_mul_bound_left hx hy (mul_ne_zero hE (pow_ne_zero 2 hN))

theorem val_mul_lt_of_val_lt_one {F : Type} [Field F] (w : Valuation F Γ) (x u : F) (N : Γ)
    (hN : N ≠ 0) (hx : w x = N) (hu : w u < 1) : w (x * u) < N := by
  rw [map_mul, hx]
  calc N * w u < N * 1 := mul_lt_mul_of_pos_left hu (zero_lt_iff.2 hN)
    _ = N := mul_one N

theorem val_nsmul_le {F : Type} [Field F] (w : Valuation F Γ) (n A : F) (T : Γ)
    (h2 : w 2 < 1) (hT : T ≠ 0) (h : w (n - A) < T) (hA : w A ≤ T) : w (-n - A) < T := by
  have e : -n - A = -(n - A) - 2 * A := by ring
  rw [e]
  refine Valuation.map_sub_lt _ (by rw [Valuation.map_neg]; exact h) ?_
  have h' := mul_lt_mul_bound_left hA h2 hT
  rw [mul_one] at h'
  rwa [map_mul, mul_comm]

theorem val_T_pow_bound {F : Type} [Field F] (w : Valuation F Γ) (T M : Γ) (hT : T ≠ 0)
    (hM : M ≠ 0) (n A C P R : F) (hP : w P = M) (hSubLt3 : w (R - P) < M) (hALe23 : w A ≤ T)
    (h2 : w (n * R - P * A) < T * M) (h3 : w (n * P - R * C) < T * M) :
    w (n - A) < T ∧ w (n - C) < T := by
  have hCoordDiffLt : (0 : Γ) < M := zero_lt_iff.2 hM
  have hR : w R = M := by
    have e : R = P + (R - P) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [hP]; exact hSubLt3), hP]
  have hn : w n ≤ T := by
    have h1 : w (n * R) ≤ T * M := by
      have e : n * R = (n * R - P * A) + P * A := by ring
      rw [e]
      refine Valuation.map_add_le _ h2.le ?_
      rw [map_mul, hP, mul_comm M]
      exact mul_le_mul' hALe23 le_rfl
    rw [map_mul, hR] at h1
    exact (mul_le_mul_iff_of_pos_right hCoordDiffLt).1 h1
  have hDivPowLe : w (n * (R - P)) < T * M := by
    rw [map_mul]; exact mul_lt_mul_bound_left hn hSubLt3 hT
  constructor
  · have e : P * (n - A) = (n * R - P * A) - n * (R - P) := by ring
    have h : w (P * (n - A)) < T * M := by rw [e]; exact Valuation.map_sub_lt _ h2 hDivPowLe
    rw [map_mul, hP, mul_comm T M] at h
    exact (mul_lt_mul_iff_of_pos_left hCoordDiffLt).1 h
  · have e : R * (n - C) = (n * P - R * C) + n * (R - P) := by ring
    have h : w (R * (n - C)) < T * M := by rw [e]; exact Valuation.map_add_lt _ h3 hDivPowLe
    rw [map_mul, hR, mul_comm T M] at h
    exact (mul_lt_mul_iff_of_pos_left hCoordDiffLt).1 h
theorem val_delta_mul_lt {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (ζ : F)
    (h2 : w 2 < 1) (hTwoSmall2 : (2 : F) ≠ 0) (hA : IsApproximateDerivation2 2 w δ) (hz : ζ ^ 8 = -1) :
    w (4 * δ ζ - ζ) < 1 := by
  have hTwoValNeZero2 : (0 : Γ) < w 2 := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hTwoSmall2)
  have hmul : ∀ g h, w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h) := by
    intro g h; simpa only [Nat.cast_ofNat] using hA.mul g h
  have hAddDefect3 : ∀ g h, w (δ (g + h) - δ g - δ h) ≤ w 2 * max (w g) (w h) := by
    intro g h; simpa only [Nat.cast_ofNat] using hA.add g h
  have hpr : w (δ 2 - 2) ≤ w 2 * w 2 := by simpa only [Nat.cast_ofNat] using hA.prime
  have hζ : w ζ = 1 := by
    have hMulLe33 : w ζ ^ 8 = 1 ^ 8 := by rw [← map_pow, hz, Valuation.map_neg, map_one, one_pow]
    exact pow_left_injective (by norm_num) hMulLe33
  have hι : w (ζ ^ 4) = 1 := by rw [map_pow, hζ, one_pow]
  have hIotaEq5 : (1 + ζ ^ 4) * (1 + ζ ^ 4) = 2 * ζ ^ 4 := by linear_combination hz
  have hs : w (1 + ζ ^ 4) * w (1 + ζ ^ 4) = w 2 := by
    rw [← map_mul, hIotaEq5, map_mul, hι, mul_one]
  have hs1 : w (1 + ζ ^ 4) ≤ 1 := Valuation.map_add_le _ (le_of_eq (map_one w)) (le_of_eq hι)
  have hs0 : w (1 + ζ ^ 4) < 1 := by
    by_contra h
    have h' : 1 ≤ w (1 + ζ ^ 4) := le_of_not_gt h
    have h'' := mul_le_mul' h' h'
    rw [one_mul, hs] at h''
    exact absurd h2 (not_lt.2 h'')
  have hDeltaOneLe : w (δ 1) ≤ w 2 := by
    have h := hmul 1 1
    rwa [show δ (1 * 1) - 1 * δ 1 - 1 * δ 1 = -δ 1 by rw [mul_one]; ring, Valuation.map_neg,
      map_one, mul_one, mul_one] at h
  have e1 := hmul (1 + ζ ^ 4) (1 + ζ ^ 4)
  rw [hIotaEq5, hs] at e1
  have e2 := hAddDefect3 1 (ζ ^ 4)
  rw [map_one, hι, max_self, mul_one] at e2
  have hValFactor := hmul 2 (ζ ^ 4)
  rw [hι, mul_one] at hValFactor
  have key : 2 * ζ ^ 4 * (δ (ζ ^ 4) - 1) =
      (δ (2 * ζ ^ 4) - 2 * δ (ζ ^ 4) - ζ ^ 4 * δ 2) -
      (δ (2 * ζ ^ 4) - (1 + ζ ^ 4) * δ (1 + ζ ^ 4) - (1 + ζ ^ 4) * δ (1 + ζ ^ 4)) -
      2 * (1 + ζ ^ 4) * (δ (1 + ζ ^ 4) - δ 1 - δ (ζ ^ 4)) - 2 * (1 + ζ ^ 4) * δ 1 +
      ζ ^ 4 * (δ 2 - 2) := by ring
  have hb : w (2 * ζ ^ 4 * (δ (ζ ^ 4) - 1)) ≤ w 2 * w 2 := by
    rw [key]
    have t2 : w (2 * (1 + ζ ^ 4) * (δ (1 + ζ ^ 4) - δ 1 - δ (ζ ^ 4))) ≤ w 2 * w 2 := by
      rw [map_mul, map_mul]
      calc w 2 * w (1 + ζ ^ 4) * w (δ (1 + ζ ^ 4) - δ 1 - δ (ζ ^ 4)) ≤ w 2 * 1 * w 2 :=
            mul_le_mul' (mul_le_mul' le_rfl hs1) e2
        _ = w 2 * w 2 := by rw [mul_one]
    have hTermLe20 : w (2 * (1 + ζ ^ 4) * δ 1) ≤ w 2 * w 2 := by
      rw [map_mul, map_mul]
      calc w 2 * w (1 + ζ ^ 4) * w (δ 1) ≤ w 2 * 1 * w 2 :=
            mul_le_mul' (mul_le_mul' le_rfl hs1) hDeltaOneLe
        _ = w 2 * w 2 := by rw [mul_one]
    have hTermLe19 : w (ζ ^ 4 * (δ 2 - 2)) ≤ w 2 * w 2 := by rw [map_mul, hι, one_mul]; exact hpr
    exact Valuation.map_add_le _ (Valuation.map_sub_le _ (Valuation.map_sub_le _
      (Valuation.map_sub_le _ hValFactor e1) t2) hTermLe20) hTermLe19
  have hdi : w (δ (ζ ^ 4) - 1) ≤ w 2 := by
    rw [map_mul, map_mul, hι, mul_one] at hb
    exact (mul_le_mul_iff_of_pos_left hTwoValNeZero2).1 hb
  have f1 := hmul ζ ζ
  simp only [hζ, mul_one] at f1
  have f2 := hmul (ζ * ζ) (ζ * ζ)
  rw [show ζ * ζ * (ζ * ζ) = ζ ^ 4 by ring] at f2
  simp only [map_mul, hζ, mul_one] at f2
  have hOneSubLt : w (1 - ζ ^ 4) < 1 := by
    rw [show 1 - ζ ^ 4 = 2 - (1 + ζ ^ 4) by ring]
    exact Valuation.map_sub_lt _ h2 hs0
  have hZetaDeriv : ζ ^ 3 * (4 * δ ζ - ζ) = (δ (ζ ^ 4) - 1) -
      (δ (ζ ^ 4) - ζ * ζ * δ (ζ * ζ) - ζ * ζ * δ (ζ * ζ)) -
      2 * (ζ * ζ) * (δ (ζ * ζ) - ζ * δ ζ - ζ * δ ζ) + (1 - ζ ^ 4) := by ring
  have hb2 : w (ζ ^ 3 * (4 * δ ζ - ζ)) < 1 := by
    rw [hZetaDeriv]
    have t1 : w (δ (ζ ^ 4) - 1) < 1 := lt_of_le_of_lt hdi h2
    have t2 : w (δ (ζ ^ 4) - ζ * ζ * δ (ζ * ζ) - ζ * ζ * δ (ζ * ζ)) < 1 :=
      lt_of_le_of_lt f2 h2
    have hTermLe20 : w (2 * (ζ * ζ) * (δ (ζ * ζ) - ζ * δ ζ - ζ * δ ζ)) < 1 := by
      simp only [map_mul, hζ, mul_one]
      exact mul_lt_one_of_nonneg_of_lt_one_left zero_le' h2 (le_of_lt (lt_of_le_of_lt f1 h2))
    exact Valuation.map_add_lt _ (Valuation.map_sub_lt _ (Valuation.map_sub_lt _ t1 t2) hTermLe20) hOneSubLt
  rwa [map_mul, map_pow, hζ, one_pow, one_mul] at hb2

theorem val_delta_mul_le {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (ζ x : F)
    (h2 : w 2 < 1) (hA : IsApproximateDerivation2 2 w δ) (hζ : w ζ = 1) (hx : w x ≠ 0) :
    w (4 * (δ (ζ * x) - ζ * δ x - x * δ ζ)) < w x := by
  have hm : w (δ (ζ * x) - ζ * δ x - x * δ ζ) ≤ w 2 * (w ζ * w x) := by
    simpa only [Nat.cast_ofNat] using hA.mul ζ x
  rw [hζ, one_mul] at hm
  have h4 : w (4 : F) ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    have h := mul_le_mul' h2.le h2.le
    rwa [one_mul] at h
  rw [map_mul]
  calc w 4 * w (δ (ζ * x) - ζ * δ x - x * δ ζ) ≤ 1 * (w 2 * w x) := mul_le_mul' h4 hm
    _ = w 2 * w x := one_mul _
    _ < 1 * w x := mul_lt_mul_of_pos_right h2 (zero_lt_iff.2 hx)
    _ = w x := one_mul _

theorem scaled_deleted_row_minor_twisted_swap_zero {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (ζ : F) (hD : ∀ x, D (ζ * x) = ζ * D x) :
    scaledDeletedRowMinor D δ ![a 0, ζ * a 3, a 2, ζ * a 1] 0 =
      ζ ^ 2 * (-(scaledDeletedRowMinor D δ (kleinFourPermute 0 a) 0) - kleinFourPermute 0 a 2 * derivativeBracket D (kleinFourPermute 0 a) 1 3) -
      ζ * (derivativeBracket D a 1 3 * (a 2 * (4 * δ ζ - ζ)) +
        derivativeBracket D a 1 2 * (4 * (δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ)) +
        derivativeBracket D a 2 3 * (4 * (δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ))) := by
  simp [scaledDeletedRowMinor, deletedRowDerivativeMinor, Matrix.det_fin_three, Fin.succAbove, kleinFourPermute, swapPairs3, derivativeBracket, hD]
  ring

theorem scaled_deleted_row_minor_twisted_swap_one {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (ζ : F) (hD : ∀ x, D (ζ * x) = ζ * D x) :
    scaledDeletedRowMinor D δ ![a 0, ζ * a 3, a 2, ζ * a 1] 1 =
      ζ * (scaledDeletedRowMinor D δ (kleinFourPermute 3 a) 0 - kleinFourPermute 3 a 2 * derivativeBracket D (kleinFourPermute 3 a) 1 3) +
      derivativeBracket D a 0 2 * (a 1 * (4 * δ ζ - ζ) + 4 * (δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ)) := by
  simp [scaledDeletedRowMinor, deletedRowDerivativeMinor, Matrix.det_fin_three, Fin.succAbove, kleinFourPermute, swapPairs3, derivativeBracket, hD]
  ring

theorem ext_poly_root_eq {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (ζ : F) (hD : ∀ x, D (ζ * x) = ζ * D x) :
    scaledDeletedRowMinor D δ ![a 0, ζ * a 3, a 2, ζ * a 1] 2 =
      ζ ^ 2 * (-(scaledDeletedRowMinor D δ (kleinFourPermute 2 a) 0) - kleinFourPermute 2 a 2 * derivativeBracket D (kleinFourPermute 2 a) 1 3) +
      ζ * (derivativeBracket D a 1 3 * (a 0 * (4 * δ ζ - ζ)) +
        derivativeBracket D a 1 0 * (4 * (δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ)) +
        derivativeBracket D a 0 3 * (4 * (δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ))) := by
  simp [scaledDeletedRowMinor, deletedRowDerivativeMinor, Matrix.det_fin_three, Fin.succAbove, kleinFourPermute, swapPairs3, derivativeBracket, hD]
  ring

theorem ext_poly_root_ne {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (ζ : F) (hD : ∀ x, D (ζ * x) = ζ * D x) :
    scaledDeletedRowMinor D δ ![a 0, ζ * a 3, a 2, ζ * a 1] 3 =
      ζ * (scaledDeletedRowMinor D δ (kleinFourPermute 1 a) 0 - kleinFourPermute 1 a 2 * derivativeBracket D (kleinFourPermute 1 a) 1 3) -
      derivativeBracket D a 0 2 * (a 3 * (4 * δ ζ - ζ) + 4 * (δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ)) := by
  simp [scaledDeletedRowMinor, deletedRowDerivativeMinor, Matrix.det_fin_three, Fin.succAbove, kleinFourPermute, swapPairs3, derivativeBracket, hD]
  ring

theorem step_poly_root_bound (translationBound2 : DyadicOcticApproximationBounds) (choiceAxiom : Choice) (nondegeneracy4 : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X)
    (ho : IsSelectionBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) (hB : X ^ 2 = normalizedBracketSup D S.projectedUnitValuation a ^ 4)
    (hO : ¬ ∀ i j, S.projectedUnitValuation (a i - a j) < maxCoordValuation S.projectedUnitValuation a)
    (hPairMax : ∀ i j, i ≠ j → max (S.projectedUnitValuation (a i)) (S.projectedUnitValuation (a j)) = maxCoordValuation S.projectedUnitValuation a)
    (hX : X = normalizedBracketSup D S.projectedUnitValuation a ^ 2) (hjm : normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a ≤ normalizedBracketSup D S.projectedUnitValuation a)
    (hCVarLe2 : ∀ k, chartBound5 D S.projectedUnitValuation S.δ0 (kleinFourPermute k a) ≤ S.projectedUnitValuation 2 * normalizedBracketSup D S.projectedUnitValuation a ^ 2)
    (hBound158 : ∀ i, S.projectedUnitValuation (a i) = maxCoordValuation S.projectedUnitValuation a)
    (hrAux8 : ∀ k, S.projectedUnitValuation (scaledDeletedRowMinor D S.δ0 (kleinFourPermute k a) 0 ^ 2 +
        (kleinFourPermute k a 2 * derivativeBracket D (kleinFourPermute k a) 1 3) * (kleinFourPermute k a 1 * derivativeBracket D (kleinFourPermute k a) 2 3)) <
          normalizedBracketSup D S.projectedUnitValuation a ^ 2 * maxCoordValuation S.projectedUnitValuation a ^ 6 ∧
      S.projectedUnitValuation (scaledDeletedRowMinor D S.δ0 (kleinFourPermute k a) 0 * (kleinFourPermute k a 0 ^ 4 - kleinFourPermute k a 2 ^ 4) -
        (kleinFourPermute k a 0 ^ 4 - kleinFourPermute k a 1 ^ 4) * (kleinFourPermute k a 2 * derivativeBracket D (kleinFourPermute k a) 1 3)) <
          normalizedBracketSup D S.projectedUnitValuation a * maxCoordValuation S.projectedUnitValuation a ^ 7)
    (hStepBound31 : ∀ k, S.projectedUnitValuation (scaledDeletedRowMinor D S.δ0 (kleinFourPermute k a) 0 * (kleinFourPermute k a 0 ^ 4 - kleinFourPermute k a 1 ^ 4) -
        (kleinFourPermute k a 0 ^ 4 - kleinFourPermute k a 2 ^ 4) * (kleinFourPermute k a 1 * derivativeBracket D (kleinFourPermute k a) 2 3)) <
          normalizedBracketSup D S.projectedUnitValuation a * maxCoordValuation S.projectedUnitValuation a ^ 7) :
    S.projectedUnitValuation (a 1 ^ 4 - a 2 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4 := by
  set w := S.projectedUnitValuation with hw
  set δ := S.δ0 with hδ
  set ζ : F := algebraMap K F z with hZetaDef2
  set N := maxCoordValuation w a with hNDef17
  set E := normalizedBracketSup D w a with hSupEq11
  have h2 : w 2 < 1 := by simpa only [Nat.cast_ofNat] using S.small
  have hTwoSmall2 : (2 : F) ≠ 0 := by
    have h : algebraMap K F 2 ≠ 0 := (map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  have hRatioNeZero3 : IsApproximateDerivation2 2 w δ := S.generatorPencil2
  have hZetaEighth : ζ ^ 8 = -1 := by rw [hZetaDef2, ← map_pow, hz, map_neg, map_one]
  have hζ : w ζ = 1 := by
    have hMulLe33 : w ζ ^ 8 = 1 ^ 8 := by rw [← map_pow, hZetaEighth, Valuation.map_neg, map_one, one_pow]
    exact pow_left_injective (by norm_num) hMulLe33
  have hDerivZeta : ∀ x, D (ζ * x) = ζ * D x := by
    intro x
    rw [Derivation.leibniz, hZetaDef2, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul]
  have hN : N ≠ 0 := by rw [← hBound158 0]; exact (Valuation.ne_zero_iff w).2 (hs.ne 0)
  have hComboBound : ∀ i j, w (derivativeBracket D a i j) ≤ E * N ^ 2 := ext_eval_lt_one D w a hN
  have hE : E ≠ 0 := by
    intro h0
    have h := hComboBound 0 1
    rw [h0, zero_mul] at h
    exact hs.exists_nondegenerate_index 0 1 (by decide) ((Valuation.zero_iff w).1 (le_antisymm h zero_le'))
  have hT : E * N ^ 3 ≠ 0 := mul_ne_zero hE (pow_ne_zero 3 hN)
  have hPowRewrite : E * N ^ 3 = N * (E * N ^ 2) := by rw [mul_left_comm, ← pow_succ']
  have hFourLeOne : w (a 1 ^ 4 - a 2 ^ 4) ≤ N ^ 4 :=
    Valuation.map_sub_le _ (le_of_eq (by rw [map_pow, hBound158 1]))
      (le_of_eq (by rw [map_pow, hBound158 2]))
  by_contra hNonzero
  have hlt : w (a 1 ^ 4 - a 2 ^ 4) < N ^ 4 := lt_of_le_of_ne hFourLeOne hNonzero
  obtain ⟨hComboFirstLe, hStepAux27⟩ := step_scaled_bound translationBound2 choiceAxiom nondegeneracy4 D S a z X hz hs ht ho hA hB hO hPairMax hX
    hjm hCVarLe2 hBound158 hrAux8 hStepBound31
  have hMaxEighthPos : (0 : Γ) < N ^ 8 := zero_lt_iff.2 (pow_ne_zero _ hN)
  have hsq : w ((a 1 ^ 4 - a 2 ^ 4) ^ 2) < N ^ 8 := by
    rw [map_pow, show N ^ 8 = (N ^ 4) ^ 2 by rw [← pow_mul]]
    exact pow_lt_pow_left₀ hlt zero_le' two_ne_zero
  have hTwoProd : ∀ x y : F, w x = N → w y = N → w (2 * (x ^ 4 * y ^ 4)) < N ^ 8 := by
    intro x y hx hy
    rw [map_mul, map_mul, map_pow, map_pow, hx, hy, ← pow_add]
    calc w 2 * N ^ (4 + 4) < 1 * N ^ (4 + 4) := mul_lt_mul_of_pos_right h2 hMaxEighthPos
      _ = N ^ 8 := one_mul _
  have hSumLt2 : w (a 1 ^ 8 + a 2 ^ 8) < N ^ 8 := by
    rw [show a 1 ^ 8 + a 2 ^ 8 = (a 1 ^ 4 - a 2 ^ 4) ^ 2 + 2 * (a 1 ^ 4 * a 2 ^ 4) by ring]
    exact Valuation.map_add_lt _ hsq (hTwoProd _ _ (hBound158 1) (hBound158 2))
  have hPairBound22 : w (a 0 ^ 4 - a 3 ^ 4) < N ^ 4 := by
    have e : (a 0 ^ 4 - a 3 ^ 4) ^ 2 =
        (a 1 ^ 4 - a 2 ^ 4) ^ 2 + 2 * (a 1 ^ 4 * a 2 ^ 4) - 2 * (a 0 ^ 4 * a 3 ^ 4) := by
      linear_combination hs.eq
    have h : w ((a 0 ^ 4 - a 3 ^ 4) ^ 2) < N ^ 8 := by
      rw [e]
      exact Valuation.map_sub_lt _ (Valuation.map_add_lt _ hsq (hTwoProd _ _ (hBound158 1) (hBound158 2)))
        (hTwoProd _ _ (hBound158 0) (hBound158 3))
    rw [map_pow, show N ^ 8 = (N ^ 4) ^ 2 by rw [← pow_mul]] at h
    exact lt_of_pow_lt_pow_left₀ 2 zero_le' h
  have h23 : w (a 2 ^ 4 - a 3 ^ 4) = N ^ 4 := by
    have hl : w (a 0 ^ 4 - a 3 ^ 4) < w (a 0 ^ 4 - a 2 ^ 4) := by rw [hStepAux27]; exact hPairBound22
    rw [show a 2 ^ 4 - a 3 ^ 4 = (a 0 ^ 4 - a 3 ^ 4) - (a 0 ^ 4 - a 2 ^ 4) by ring,
      w.map_sub_eq_of_lt_right hl, hStepAux27]
  have hLevelDiff : ∀ permIndex3 : Fin 4, w (kleinFourPermute permIndex3 a 0 ^ 4 - kleinFourPermute permIndex3 a 1 ^ 4) = N ^ 4 := by
    intro permIndex3
    fin_cases permIndex3 <;> simp [kleinFourPermute, swapPairs3] <;>
      first | exact hComboFirstLe | exact h23 | (rw [Valuation.map_sub_swap]; exact hComboFirstLe) |
        (rw [Valuation.map_sub_swap]; exact h23)
  have hPermDiffBound : ∀ permIndex3 : Fin 4, w ((kleinFourPermute permIndex3 a 0 ^ 4 - kleinFourPermute permIndex3 a 2 ^ 4) -
      (kleinFourPermute permIndex3 a 0 ^ 4 - kleinFourPermute permIndex3 a 1 ^ 4)) < N ^ 4 := by
    intro permIndex3
    rw [show ∀ x y t : F, (x - t) - (x - y) = y - t from fun x y t => by ring]
    fin_cases permIndex3 <;> simp [kleinFourPermute, swapPairs3] <;>
      first | exact hlt | exact hPairBound22 | (rw [Valuation.map_sub_swap]; exact hlt) |
        (rw [Valuation.map_sub_swap]; exact hPairBound22)
  have hPermVal2 : ∀ permIndex3 i, w (kleinFourPermute permIndex3 a i) = N := by
    intro permIndex3 i
    obtain ⟨j, hj⟩ := quartic_coeff_swap_eq a permIndex3 i
    rw [hj]; exact hBound158 j
  have hComboBound2 : ∀ permIndex3 i j, w (derivativeBracket D (kleinFourPermute permIndex3 a) i j) ≤ E * N ^ 2 := fun permIndex3 =>
    val_bracket_le_normalized_bracket_sup_mul_sq D w a (kleinFourPermute permIndex3 a) hN (quartic_coeff_swap_eq a permIndex3)
  have hComboProd : ∀ permIndex3, w (kleinFourPermute permIndex3 a 2 * derivativeBracket D (kleinFourPermute permIndex3 a) 1 3) ≤ E * N ^ 3 := fun permIndex3 =>
    val_x_add_le w _ _ N E (hPermVal2 permIndex3 2) (hComboBound2 permIndex3 1 3)
  have hrel : ∀ permIndex3, w (scaledDeletedRowMinor D δ (kleinFourPermute permIndex3 a) 0 - kleinFourPermute permIndex3 a 2 * derivativeBracket D (kleinFourPermute permIndex3 a) 1 3) <
      E * N ^ 3 ∧ w (scaledDeletedRowMinor D δ (kleinFourPermute permIndex3 a) 0 - kleinFourPermute permIndex3 a 1 * derivativeBracket D (kleinFourPermute permIndex3 a) 2 3) <
      E * N ^ 3 := by
    intro permIndex3
    have hPowSplit19 : E * N ^ 7 = E * N ^ 3 * N ^ 4 := by rw [mul_assoc, ← pow_add]
    have h2' := (hrAux8 permIndex3).2
    have hLevel := hStepBound31 permIndex3
    rw [hPowSplit19] at h2' hLevel
    exact val_T_pow_bound w (E * N ^ 3) (N ^ 4) hT (pow_ne_zero _ hN) _ _ _ _ _ (hLevelDiff permIndex3)
      (hPermDiffBound permIndex3) (hComboProd permIndex3) h2' hLevel
  have hCombo12Lt : w (derivativeBracket D a 1 2) < E * N ^ 2 := by
    obtain ⟨hCoeffAux16, hRelZero⟩ := hrel 0
    have e : a 3 * derivativeBracket D a 1 2 =
        (scaledDeletedRowMinor D δ (kleinFourPermute 0 a) 0 - kleinFourPermute 0 a 1 * derivativeBracket D (kleinFourPermute 0 a) 2 3) -
        (scaledDeletedRowMinor D δ (kleinFourPermute 0 a) 0 - kleinFourPermute 0 a 2 * derivativeBracket D (kleinFourPermute 0 a) 1 3) := by
      simp only [kleinFourPermute, derivativeBracket, Matrix.cons_val_zero]; ring
    have h : w (a 3 * derivativeBracket D a 1 2) < E * N ^ 3 := by
      rw [e]; exact Valuation.map_sub_lt _ hRelZero hCoeffAux16
    rw [map_mul, hBound158 3, hPowRewrite] at h
    exact (mul_lt_mul_iff_of_pos_left (zero_lt_iff.2 hN)).1 h
  have hCombo03Lt : w (derivativeBracket D a 0 3) < E * N ^ 2 := by
    obtain ⟨hA1, hRelOne⟩ := hrel 1
    have e : a 2 * derivativeBracket D a 0 3 =
        (scaledDeletedRowMinor D δ (kleinFourPermute 1 a) 0 - kleinFourPermute 1 a 1 * derivativeBracket D (kleinFourPermute 1 a) 2 3) -
        (scaledDeletedRowMinor D δ (kleinFourPermute 1 a) 0 - kleinFourPermute 1 a 2 * derivativeBracket D (kleinFourPermute 1 a) 1 3) := by
      simp [kleinFourPermute, derivativeBracket]; ring
    have h : w (a 2 * derivativeBracket D a 0 3) < E * N ^ 3 := by
      rw [e]; exact Valuation.map_sub_lt _ hRelOne hA1
    rw [map_mul, hBound158 2, hPowRewrite] at h
    exact (mul_lt_mul_iff_of_pos_left (zero_lt_iff.2 hN)).1 h
  have hu : w (4 * δ ζ - ζ) < 1 := val_delta_mul_lt w δ ζ h2 hTwoSmall2 hRatioNeZero3 hZetaEighth
  have hr1 : w (4 * (δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ)) < N := by
    rw [← hBound158 1]
    exact val_delta_mul_le w δ ζ (a 1) h2 hRatioNeZero3 hζ (by rw [hBound158 1]; exact hN)
  have hFourLt : w (4 * (δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ)) < N := by
    rw [← hBound158 3]
    exact val_delta_mul_le w δ ζ (a 3) h2 hRatioNeZero3 hζ (by rw [hBound158 3]; exact hN)
  have hau : ∀ i, w (a i * (4 * δ ζ - ζ)) < N := fun i =>
    val_mul_lt_of_val_lt_one w _ _ N hN (hBound158 i) hu
  have hMulLt3 : ∀ x y : F, w x ≤ E * N ^ 2 → w y < N → w (x * y) < E * N ^ 3 :=
    fun x y => val_x_add_lt w x y N E hE hN
  have hz2 : ∀ x : F, w (ζ ^ 2 * x) = w x := fun x => by rw [map_mul, map_pow, hζ, one_pow, one_mul]
  have hValMul8 : ∀ x : F, w (ζ * x) = w x := fun x => by rw [map_mul, hζ, one_mul]
  have hm0 : w (scaledDeletedRowMinor D δ ![a 0, ζ * a 3, a 2, ζ * a 1] 0) < E * N ^ 3 := by
    rw [scaled_deleted_row_minor_twisted_swap_zero D δ a ζ hDerivZeta]
    refine Valuation.map_sub_lt _ ?_ ?_
    · rw [hz2]; exact val_nsmul_le w _ _ _ h2 hT (hrel 0).1 (hComboProd 0)
    · rw [hValMul8]
      exact Valuation.map_add_lt _ (Valuation.map_add_lt _ (hMulLt3 _ _ (hComboBound 1 3) (hau 2))
        (hMulLt3 _ _ (hComboBound 1 2) hFourLt)) (hMulLt3 _ _ (hComboBound 2 3) hr1)
  have hm1 : w (scaledDeletedRowMinor D δ ![a 0, ζ * a 3, a 2, ζ * a 1] 1) < E * N ^ 3 := by
    rw [scaled_deleted_row_minor_twisted_swap_one D δ a ζ hDerivZeta]
    refine Valuation.map_add_lt _ ?_ ?_
    · rw [hValMul8]; exact (hrel 3).1
    · exact hMulLt3 _ _ (hComboBound 0 2) (Valuation.map_add_lt _ (hau 1) hr1)
  have hScaledEq7 : w (scaledDeletedRowMinor D δ ![a 0, ζ * a 3, a 2, ζ * a 1] 2) < E * N ^ 3 := by
    rw [ext_poly_root_eq D δ a ζ hDerivZeta]
    refine Valuation.map_add_lt _ ?_ ?_
    · rw [hz2]; exact val_nsmul_le w _ _ _ h2 hT (hrel 2).1 (hComboProd 2)
    · rw [hValMul8]
      exact Valuation.map_add_lt _ (Valuation.map_add_lt _ (hMulLt3 _ _ (hComboBound 1 3) (hau 0))
        (hMulLt3 _ _ (hComboBound 1 0) hFourLt)) (hMulLt3 _ _ (hComboBound 0 3) hr1)
  have hRatioEq18 : w (scaledDeletedRowMinor D δ ![a 0, ζ * a 3, a 2, ζ * a 1] 3) < E * N ^ 3 := by
    rw [ext_poly_root_ne D δ a ζ hDerivZeta]
    refine Valuation.map_sub_lt _ ?_ ?_
    · rw [hValMul8]; exact (hrel 1).1
    · exact hMulLt3 _ _ (hComboBound 0 2) (Valuation.map_add_lt _ (hau 3) hFourLt)
  apply ho.1
  refine ⟨(2, false), ?_⟩
  have hch : selectedColumn a ζ (2, false) = ![a 0, ζ * a 3, a 2, ζ * a 1] := rfl
  rw [hch]
  set b : Fin 4 → F := ![a 0, ζ * a 3, a 2, ζ * a 1] with hbDef
  have hValEq78 : ∀ i, w (b i) = N := by
    intro i
    fin_cases i <;> simp [hbDef, hValMul8, hBound158]
  have hNorm : maxCoordValuation w b = N := max_coord_valuation_eq_of_val_eq2 w b N hValEq78
  have hem : firstPairMaxRatio w b = 1 := first_pair_max_ratio_eq_one_of_val_eq2 w b N hValEq78 hN
  have hPermExists : ∀ i, w (swapPairs3 b i) = N := by
    intro i
    fin_cases i <;> simp [swapPairs3, hValEq78]
  have hDConst : ∀ i, D ((![1, ζ, 1, ζ] : Fin 4 → F) i) = 0 := by
    intro i
    fin_cases i <;> simp [hZetaDef2]
  have hc1 : ∀ i, w ((![1, ζ, 1, ζ] : Fin 4 → F) i) = 1 := by
    intro i
    fin_cases i <;> simp [hζ]
  have hInvolutive : ∀ i, (![0, 3, 2, 1] : Fin 4 → Fin 4) ((![0, 3, 2, 1] : Fin 4 → Fin 4) i) = i := by
    intro i
    fin_cases i <;> rfl
  have hbf : b =
      fun k => (![1, ζ, 1, ζ] : Fin 4 → F) k * a ((![0, 3, 2, 1] : Fin 4 → Fin 4) k) := by
    rw [hbDef]
    funext k
    fin_cases k <;> simp
  have hwb : ∀ i j, w (derivativeBracket D b i j) =
      w (derivativeBracket D a ((![0, 3, 2, 1] : Fin 4 → Fin 4) i) ((![0, 3, 2, 1] : Fin 4 → Fin 4) j)) := by
    intro i j
    rw [hbf, ext_coeff_swap_val D a _ _ hDConst, map_mul, map_mul, hc1, hc1, one_mul, one_mul]
  have hComboLe : ∀ i j, w (derivativeBracket D b i j) ≤ normalizedBracketSup D w b * N ^ 2 := by
    intro i j
    rw [← hNorm]
    exact ext_eval_lt_one D w b (by rw [hNorm]; exact hN) i j
  have hELe20 : E ≤ normalizedBracketSup D w b := by
    refine ext_eval_le_one D w a (normalizedBracketSup D w b) hN fun i j => ?_
    have h := hComboLe ((![0, 3, 2, 1] : Fin 4 → Fin 4) i) ((![0, 3, 2, 1] : Fin 4 → Fin 4) j)
    rwa [hwb, hInvolutive, hInvolutive] at h
  have hnn : normalizedBracketPairMax D w b < normalizedBracketSup D w b := by
    unfold normalizedBracketPairMax
    rw [hNorm, div_lt_iff₀ (zero_lt_iff.2 (pow_ne_zero 2 hN)), hwb, hwb]
    have h21 : w (derivativeBracket D a 2 1) = w (derivativeBracket D a 1 2) := by
      rw [show derivativeBracket D a 2 1 = -derivativeBracket D a 1 2 by unfold derivativeBracket; ring, Valuation.map_neg]
    refine max_lt ?_ ?_
    · exact lt_of_lt_of_le (show w (derivativeBracket D a 0 3) < E * N ^ 2 from hCombo03Lt) (mul_le_mul' hELe20 le_rfl)
    · refine lt_of_lt_of_le ?_ (mul_le_mul' hELe20 le_rfl)
      show w (derivativeBracket D a 2 1) < E * N ^ 2
      rw [h21]; exact hCombo12Lt
  have hCVarLt2 : normalizedCubicMinorSup D w δ b < normalizedBracketSup D w b := by
    refine lt_of_lt_of_le ?_ hELe20
    unfold normalizedCubicMinorSup
    rw [Finset.sup_lt_iff (lt_of_le_of_lt bot_le (zero_lt_iff.2 hE))]
    intro k _
    unfold normalizedCubicMinor
    rw [hNorm, div_lt_iff₀ (zero_lt_iff.2 (pow_ne_zero 3 hN))]
    fin_cases k
    · exact hm0
    · exact hm1
    · exact hScaledEq7
    · exact hRatioEq18
  unfold IsAdmissibleBlock
  rw [if_neg (by rw [hem]; exact lt_irrefl 1)]
  refine ⟨first_pair_max_ratio_eq_one_of_val_eq2 w (swapPairs3 b) N hPermExists hN, ?_, hnn, hCVarLt2⟩
  unfold normalizedOcticDifference
  rw [hNorm, div_lt_one₀ hMaxEighthPos]
  have hbe : octicDifference b = a 1 ^ 8 + a 2 ^ 8 := by
    show a 0 ^ 8 - (ζ * a 3) ^ 8 = a 1 ^ 8 + a 2 ^ 8
    rw [mul_pow, hZetaEighth]
    linear_combination hs.eq
  rw [hbe]
  exact hSumLt2

theorem mul_lt_mul_of_le_lt_ne {a b c d : Γ} (h1 : a ≤ b) (h2 : c < d) (hb : b ≠ 0) :
    a * c < b * d :=
  lt_of_le_of_lt (mul_le_mul' h1 (le_refl c)) (mul_lt_mul_of_pos_left h2 (zero_lt_iff.mpr hb))

theorem lt_of_mul_lt_mul_ne_zero {a c d : Γ} (h : a * c < a * d) (ha : a ≠ 0) : c < d :=
  lt_of_mul_lt_mul_of_le₀ h (zero_lt_iff.mpr ha) le_rfl

theorem val_two_add_le {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1)
    {y : F} {M : Γ} (hy : w y ≤ M) (hM : M ≠ 0) : w (2 * y) < M := by
  rw [map_mul]
  calc w 2 * w y < 1 * M := by
        rw [mul_comm (w 2), mul_comm 1]; exact mul_lt_mul_of_le_lt_ne hy h2 hM
    _ = M := one_mul M

theorem val_eq_pow_eight_of_sub_sq_eq_two_mul {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1)
    {X Q y : F} {M : Γ} (hM : M ≠ 0) (hQ : w Q = M ^ 4) (hy : w y ≤ M ^ 8)
    (hX : X - Q ^ 2 = 2 * y) : w X = M ^ 8 := by
  have hSqVal : w (Q ^ 2) = M ^ 8 := by rw [map_pow, hQ, ← pow_mul]
  rw [← hSqVal]
  apply Valuation.map_eq_of_sub_lt
  rw [hX, hSqVal]
  exact val_two_add_le w h2 hy (pow_ne_zero _ hM)

theorem val_inv_le_of {F : Type} [Field F] (w : Valuation F Γ) {x y U V e : F}
    {M E : Γ} (hU : w U = M) (hV : w V = M) (hM : M ≠ 0)
    (hs : w (x * U - y * V) < E * M) (hx : w (x - e * V) < E) : w (y - e * U) < E := by
  have hIdentity20 : V * (y - e * U) = U * (x - e * V) - (x * U - y * V) := by ring
  have h1 : w (U * (x - e * V)) < M * E := by
    rw [map_mul, hU]; exact mul_lt_mul_of_pos_left hx (zero_lt_iff.mpr hM)
  have h2 : w (V * (y - e * U)) < M * E := by
    rw [hIdentity20]; exact Valuation.map_sub_lt _ h1 (by rw [mul_comm M E]; exact hs)
  rw [map_mul, hV] at h2
  exact lt_of_mul_lt_mul_ne_zero (by simpa using h2) hM

theorem val_two_pow_le {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1)
    {x e U : F} {E : Γ} (hE : E ≠ 0) (he : w e * w U ≤ E) (hx : w (x - e * U) < E) :
    w (-x - e * U) < E := by
  have hIdentity20 : -x - e * U = -(x - e * U) - 2 * (e * U) := by ring
  rw [hIdentity20]
  refine Valuation.map_sub_lt _ (by rw [Valuation.map_neg]; exact hx) ?_
  exact val_two_add_le w h2 (by rw [map_mul]; exact he) hE

theorem val_two_pow_lt {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1)
    {x y e leftTerm generalPosition_apply rightTerm : F} {E : Γ} (hE : E ≠ 0) (he : w e * w generalPosition_apply ≤ E)
    (hx : w (x - e * (leftTerm + generalPosition_apply)) < E) (hy : w (y - e * (generalPosition_apply + rightTerm)) < E) :
    w (x + y - e * (leftTerm + rightTerm)) < E := by
  have hIdentity20 : x + y - e * (leftTerm + rightTerm) =
      (x - e * (leftTerm + generalPosition_apply)) + (y - e * (generalPosition_apply + rightTerm)) + 2 * (e * generalPosition_apply) := by ring
  rw [hIdentity20]
  exact Valuation.map_add_lt _ (Valuation.map_add_lt _ hx hy)
    (val_two_add_le w h2 (by rw [map_mul]; exact he) hE)

theorem val_two_pow_eq {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1)
    (x0 x1 secondCoord3 thirdCoord2 pairSecond comboLast n : F) {N E : Γ} (hN : N ≠ 0) (hE : E ≠ 0)
    (hx0 : w x0 = N) (hx1 : w x1 = N) (hx2 : w secondCoord3 = N) (hx3 : w thirdCoord2 = N)
    (heq : x0 ^ 8 + thirdCoord2 ^ 8 = x1 ^ 8 + secondCoord3 ^ 8)
    (hThirdLe3 : w pairSecond ≤ E * N ^ 2) (hComboLe3 : w comboLast ≤ E * N ^ 2)
    (h1 : w (n * (x0 ^ 4 - secondCoord3 ^ 4) - (x0 ^ 4 - x1 ^ 4) * (secondCoord3 * pairSecond)) < E * N ^ 7)
    (h3 : w (n * (x0 ^ 4 - x1 ^ 4) - (x0 ^ 4 - secondCoord3 ^ 4) * (x1 * comboLast)) < E * N ^ 7) :
    w (pairSecond / (x1 * thirdCoord2) * (secondCoord3 ^ 8 + thirdCoord2 ^ 8) - comboLast / (secondCoord3 * thirdCoord2) * (x1 ^ 8 + thirdCoord2 ^ 8)) <
      E * N ^ 8 := by
  have hNonzero : ∀ {x : F}, w x = N → x ≠ 0 := fun hx h0 => hN (by rw [← hx, h0, map_zero])
  have h4 : ∀ {x : F}, w x = N → w (x ^ 4) = N ^ 4 := fun hx => by rw [map_pow, hx]
  have hMulLe33 : ∀ {x : F}, w x = N → w (x ^ 8) = N ^ 8 := fun hx => by rw [map_pow, hx]
  have hm : ∀ {x y : F}, w x = N → w y = N → w (x ^ 4 * y ^ 4) = N ^ 8 := fun hx hy => by
    rw [map_mul, h4 hx, h4 hy, ← pow_add]
  have hP : w (x0 ^ 4 - x1 ^ 4) ≤ N ^ 4 := Valuation.map_sub_le _ (h4 hx0).le (h4 hx1).le
  have hR : w (x0 ^ 4 - secondCoord3 ^ 4) ≤ N ^ 4 := Valuation.map_sub_le _ (h4 hx0).le (h4 hx2).le
  have hValLe43 : w (x0 ^ 4 * x1 ^ 4 + thirdCoord2 ^ 8 - x1 ^ 8) ≤ N ^ 8 :=
    Valuation.map_sub_le _ (Valuation.map_add_le _ (hm hx0 hx1).le (hMulLe33 hx3).le) (hMulLe33 hx1).le
  have hSqPos2 : w (x0 ^ 4 * secondCoord3 ^ 4 + thirdCoord2 ^ 8 - secondCoord3 ^ 8) ≤ N ^ 8 :=
    Valuation.map_sub_le _ (Valuation.map_add_le _ (hm hx0 hx2).le (hMulLe33 hx3).le) (hMulLe33 hx2).le
  have hA : w (secondCoord3 * pairSecond) ≤ E * N ^ 3 := by
    rw [map_mul, hx2]
    calc N * w pairSecond ≤ N * (E * N ^ 2) := mul_le_mul' (le_refl N) hThirdLe3
      _ = E * N ^ 3 := by rw [mul_left_comm, ← pow_succ']
  have hC : w (x1 * comboLast) ≤ E * N ^ 3 := by
    rw [map_mul, hx1]
    calc N * w comboLast ≤ N * (E * N ^ 2) := mul_le_mul' (le_refl N) hComboLe3
      _ = E * N ^ 3 := by rw [mul_left_comm, ← pow_succ']
  have hDataZ : w (secondCoord3 * pairSecond * (x0 ^ 4 * x1 ^ 4 + thirdCoord2 ^ 8 - x1 ^ 8) -
      x1 * comboLast * (x0 ^ 4 * secondCoord3 ^ 4 + thirdCoord2 ^ 8 - secondCoord3 ^ 8)) ≤ E * N ^ 11 := by
    have hSuccAboveOne : E * N ^ 3 * N ^ 8 = E * N ^ 11 := by rw [mul_assoc, ← pow_add]
    apply Valuation.map_sub_le
    · rw [map_mul, ← hSuccAboveOne]; exact mul_le_mul' hA hValLe43
    · rw [map_mul, ← hSuccAboveOne]; exact mul_le_mul' hC hSqPos2
  have hSuccAboveOne : N ^ 4 * (E * N ^ 7) = E * N ^ 11 := by rw [mul_left_comm, ← pow_add]
  have hBoundNeZero : E * N ^ 11 ≠ 0 := mul_ne_zero hE (pow_ne_zero _ hN)
  have hX : w (secondCoord3 * pairSecond * (secondCoord3 ^ 8 + thirdCoord2 ^ 8) - x1 * comboLast * (x1 ^ 8 + thirdCoord2 ^ 8)) < E * N ^ 11 := by
    have hIdentity20 : secondCoord3 * pairSecond * (secondCoord3 ^ 8 + thirdCoord2 ^ 8) - x1 * comboLast * (x1 ^ 8 + thirdCoord2 ^ 8) =
        -(x0 ^ 4 - x1 ^ 4) * (n * (x0 ^ 4 - secondCoord3 ^ 4) - (x0 ^ 4 - x1 ^ 4) * (secondCoord3 * pairSecond)) +
        (x0 ^ 4 - secondCoord3 ^ 4) * (n * (x0 ^ 4 - x1 ^ 4) - (x0 ^ 4 - secondCoord3 ^ 4) * (x1 * comboLast)) +
        2 * (secondCoord3 * pairSecond * (x0 ^ 4 * x1 ^ 4 + thirdCoord2 ^ 8 - x1 ^ 8) -
          x1 * comboLast * (x0 ^ 4 * secondCoord3 ^ 4 + thirdCoord2 ^ 8 - secondCoord3 ^ 8)) := by
      linear_combination (x1 * comboLast - secondCoord3 * pairSecond) * heq
    rw [hIdentity20]
    refine Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ ?_) (val_two_add_le w h2 hDataZ hBoundNeZero)
    · rw [map_mul, Valuation.map_neg, ← hSuccAboveOne]
      exact mul_lt_mul_of_le_lt_ne hP h1 (pow_ne_zero _ hN)
    · rw [map_mul, ← hSuccAboveOne]
      exact mul_lt_mul_of_le_lt_ne hR h3 (pow_ne_zero _ hN)
  have hCombo : (pairSecond / (x1 * thirdCoord2) * (secondCoord3 ^ 8 + thirdCoord2 ^ 8) - comboLast / (secondCoord3 * thirdCoord2) * (x1 ^ 8 + thirdCoord2 ^ 8)) *
      (x1 * secondCoord3 * thirdCoord2) = secondCoord3 * pairSecond * (secondCoord3 ^ 8 + thirdCoord2 ^ 8) - x1 * comboLast * (x1 ^ 8 + thirdCoord2 ^ 8) := by
    field_simp [hNonzero hx1, hNonzero hx2, hNonzero hx3]
  have hTripleVal : w (x1 * secondCoord3 * thirdCoord2) = N ^ 3 := by
    rw [map_mul, map_mul, hx1, hx2, hx3, pow_three, mul_assoc]
  rw [← hCombo, map_mul, hTripleVal] at hX
  apply lt_of_mul_lt_mul_ne_zero (a := N ^ 3) _ (pow_ne_zero _ hN)
  have hValFactor : N ^ 3 * (E * N ^ 8) = E * N ^ 11 := by rw [mul_left_comm, ← pow_add]
  rw [hValFactor, mul_comm (N ^ 3)]
  exact hX

theorem step_two_pow_bound (translationBound2 : DyadicOcticApproximationBounds) (choiceAxiom : Choice) (nondegeneracy4 : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X)
    (ho : IsSelectionBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) (hB : X ^ 2 = normalizedBracketSup D S.projectedUnitValuation a ^ 4)
    (hO : ¬ ∀ i j, S.projectedUnitValuation (a i - a j) < maxCoordValuation S.projectedUnitValuation a)
    (hPairMax : ∀ i j, i ≠ j → max (S.projectedUnitValuation (a i)) (S.projectedUnitValuation (a j)) = maxCoordValuation S.projectedUnitValuation a)
    (hX : X = normalizedBracketSup D S.projectedUnitValuation a ^ 2) (hjm : normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a ≤ normalizedBracketSup D S.projectedUnitValuation a)
    (hCVarLe2 : ∀ k, chartBound5 D S.projectedUnitValuation S.δ0 (kleinFourPermute k a) ≤ S.projectedUnitValuation 2 * normalizedBracketSup D S.projectedUnitValuation a ^ 2)
    (hBound158 : ∀ i, S.projectedUnitValuation (a i) = maxCoordValuation S.projectedUnitValuation a)
    (hrAux8 : ∀ k, S.projectedUnitValuation (scaledDeletedRowMinor D S.δ0 (kleinFourPermute k a) 0 ^ 2 +
        (kleinFourPermute k a 2 * derivativeBracket D (kleinFourPermute k a) 1 3) * (kleinFourPermute k a 1 * derivativeBracket D (kleinFourPermute k a) 2 3)) <
          normalizedBracketSup D S.projectedUnitValuation a ^ 2 * maxCoordValuation S.projectedUnitValuation a ^ 6 ∧
      S.projectedUnitValuation (scaledDeletedRowMinor D S.δ0 (kleinFourPermute k a) 0 * (kleinFourPermute k a 0 ^ 4 - kleinFourPermute k a 2 ^ 4) -
        (kleinFourPermute k a 0 ^ 4 - kleinFourPermute k a 1 ^ 4) * (kleinFourPermute k a 2 * derivativeBracket D (kleinFourPermute k a) 1 3)) <
          normalizedBracketSup D S.projectedUnitValuation a * maxCoordValuation S.projectedUnitValuation a ^ 7)
    (hStepBound31 : ∀ k, S.projectedUnitValuation (scaledDeletedRowMinor D S.δ0 (kleinFourPermute k a) 0 * (kleinFourPermute k a 0 ^ 4 - kleinFourPermute k a 1 ^ 4) -
        (kleinFourPermute k a 0 ^ 4 - kleinFourPermute k a 2 ^ 4) * (kleinFourPermute k a 1 * derivativeBracket D (kleinFourPermute k a) 2 3)) <
          normalizedBracketSup D S.projectedUnitValuation a * maxCoordValuation S.projectedUnitValuation a ^ 7)
    (h1 : S.projectedUnitValuation (a 0 ^ 4 - a 1 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4 ∧ S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4 ∧
      S.projectedUnitValuation (a 1 ^ 4 - a 2 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4) :
    ∃ e : F, S.projectedUnitValuation e * maxCoordValuation S.projectedUnitValuation a ^ 8 = normalizedBracketSup D S.projectedUnitValuation a ∧ ∀ i j, i ≠ j → S.projectedUnitValuation (a i) = maxCoordValuation S.projectedUnitValuation a →
      S.projectedUnitValuation (a j) = maxCoordValuation S.projectedUnitValuation a → S.projectedUnitValuation (a i ^ 8 + a j ^ 8) = maxCoordValuation S.projectedUnitValuation a ^ 8 ∧
        S.projectedUnitValuation (derivativeBracket D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < normalizedBracketSup D S.projectedUnitValuation a := by
  have h2 : S.projectedUnitValuation 2 < 1 := by simpa using S.small
  set N := maxCoordValuation S.projectedUnitValuation a with hNormEq42
  set E := normalizedBracketSup D S.projectedUnitValuation a with hDerivRelation2
  have hN : N ≠ 0 := by rw [← hBound158 0]; exact (Valuation.ne_zero_iff _).mpr (hs.ne 0)
  have hsup : E * N ^ 2 = Finset.univ.sup fun q : Fin 4 × Fin 4 => S.projectedUnitValuation (derivativeBracket D a q.1 q.2) := by
    have hEDef30 : E = (Finset.univ.sup fun q : Fin 4 × Fin 4 => S.projectedUnitValuation (derivativeBracket D a q.1 q.2)) / N ^ 2 := rfl
    rw [hEDef30]; exact div_mul_cancel₀ _ (pow_ne_zero _ hN)
  have hComboBound : ∀ i j, S.projectedUnitValuation (derivativeBracket D a i j) ≤ E * N ^ 2 := fun i j => by
    rw [hsup]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.projectedUnitValuation (derivativeBracket D a q.1 q.2))
      (Finset.mem_univ (i, j))
  have hE : E ≠ 0 := by
    intro h0
    have hComboFirstLe := hComboBound 0 1
    rw [h0, zero_mul] at hComboFirstLe
    exact hs.exists_nondegenerate_index 0 1 (by decide) ((Valuation.zero_iff _).mp (le_antisymm hComboFirstLe zero_le'))
  have h4 : ∀ i, S.projectedUnitValuation (a i ^ 4) = N ^ 4 := fun i => by rw [map_pow, hBound158]
  have hMulLe33 : ∀ i, S.projectedUnitValuation (a i ^ 8) = N ^ 8 := fun i => by rw [map_pow, hBound158]
  have hm : ∀ i j, S.projectedUnitValuation (a i ^ 4 * a j ^ 4) = N ^ 8 := fun i j => by
    rw [map_mul, h4, h4, ← pow_add]
  have hValZeroOne : S.projectedUnitValuation (a 0 ^ 8 + a 1 ^ 8) = N ^ 8 :=
    val_eq_pow_eight_of_sub_sq_eq_two_mul S.projectedUnitValuation h2 hN h1.1 (hm 0 1).le (by ring)
  have hValTwoThree : S.projectedUnitValuation (a 2 ^ 8 + a 3 ^ 8) = N ^ 8 :=
    val_eq_pow_eight_of_sub_sq_eq_two_mul S.projectedUnitValuation h2 hN h1.1
      (Valuation.map_sub_le _ (Valuation.map_add_le _ (hm 0 1).le (hMulLe33 3).le) (hMulLe33 1).le)
      (by linear_combination (-1 : F) * hs.eq)
  have hSum02Eq : S.projectedUnitValuation (a 0 ^ 8 + a 2 ^ 8) = N ^ 8 :=
    val_eq_pow_eight_of_sub_sq_eq_two_mul S.projectedUnitValuation h2 hN h1.2.1 (hm 0 2).le (by ring)
  have hValOneThree : S.projectedUnitValuation (a 1 ^ 8 + a 3 ^ 8) = N ^ 8 :=
    val_eq_pow_eight_of_sub_sq_eq_two_mul S.projectedUnitValuation h2 hN h1.2.1
      (Valuation.map_sub_le _ (Valuation.map_add_le _ (hm 0 2).le (hMulLe33 3).le) (hMulLe33 2).le)
      (by linear_combination (-1 : F) * hs.eq)
  have hValOneTwo : S.projectedUnitValuation (a 1 ^ 8 + a 2 ^ 8) = N ^ 8 :=
    val_eq_pow_eight_of_sub_sq_eq_two_mul S.projectedUnitValuation h2 hN h1.2.2 (hm 1 2).le (by ring)
  have hSum03Eq : S.projectedUnitValuation (a 0 ^ 8 + a 3 ^ 8) = N ^ 8 :=
    val_eq_pow_eight_of_sub_sq_eq_two_mul S.projectedUnitValuation h2 hN h1.2.2 (hm 1 2).le (by linear_combination hs.eq)
  have hu : ∀ i j, i ≠ j → S.projectedUnitValuation (a i ^ 8 + a j ^ 8) = N ^ 8 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
        | exact absurd rfl hij
        | assumption
        | (rw [add_comm]; assumption)
  obtain ⟨L, hL⟩ : ∃ L : Fin 4 → Fin 4 → F, ∀ i j, L i j = derivativeBracket D a i j / (a i * a j) :=
    ⟨_, fun _ _ => rfl⟩
  have hAntisymm : ∀ i j, L j i = -L i j := fun i j => by
    rw [hL, hL]; simp only [derivativeBracket]; field_simp [hs.ne i, hs.ne j]; ring
  have hCocycle : ∀ i j k, L i j + L j k = L i k := fun i j k => by
    rw [hL, hL, hL]; simp only [derivativeBracket]; field_simp [hs.ne i, hs.ne j, hs.ne k]; ring
  have hSum13NeZero : a 1 ^ 8 + a 3 ^ 8 ≠ 0 :=
    (Valuation.ne_zero_iff _).mp (by rw [hValOneThree]; exact pow_ne_zero _ hN)
  obtain ⟨e, he⟩ : ∃ e : F, e = L 1 3 / (a 1 ^ 8 + a 3 ^ 8) := ⟨_, rfl⟩
  have heMul : e * (a 1 ^ 8 + a 3 ^ 8) = L 1 3 := by rw [he]; exact div_mul_cancel₀ _ hSum13NeZero
  have hLOneThreeLe : S.projectedUnitValuation (L 1 3) ≤ E := by
    have hp : L 1 3 * (a 1 * a 3) = derivativeBracket D a 1 3 := by
      rw [hL]; exact div_mul_cancel₀ _ (mul_ne_zero (hs.ne 1) (hs.ne 3))
    have hw : S.projectedUnitValuation (L 1 3) * N ^ 2 ≤ E * N ^ 2 := by
      have hq : S.projectedUnitValuation (L 1 3) * N ^ 2 = S.projectedUnitValuation (derivativeBracket D a 1 3) := by
        rw [← hp, map_mul, map_mul, hBound158, hBound158, sq]
      rw [hq]; exact hComboBound 1 3
    by_contra hlt
    rw [not_le] at hlt
    exact absurd hw (not_le.mpr (mul_lt_mul_of_pos_right hlt (zero_lt_iff.mpr (pow_ne_zero _ hN))))
  have hle : S.projectedUnitValuation e * N ^ 8 ≤ E := by rw [← hValOneThree, ← map_mul, heMul]; exact hLOneThreeLe
  have hScaledLe : ∀ i, S.projectedUnitValuation e * S.projectedUnitValuation (a i ^ 8) ≤ E := fun i => by rw [hMulLe33]; exact hle
  have hPairSumBound : ∀ i j, i ≠ j → S.projectedUnitValuation e * S.projectedUnitValuation (a i ^ 8 + a j ^ 8) ≤ E := fun i j hij => by
    rw [hu i j hij]; exact hle
  have hMaxEighthPos : N ^ 8 ≠ 0 := pow_ne_zero _ hN
  have hPairLt3 : S.projectedUnitValuation (L 1 3 - e * (a 1 ^ 8 + a 3 ^ 8)) < E := by
    rw [heMul, sub_self, map_zero]; exact zero_lt_iff.mpr hE
  have c0 := val_two_pow_eq S.projectedUnitValuation h2 (a 0) (a 1) (a 2) (a 3) (derivativeBracket D a 1 3) (derivativeBracket D a 2 3)
    (scaledDeletedRowMinor D S.δ0 a 0) hN hE (hBound158 0) (hBound158 1) (hBound158 2) (hBound158 3) hs.eq (hComboBound 1 3) (hComboBound 2 3)
    (hrAux8 0).2 (hStepBound31 0)
  rw [← hL, ← hL] at c0
  have hPairTwoThree : S.projectedUnitValuation (L 2 3 - e * (a 2 ^ 8 + a 3 ^ 8)) < E :=
    val_inv_le_of S.projectedUnitValuation hValTwoThree hValOneThree hMaxEighthPos c0 hPairLt3
  have hBoundFrom01 : S.projectedUnitValuation (L 3 2 - e * (a 3 ^ 8 + a 2 ^ 8)) < E := by
    have := val_two_pow_le S.projectedUnitValuation h2 hE (hPairSumBound 2 3 (by decide)) hPairTwoThree
    rwa [← hAntisymm, add_comm] at this
  have c1 := val_two_pow_eq S.projectedUnitValuation h2 (a 1) (a 0) (a 3) (a 2) (derivativeBracket D a 0 2) (derivativeBracket D a 3 2)
    (scaledDeletedRowMinor D S.δ0 (kleinFourPermute 1 a) 0) hN hE (hBound158 1) (hBound158 0) (hBound158 3) (hBound158 2)
    (by linear_combination (-1 : F) * hs.eq) (hComboBound 0 2) (hComboBound 3 2) (hrAux8 1).2 (hStepBound31 1)
  rw [← hL, ← hL, Valuation.map_sub_swap] at c1
  have hChain2_2 : S.projectedUnitValuation (L 0 2 - e * (a 0 ^ 8 + a 2 ^ 8)) < E :=
    val_inv_le_of S.projectedUnitValuation hSum02Eq (by rw [add_comm]; exact hValTwoThree) hMaxEighthPos c1 hBoundFrom01
  have hImplies3 : S.projectedUnitValuation (L 1 2 - e * (a 1 ^ 8 + a 2 ^ 8)) < E := by
    rw [← hCocycle 1 3 2]; exact val_two_pow_lt S.projectedUnitValuation h2 hE (hScaledLe 3) hPairLt3 hBoundFrom01
  have hBoundFrom03 : S.projectedUnitValuation (L 2 1 - e * (a 2 ^ 8 + a 1 ^ 8)) < E := by
    have := val_two_pow_le S.projectedUnitValuation h2 hE (hPairSumBound 1 2 (by decide)) hImplies3
    rwa [← hAntisymm, add_comm] at this
  have hPairZeroThree2 : S.projectedUnitValuation (L 0 3 - e * (a 0 ^ 8 + a 3 ^ 8)) < E := by
    rw [← hCocycle 0 2 3]; exact val_two_pow_lt S.projectedUnitValuation h2 hE (hScaledLe 2) hChain2_2 hPairTwoThree
  have hPairZeroOne3 : S.projectedUnitValuation (L 0 1 - e * (a 0 ^ 8 + a 1 ^ 8)) < E := by
    rw [← hCocycle 0 2 1]; exact val_two_pow_lt S.projectedUnitValuation h2 hE (hScaledLe 2) hChain2_2 hBoundFrom03
  have t10 : S.projectedUnitValuation (L 1 0 - e * (a 1 ^ 8 + a 0 ^ 8)) < E := by
    have := val_two_pow_le S.projectedUnitValuation h2 hE (hPairSumBound 0 1 (by decide)) hPairZeroOne3
    rwa [← hAntisymm, add_comm] at this
  have hLTwoZeroLt : S.projectedUnitValuation (L 2 0 - e * (a 2 ^ 8 + a 0 ^ 8)) < E := by
    have := val_two_pow_le S.projectedUnitValuation h2 hE (hPairSumBound 0 2 (by decide)) hChain2_2
    rwa [← hAntisymm, add_comm] at this
  have hCorrectedLtE : S.projectedUnitValuation (L 3 0 - e * (a 3 ^ 8 + a 0 ^ 8)) < E := by
    have := val_two_pow_le S.projectedUnitValuation h2 hE (hPairSumBound 0 3 (by decide)) hPairZeroThree2
    rwa [← hAntisymm, add_comm] at this
  have hBoundFrom02 : S.projectedUnitValuation (L 3 1 - e * (a 3 ^ 8 + a 1 ^ 8)) < E := by
    have := val_two_pow_le S.projectedUnitValuation h2 hE (hPairSumBound 1 3 (by decide)) hPairLt3
    rwa [← hAntisymm, add_comm] at this
  have ht : ∀ i j, i ≠ j → S.projectedUnitValuation (L i j - e * (a i ^ 8 + a j ^ 8)) < E := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
        | exact absurd rfl hij
        | assumption
  have hELeScaledN8 : E ≤ S.projectedUnitValuation e * N ^ 8 := by
    by_contra hlt
    rw [not_le] at hlt
    have hlt' : ∀ q ∈ (Finset.univ : Finset (Fin 4 × Fin 4)),
        S.projectedUnitValuation (derivativeBracket D a q.1 q.2) < E * N ^ 2 := by
      intro q _
      by_cases hq : q.1 = q.2
      · rw [hq, derivativeBracket, sub_self, map_zero]
        exact zero_lt_iff.mpr (mul_ne_zero hE (pow_ne_zero _ hN))
      · have hLqLtE : S.projectedUnitValuation (L q.1 q.2) < E := by
          have hIdentity20 : L q.1 q.2 = (L q.1 q.2 - e * (a q.1 ^ 8 + a q.2 ^ 8)) +
              e * (a q.1 ^ 8 + a q.2 ^ 8) := by ring
          rw [hIdentity20]
          refine Valuation.map_add_lt _ (ht _ _ hq) ?_
          rw [map_mul, hu _ _ hq]; exact hlt
        have hp : derivativeBracket D a q.1 q.2 = L q.1 q.2 * (a q.1 * a q.2) := by
          rw [hL]; exact (div_mul_cancel₀ _ (mul_ne_zero (hs.ne _) (hs.ne _))).symm
        rw [hp, map_mul, map_mul, hBound158, hBound158, ← sq]
        exact mul_lt_mul_of_pos_right hLqLtE (zero_lt_iff.mpr (pow_ne_zero _ hN))
    have := (Finset.sup_lt_iff (zero_lt_iff.mpr (mul_ne_zero hE (pow_ne_zero _ hN)))).mpr hlt'
    rw [← hsup] at this
    exact lt_irrefl _ this
  refine ⟨e, le_antisymm hle hELeScaledN8, fun i j hij _ _ => ⟨hu i j hij, ?_⟩⟩
  rw [← hL]
  exact ht i j hij

theorem mul_lt_mul_bound_right {x y X Y : Γ} (hx : x < X) (hy : y ≤ Y) (hY : 0 < Y) :
    x * y < X * Y :=
  lt_of_le_of_lt (mul_le_mul_of_nonneg_left hy zero_le) (mul_lt_mul_of_pos_right hx hY)

theorem val_eq_of_val_mul_sub_mul_lt {F : Type} [Field F] (w : Valuation F Γ) {x y x' y' z : F}
    {N E : Γ} (hN : N ≠ 0) (h : x * y - x' * y' = z) (hx : w x = N) (hx' : w x' = N)
    (hz : w z < N * E) (hy' : w y' = E) : w y = E := by
  have e1 : x * y = x' * y' + z := by linear_combination h
  have h3 : w (x * y) = N * E := by
    rw [e1, Valuation.map_add_eq_of_lt_left _ (by rw [map_mul, hx', hy']; exact hz), map_mul,
      hx', hy']
  rw [map_mul, hx] at h3
  exact mul_left_cancel₀ hN h3

theorem val_two_div_le {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {x y : F}
    {B : Γ} (h : w (x - y) < B) (hy : w y ≤ B) : w (x + y) < B := by
  have e : x + y = (x - y) + 2 * y := by ring
  rw [e]
  apply Valuation.map_add_lt _ h
  rw [map_mul]
  calc w 2 * w y ≤ w 2 * B := mul_le_mul_of_nonneg_left hy zero_le
    _ < 1 * B := mul_lt_mul_of_pos_right h2 (lt_of_le_of_lt zero_le h)
    _ = B := one_mul B

theorem val_N_inv_le {F : Type} [Field F] (w : Valuation F Γ) (N bracketScale : Γ)
    (hN : 0 < N) (hep : 0 < bracketScale) (h2 : w 2 < 1)
    (c0 c1 c2 thirdCoeff hEpsMul3 comboSwap hComboTwoThree firstTerm3 secondTerm7 pivotTerm m0 m1 valueTwo hMulPair2 : F)
    (hc0 : w c0 < N) (hc1 : w c1 = N) (hSelectEq2 : w c2 = N) (hc3 : w thirdCoeff = N)
    (hCombo12 : w hEpsMul3 ≤ bracketScale * N ^ 2) (hSecondLe10 : w comboSwap ≤ bracketScale * N ^ 2) (hBaseBound32 : w hComboTwoThree ≤ bracketScale * N ^ 2)
    (hPowBound46 : w firstTerm3 ≤ bracketScale * N ^ 2) (hSqVal : w secondTerm7 ≤ bracketScale * N ^ 2) (hTermLe21 : w pivotTerm ≤ bracketScale * N ^ 2)
    (hNotAllLt : w hEpsMul3 < bracketScale * N ^ 2 → w comboSwap < bracketScale * N ^ 2 → w hComboTwoThree < bracketScale * N ^ 2 →
      w firstTerm3 < bracketScale * N ^ 2 → w secondTerm7 < bracketScale * N ^ 2 → w pivotTerm < bracketScale * N ^ 2 → False)
    (hComparison19 : c1 * secondTerm7 - c2 * firstTerm3 = c0 * hEpsMul3) (hThirteenBound : c1 * pivotTerm - thirdCoeff * firstTerm3 = c0 * comboSwap)
    (hLinRel2 : c2 * pivotTerm - thirdCoeff * secondTerm7 = c0 * hComboTwoThree)
    (hm0 : w m0 ≤ bracketScale * N ^ 3) (hm1 : w m1 < bracketScale * N ^ 3) (hScaledEq7 : w valueTwo < bracketScale * N ^ 3)
    (hRatioEq18 : w (hMulPair2 ^ 2 + c1 * c2 * firstTerm3 * secondTerm7) < bracketScale ^ 2 * N ^ 6)
    (hFourthOfThree : w (c0 * m0) < bracketScale * N ^ 4 → w (c1 * m1) < bracketScale * N ^ 4 → w (c2 * valueTwo) < bracketScale * N ^ 4 →
      w (thirdCoeff * hMulPair2) < bracketScale * N ^ 4)
    (hComboLe4 : w (c2 ^ 7 * hEpsMul3 + thirdCoeff ^ 7 * comboSwap) < N ^ 7 * (bracketScale * N ^ 2))
    (hL2 : w (c1 ^ 7 * hEpsMul3 + thirdCoeff ^ 7 * hComboTwoThree) < N ^ 7 * (bracketScale * N ^ 2))
    (hU : w (c1 ^ 8 + c2 ^ 8 + thirdCoeff ^ 8) < N ^ 8) :
    ∃ e : F, w e * N ^ 8 = bracketScale ∧
      w (hEpsMul3 / (c1 * c2) - e * (c1 ^ 8 + c2 ^ 8)) < bracketScale ∧
      w (comboSwap / (c1 * thirdCoeff) - e * (c1 ^ 8 + thirdCoeff ^ 8)) < bracketScale ∧
      w (hComboTwoThree / (c2 * thirdCoeff) - e * (c2 ^ 8 + thirdCoeff ^ 8)) < bracketScale := by
  have hMaxNeZero3 : N ≠ 0 := ne_of_gt hN
  have hMaxAttained : w hEpsMul3 = bracketScale * N ^ 2 ∨ w comboSwap = bracketScale * N ^ 2 ∨ w hComboTwoThree = bracketScale * N ^ 2 ∨
      w firstTerm3 = bracketScale * N ^ 2 ∨ w secondTerm7 = bracketScale * N ^ 2 ∨ w pivotTerm = bracketScale * N ^ 2 := by
    by_contra hn
    simp only [not_or] at hn
    exact hNotAllLt (lt_of_le_of_ne hCombo12 hn.1) (lt_of_le_of_ne hSecondLe10 hn.2.1)
      (lt_of_le_of_ne hBaseBound32 hn.2.2.1) (lt_of_le_of_ne hPowBound46 hn.2.2.2.1)
      (lt_of_le_of_ne hSqVal hn.2.2.2.2.1) (lt_of_le_of_ne hTermLe21 hn.2.2.2.2.2)
  have hDeltaQuotLt : 0 < bracketScale * N ^ 2 := mul_pos hep (pow_pos hN 2)
  have hMulLt : ∀ P : F, w P ≤ bracketScale * N ^ 2 → w (c0 * P) < N * (bracketScale * N ^ 2) := fun P hP => by
    rw [map_mul]; exact mul_lt_mul_bound_right hc0 hP hDeltaQuotLt
  have hSqSq2 : N * (bracketScale * N ^ 3) = bracketScale * N ^ 4 := by
    simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hNotBothEq : w firstTerm3 = bracketScale * N ^ 2 → w secondTerm7 = bracketScale * N ^ 2 → False := by
    intro e1 e2
    have hT : w (c1 * c2 * firstTerm3 * secondTerm7) = bracketScale ^ 2 * N ^ 6 := by
      rw [map_mul, map_mul, map_mul, hc1, hSelectEq2, e1, e2]
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    have hN3Le : bracketScale * N ^ 3 ≤ w hMulPair2 := by
      by_contra hlt
      replace hlt := not_le.mp hlt
      have hsq : w (hMulPair2 ^ 2) < bracketScale ^ 2 * N ^ 6 := by
        rw [map_pow]
        calc w hMulPair2 ^ 2 < (bracketScale * N ^ 3) ^ 2 := pow_lt_pow_left₀ hlt zero_le two_ne_zero
          _ = bracketScale ^ 2 * N ^ 6 := by rw [mul_pow, ← pow_mul]
      have e : c1 * c2 * firstTerm3 * secondTerm7 = (hMulPair2 ^ 2 + c1 * c2 * firstTerm3 * secondTerm7) - hMulPair2 ^ 2 := by ring
      have hh := Valuation.map_sub_lt w hRatioEq18 hsq
      rw [← e, hT] at hh
      exact lt_irrefl _ hh
    have h0 : w (c0 * m0) < bracketScale * N ^ 4 := by
      rw [map_mul, ← hSqSq2]
      exact mul_lt_mul_bound_right hc0 hm0 (mul_pos hep (pow_pos hN 3))
    have h1 : w (c1 * m1) < bracketScale * N ^ 4 := by
      rw [map_mul, hc1, ← hSqSq2]; exact mul_lt_mul_of_pos_left hm1 hN
    have h2' : w (c2 * valueTwo) < bracketScale * N ^ 4 := by
      rw [map_mul, hSelectEq2, ← hSqSq2]; exact mul_lt_mul_of_pos_left hScaledEq7 hN
    have h3 := hFourthOfThree h0 h1 h2'
    rw [map_mul, hc3, ← hSqSq2] at h3
    exact absurd h3 (not_lt.mpr (mul_le_mul_of_nonneg_left hN3Le zero_le))
  have hImplies3 : w firstTerm3 = bracketScale * N ^ 2 → w secondTerm7 = bracketScale * N ^ 2 :=
    val_eq_of_val_mul_sub_mul_lt w hMaxNeZero3 hComparison19 hc1 hSelectEq2 (hMulLt _ hCombo12)
  have hBoundFrom03 : w secondTerm7 = bracketScale * N ^ 2 → w firstTerm3 = bracketScale * N ^ 2 :=
    val_eq_of_val_mul_sub_mul_lt w hMaxNeZero3 (by linear_combination -hComparison19 : c2 * firstTerm3 - c1 * secondTerm7 = -(c0 * hEpsMul3))
      hSelectEq2 hc1 (by rw [Valuation.map_neg]; exact hMulLt _ hCombo12)
  have hBoundFrom02 : w pivotTerm = bracketScale * N ^ 2 → w firstTerm3 = bracketScale * N ^ 2 :=
    val_eq_of_val_mul_sub_mul_lt w hMaxNeZero3 (by linear_combination -hThirteenBound : thirdCoeff * firstTerm3 - c1 * pivotTerm = -(c0 * comboSwap))
      hc3 hc1 (by rw [Valuation.map_neg]; exact hMulLt _ hSecondLe10)
  have hBoundFrom01 : w pivotTerm = bracketScale * N ^ 2 → w secondTerm7 = bracketScale * N ^ 2 :=
    val_eq_of_val_mul_sub_mul_lt w hMaxNeZero3 (by linear_combination -hLinRel2 : thirdCoeff * secondTerm7 - c2 * pivotTerm = -(c0 * hComboTwoThree))
      hc3 hSelectEq2 (by rw [Valuation.map_neg]; exact hMulLt _ hBaseBound32)
  have hSeventhPos : N ^ 7 ≠ 0 := pow_ne_zero 7 hMaxNeZero3
  have hFirstMax : w hEpsMul3 = bracketScale * N ^ 2 := by
    rcases hMaxAttained with h | h | h | h | h | h
    · exact h
    · exact val_eq_of_val_mul_sub_mul_lt w hSeventhPos (x' := thirdCoeff ^ 7) (y' := -comboSwap)
        (by ring : c2 ^ 7 * hEpsMul3 - thirdCoeff ^ 7 * -comboSwap = c2 ^ 7 * hEpsMul3 + thirdCoeff ^ 7 * comboSwap)
        (by rw [map_pow, hSelectEq2]) (by rw [map_pow, hc3]) hComboLe4 (by rw [Valuation.map_neg, h])
    · exact val_eq_of_val_mul_sub_mul_lt w hSeventhPos (x' := thirdCoeff ^ 7) (y' := -hComboTwoThree)
        (by ring : c1 ^ 7 * hEpsMul3 - thirdCoeff ^ 7 * -hComboTwoThree = c1 ^ 7 * hEpsMul3 + thirdCoeff ^ 7 * hComboTwoThree)
        (by rw [map_pow, hc1]) (by rw [map_pow, hc3]) hL2 (by rw [Valuation.map_neg, h])
    · exact (hNotBothEq h (hImplies3 h)).elim
    · exact (hNotBothEq (hBoundFrom03 h) h).elim
    · exact (hNotBothEq (hBoundFrom02 h) (hBoundFrom01 h)).elim
  have hCOneNe : c1 ≠ 0 := fun h => hMaxNeZero3 (by rw [← hc1, h, map_zero])
  have hCTwoNe : c2 ≠ 0 := fun h => hMaxNeZero3 (by rw [← hSelectEq2, h, map_zero])
  have hcThreeNeZero : thirdCoeff ≠ 0 := fun h => hMaxNeZero3 (by rw [← hc3, h, map_zero])
  obtain ⟨e, he⟩ : ∃ e, e = hEpsMul3 / (c1 * c2 * thirdCoeff ^ 8) := ⟨_, rfl⟩
  have hP : hEpsMul3 = e * (c1 * c2 * thirdCoeff ^ 8) := by rw [he]; field_simp
  have hwe : w e * N ^ 8 = bracketScale := by
    have hw : w e * (N ^ 8 * N ^ 2) = bracketScale * N ^ 2 := by
      rw [he, map_div₀, map_mul, map_mul, map_pow, hc1, hSelectEq2, hc3, hFirstMax]
      rw [show N ^ 8 * N ^ 2 = N * N * N ^ 8 by simp only [pow_succ, pow_zero, one_mul]; ac_rfl]
      exact div_mul_cancel₀ _ (mul_ne_zero (mul_ne_zero hMaxNeZero3 hMaxNeZero3) (pow_ne_zero 8 hMaxNeZero3))
    rw [← mul_assoc] at hw
    exact mul_right_cancel₀ (pow_ne_zero 2 hMaxNeZero3) hw
  have hValEPos : 0 < w e := by
    by_contra h
    have h0 : w e = 0 := le_antisymm (not_lt.mp h) zero_le
    rw [h0, zero_mul] at hwe
    exact hep.ne hwe
  have heU : w (e * (c1 ^ 8 + c2 ^ 8 + thirdCoeff ^ 8)) < bracketScale := by
    rw [map_mul, ← hwe]; exact mul_lt_mul_of_pos_left hU hValEPos
  have hTermLt2 : w (2 * (e * thirdCoeff ^ 8)) < bracketScale := by
    rw [map_mul, map_mul, map_pow, hc3, hwe]; exact mul_lt_of_lt_one_left hep h2
  have hR : ∀ (R c : F), w c = N → w R < N ^ 7 * (bracketScale * N ^ 2) → w (R / (c * thirdCoeff ^ 8)) < bracketScale := by
    intro R c hc hR'
    rw [map_div₀, map_mul, map_pow, hc, hc3, div_lt_iff₀ (mul_pos hN (pow_pos hN 8))]
    calc w R < N ^ 7 * (bracketScale * N ^ 2) := hR'
      _ = bracketScale * (N * N ^ 8) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  refine ⟨e, hwe, ?_, ?_, ?_⟩
  · rw [show hEpsMul3 / (c1 * c2) - e * (c1 ^ 8 + c2 ^ 8) =
        -(e * (c1 ^ 8 + c2 ^ 8 + thirdCoeff ^ 8)) + 2 * (e * thirdCoeff ^ 8) by rw [hP]; field_simp; ring]
    exact Valuation.map_add_lt _ (by rwa [Valuation.map_neg]) hTermLt2
  · rw [show comboSwap / (c1 * thirdCoeff) - e * (c1 ^ 8 + thirdCoeff ^ 8) =
        -(e * (c1 ^ 8 + c2 ^ 8 + thirdCoeff ^ 8)) + (c2 ^ 7 * hEpsMul3 + thirdCoeff ^ 7 * comboSwap) / (c1 * thirdCoeff ^ 8) by
        rw [hP]; field_simp; ring]
    exact Valuation.map_add_lt _ (by rwa [Valuation.map_neg]) (hR _ _ hc1 hComboLe4)
  · rw [show hComboTwoThree / (c2 * thirdCoeff) - e * (c2 ^ 8 + thirdCoeff ^ 8) =
        -(e * (c1 ^ 8 + c2 ^ 8 + thirdCoeff ^ 8)) + (c1 ^ 7 * hEpsMul3 + thirdCoeff ^ 7 * hComboTwoThree) / (c2 * thirdCoeff ^ 8) by
        rw [hP]; field_simp; ring]
    exact Valuation.map_add_lt _ (by rwa [Valuation.map_neg]) (hR _ _ hSelectEq2 hL2)

theorem derivative_bracket_swap2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a : Fin 4 → F) (i j : Fin 4) : derivativeBracket D a j i = -derivativeBracket D a i j := by
  unfold derivativeBracket; ring

theorem derivative_bracket_three_term {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a : Fin 4 → F) (s j k : Fin 4) :
    a j * derivativeBracket D a s k - a k * derivativeBracket D a s j = a s * derivativeBracket D a j k := by
  unfold derivativeBracket; ring

theorem ext_norm_eq_one {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) :
    a 0 * scaledDeletedRowMinor D δ a 0 - a 1 * scaledDeletedRowMinor D δ a 1 + a 2 * scaledDeletedRowMinor D δ a 2 - a 3 * scaledDeletedRowMinor D δ a 3 = 0 := by
  simp [scaledDeletedRowMinor, deletedRowDerivativeMinor, Matrix.det_fin_three, Fin.succAbove]
  ring

theorem ext_norm_mul_eq {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]
    (D : Derivation K F F) (a : Fin 4 → F) (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (r : Fin 4) :
    a 0 ^ 7 * derivativeBracket D a r 0 - a 1 ^ 7 * derivativeBracket D a r 1 - a 2 ^ 7 * derivativeBracket D a r 2 +
      a 3 ^ 7 * derivativeBracket D a r 3 = 0 := by
  have h := congrArg D heq
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h
  have hMulLe33 : a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) - a 1 ^ 7 * D (a 1) -
      a 2 ^ 7 * D (a 2) = 0 := by
    have hEightSmall : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ hEightSmall
    linear_combination h
  unfold derivativeBracket
  linear_combination a r * hMulLe33 - D (a r) * heq

theorem ext_norm_pow_eq {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (k : Fin 4) :
    scaledDeletedRowMinor D δ (kleinFourPermute k a) 0 ^ 2 = scaledDeletedRowMinor D δ a k ^ 2 := by
  fin_cases k <;> simp [scaledDeletedRowMinor, deletedRowDerivativeMinor, kleinFourPermute, swapPairs3, Matrix.det_fin_three, Fin.succAbove] <;> ring

theorem exists_fin4_complement {F : Type} (a : Fin 4 → F) (k i : Fin 4) :
    ∃ j, kleinFourPermute k a i = a j := by
  fin_cases k <;> fin_cases i <;> simp [kleinFourPermute, swapPairs3]

theorem exists_fin4_other {F : Type} (a : Fin 4 → F) (k i : Fin 4) :
    ∃ j, kleinFourPermute k a j = a i := by
  fin_cases k <;> fin_cases i <;>
    first
    | (refine ⟨0, ?_⟩; simp [kleinFourPermute, swapPairs3]; done)
    | (refine ⟨1, ?_⟩; simp [kleinFourPermute, swapPairs3]; done)
    | (refine ⟨2, ?_⟩; simp [kleinFourPermute, swapPairs3]; done)
    | (refine ⟨3, ?_⟩; simp [kleinFourPermute, swapPairs3]; done)

theorem max_coord_valuation_klein_four_permute {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (k : Fin 4) : maxCoordValuation w (kleinFourPermute k a) = maxCoordValuation w a := by
  unfold maxCoordValuation
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    obtain ⟨j, hj⟩ := exists_fin4_complement a k i
    rw [hj]
    exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ j)
  · apply Finset.sup_le
    intro i _
    obtain ⟨j, hj⟩ := exists_fin4_other a k i
    rw [← hj]
    exact Finset.le_sup (f := fun i => w (kleinFourPermute k a i)) (Finset.mem_univ j)

theorem val_y_le_max {F : Type} [Field F] (w : Valuation F Γ) (y : Fin 4 → F) (B : Γ)
    (h : y 0 - y 1 + y 2 - y 3 = 0) (k : Fin 4) (hB : ∀ j, j ≠ k → w (y j) < B) :
    w (y k) < B := by
  have h0 := hB 0
  have h1 := hB 1
  have h2 := hB 2
  have h3 := hB 3
  fin_cases k
  · show w (y 0) < B
    rw [show y 0 = y 1 - y 2 + y 3 by linear_combination h]
    exact Valuation.map_add_lt _ (Valuation.map_sub_lt _ (h1 (by decide)) (h2 (by decide)))
      (h3 (by decide))
  · show w (y 1) < B
    rw [show y 1 = y 0 + y 2 - y 3 by linear_combination -h]
    exact Valuation.map_sub_lt _ (Valuation.map_add_lt _ (h0 (by decide)) (h2 (by decide)))
      (h3 (by decide))
  · show w (y 2) < B
    rw [show y 2 = y 1 - y 0 + y 3 by linear_combination h]
    exact Valuation.map_add_lt _ (Valuation.map_sub_lt _ (h1 (by decide)) (h0 (by decide)))
      (h3 (by decide))
  · show w (y 3) < B
    rw [show y 3 = y 0 - y 1 + y 2 by linear_combination -h]
    exact Valuation.map_add_lt _ (Valuation.map_sub_lt _ (h0 (by decide)) (h1 (by decide)))
      (h2 (by decide))

theorem ext_max_val_le {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (k : Fin 4)
    (h2 : w 2 < 1) (hN : 0 < maxCoordValuation w a) (hep : 0 < normalizedBracketSup D w a) (hk : w (a k) = maxCoordValuation w a)
    (h : chartBound5 D w δ (kleinFourPermute k a) ≤ w 2 * normalizedBracketSup D w a ^ 2) :
    w (scaledDeletedRowMinor D δ (kleinFourPermute k a) 0 ^ 2 + kleinFourPermute k a 1 * kleinFourPermute k a 2 * derivativeBracket D (kleinFourPermute k a) 1 3 *
      derivativeBracket D (kleinFourPermute k a) 2 3) < normalizedBracketSup D w a ^ 2 * maxCoordValuation w a ^ 6 := by
  have hBaseLe14 : kleinFourPermute k a 0 = a k := by fin_cases k <;> simp [kleinFourPermute, swapPairs3]
  have hMaxNeZero3 : maxCoordValuation w a ≠ 0 := hN.ne'
  unfold chartBound5 at h
  rw [max_coord_valuation_klein_four_permute, if_pos (by rw [hBaseLe14, hk])] at h
  unfold firstChartExpression at h
  rw [map_div₀, map_pow, hBaseLe14, hk] at h
  have hPowSplit19 : maxCoordValuation w a * maxCoordValuation w a ^ 6 = maxCoordValuation w a ^ 7 := by
    simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  calc _ = w (scaledDeletedRowMinor D δ (kleinFourPermute k a) 0 ^ 2 + kleinFourPermute k a 1 * kleinFourPermute k a 2 * derivativeBracket D (kleinFourPermute k a) 1 3 *
          derivativeBracket D (kleinFourPermute k a) 2 3) / maxCoordValuation w a ^ 7 * maxCoordValuation w a ^ 7 :=
        (div_mul_cancel₀ _ (pow_ne_zero 7 hMaxNeZero3)).symm
    _ = maxCoordValuation w a * (w (scaledDeletedRowMinor D δ (kleinFourPermute k a) 0 ^ 2 + kleinFourPermute k a 1 * kleinFourPermute k a 2 *
          derivativeBracket D (kleinFourPermute k a) 1 3 * derivativeBracket D (kleinFourPermute k a) 2 3) / maxCoordValuation w a ^ 7) * maxCoordValuation w a ^ 6 := by
        rw [← hPowSplit19]; ac_rfl
    _ ≤ w 2 * normalizedBracketSup D w a ^ 2 * maxCoordValuation w a ^ 6 := mul_le_mul_of_nonneg_right h zero_le
    _ < normalizedBracketSup D w a ^ 2 * maxCoordValuation w a ^ 6 := by
      rw [mul_assoc]; exact mul_lt_of_lt_one_left (mul_pos (pow_pos hep 2) (pow_pos hN 6)) h2

theorem ext_max_val_lt {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (k : Fin 4)
    (N bracketScale : Γ) (hN : 0 < N) (hep : 0 < bracketScale) (hle : ∀ i, w (a i) ≤ N)
    (hComboBound : ∀ i j, w (derivativeBracket D a i j) ≤ bracketScale * N ^ 2)
    (hCVarLe2 : w (scaledDeletedRowMinor D δ (kleinFourPermute k a) 0 ^ 2 + kleinFourPermute k a 1 * kleinFourPermute k a 2 * derivativeBracket D (kleinFourPermute k a) 1 3 *
      derivativeBracket D (kleinFourPermute k a) 2 3) < bracketScale ^ 2 * N ^ 6)
    (hDivPowLe : w (kleinFourPermute k a 1) < N ∨ w (kleinFourPermute k a 2) < N) : w (scaledDeletedRowMinor D δ a k) < bracketScale * N ^ 3 := by
  have hb : ∀ i, w (kleinFourPermute k a i) ≤ N := fun i => by
    obtain ⟨j, hj⟩ := exists_fin4_complement a k i
    rw [hj]; exact hle j
  have hp : ∀ i j, w (derivativeBracket D (kleinFourPermute k a) i j) ≤ bracketScale * N ^ 2 := fun i j => by
    obtain ⟨i', hi⟩ := exists_fin4_complement a k i
    obtain ⟨j', hj⟩ := exists_fin4_complement a k j
    unfold derivativeBracket; rw [hi, hj]; exact hComboBound i' j'
  have hE : 0 < bracketScale * N ^ 2 := mul_pos hep (pow_pos hN 2)
  have h12 : w (kleinFourPermute k a 1 * kleinFourPermute k a 2) < N * N := by
    rw [map_mul]
    rcases hDivPowLe with h | h
    · exact mul_lt_mul_bound_right h (hb 2) hN
    · rw [mul_comm (w _)]; exact mul_lt_mul_bound_right h (hb 1) hN
  have hT : w (kleinFourPermute k a 1 * kleinFourPermute k a 2 * derivativeBracket D (kleinFourPermute k a) 1 3 * derivativeBracket D (kleinFourPermute k a) 2 3) <
      bracketScale ^ 2 * N ^ 6 := by
    rw [map_mul, map_mul]
    calc _ < N * N * (bracketScale * N ^ 2) * (bracketScale * N ^ 2) :=
          mul_lt_mul_bound_right (mul_lt_mul_bound_right h12 (hp 1 3) hE) (hp 2 3) hE
      _ = bracketScale ^ 2 * N ^ 6 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hsq : w (scaledDeletedRowMinor D δ a k ^ 2) < bracketScale ^ 2 * N ^ 6 := by
    rw [← ext_norm_pow_eq D δ a k,
      show scaledDeletedRowMinor D δ (kleinFourPermute k a) 0 ^ 2 = (scaledDeletedRowMinor D δ (kleinFourPermute k a) 0 ^ 2 + kleinFourPermute k a 1 * kleinFourPermute k a 2 *
        derivativeBracket D (kleinFourPermute k a) 1 3 * derivativeBracket D (kleinFourPermute k a) 2 3) - kleinFourPermute k a 1 * kleinFourPermute k a 2 *
        derivativeBracket D (kleinFourPermute k a) 1 3 * derivativeBracket D (kleinFourPermute k a) 2 3 by ring]
    exact Valuation.map_sub_lt _ hCVarLe2 hT
  by_contra hc
  have h' := pow_le_pow_left₀ zero_le (not_lt.mp hc) 2
  rw [map_pow] at hsq
  rw [mul_pow, ← pow_mul] at h'
  exact absurd hsq (not_lt.mpr h')

theorem val_seventh_power_bracket_sum_sub_lt {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (N bracketScale : Γ) (hN : 0 < N)
    (hep : 0 < bracketScale) (h2 : w 2 < 1) (hle : ∀ i, w (a i) ≤ N)
    (hComboBound : ∀ i j, w (derivativeBracket D a i j) ≤ bracketScale * N ^ 2) (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (r s : Fin 4) (hs : w (a s) < N) (X : F)
    (hX : X = a 0 ^ 7 * derivativeBracket D a r 0 + a 1 ^ 7 * derivativeBracket D a r 1 + a 2 ^ 7 * derivativeBracket D a r 2 +
      a 3 ^ 7 * derivativeBracket D a r 3 - a s ^ 7 * derivativeBracket D a r s) : w X < N ^ 7 * (bracketScale * N ^ 2) := by
  have hE : 0 < N ^ 7 * (bracketScale * N ^ 2) := mul_pos (pow_pos hN 7) (mul_pos hep (pow_pos hN 2))
  have hComboTermBound : ∀ l, w (a l ^ 7 * derivativeBracket D a r l) ≤ N ^ 7 * (bracketScale * N ^ 2) := fun l => by
    rw [map_mul, map_pow]
    exact mul_le_mul' (pow_le_pow_left₀ zero_le (hle l) 7) (hComboBound r l)
  have hsum : w (a 0 ^ 7 * derivativeBracket D a r 0 + a 1 ^ 7 * derivativeBracket D a r 1 + a 2 ^ 7 * derivativeBracket D a r 2 +
      a 3 ^ 7 * derivativeBracket D a r 3) < N ^ 7 * (bracketScale * N ^ 2) := by
    rw [show a 0 ^ 7 * derivativeBracket D a r 0 + a 1 ^ 7 * derivativeBracket D a r 1 + a 2 ^ 7 * derivativeBracket D a r 2 +
        a 3 ^ 7 * derivativeBracket D a r 3 = 2 * (a 1 ^ 7 * derivativeBracket D a r 1 + a 2 ^ 7 * derivativeBracket D a r 2) by
        linear_combination ext_norm_mul_eq D a heq r, map_mul]
    calc w 2 * w (a 1 ^ 7 * derivativeBracket D a r 1 + a 2 ^ 7 * derivativeBracket D a r 2) ≤
          w 2 * (N ^ 7 * (bracketScale * N ^ 2)) :=
          mul_le_mul_of_nonneg_left (Valuation.map_add_le _ (hComboTermBound 1) (hComboTermBound 2)) zero_le
      _ < N ^ 7 * (bracketScale * N ^ 2) := mul_lt_of_lt_one_left hE h2
  have hDivBound7 : w (a s ^ 7 * derivativeBracket D a r s) < N ^ 7 * (bracketScale * N ^ 2) := by
    rw [map_mul, map_pow]
    exact mul_lt_mul_bound_right (pow_lt_pow_left₀ hs zero_le (by norm_num)) (hComboBound r s)
      (mul_pos hep (pow_pos hN 2))
  rw [hX]
  exact Valuation.map_sub_lt _ hsum hDivBound7

theorem val_a_le_max {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) (N : Γ)
    (hN : 0 < N) (h2 : w 2 < 1) (hle : ∀ i, w (a i) ≤ N)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (s : Fin 4) (hs : w (a s) < N) (X : F)
    (hX : X = a 0 ^ 8 + a 1 ^ 8 + a 2 ^ 8 + a 3 ^ 8 - a s ^ 8) : w X < N ^ 8 := by
  have hMulLe33 : ∀ l, w (a l ^ 8) ≤ N ^ 8 := fun l => by
    rw [map_pow]; exact pow_le_pow_left₀ zero_le (hle l) 8
  have hsum : w (a 0 ^ 8 + a 1 ^ 8 + a 2 ^ 8 + a 3 ^ 8) < N ^ 8 := by
    rw [show a 0 ^ 8 + a 1 ^ 8 + a 2 ^ 8 + a 3 ^ 8 = 2 * (a 1 ^ 8 + a 2 ^ 8) by
      linear_combination heq, map_mul]
    calc w 2 * w (a 1 ^ 8 + a 2 ^ 8) ≤ w 2 * N ^ 8 :=
          mul_le_mul_of_nonneg_left (Valuation.map_add_le _ (hMulLe33 1) (hMulLe33 2)) zero_le
      _ < N ^ 8 := mul_lt_of_lt_one_left (pow_pos hN 8) h2
  rw [hX]
  exact Valuation.map_sub_lt _ hsum
    (by rw [map_pow]; exact pow_lt_pow_left₀ hs zero_le (by norm_num))

theorem ext_min_val_le {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (N bracketScale : Γ) (hep : 0 < bracketScale)
    (h2 : w 2 < 1) (e : F) (hwe : w e * N ^ 8 = bracketScale) (i j k : Fin 4) (hk : w (a k) = N)
    (hU : w (a i ^ 8 + a j ^ 8 + a k ^ 8) < N ^ 8)
    (hT : w (derivativeBracket D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < bracketScale) :
    (w (a i ^ 8 + a j ^ 8) = N ^ 8 ∧
      w (derivativeBracket D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < bracketScale) ∧
    (w (a j ^ 8 + a i ^ 8) = N ^ 8 ∧
      w (derivativeBracket D a j i / (a j * a i) - e * (a j ^ 8 + a i ^ 8)) < bracketScale) := by
  have hAk8Eq : w (a k ^ 8) = N ^ 8 := by rw [map_pow, hk]
  have hij : w (a i ^ 8 + a j ^ 8) = N ^ 8 := by
    rw [show a i ^ 8 + a j ^ 8 = (a i ^ 8 + a j ^ 8 + a k ^ 8) - a k ^ 8 by ring,
      Valuation.map_sub_eq_of_lt_right _ (by rw [hAk8Eq]; exact hU), hAk8Eq]
  have hTermLt2 : w (2 * (e * (a i ^ 8 + a j ^ 8))) < bracketScale := by
    rw [map_mul, map_mul, hij, hwe]; exact mul_lt_of_lt_one_left hep h2
  refine ⟨⟨hij, hT⟩, ⟨by rw [add_comm]; exact hij, ?_⟩⟩
  rw [show derivativeBracket D a j i / (a j * a i) - e * (a j ^ 8 + a i ^ 8) =
      -(derivativeBracket D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) + -(2 * (e * (a i ^ 8 + a j ^ 8))) by
      rw [derivative_bracket_swap2]; ring]
  exact Valuation.map_add_lt _ (by rwa [Valuation.map_neg]) (by rwa [Valuation.map_neg])

theorem step_max_bound (translationBound2 : DyadicOcticApproximationBounds) (choiceAxiom : Choice) (nondegeneracy4 : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X)
    (ho : IsSelectionBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) (hB : X ^ 2 = normalizedBracketSup D S.projectedUnitValuation a ^ 4)
    (hO : ¬ ∀ i j, S.projectedUnitValuation (a i - a j) < maxCoordValuation S.projectedUnitValuation a)
    (hPairMax : ∀ i j, i ≠ j → max (S.projectedUnitValuation (a i)) (S.projectedUnitValuation (a j)) = maxCoordValuation S.projectedUnitValuation a)
    (hX : X = normalizedBracketSup D S.projectedUnitValuation a ^ 2) (hjm : normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a ≤ normalizedBracketSup D S.projectedUnitValuation a)
    (hCVarLe2 : ∀ k, chartBound5 D S.projectedUnitValuation S.δ0 (kleinFourPermute k a) ≤ S.projectedUnitValuation 2 * normalizedBracketSup D S.projectedUnitValuation a ^ 2)
    (hk : ∃ k, S.projectedUnitValuation (a k) < maxCoordValuation S.projectedUnitValuation a)
    (h1 : S.projectedUnitValuation (a 0 ^ 4 - a 1 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4 ∧ S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4 ∧
      S.projectedUnitValuation (a 1 ^ 4 - a 2 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4) :
    ∃ e : F, S.projectedUnitValuation e * maxCoordValuation S.projectedUnitValuation a ^ 8 = normalizedBracketSup D S.projectedUnitValuation a ∧ ∀ i j, i ≠ j → S.projectedUnitValuation (a i) = maxCoordValuation S.projectedUnitValuation a →
      S.projectedUnitValuation (a j) = maxCoordValuation S.projectedUnitValuation a → S.projectedUnitValuation (a i ^ 8 + a j ^ 8) = maxCoordValuation S.projectedUnitValuation a ^ 8 ∧
        S.projectedUnitValuation (derivativeBracket D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < normalizedBracketSup D S.projectedUnitValuation a := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h2 : S.projectedUnitValuation 2 < 1 := by simpa using S.small
  have hpos : ∀ x : F, x ≠ 0 → 0 < S.projectedUnitValuation x := fun x hx =>
    zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hx)
  have hle : ∀ i, S.projectedUnitValuation (a i) ≤ maxCoordValuation S.projectedUnitValuation a := fun i =>
    Finset.le_sup (f := fun i => S.projectedUnitValuation (a i)) (Finset.mem_univ i)
  have hN : 0 < maxCoordValuation S.projectedUnitValuation a := lt_of_lt_of_le (hpos _ (hs.ne 0)) (hle 0)
  obtain ⟨s, hDivPowLe⟩ := hk
  have htop : ∀ i, i ≠ s → S.projectedUnitValuation (a i) = maxCoordValuation S.projectedUnitValuation a := fun i hi => by
    have h := hPairMax i s hi
    rcases le_total (S.projectedUnitValuation (a i)) (S.projectedUnitValuation (a s)) with h' | h'
    · rw [max_eq_right h'] at h
      exact absurd h (ne_of_lt hDivPowLe)
    · rwa [max_eq_left h'] at h
  have hSupEq11 : normalizedBracketSup D S.projectedUnitValuation a * maxCoordValuation S.projectedUnitValuation a ^ 2 =
      Finset.univ.sup fun q : Fin 4 × Fin 4 => S.projectedUnitValuation (derivativeBracket D a q.1 q.2) := by
    unfold normalizedBracketSup
    exact div_mul_cancel₀ _ (pow_ne_zero 2 hN.ne')
  have hComboBound : ∀ i j, S.projectedUnitValuation (derivativeBracket D a i j) ≤ normalizedBracketSup D S.projectedUnitValuation a * maxCoordValuation S.projectedUnitValuation a ^ 2 := fun i j => by
    rw [hSupEq11]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.projectedUnitValuation (derivativeBracket D a q.1 q.2))
      (Finset.mem_univ (i, j))
  have hDeltaQuotLt : 0 < normalizedBracketSup D S.projectedUnitValuation a * maxCoordValuation S.projectedUnitValuation a ^ 2 :=
    lt_of_lt_of_le (hpos _ (hs.exists_nondegenerate_index 0 1 (by decide))) (hComboBound 0 1)
  have hep : 0 < normalizedBracketSup D S.projectedUnitValuation a := zero_lt_iff.mpr fun h => by
    rw [h, zero_mul] at hDeltaQuotLt
    exact lt_irrefl _ hDeltaQuotLt
  have hNotAllLt : (∀ i j, S.projectedUnitValuation (derivativeBracket D a i j) < normalizedBracketSup D S.projectedUnitValuation a * maxCoordValuation S.projectedUnitValuation a ^ 2) → False := fun h => by
    obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun q : Fin 4 × Fin 4 => S.projectedUnitValuation (derivativeBracket D a q.1 q.2))
    have h' := h q.1 q.2
    rw [hSupEq11, hq] at h'
    exact lt_irrefl _ h'
  have hmi : ∀ k, S.projectedUnitValuation (scaledDeletedRowMinor D S.δ0 a k) ≤ normalizedBracketSup D S.projectedUnitValuation a * maxCoordValuation S.projectedUnitValuation a ^ 3 := fun k => by
    have h := le_trans (Finset.le_sup (f := normalizedCubicMinor D S.projectedUnitValuation S.δ0 a) (Finset.mem_univ k)) hjm
    unfold normalizedCubicMinor at h
    exact (div_le_iff₀ (pow_pos hN 3)).mp h
  have hPerIndexBound := fun k hk => ext_max_val_le D S.projectedUnitValuation S.δ0 a k h2 hN hep hk (hCVarLe2 k)
  fin_cases s
  · have hs0 : S.projectedUnitValuation (a 0) < maxCoordValuation S.projectedUnitValuation a := hDivPowLe
    obtain ⟨e, hwe, hLeftAux2, hTPowThirteen, hInvBound7⟩ := val_N_inv_le S.projectedUnitValuation (maxCoordValuation S.projectedUnitValuation a)
      (normalizedBracketSup D S.projectedUnitValuation a) hN hep h2 (a 0) (a 1) (a 2) (a 3) (derivativeBracket D a 1 2)
      (derivativeBracket D a 1 3) (derivativeBracket D a 2 3) (derivativeBracket D a 0 1) (derivativeBracket D a 0 2)
      (derivativeBracket D a 0 3) (scaledDeletedRowMinor D S.δ0 a 0) (scaledDeletedRowMinor D S.δ0 a 1) (scaledDeletedRowMinor D S.δ0 a 2)
      (scaledDeletedRowMinor D S.δ0 a 3) hs0 (htop 1 (by decide)) (htop 2 (by decide))
      (htop 3 (by decide)) (hComboBound _ _) (hComboBound _ _) (hComboBound _ _) (hComboBound _ _) (hComboBound _ _) (hComboBound _ _)
      (fun h12 h13 h23 hProdLe36 hProdLe38 hq3 => hNotAllLt fun i j => by
        fin_cases i <;> fin_cases j <;>
          first
          | assumption
          | (rw [derivative_bracket_swap2, Valuation.map_neg]; assumption)
          | (simp [derivativeBracket]; exact hDeltaQuotLt))
      (derivative_bracket_three_term D a 0 1 2)
      (derivative_bracket_three_term D a 0 1 3)
      (derivative_bracket_three_term D a 0 2 3) (hmi 0)
      (ext_max_val_lt D S.projectedUnitValuation S.δ0 a 1 _ _ hN hep hle hComboBound
        (hPerIndexBound 1 (htop 1 (by decide))) (by simp [kleinFourPermute, swapPairs3, hs0]))
      (ext_max_val_lt D S.projectedUnitValuation S.δ0 a 2 _ _ hN hep hle hComboBound
        (hPerIndexBound 2 (htop 2 (by decide))) (by simp [kleinFourPermute, swapPairs3, hs0]))
      (by
        have h := hPerIndexBound 3 (htop 3 (by decide))
        rw [ext_norm_pow_eq] at h
        convert h using 3
        simp [kleinFourPermute, swapPairs3, derivativeBracket]
        try ring)
      (fun h0 h1 h2' => val_y_le_max S.projectedUnitValuation (fun k => a k * scaledDeletedRowMinor D S.δ0 a k) _
        (ext_norm_eq_one D S.δ0 a) 3 (by
          intro j hj
          fin_cases j <;> first | exact absurd rfl hj | assumption))
      (val_seventh_power_bracket_sum_sub_lt D S.projectedUnitValuation a _ _ hN hep h2 hle hComboBound hs.eq 1 0 hs0 _
        (by unfold derivativeBracket; ring))
      (by
        have h := val_seventh_power_bracket_sum_sub_lt D S.projectedUnitValuation a _ _ hN hep h2 hle hComboBound hs.eq 2 0 hs0
          (a 3 ^ 7 * derivativeBracket D a 2 3 - a 1 ^ 7 * derivativeBracket D a 1 2) (by unfold derivativeBracket; ring)
        rw [add_comm]
        refine val_two_div_le S.projectedUnitValuation h2 h ?_
        rw [map_mul, map_pow, htop 1 (by decide)]
        exact mul_le_mul' le_rfl (hComboBound _ _))
      (val_a_le_max S.projectedUnitValuation a _ hN h2 hle hs.eq 0 hs0 _ (by ring))
    have hExtMinSwap := ext_min_val_le D S.projectedUnitValuation a _ _ hep h2 e hwe 1 2 3
      (htop 3 (by decide)) (val_a_le_max S.projectedUnitValuation a _ hN h2 hle hs.eq 0 hs0 _
        (by ring)) hLeftAux2
    have hExtMin := ext_min_val_le D S.projectedUnitValuation a _ _ hep h2 e hwe 1 3 2
      (htop 2 (by decide)) (val_a_le_max S.projectedUnitValuation a _ hN h2 hle hs.eq 0 hs0 _
        (by ring)) hTPowThirteen
    have hExtMinAux := ext_min_val_le D S.projectedUnitValuation a _ _ hep h2 e hwe 2 3 1
      (htop 1 (by decide)) (val_a_le_max S.projectedUnitValuation a _ hN h2 hle hs.eq 0 hs0 _
        (by ring)) hInvBound7
    refine ⟨e, hwe, ?_⟩
    intro i j hij hi hj
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | exact absurd hi (ne_of_lt hs0)
      | exact absurd hj (ne_of_lt hs0)
      | exact hExtMinSwap.1
      | exact hExtMinSwap.2
      | exact hExtMin.1
      | exact hExtMin.2
      | exact hExtMinAux.1
      | exact hExtMinAux.2
  · have hs0 : S.projectedUnitValuation (a 1) < maxCoordValuation S.projectedUnitValuation a := hDivPowLe
    obtain ⟨e, hwe, hLeftAux2, hTPowThirteen, hInvBound7⟩ := val_N_inv_le S.projectedUnitValuation (maxCoordValuation S.projectedUnitValuation a)
      (normalizedBracketSup D S.projectedUnitValuation a) hN hep h2 (a 1) (a 0) (a 3) (a 2) (derivativeBracket D a 0 3)
      (derivativeBracket D a 0 2) (derivativeBracket D a 3 2) (derivativeBracket D a 1 0) (derivativeBracket D a 1 3)
      (derivativeBracket D a 1 2) (scaledDeletedRowMinor D S.δ0 a 1) (scaledDeletedRowMinor D S.δ0 a 0) (scaledDeletedRowMinor D S.δ0 a 3)
      (scaledDeletedRowMinor D S.δ0 a 2) hs0 (htop 0 (by decide)) (htop 3 (by decide))
      (htop 2 (by decide)) (hComboBound _ _) (hComboBound _ _) (hComboBound _ _) (hComboBound _ _) (hComboBound _ _) (hComboBound _ _)
      (fun h12 h13 h23 hProdLe36 hProdLe38 hq3 => hNotAllLt fun i j => by
        fin_cases i <;> fin_cases j <;>
          first
          | assumption
          | (rw [derivative_bracket_swap2, Valuation.map_neg]; assumption)
          | (simp [derivativeBracket]; exact hDeltaQuotLt))
      (derivative_bracket_three_term D a 1 0 3)
      (derivative_bracket_three_term D a 1 0 2)
      (derivative_bracket_three_term D a 1 3 2) (hmi 1)
      (ext_max_val_lt D S.projectedUnitValuation S.δ0 a 0 _ _ hN hep hle hComboBound
        (hPerIndexBound 0 (htop 0 (by decide))) (by simp [kleinFourPermute, swapPairs3, hs0]))
      (ext_max_val_lt D S.projectedUnitValuation S.δ0 a 3 _ _ hN hep hle hComboBound
        (hPerIndexBound 3 (htop 3 (by decide))) (by simp [kleinFourPermute, swapPairs3, hs0]))
      (by
        have h := hPerIndexBound 2 (htop 2 (by decide))
        rw [ext_norm_pow_eq] at h
        convert h using 3
        simp [kleinFourPermute, swapPairs3, derivativeBracket]
        try ring)
      (fun h0 h1 h2' => val_y_le_max S.projectedUnitValuation (fun k => a k * scaledDeletedRowMinor D S.δ0 a k) _
        (ext_norm_eq_one D S.δ0 a) 2 (by
          intro j hj
          fin_cases j <;> first | exact absurd rfl hj | assumption))
      (val_seventh_power_bracket_sum_sub_lt D S.projectedUnitValuation a _ _ hN hep h2 hle hComboBound hs.eq 0 1 hs0 _
        (by unfold derivativeBracket; ring))
      (by
        have h := val_seventh_power_bracket_sum_sub_lt D S.projectedUnitValuation a _ _ hN hep h2 hle hComboBound hs.eq 3 1 hs0
          (a 2 ^ 7 * derivativeBracket D a 3 2 - a 0 ^ 7 * derivativeBracket D a 0 3) (by unfold derivativeBracket; ring)
        rw [add_comm]
        refine val_two_div_le S.projectedUnitValuation h2 h ?_
        rw [map_mul, map_pow, htop 0 (by decide)]
        exact mul_le_mul' le_rfl (hComboBound _ _))
      (val_a_le_max S.projectedUnitValuation a _ hN h2 hle hs.eq 1 hs0 _ (by ring))
    have hExtMinSwap := ext_min_val_le D S.projectedUnitValuation a _ _ hep h2 e hwe 0 3 2
      (htop 2 (by decide)) (val_a_le_max S.projectedUnitValuation a _ hN h2 hle hs.eq 1 hs0 _
        (by ring)) hLeftAux2
    have hExtMin := ext_min_val_le D S.projectedUnitValuation a _ _ hep h2 e hwe 0 2 3
      (htop 3 (by decide)) (val_a_le_max S.projectedUnitValuation a _ hN h2 hle hs.eq 1 hs0 _
        (by ring)) hTPowThirteen
    have hExtMinAux := ext_min_val_le D S.projectedUnitValuation a _ _ hep h2 e hwe 3 2 0
      (htop 0 (by decide)) (val_a_le_max S.projectedUnitValuation a _ hN h2 hle hs.eq 1 hs0 _
        (by ring)) hInvBound7
    refine ⟨e, hwe, ?_⟩
    intro i j hij hi hj
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | exact absurd hi (ne_of_lt hs0)
      | exact absurd hj (ne_of_lt hs0)
      | exact hExtMinSwap.1
      | exact hExtMinSwap.2
      | exact hExtMin.1
      | exact hExtMin.2
      | exact hExtMinAux.1
      | exact hExtMinAux.2
  · have hs0 : S.projectedUnitValuation (a 2) < maxCoordValuation S.projectedUnitValuation a := hDivPowLe
    obtain ⟨e, hwe, hLeftAux2, hTPowThirteen, hInvBound7⟩ := val_N_inv_le S.projectedUnitValuation (maxCoordValuation S.projectedUnitValuation a)
      (normalizedBracketSup D S.projectedUnitValuation a) hN hep h2 (a 2) (a 0) (a 3) (a 1) (derivativeBracket D a 0 3)
      (derivativeBracket D a 0 1) (derivativeBracket D a 3 1) (derivativeBracket D a 2 0) (derivativeBracket D a 2 3)
      (derivativeBracket D a 2 1) (scaledDeletedRowMinor D S.δ0 a 2) (scaledDeletedRowMinor D S.δ0 a 0) (scaledDeletedRowMinor D S.δ0 a 3)
      (scaledDeletedRowMinor D S.δ0 a 1) hs0 (htop 0 (by decide)) (htop 3 (by decide))
      (htop 1 (by decide)) (hComboBound _ _) (hComboBound _ _) (hComboBound _ _) (hComboBound _ _) (hComboBound _ _) (hComboBound _ _)
      (fun h12 h13 h23 hProdLe36 hProdLe38 hq3 => hNotAllLt fun i j => by
        fin_cases i <;> fin_cases j <;>
          first
          | assumption
          | (rw [derivative_bracket_swap2, Valuation.map_neg]; assumption)
          | (simp [derivativeBracket]; exact hDeltaQuotLt))
      (derivative_bracket_three_term D a 2 0 3)
      (derivative_bracket_three_term D a 2 0 1)
      (derivative_bracket_three_term D a 2 3 1) (hmi 2)
      (ext_max_val_lt D S.projectedUnitValuation S.δ0 a 0 _ _ hN hep hle hComboBound
        (hPerIndexBound 0 (htop 0 (by decide))) (by simp [kleinFourPermute, swapPairs3, hs0]))
      (ext_max_val_lt D S.projectedUnitValuation S.δ0 a 3 _ _ hN hep hle hComboBound
        (hPerIndexBound 3 (htop 3 (by decide))) (by simp [kleinFourPermute, swapPairs3, hs0]))
      (by
        have h := hPerIndexBound 1 (htop 1 (by decide))
        rw [ext_norm_pow_eq] at h
        convert h using 3
        simp [kleinFourPermute, swapPairs3, derivativeBracket]
        try ring)
      (fun h0 h1 h2' => val_y_le_max S.projectedUnitValuation (fun k => a k * scaledDeletedRowMinor D S.δ0 a k) _
        (ext_norm_eq_one D S.δ0 a) 1 (by
          intro j hj
          fin_cases j <;> first | exact absurd rfl hj | assumption))
      (val_seventh_power_bracket_sum_sub_lt D S.projectedUnitValuation a _ _ hN hep h2 hle hComboBound hs.eq 0 2 hs0 _
        (by unfold derivativeBracket; ring))
      (by
        have h := val_seventh_power_bracket_sum_sub_lt D S.projectedUnitValuation a _ _ hN hep h2 hle hComboBound hs.eq 3 2 hs0
          (a 1 ^ 7 * derivativeBracket D a 3 1 - a 0 ^ 7 * derivativeBracket D a 0 3) (by unfold derivativeBracket; ring)
        rw [add_comm]
        refine val_two_div_le S.projectedUnitValuation h2 h ?_
        rw [map_mul, map_pow, htop 0 (by decide)]
        exact mul_le_mul' le_rfl (hComboBound _ _))
      (val_a_le_max S.projectedUnitValuation a _ hN h2 hle hs.eq 2 hs0 _ (by ring))
    have hExtMinSwap := ext_min_val_le D S.projectedUnitValuation a _ _ hep h2 e hwe 0 3 1
      (htop 1 (by decide)) (val_a_le_max S.projectedUnitValuation a _ hN h2 hle hs.eq 2 hs0 _
        (by ring)) hLeftAux2
    have hExtMin := ext_min_val_le D S.projectedUnitValuation a _ _ hep h2 e hwe 0 1 3
      (htop 3 (by decide)) (val_a_le_max S.projectedUnitValuation a _ hN h2 hle hs.eq 2 hs0 _
        (by ring)) hTPowThirteen
    have hExtMinAux := ext_min_val_le D S.projectedUnitValuation a _ _ hep h2 e hwe 3 1 0
      (htop 0 (by decide)) (val_a_le_max S.projectedUnitValuation a _ hN h2 hle hs.eq 2 hs0 _
        (by ring)) hInvBound7
    refine ⟨e, hwe, ?_⟩
    intro i j hij hi hj
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | exact absurd hi (ne_of_lt hs0)
      | exact absurd hj (ne_of_lt hs0)
      | exact hExtMinSwap.1
      | exact hExtMinSwap.2
      | exact hExtMin.1
      | exact hExtMin.2
      | exact hExtMinAux.1
      | exact hExtMinAux.2
  · have hs0 : S.projectedUnitValuation (a 3) < maxCoordValuation S.projectedUnitValuation a := hDivPowLe
    obtain ⟨e, hwe, hLeftAux2, hTPowThirteen, hInvBound7⟩ := val_N_inv_le S.projectedUnitValuation (maxCoordValuation S.projectedUnitValuation a)
      (normalizedBracketSup D S.projectedUnitValuation a) hN hep h2 (a 3) (a 1) (a 2) (a 0) (derivativeBracket D a 1 2)
      (derivativeBracket D a 1 0) (derivativeBracket D a 2 0) (derivativeBracket D a 3 1) (derivativeBracket D a 3 2)
      (derivativeBracket D a 3 0) (scaledDeletedRowMinor D S.δ0 a 3) (scaledDeletedRowMinor D S.δ0 a 1) (scaledDeletedRowMinor D S.δ0 a 2)
      (scaledDeletedRowMinor D S.δ0 a 0) hs0 (htop 1 (by decide)) (htop 2 (by decide))
      (htop 0 (by decide)) (hComboBound _ _) (hComboBound _ _) (hComboBound _ _) (hComboBound _ _) (hComboBound _ _) (hComboBound _ _)
      (fun h12 h13 h23 hProdLe36 hProdLe38 hq3 => hNotAllLt fun i j => by
        fin_cases i <;> fin_cases j <;>
          first
          | assumption
          | (rw [derivative_bracket_swap2, Valuation.map_neg]; assumption)
          | (simp [derivativeBracket]; exact hDeltaQuotLt))
      (derivative_bracket_three_term D a 3 1 2)
      (derivative_bracket_three_term D a 3 1 0)
      (derivative_bracket_three_term D a 3 2 0) (hmi 3)
      (ext_max_val_lt D S.projectedUnitValuation S.δ0 a 1 _ _ hN hep hle hComboBound
        (hPerIndexBound 1 (htop 1 (by decide))) (by simp [kleinFourPermute, swapPairs3, hs0]))
      (ext_max_val_lt D S.projectedUnitValuation S.δ0 a 2 _ _ hN hep hle hComboBound
        (hPerIndexBound 2 (htop 2 (by decide))) (by simp [kleinFourPermute, swapPairs3, hs0]))
      (by
        have h := hPerIndexBound 0 (htop 0 (by decide))
        rw [ext_norm_pow_eq] at h
        convert h using 3
        simp [kleinFourPermute, swapPairs3, derivativeBracket]
        try ring)
      (fun h0 h1 h2' => val_y_le_max S.projectedUnitValuation (fun k => a k * scaledDeletedRowMinor D S.δ0 a k) _
        (ext_norm_eq_one D S.δ0 a) 0 (by
          intro j hj
          fin_cases j <;> first | exact absurd rfl hj | assumption))
      (val_seventh_power_bracket_sum_sub_lt D S.projectedUnitValuation a _ _ hN hep h2 hle hComboBound hs.eq 1 3 hs0 _
        (by unfold derivativeBracket; ring))
      (by
        have h := val_seventh_power_bracket_sum_sub_lt D S.projectedUnitValuation a _ _ hN hep h2 hle hComboBound hs.eq 2 3 hs0
          (a 0 ^ 7 * derivativeBracket D a 2 0 - a 1 ^ 7 * derivativeBracket D a 1 2) (by unfold derivativeBracket; ring)
        rw [add_comm]
        refine val_two_div_le S.projectedUnitValuation h2 h ?_
        rw [map_mul, map_pow, htop 1 (by decide)]
        exact mul_le_mul' le_rfl (hComboBound _ _))
      (val_a_le_max S.projectedUnitValuation a _ hN h2 hle hs.eq 3 hs0 _ (by ring))
    have hExtMinSwap := ext_min_val_le D S.projectedUnitValuation a _ _ hep h2 e hwe 1 2 0
      (htop 0 (by decide)) (val_a_le_max S.projectedUnitValuation a _ hN h2 hle hs.eq 3 hs0 _
        (by ring)) hLeftAux2
    have hExtMin := ext_min_val_le D S.projectedUnitValuation a _ _ hep h2 e hwe 1 0 2
      (htop 2 (by decide)) (val_a_le_max S.projectedUnitValuation a _ hN h2 hle hs.eq 3 hs0 _
        (by ring)) hTPowThirteen
    have hExtMinAux := ext_min_val_le D S.projectedUnitValuation a _ _ hep h2 e hwe 2 0 1
      (htop 1 (by decide)) (val_a_le_max S.projectedUnitValuation a _ hN h2 hle hs.eq 3 hs0 _
        (by ring)) hInvBound7
    refine ⟨e, hwe, ?_⟩
    intro i j hij hi hj
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | exact absurd hi (ne_of_lt hs0)
      | exact absurd hj (ne_of_lt hs0)
      | exact hExtMinSwap.1
      | exact hExtMinSwap.2
      | exact hExtMin.1
      | exact hExtMin.2
      | exact hExtMinAux.1
      | exact hExtMinAux.2

theorem ne_of_dim_lt {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : size2 γ < size2 γ') :
    γ < γ' := by
  rw [eq_coe_of_add_dim_neg_valuation_order2 h, eq_coe_of_add_dim_neg_valuation_order2 h', WithZero.coe_lt_coe, Multiplicative.ofAdd_lt,
    Prod.Lex.toLex_lt_toLex]
  exact Or.inl hl

theorem size_projected_lt_of_projected_lt {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem p K F D) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0)
    (hgh : S.projectedUnitValuation g < S.projectedUnitValuation h) : size2 (S.projectedUnitValuation g) < size2 (S.projectedUnitValuation h) := by
  have hg0 : S.projectedUnitValuation g ≠ 0 := by simpa using hg
  have hValNeZero19 : S.projectedUnitValuation h ≠ 0 := by simpa using hh
  rcases lt_trichotomy (size2 (S.projectedUnitValuation g)) (size2 (S.projectedUnitValuation h)) with hl | hl | hl
  · exact hl
  · exact absurd (eq_of_dim_eq_of_valuation_order_eq8 hg0 hValNeZero19 hl (by rw [S.real2, S.real2])) (ne_of_lt hgh)
  · exact absurd (ne_of_dim_lt hValNeZero19 hg0 hl) (not_lt_of_gt hgh)

theorem dir_val_eq_of_projected_sub_lt {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem p K F D) {g g' : F} (h : S.projectedUnitValuation (g' - g) < S.projectedUnitValuation g)
    (d : S.Dir) : S.w d g' = S.w d g := by
  by_cases h0 : g' - g = 0
  · rw [sub_eq_zero.mp h0]
  have hg : g ≠ 0 := by
    rintro rfl
    rw [map_zero] at h
    exact not_lt_zero h
  have hl := size_projected_lt_of_projected_lt S h0 hg h
  have hlt : S.w d (g' - g) < S.w d g :=
    ne_of_dim_lt (by simpa using h0) (by simpa using hg)
      (by rw [S.size, S.size]; exact hl)
  have e : g' = g + (g' - g) := by ring
  rw [e, Valuation.map_add_eq_of_lt_left _ hlt]

theorem charP_pow_val_lt {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem p K F D) {g h : F} (hgh : S.projectedUnitValuation g < S.projectedUnitValuation h) (d : S.Dir) :
    S.w d g < S.w d h := by
  have hh : h ≠ 0 := by
    rintro rfl
    rw [map_zero] at hgh
    exact not_lt_zero hgh
  by_cases hg : g = 0
  · rw [hg, map_zero]
    exact zero_lt_iff.mpr (by simpa using hh)
  exact ne_of_dim_lt (by simpa using hg) (by simpa using hh)
    (by rw [S.size, S.size]; exact size_projected_lt_of_projected_lt S hg hh hgh)

theorem dir_val_two_lt_one {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) : S.w d 2 < 1 := by
  have hs : S.projectedUnitValuation 2 < S.projectedUnitValuation 1 := by
    have := S.small
    rw [map_one]
    exact_mod_cast this
  have := charP_pow_val_lt S hs d
  rwa [map_one] at this


theorem ext_pow_val_le {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (e : F)
    (he : S.projectedUnitValuation e * maxCoordValuation S.projectedUnitValuation a ^ 8 = normalizedBracketSup D S.projectedUnitValuation a ∧ ∀ i j, i ≠ j → S.projectedUnitValuation (a i) = maxCoordValuation S.projectedUnitValuation a →
      S.projectedUnitValuation (a j) = maxCoordValuation S.projectedUnitValuation a → S.projectedUnitValuation (a i ^ 8 + a j ^ 8) = maxCoordValuation S.projectedUnitValuation a ^ 8 ∧
        S.projectedUnitValuation (derivativeBracket D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < normalizedBracketSup D S.projectedUnitValuation a)
    (i j : Fin 4) (hij : i ≠ j) (hi : S.projectedUnitValuation (a i) = maxCoordValuation S.projectedUnitValuation a) (hj : S.projectedUnitValuation (a j) = maxCoordValuation S.projectedUnitValuation a)
    (d : S.Dir) : S.w d (e * (a i ^ 8 + a j ^ 8)) = S.w d (derivativeBracket D a i j / (a i * a j)) := by
  obtain ⟨hu, hl⟩ := he.2 i j hij hi hj
  refine (dir_val_eq_of_projected_sub_lt S ?_ d).symm
  rw [map_mul, hu, he.1]
  exact hl

theorem choice_pow_val_bound (choiceAxiom : Choice) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a)
    (ht : Top S a (algebraMap K F z) X) (d : S.Dir) (q : Fin 3 × Bool)
    (hq : IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) q)) :
    primaryBoundSquared D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) q) ≤ X ^ 2 ∧
      secondaryBound D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) q) ≤ S.w d 2 * X := by
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h := (choiceAxiom K F D (S.w d) (S.δ d) a _ (dir_val_two_lt_one S d) (S.ap d) hz' hs q).2 hq
  rw [← h.1, ← h.2.1]
  exact ⟨ht.1.2.2.2 d, ht.2.2.2 d⟩

theorem ord_mul2 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    secondaryOrder (γ * γ') = secondaryOrder γ + secondaryOrder γ' ∧ size2 (γ * γ') = size2 γ + size2 γ' := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  rw [← WithZero.coe_mul]
  simp only [size2, secondaryOrder, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul,
    ofLex_add, Prod.fst_add, Prod.snd_add]
  exact ⟨by ring, trivial⟩

theorem lt_X_of_dim_lt {γ X : Γ} (h : γ ≠ 0) (hX : X ≠ 0) (hl : size2 γ = size2 X)
    (hOrderNonneg13 : secondaryOrder X = 0) (h0 : 0 ≤ secondaryOrder γ) : γ ≤ X :=
  (le_iff_valuation_order_ge_of_dim_eq2 h hX hl).mpr (by omega)

theorem val_zeta_eq_of {F : Type} [Field F] (w : Valuation F Γ) {ζ : F}
    (hz : ζ ^ 8 = -1) : w ζ = 1 := by
  have h : w ζ ^ 8 = 1 := by rw [← map_pow, hz, Valuation.map_neg, map_one]
  exact (pow_eq_one_iff.mp h).resolve_right (by norm_num)

theorem sup_univ_eq_of_equiv {ι : Type} [Fintype ι] (f g : ι → Γ) (τ : ι ≃ ι)
    (h : ∀ i, f i = g (τ i)) : Finset.univ.sup f = Finset.univ.sup g := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => (h i).symm ▸ Finset.le_sup (f := g) (Finset.mem_univ _)
  · refine Finset.sup_le fun j _ => ?_
    rw [← τ.apply_symm_apply j, ← h]
    exact Finset.le_sup (f := f) (Finset.mem_univ _)

theorem ext_prod_val_eq {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a b : Fin 4 → F) (σ : Equiv.Perm (Fin 4))
    (c : Fin 4 → K) (hc : ∀ i, w (algebraMap K F (c i)) = 1)
    (hb : ∀ i, b i = algebraMap K F (c i) * a (σ i)) :
    maxCoordValuation w b = maxCoordValuation w a ∧ normalizedBracketSup D w b = normalizedBracketSup D w a := by
  have hWitness : ∀ i, w (b i) = w (a (σ i)) := fun i => by rw [hb, map_mul, hc, one_mul]
  have hp : ∀ i j, w (derivativeBracket D b i j) = w (derivativeBracket D a (σ i) (σ j)) := by
    intro i j
    have e : derivativeBracket D b i j =
        algebraMap K F (c i) * algebraMap K F (c j) * derivativeBracket D a (σ i) (σ j) := by
      simp only [derivativeBracket, hb, Derivation.leibniz, Derivation.map_algebraMap, smul_eq_mul]
      ring
    rw [e, map_mul, map_mul, hc, hc, one_mul, one_mul]
  have hN : maxCoordValuation w b = maxCoordValuation w a := sup_univ_eq_of_equiv _ _ σ hWitness
  refine ⟨hN, ?_⟩
  unfold normalizedBracketSup
  rw [hN, sup_univ_eq_of_equiv (fun q : Fin 4 × Fin 4 => w (derivativeBracket D b q.1 q.2))
    (fun q : Fin 4 × Fin 4 => w (derivativeBracket D a q.1 q.2)) (σ.prodCongr σ) fun q => hp q.1 q.2]

theorem ext_prod_val_le {K F : Type} [Field K] [Field F] [Algebra K F] (a : Fin 4 → F)
    (z : K) (q : Fin 3 × Bool) :
    ∃ (σ : Equiv.Perm (Fin 4)) (c : Fin 4 → K), (∀ i, c i = 1 ∨ c i = z) ∧
      ∀ i, selectedColumn a (algebraMap K F z) q i = algebraMap K F (c i) * a (σ i) := by
  obtain ⟨k, s⟩ := q
  fin_cases k <;> cases s
  · exact ⟨1, fun _ => 1, fun _ => Or.inl rfl, fun i => by fin_cases i <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates]⟩
  · exact ⟨⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩, fun _ => 1, fun _ => Or.inl rfl,
      fun i => by fin_cases i <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]⟩
  · exact ⟨Equiv.swap 1 2, fun _ => 1, fun _ => Or.inl rfl,
      fun i => by fin_cases i <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, Equiv.swap_apply_of_ne_of_ne]⟩
  · exact ⟨⟨![1, 3, 0, 2], ![2, 0, 3, 1], by decide, by decide⟩, fun _ => 1, fun _ => Or.inl rfl,
      fun i => by fin_cases i <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]⟩
  · exact ⟨⟨![0, 3, 2, 1], ![0, 3, 2, 1], by decide, by decide⟩, ![1, z, 1, z],
      fun i => by fin_cases i <;> simp, fun i => by fin_cases i <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates]⟩
  · exact ⟨⟨![2, 1, 0, 3], ![2, 1, 0, 3], by decide, by decide⟩, ![1, z, 1, z],
      fun i => by fin_cases i <;> simp, fun i => by fin_cases i <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]⟩

theorem ext_prod_val_lt {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1)
    (q : Fin 3 × Bool) :
    maxCoordValuation w (selectedColumn a (algebraMap K F z) q) = maxCoordValuation w a ∧ normalizedBracketSup D w (selectedColumn a (algebraMap K F z) q) = normalizedBracketSup D w a := by
  obtain ⟨σ, c, hc, hb⟩ := ext_prod_val_le a z q
  have hu : w (algebraMap K F z) = 1 :=
    val_zeta_eq_of w (by rw [← map_pow, hz, map_neg, map_one])
  refine ext_prod_val_eq D w a _ σ c (fun i => ?_) hb
  rcases hc i with h | h <;> rw [h]
  · rw [map_one, map_one]
  · exact hu

theorem projected_quartic_mul_le_max_coord_valuation_pow {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem p K F D) (a : Fin 4 → F) (i j : Fin 4) :
    S.projectedUnitValuation (a i ^ 4 * a j ^ 4) ≤ maxCoordValuation S.projectedUnitValuation a ^ 8 := by
  have hi : S.projectedUnitValuation (a i) ≤ maxCoordValuation S.projectedUnitValuation a :=
    Finset.le_sup (f := fun k => S.projectedUnitValuation (a k)) (Finset.mem_univ i)
  have hj : S.projectedUnitValuation (a j) ≤ maxCoordValuation S.projectedUnitValuation a :=
    Finset.le_sup (f := fun k => S.projectedUnitValuation (a k)) (Finset.mem_univ j)
  rw [map_mul, map_pow, map_pow, show 8 = 4 + 4 from rfl, pow_add]
  exact mul_le_mul' (pow_le_pow_left' hi 4) (pow_le_pow_left' hj 4)

theorem ext_sum_val_eq {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (x y c : F) (hN : maxCoordValuation S.projectedUnitValuation a ≠ 0)
    (hy : S.projectedUnitValuation y = maxCoordValuation S.projectedUnitValuation a ^ 8) (hc : S.projectedUnitValuation c ≤ maxCoordValuation S.projectedUnitValuation a ^ 8) (hxy : x - y = 2 * c)
    (d : S.Dir) : S.w d x = S.w d y := by
  refine dir_val_eq_of_projected_sub_lt S ?_ d
  have h2 : S.projectedUnitValuation 2 < 1 := by
    have := S.small
    exact_mod_cast this
  have hpos : 0 < maxCoordValuation S.projectedUnitValuation a ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  rw [hxy, hy, map_mul]
  calc S.projectedUnitValuation 2 * S.projectedUnitValuation c ≤ S.projectedUnitValuation 2 * maxCoordValuation S.projectedUnitValuation a ^ 8 := mul_le_mul' le_rfl hc
    _ < maxCoordValuation S.projectedUnitValuation a ^ 8 := mul_lt_of_lt_one_left hpos h2

theorem dir_val_octic_add_eq_sq_first_pair {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hN : maxCoordValuation S.projectedUnitValuation a ≠ 0) (hP : S.projectedUnitValuation (a 0 ^ 4 - a 1 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4) (i j : Fin 4)
    (hij : i = 0 ∧ j = 1 ∨ i = 2 ∧ j = 3) (d : S.Dir) :
    S.w d (a i ^ 8 + a j ^ 8) = S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 := by
  have hy : S.projectedUnitValuation ((a 0 ^ 4 - a 1 ^ 4) ^ 2) = maxCoordValuation S.projectedUnitValuation a ^ 8 := by rw [map_pow, hP, ← pow_mul]
  rw [← map_pow]
  rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ext_sum_val_eq S a _ _ _ hN hy (projected_quartic_mul_le_max_coord_valuation_pow S a 0 1) (by ring) d
  · exact ext_sum_val_eq S a _ _ (a 2 ^ 4 * a 2 ^ 4 - a 0 ^ 4 * a 0 ^ 4 + a 0 ^ 4 * a 1 ^ 4)
      hN hy (Valuation.map_add_le _ (Valuation.map_sub_le _ (projected_quartic_mul_le_max_coord_valuation_pow S a 2 2)
        (projected_quartic_mul_le_max_coord_valuation_pow S a 0 0)) (projected_quartic_mul_le_max_coord_valuation_pow S a 0 1))
      (by linear_combination heq) d

theorem dir_val_octic_add_eq_sq_cross_pair {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hN : maxCoordValuation S.projectedUnitValuation a ≠ 0) (hR : S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4) (i j : Fin 4)
    (hij : i = 0 ∧ j = 2 ∨ i = 1 ∧ j = 3) (d : S.Dir) :
    S.w d (a i ^ 8 + a j ^ 8) = S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 := by
  have hy : S.projectedUnitValuation ((a 0 ^ 4 - a 2 ^ 4) ^ 2) = maxCoordValuation S.projectedUnitValuation a ^ 8 := by rw [map_pow, hR, ← pow_mul]
  rw [← map_pow]
  rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ext_sum_val_eq S a _ _ _ hN hy (projected_quartic_mul_le_max_coord_valuation_pow S a 0 2) (by ring) d
  · exact ext_sum_val_eq S a _ _ (a 1 ^ 4 * a 1 ^ 4 - a 0 ^ 4 * a 0 ^ 4 + a 0 ^ 4 * a 2 ^ 4)
      hN hy (Valuation.map_add_le _ (Valuation.map_sub_le _ (projected_quartic_mul_le_max_coord_valuation_pow S a 1 1)
        (projected_quartic_mul_le_max_coord_valuation_pow S a 0 0)) (projected_quartic_mul_le_max_coord_valuation_pow S a 0 2))
      (by linear_combination heq) d

theorem ext_sum_val_ne {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hN : maxCoordValuation S.projectedUnitValuation a ≠ 0) (hQ : S.projectedUnitValuation (a 1 ^ 4 - a 2 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4) (i j : Fin 4)
    (hij : i = 1 ∧ j = 2 ∨ i = 0 ∧ j = 3) (d : S.Dir) :
    S.w d (a i ^ 8 + a j ^ 8) = S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 := by
  have hy : S.projectedUnitValuation ((a 1 ^ 4 - a 2 ^ 4) ^ 2) = maxCoordValuation S.projectedUnitValuation a ^ 8 := by rw [map_pow, hQ, ← pow_mul]
  rw [← map_pow]
  rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ext_sum_val_eq S a _ _ _ hN hy (projected_quartic_mul_le_max_coord_valuation_pow S a 1 2) (by ring) d
  · exact ext_sum_val_eq S a _ _ (a 1 ^ 4 * a 2 ^ 4) hN hy (projected_quartic_mul_le_max_coord_valuation_pow S a 1 2)
      (by linear_combination heq) d

theorem val_e_lt_one {F : Type} [Field F] (w : Valuation F Γ)
    (e P R Q L1 L2 thirdLeft hNeg hSq2 thirdFactor2 : F) (h1 : w (e * hNeg) = w L1) (h2 : w (e * hSq2) = w L2)
    (h3 : w (e * thirdFactor2) = w thirdLeft) (hValPSq : w hNeg = w P ^ 2) (hValRSq : w hSq2 = w R ^ 2)
    (hwQSq : w thirdFactor2 = w Q ^ 2) :
    w (e ^ 2 * P ^ 2 * R * Q) ^ 2 = w L1 ^ 2 * w L2 * w thirdLeft ∧
      w (e ^ 2 * P * R ^ 2 * Q) ^ 2 = w L1 * w L2 ^ 2 * w thirdLeft := by
  rw [← h1, ← h2, ← h3]
  simp only [map_mul, hValPSq, hValRSq, hwQSq, pow_succ, pow_zero, one_mul]
  constructor <;> ac_rfl

theorem ext_root_e_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hN : maxCoordValuation S.projectedUnitValuation a ≠ 0) (X : Γ)
    (h1 : S.projectedUnitValuation (a 0 ^ 4 - a 1 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4 ∧ S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4 ∧
      S.projectedUnitValuation (a 1 ^ 4 - a 2 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4)
    (e : F) (he : S.projectedUnitValuation e * maxCoordValuation S.projectedUnitValuation a ^ 8 = normalizedBracketSup D S.projectedUnitValuation a ∧ ∀ i j, i ≠ j → S.projectedUnitValuation (a i) = maxCoordValuation S.projectedUnitValuation a →
      S.projectedUnitValuation (a j) = maxCoordValuation S.projectedUnitValuation a → S.projectedUnitValuation (a i ^ 8 + a j ^ 8) = maxCoordValuation S.projectedUnitValuation a ^ 8 ∧
        S.projectedUnitValuation (derivativeBracket D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < normalizedBracketSup D S.projectedUnitValuation a)
    (d : S.Dir) (i j k l m n : Fin 4) (hij : i = 0 ∧ j = 1 ∨ i = 2 ∧ j = 3)
    (hPermCoord : k = 0 ∧ l = 2 ∨ k = 1 ∧ l = 3) (hmn : m = 1 ∧ n = 2 ∨ m = 0 ∧ n = 3)
    (hi : S.projectedUnitValuation (a i) = maxCoordValuation S.projectedUnitValuation a) (hj : S.projectedUnitValuation (a j) = maxCoordValuation S.projectedUnitValuation a)
    (hk : S.projectedUnitValuation (a k) = maxCoordValuation S.projectedUnitValuation a) (hl : S.projectedUnitValuation (a l) = maxCoordValuation S.projectedUnitValuation a)
    (hm : S.projectedUnitValuation (a m) = maxCoordValuation S.projectedUnitValuation a) (hn : S.projectedUnitValuation (a n) = maxCoordValuation S.projectedUnitValuation a)
    (hG : S.w d (derivativeBracket D a i j / (a i * a j)) ^ 2 * S.w d (derivativeBracket D a k l / (a k * a l)) *
      S.w d (derivativeBracket D a m n / (a m * a n)) ≤ X ^ 2)
    (hG' : S.w d (derivativeBracket D a i j / (a i * a j)) * S.w d (derivativeBracket D a k l / (a k * a l)) ^ 2 *
      S.w d (derivativeBracket D a m n / (a m * a n)) ≤ X ^ 2) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hijNe : i ≠ j := by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hklNe : k ≠ l := by rcases hPermCoord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hmnNe : m ≠ n := by rcases hmn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  obtain ⟨s1, s2⟩ := val_e_lt_one (S.w d) e _ _ _ _ _ _ _ _ _
    (ext_pow_val_le S a e he i j hijNe hi hj d)
    (ext_pow_val_le S a e he k l hklNe hk hl d)
    (ext_pow_val_le S a e he m n hmnNe hm hn d)
    (dir_val_octic_add_eq_sq_first_pair S a heq hN h1.1 i j hij d)
    (dir_val_octic_add_eq_sq_cross_pair S a heq hN h1.2.1 k l hPermCoord d)
    (ext_sum_val_ne S a heq hN h1.2.2 m n hmn d)
  exact ⟨(pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp (s1 ▸ hG),
    (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp (s2 ▸ hG')⟩

theorem val_a_mul_b_le {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (hPairMax : ∀ i j, i ≠ j → max (w (a i)) (w (a j)) = maxCoordValuation w a) :
    (∃ i j : Fin 4, (i = 0 ∧ j = 1 ∨ i = 2 ∧ j = 3) ∧ w (a i) = maxCoordValuation w a ∧ w (a j) = maxCoordValuation w a) ∧
    (∃ i j : Fin 4, (i = 0 ∧ j = 2 ∨ i = 1 ∧ j = 3) ∧ w (a i) = maxCoordValuation w a ∧ w (a j) = maxCoordValuation w a) ∧
    (∃ i j : Fin 4, (i = 1 ∧ j = 2 ∨ i = 0 ∧ j = 3) ∧ w (a i) = maxCoordValuation w a ∧ w (a j) = maxCoordValuation w a) := by
  have t : ∀ i j : Fin 4, i ≠ j → w (a i) = maxCoordValuation w a ∨ w (a j) = maxCoordValuation w a := fun i j h => by
    rcases max_choice (w (a i)) (w (a j)) with e | e <;> rw [hPairMax i j h] at e
    · exact Or.inl e.symm
    · exact Or.inr e.symm
  have hPairZeroOne3 := t 0 1 (by decide)
  have hChain2_2 := t 0 2 (by decide)
  have hPairZeroThree2 := t 0 3 (by decide)
  have hImplies3 := t 1 2 (by decide)
  have hPairLt3 := t 1 3 (by decide)
  have hPairTwoThree := t 2 3 (by decide)
  refine ⟨?_, ?_, ?_⟩
  · by_cases h0 : w (a 0) = maxCoordValuation w a
    · by_cases h1 : w (a 1) = maxCoordValuation w a
      · exact ⟨0, 1, Or.inl ⟨rfl, rfl⟩, h0, h1⟩
      · exact ⟨2, 3, Or.inr ⟨rfl, rfl⟩, hImplies3.resolve_left h1, hPairLt3.resolve_left h1⟩
    · exact ⟨2, 3, Or.inr ⟨rfl, rfl⟩, hChain2_2.resolve_left h0, hPairZeroThree2.resolve_left h0⟩
  · by_cases h0 : w (a 0) = maxCoordValuation w a
    · by_cases h2 : w (a 2) = maxCoordValuation w a
      · exact ⟨0, 2, Or.inl ⟨rfl, rfl⟩, h0, h2⟩
      · exact ⟨1, 3, Or.inr ⟨rfl, rfl⟩, hImplies3.resolve_right h2, hPairTwoThree.resolve_left h2⟩
    · exact ⟨1, 3, Or.inr ⟨rfl, rfl⟩, hPairZeroOne3.resolve_left h0, hPairZeroThree2.resolve_left h0⟩
  · by_cases h1 : w (a 1) = maxCoordValuation w a
    · by_cases h2 : w (a 2) = maxCoordValuation w a
      · exact ⟨1, 2, Or.inl ⟨rfl, rfl⟩, h1, h2⟩
      · exact ⟨0, 3, Or.inr ⟨rfl, rfl⟩, hChain2_2.resolve_right h2, hPairTwoThree.resolve_left h2⟩
    · exact ⟨0, 3, Or.inr ⟨rfl, rfl⟩, hPairZeroOne3.resolve_right h1, hPairLt3.resolve_left h1⟩

namespace Estimates22

theorem gamma_estimate_chain {N m S p q ε X : Γ} (hN : N ≠ 0) (hm : m ≠ 0) (hp : p ≠ 0)
    (hDiffFourthLe : p ≤ N ^ 4) (hε : ε * N ^ 8 * m * N ≤ S) (hq : q < p ^ 2 / N ^ 8)
    (hDataZ : (S / N ^ 2) ^ 4 * (p ^ 2 / N ^ 8) ^ 2 / ((m / N) ^ 4 * max (p ^ 2 / N ^ 8) q) ≤ X ^ 2) :
    ε ^ 2 * p ^ 2 * N ^ 4 * N ^ 4 ≤ X ∧ ε ^ 2 * p * (N ^ 4) ^ 2 * N ^ 4 ≤ X := by
  rw [max_eq_left hq.le] at hDataZ
  have h2 : (ε ^ 2 * p * (N ^ 4) ^ 2 * N ^ 4) ^ 2 ≤ X ^ 2 := by
    calc (ε ^ 2 * p * (N ^ 4) ^ 2 * N ^ 4) ^ 2
        = ((ε * N ^ 8 * m * N) / N ^ 2) ^ 4 * (p ^ 2 / N ^ 8) ^ 2 /
          ((m / N) ^ 4 * (p ^ 2 / N ^ 8)) := by field_simp
      _ ≤ (S / N ^ 2) ^ 4 * (p ^ 2 / N ^ 8) ^ 2 / ((m / N) ^ 4 * (p ^ 2 / N ^ 8)) := by
        gcongr
        all_goals exact zero_le
      _ ≤ X ^ 2 := hDataZ
  have h3 := (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h2
  refine ⟨le_trans ?_ h3, h3⟩
  have h4 : p ^ 2 * N ^ 4 ≤ p * (N ^ 4) ^ 2 := by
    rw [sq, sq, mul_assoc]
    exact mul_le_mul' le_rfl (mul_le_mul' hDiffFourthLe le_rfl)
  calc ε ^ 2 * p ^ 2 * N ^ 4 * N ^ 4 = ε ^ 2 * (p ^ 2 * N ^ 4) * N ^ 4 := by
        rw [mul_assoc (ε ^ 2)]
    _ ≤ ε ^ 2 * (p * (N ^ 4) ^ 2) * N ^ 4 := by gcongr
    _ = ε ^ 2 * p * (N ^ 4) ^ 2 * N ^ 4 := by simp only [mul_assoc]

theorem val_a_sub_b_le {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) :
    ∃ k, maxCoordValuation w a = w (a k) := by
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => w (a i)
  exact ⟨k, hk⟩

theorem val_a_sub_b_lt {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (ha : a 0 ≠ 0) : maxCoordValuation w a ≠ 0 := by
  intro h0
  have h := Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ (0 : Fin 4))
  have h' : w (a 0) = 0 := le_antisymm (le_of_le_of_eq h h0) zero_le
  exact ha ((Valuation.zero_iff w).mp h')

theorem val_x_mul_y_lt {F : Type} [Field F] (w : Valuation F Γ) (x y u v : F) (N : Γ)
    (hex : w x = N ∨ w y = N ∨ w u = N ∨ w v = N) (hu : w u ≤ N) (hWitness : w v ≤ N)
    (hx : w x < N) (hy : w y < N) (heq : u ^ 8 - v ^ 8 = x ^ 8 - y ^ 8) :
    w u = N ∧ w v = N := by
  have hs : w (u ^ 8 - v ^ 8) < N ^ 8 := by
    rw [heq]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
    · rw [map_pow]; exact pow_lt_pow_left₀ hx zero_le (by norm_num)
    · rw [map_pow]; exact pow_lt_pow_left₀ hy zero_le (by norm_num)
  have hN : w u = N ∨ w v = N := by
    rcases hex with h | h | h | h
    · exact absurd h (ne_of_lt hx)
    · exact absurd h (ne_of_lt hy)
    · exact Or.inl h
    · exact Or.inr h
  rcases hN with h | h
  · refine ⟨h, ?_⟩
    by_contra hNonzero
    have hlt : w (v ^ 8) < w (u ^ 8) := by
      rw [map_pow, map_pow, h]
      exact pow_lt_pow_left₀ (lt_of_le_of_ne hWitness hNonzero) zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left _ hlt, map_pow, h] at hs
    exact lt_irrefl _ hs
  · refine ⟨?_, h⟩
    by_contra hNonzero
    have hlt : w (u ^ 8) < w (v ^ 8) := by
      rw [map_pow, map_pow, h]
      exact pow_lt_pow_left₀ (lt_of_le_of_ne hu hNonzero) zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right _ hlt, map_pow, h] at hs
    exact lt_irrefl _ hs

theorem ext_mul_val_lt {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (i j : Fin 4) (maxVal : Γ)
    (hmax : max (S.projectedUnitValuation (a i)) (S.projectedUnitValuation (a j)) = maxVal) (d : S.Dir) :
    ∃ c, (c = i ∨ c = j) ∧ S.projectedUnitValuation (a c) = maxVal ∧
      S.w d (a c) = max (S.w d (a i)) (S.w d (a j)) := by
  rcases lt_trichotomy (S.projectedUnitValuation (a i)) (S.projectedUnitValuation (a j)) with h | h | h
  · have hd := charP_pow_val_lt S h d
    exact ⟨j, Or.inr rfl, by rw [← hmax, max_eq_right h.le], (max_eq_right hd.le).symm⟩
  · have hi : S.projectedUnitValuation (a i) = maxVal := by rw [← hmax, h, max_self]
    rcases le_total (S.w d (a i)) (S.w         d (a j)) with hd | hd
    · exact ⟨j, Or.inr rfl, by rw [←           h]; exact hi, (max_eq_right hd).symm⟩
    · exact ⟨i, Or.inl rfl, hi, (max_eq_left   hd).symm⟩
  · have hd := charP_pow_val_lt S h d
    exact ⟨i, Or.inl rfl, by rw [← hmax, max_eq_left h.le], (max_eq_left hd.le).symm⟩

theorem projected_eq_max_coord_valuation_of_dir_val_eq {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (t : Fin 4) (d : S.Dir)
    (ht : S.w d (a t) = maxCoordValuation (S.w d) a) : S.projectedUnitValuation (a t) = maxCoordValuation S.projectedUnitValuation a := by
  obtain ⟨k, hk⟩ := val_a_sub_b_le S.projectedUnitValuation a
  refine le_antisymm (Finset.le_sup (f := fun i => S.projectedUnitValuation (a i)) (Finset.mem_univ t)) ?_
  rw [hk]
  by_contra h
  have hd := charP_pow_val_lt S (not_le.mp h) d
  rw [ht] at hd
  exact absurd (Finset.le_sup (f := fun i => S.w d (a i)) (Finset.mem_univ k)) (not_le.mpr hd)

theorem ext_mul_val_eq {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (hN : maxCoordValuation S.projectedUnitValuation a ≠ 0)
    (hP : S.projectedUnitValuation (a 0 ^ 4 - a 1 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4) (d : S.Dir) :
    S.w d (a 0 ^ 8 - a 1 ^ 8) = S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 := by
  have hy : S.projectedUnitValuation ((a 0 ^ 4 - a 1 ^ 4) ^ 2) = maxCoordValuation S.projectedUnitValuation a ^ 8 := by rw [map_pow, hP, ← pow_mul]
  have h1 : S.projectedUnitValuation (a 1) ≤ maxCoordValuation S.projectedUnitValuation a :=
    Finset.le_sup (f := fun k => S.projectedUnitValuation (a k)) (Finset.mem_univ 1)
  have hc : S.projectedUnitValuation (a 1 ^ 4 * (a 0 ^ 4 - a 1 ^ 4)) ≤ maxCoordValuation S.projectedUnitValuation a ^ 8 := by
    rw [map_mul, map_pow, hP, show 8 = 4 + 4 from rfl, pow_add]
    exact mul_le_mul' (pow_le_pow_left' h1 4) le_rfl
  rw [← map_pow]
  exact ext_sum_val_eq S a _ _ _ hN hy hc (by ring) d

theorem ext_mul_val_ne {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (hN : maxCoordValuation S.projectedUnitValuation a ≠ 0)
    (hP : S.projectedUnitValuation (a 0 ^ 4 - a 1 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4) (c : Fin 4) (d : S.Dir) :
    S.w d 4 * S.w d (a c) ^ 8 < S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 := by
  have h2 : S.projectedUnitValuation 2 < 1 := by
    have := S.small
    exact_mod_cast this
  have hc : S.projectedUnitValuation (a c) ≤ maxCoordValuation S.projectedUnitValuation a :=
    Finset.le_sup (f := fun k => S.projectedUnitValuation (a k)) (Finset.mem_univ c)
  have hpos : 0 < maxCoordValuation S.projectedUnitValuation a ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have h0 : S.projectedUnitValuation (4 * a c ^ 8) < S.projectedUnitValuation ((a 0 ^ 4 - a 1 ^ 4) ^ 2) := by
    rw [map_pow, hP, ← pow_mul, map_mul, map_pow, show (4 : F) = 2 * 2 by norm_num, map_mul]
    calc S.projectedUnitValuation 2 * S.projectedUnitValuation 2 * S.projectedUnitValuation (a c) ^ 8 ≤ S.projectedUnitValuation 2 * maxCoordValuation S.projectedUnitValuation a ^ 8 :=
          mul_le_mul' ((mul_le_mul' le_rfl h2.le).trans_eq (mul_one _)) (pow_le_pow_left' hc 8)
      _ < maxCoordValuation S.projectedUnitValuation a ^ 8 := mul_lt_of_lt_one_left hpos h2
  have hd := charP_pow_val_lt S h0 d
  rwa [map_mul, map_pow, map_pow] at hd

theorem ext_mul_val_ge {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a b : Fin 4 → F) (e : F) (X : Γ) (i j : Fin 4)
    (hN : maxCoordValuation w a ≠ 0) (hValEq78 : maxCoordValuation w b = maxCoordValuation w a) (hFactorEq22 : normalizedBracketSup D w b = normalizedBracketSup D w a)
    (hbe : w (octicDifference b) = w (a 0 ^ 4 - a 1 ^ 4) ^ 2) (hm0 : max (w (b 0)) (w (b 1)) ≠ 0)
    (hc : max (w (b 0)) (w (b 1)) * maxCoordValuation w a = w (a i) * w (a j))
    (hai : a i ≠ 0) (haj : a j ≠ 0)
    (hL : w (derivativeBracket D a i j / (a i * a j)) = w e * maxCoordValuation w a ^ 8)
    (hR : w (a 0 ^ 4 - a 2 ^ 4) = maxCoordValuation w a ^ 4) (hR' : w (a 1 ^ 4 - a 2 ^ 4) = maxCoordValuation w a ^ 4)
    (hP : a 0 ^ 4 - a 1 ^ 4 ≠ 0)
    (hq : w 4 * max (w (b 0)) (w (b 1)) ^ 8 < w (a 0 ^ 4 - a 1 ^ 4) ^ 2)
    (hDataZ : octicPairingBoundTerm D w b ≤ X ^ 2) :
    w (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      w (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hp : w (a 0 ^ 4 - a 1 ^ 4) ≠ 0 := by simpa using hP
  have hDiffFourthLe : w (a 0 ^ 4 - a 1 ^ 4) ≤ maxCoordValuation w a ^ 4 := by
    have h0 : w (a 0) ≤ maxCoordValuation w a := Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ 0)
    have h1 : w (a 1) ≤ maxCoordValuation w a := Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ 1)
    refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
    · rw [map_pow]; exact pow_le_pow_left' h0 4
    · rw [map_pow]; exact pow_le_pow_left' h1 4
  have hij : w (derivativeBracket D a i j) = w e * maxCoordValuation w a ^ 8 * (w (a i) * w (a j)) := by
    rw [map_div₀, map_mul, div_eq_iff (mul_ne_zero (by simpa using hai) (by simpa using haj))]
      at hL
    exact hL
  have hε : w e * maxCoordValuation w a ^ 8 * max (w (b 0)) (w (b 1)) * maxCoordValuation w a ≤
      Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D a q.1 q.2) := by
    rw [mul_assoc _ (max _ _), hc, ← hij]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D a q.1 q.2))
      (Finset.mem_univ (i, j))
  have hq' : w 4 * (max (w (b 0)) (w (b 1)) / maxCoordValuation w a) ^ 8 <
      w (a 0 ^ 4 - a 1 ^ 4) ^ 2 / maxCoordValuation w a ^ 8 := by
    rw [div_pow, ← mul_div_assoc]
    exact div_lt_div_of_pos_right hq (zero_lt_iff.mpr (pow_ne_zero _ hN))
  unfold octicPairingBoundTerm normalizedOcticDifference firstPairMaxRatio at hDataZ
  rw [hFactorEq22, hValEq78, hbe] at hDataZ
  have h := gamma_estimate_chain hN hm0 hp hDiffFourthLe hε hq' hDataZ
  simp only [map_mul, map_pow, hR, hR']
  exact h

theorem step_mul_bound (translationBound2 : DyadicOcticApproximationBounds) (choiceAxiom : Choice) (nondegeneracy4 : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X)
    (ho : IsSelectionBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) (hB : X ^ 2 = normalizedBracketSup D S.projectedUnitValuation a ^ 4)
    (hO : ¬ ∀ i j, S.projectedUnitValuation (a i - a j) < maxCoordValuation S.projectedUnitValuation a)
    (hPairMax : ∀ i j, i ≠ j → max (S.projectedUnitValuation (a i)) (S.projectedUnitValuation (a j)) = maxCoordValuation S.projectedUnitValuation a)
    (hX : X = normalizedBracketSup D S.projectedUnitValuation a ^ 2) (hjm : normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a ≤ normalizedBracketSup D S.projectedUnitValuation a)
    (hCVarLe2 : ∀ k, chartBound5 D S.projectedUnitValuation S.δ0 (kleinFourPermute k a) ≤ S.projectedUnitValuation 2 * normalizedBracketSup D S.projectedUnitValuation a ^ 2)
    (h1 : S.projectedUnitValuation (a 0 ^ 4 - a 1 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4 ∧ S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4 ∧
      S.projectedUnitValuation (a 1 ^ 4 - a 2 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4)
    (e : F) (he : S.projectedUnitValuation e * maxCoordValuation S.projectedUnitValuation a ^ 8 = normalizedBracketSup D S.projectedUnitValuation a ∧ ∀ i j, i ≠ j → S.projectedUnitValuation (a i) = maxCoordValuation S.projectedUnitValuation a →
      S.projectedUnitValuation (a j) = maxCoordValuation S.projectedUnitValuation a → S.projectedUnitValuation (a i ^ 8 + a j ^ 8) = maxCoordValuation S.projectedUnitValuation a ^ 8 ∧
        S.projectedUnitValuation (derivativeBracket D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < normalizedBracketSup D S.projectedUnitValuation a)
    (d : S.Dir)
    (s : Bool)
    (hr : IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (0, s)))
    (hc : firstPairMaxRatio (S.w d) (selectedColumn a (algebraMap K F z) (0, s)) < 1)
    (hDataZ : primaryBoundSquared D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (0, s)) ≤ X ^ 2)
    (hSecondaryBound : secondaryBound D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (0, s)) ≤ S.w d 2 * X) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  obtain ⟨hValEq78, hFactorEq22⟩ := ext_prod_val_lt D (S.w d) a z hz (0, s)
  have hN := val_a_sub_b_lt (S.w d) a (hs.ne 0)
  have hMaxNeZero3 := val_a_sub_b_lt S.projectedUnitValuation a (hs.ne 0)
  have hP0 : a 0 ^ 4 - a 1 ^ 4 ≠ 0 := by
    intro h
    have h' := h1.1
    rw [h, map_zero] at h'
    exact pow_ne_zero 4 hMaxNeZero3 h'.symm
  have hpos : octicPairingBoundTerm D (S.w d) (selectedColumn a (algebraMap K F z) (0, s)) ≤ X ^ 2 :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hDataZ
  have hem : max (S.w d (selectedColumn a (algebraMap K F z) (0, s) 0))
      (S.w d (selectedColumn a (algebraMap K F z) (0, s) 1)) < maxCoordValuation (S.w d) a := by
    unfold firstPairMaxRatio at hc
    rw [hValEq78, div_lt_one₀ (zero_lt_iff.mpr hN)] at hc
    exact hc
  have hBoundSpec := ext_mul_val_eq S a hMaxNeZero3 h1.1 d
  have hle : ∀ i, S.w d (a i) ≤ maxCoordValuation (S.w d) a := fun i =>
    Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ i)
  have hw0 : ∀ i, S.w d (a i) ≠ 0 := fun i => by simpa using hs.ne i
  obtain ⟨k, hk⟩ := val_a_sub_b_le (S.w d) a
  have hFinCases2 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
  cases s
  · have hb : selectedColumn a (algebraMap K F z) (0, false) = a := by simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates]
    rw [hb] at hem hpos hValEq78 hFactorEq22
    have hx : S.w d (a 0) < maxCoordValuation (S.w d) a := (le_max_left _ _).trans_lt hem
    have hy : S.w d (a 1) < maxCoordValuation (S.w d) a := (le_max_right _ _).trans_lt hem
    have hex : S.w d (a 0) = maxCoordValuation (S.w d) a ∨ S.w d (a 1) = maxCoordValuation (S.w d) a ∨
        S.w d (a 2) = maxCoordValuation (S.w d) a ∨ S.w d (a 3) = maxCoordValuation (S.w d) a := by
      rcases hFinCases2 with rfl | rfl | rfl | rfl
      · exact Or.inl hk.symm
      · exact Or.inr (Or.inl hk.symm)
      · exact Or.inr (Or.inr (Or.inl hk.symm))
      · exact Or.inr (Or.inr (Or.inr hk.symm))
    obtain ⟨h2, -⟩ := val_x_mul_y_lt (S.w d) (a 0)                      (a 1) (a 2) (a 3) _ hex (hle 2)
      (hle 3) hx hy (by linear_combination (-1 : F) * hs.eq)
    have hTwoSmall3 := projected_eq_max_coord_valuation_of_dir_val_eq S a 2 d h2
    obtain ⟨c, hContDiff2, hc0, hcd⟩ := ext_mul_val_lt                     S a 0 1 _ (hPairMax 0 1 (by decide)) d
    have hR : S.w d (a 0 ^ 4 - a 2 ^ 4) = maxCoordValuation (S.w d) a ^ 4 := by
      rw [Valuation.map_sub_eq_of_lt_right _ (by
        rw [map_pow, map_pow, h2]; exact pow_lt_pow_left₀ hx     zero_le (by norm_num)), map_pow, h2]
    have hR' : S.w d (a 1 ^ 4 - a 2 ^ 4) = maxCoordValuation (S.w d) a ^ 4 := by
      rw [Valuation.map_sub_eq_of_lt_right _ (by
        rw [map_pow, map_pow, h2]; exact pow_lt_pow_left₀ hy     zero_le (by norm_num)), map_pow, h2]
    have hSelectEq2 : c ≠ 2 := by rcases hContDiff2 with rfl | rfl <;> decide
    have hL : S.w d (derivativeBracket D a c 2 / (a c * a 2)) = S.w d e * maxCoordValuation (S.w d) a ^ 8 := by
      rw [← ext_pow_val_le S a e he c 2 hSelectEq2 hc0 hTwoSmall3 d,          map_mul]
      rcases hContDiff2 with rfl | rfl
      · rw [dir_val_octic_add_eq_sq_cross_pair S a hs.eq hMaxNeZero3 h1.2.1 0 2 (Or.inl         ⟨rfl, rfl⟩) d, hR, ← pow_mul]
      · rw [ext_sum_val_ne S a hs.eq hMaxNeZero3 h1.2.2 1 2 (Or.inl         ⟨rfl, rfl⟩) d, hR', ← pow_mul]
    refine ext_mul_val_ge D (S.w d) a a e X c 2 hN                      hValEq78 hFactorEq22 hBoundSpec
      (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (hw0 0)) (le_max_left _ _)))
      (by rw [← hcd, h2]) (hs.ne c) (hs.ne 2) hL hR hR' hP0
      (by rw [← hcd]; exact ext_mul_val_ne S a hMaxNeZero3                  h1.1 c d) hpos
  · have hb : selectedColumn a (algebraMap K F z) (0, true) = swapPairs3 a := by simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates]
    have hBaseLe14 : swapPairs3 a 0 = a 2 := rfl
    have hb1 : swapPairs3 a 1 = a 3 := rfl
    rw [hb] at hem hpos hValEq78 hFactorEq22
    rw [hBaseLe14, hb1] at hem
    have hx : S.w d (a 2) < maxCoordValuation (S.w d) a := (le_max_left _ _).trans_lt hem
    have hy : S.w d (a 3) < maxCoordValuation (S.w d) a := (le_max_right _ _).trans_lt hem
    have hex : S.w d (a 2) = maxCoordValuation (S.w d) a ∨ S.w d (a 3) = maxCoordValuation (S.w d) a ∨
        S.w d (a 0) = maxCoordValuation (S.w d) a ∨ S.w d (a 1) = maxCoordValuation (S.w d) a := by
      rcases hFinCases2 with rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inl hk.symm))
      · exact Or.inr (Or.inr (Or.inr hk.symm))
      · exact Or.inl hk.symm
      · exact Or.inr (Or.inl hk.symm)
    obtain ⟨h0, hSumLt8⟩ := val_x_mul_y_lt (S.w d) (a 2) (a                    3) (a 0) (a 1) _ hex (hle 0)
      (hle 1) hx hy (by linear_combination hs.eq)
    have hBound0 := projected_eq_max_coord_valuation_of_dir_val_eq S a 0 d h0
    obtain ⟨c, hContDiff2, hc0, hcd⟩ := ext_mul_val_lt S a 2                      3 _ (hPairMax 2 3 (by decide)) d
    have hR : S.w d (a 0 ^ 4 - a 2 ^ 4) = maxCoordValuation (S.w d) a ^ 4 := by
      rw [Valuation.map_sub_eq_of_lt_left _ (by
        rw [map_pow, map_pow, h0]; exact pow_lt_pow_left₀ hx zero_le    (by norm_num)), map_pow, h0]
    have hR' : S.w d (a 1 ^ 4 - a 2 ^ 4) = maxCoordValuation (S.w d) a ^ 4 := by
      rw [Valuation.map_sub_eq_of_lt_left _ (by
        rw [map_pow, map_pow, hSumLt8]; exact pow_lt_pow_left₀ hx zero_le (by norm_num)), map_pow,
        hSumLt8]
    have hSelectEq2 : (0 : Fin 4) ≠ c := by rcases hContDiff2 with rfl | rfl <;> decide
    have hL : S.w d (derivativeBracket D a 0 c / (a 0 * a c)) = S.w d e * maxCoordValuation (S.w d) a ^ 8 := by
      rw [← ext_pow_val_le S a e he 0 c hSelectEq2 hBound0 hc0 d, map_mul]
      rcases hContDiff2 with rfl | rfl
      · rw [dir_val_octic_add_eq_sq_cross_pair S a hs.eq hMaxNeZero3 h1.2.1 0 2 (Or.inl                ⟨rfl, rfl⟩) d, hR, ← pow_mul]
      · rw [ext_sum_val_ne S a hs.eq hMaxNeZero3 h1.2.2 0 3 (Or.inr                ⟨rfl, rfl⟩) d, hR', ← pow_mul]
    have hbe : octicDifference (swapPairs3 a) = a 0 ^ 8 - a 1 ^ 8 := by
      unfold octicDifference
      rw [hBaseLe14, hb1]
      linear_combination (-1 : F) * hs.eq
    refine ext_mul_val_ge D (S.w d) a (swapPairs3 a) e X 0                        c hN hValEq78 hFactorEq22
      (by rw [hbe]; exact hBoundSpec)
      (by rw [hBaseLe14]; exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (hw0 2)) (le_max_left _ _)))
      (by rw [hBaseLe14, hb1, ← hcd, h0, mul_comm]) (hs.ne 0) (hs.ne c)   hL hR hR' hP0
      (by rw [hBaseLe14, hb1, ← hcd]; exact ext_mul_val_ne S a                   hMaxNeZero3 h1.1 c d) hpos

theorem gamma_scaled_bound (ε N m r p q bracketScale denomFactor twoVal X : Γ) (hN : N ≠ 0) (hm : m ≠ 0)
    (hr : r ≠ 0) (hep : ε * N ^ 8 * m * N ≤ bracketScale * N ^ 2) (hnb : denomFactor * N ^ 8 = r ^ 2)
    (h4 : twoVal * m ^ 8 ≤ r ^ 2)
    (hDataZ : bracketScale ^ 4 * denomFactor ^ 2 / ((m / N) ^ 4 * max denomFactor (twoVal * (m / N) ^ 8)) ≤ X ^ 2)
    (hp : p ≤ N ^ 4) (hq : q ≤ N ^ 4) (hDiffLe9 : r ≤ N ^ 4) :
    ε ^ 2 * p ^ 2 * r * q ≤ X ∧ ε ^ 2 * p * r ^ 2 * q ≤ X := by
  have hMaxEighthPos : (0 : Γ) < N ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have hRatioLt7 : denomFactor ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hnb
    exact hr ((pow_eq_zero_iff two_ne_zero).mp hnb.symm)
  have hMaxEq16 : max denomFactor (twoVal * (m / N) ^ 8) = denomFactor := by
    refine max_eq_left ?_
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ hMaxEighthPos, hnb]
    exact h4
  rw [hMaxEq16] at hDataZ
  have ht : m / N ≠ 0 := div_ne_zero hm hN
  have hEpsLe : ε * N ^ 8 * (m / N) ≤ bracketScale := by
    have hN2 : (0 : Γ) < N ^ 2 := zero_lt_iff.mpr (pow_ne_zero _ hN)
    rw [← mul_le_mul_iff_left₀ hN2]
    calc ε * N ^ 8 * (m / N) * N ^ 2 = ε * N ^ 8 * (m / N * N) * N := by
          rw [pow_two]; ac_rfl
      _ = ε * N ^ 8 * m * N := by rw [div_mul_cancel₀ _ hN]
      _ ≤ bracketScale * N ^ 2 := hep
  generalize m / N = t at hDataZ hEpsLe ht
  have hden : (0 : Γ) < t ^ 4 * denomFactor := zero_lt_iff.mpr (mul_ne_zero (pow_ne_zero _ ht) hRatioLt7)
  have hG : (ε ^ 2 * N ^ 4 * (r * N ^ 4) * N ^ 4) ^ 2 ≤ X ^ 2 := by
    refine le_trans ?_ hDataZ
    rw [le_div_iff₀ hden]
    calc (ε ^ 2 * N ^ 4 * (r * N ^ 4) * N ^ 4) ^ 2 * (t ^ 4 * denomFactor)
        = ε ^ 4 * N ^ 24 * t ^ 4 * denomFactor * r ^ 2 := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ = (ε * N ^ 8 * t) ^ 4 * denomFactor ^ 2 := by
          rw [← hnb]; simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ bracketScale ^ 4 * denomFactor ^ 2 := mul_le_mul' (pow_le_pow_left₀ zero_le hEpsLe 4) le_rfl
  have hG' := (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp hG
  constructor
  · refine le_trans ?_ hG'
    calc ε ^ 2 * p ^ 2 * r * q ≤ ε ^ 2 * (N ^ 4) ^ 2 * r * N ^ 4 :=
          mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hp 2)) le_rfl) hq
      _ = ε ^ 2 * N ^ 4 * (r * N ^ 4) * N ^ 4 := by rw [pow_two (N ^ 4)]; ac_rfl
  · refine le_trans ?_ hG'
    exact mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hp)
      (by rw [pow_two]; exact mul_le_mul' le_rfl hDiffLe9)) hq

theorem ext_quot_val_le {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (hPairMax : ∀ i j, i ≠ j → max (S.projectedUnitValuation (a i)) (S.projectedUnitValuation (a j)) = maxCoordValuation S.projectedUnitValuation a) (d : S.Dir)
    (k l u v : Fin 4) (hku : k ≠ u) (hkv : k ≠ v) (hlu : l ≠ u) (hlv : l ≠ v) (hPermCoord : k ≠ l)
    (huv : u ≠ v) (hBound158 : ∀ t, t = k ∨ t = l ∨ t = u ∨ t = v)
    (heq : a k ^ 8 - a l ^ 8 = a u ^ 8 - a v ^ 8)
    (hc : max (S.w d (a k)) (S.w d (a l)) < maxCoordValuation (S.w d) a) :
    ∃ i j, i ≠ j ∧ S.projectedUnitValuation (a i) = maxCoordValuation S.projectedUnitValuation a ∧ S.projectedUnitValuation (a j) = maxCoordValuation S.projectedUnitValuation a ∧
      S.w d (a j) = maxCoordValuation (S.w d) a ∧ S.w d (a i) < maxCoordValuation (S.w d) a ∧
      max (S.w d (a k)) (S.w d (a l)) = S.w d (a i) := by
  have hle : ∀ t, S.w d (a t) ≤ maxCoordValuation (S.w d) a := fun t =>
    Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ t)
  have hValLeMax : ∀ t, S.projectedUnitValuation (a t) ≤ maxCoordValuation S.projectedUnitValuation a := fun t =>
    Finset.le_sup (f := fun k => S.projectedUnitValuation (a k)) (Finset.mem_univ t)
  have hk : S.w d (a k) < maxCoordValuation (S.w d) a := lt_of_le_of_lt (le_max_left _ _) hc
  have hl : S.w d (a l) < maxCoordValuation (S.w d) a := lt_of_le_of_lt (le_max_right _ _) hc
  have hMulLe33 : ∀ t, S.w d (a t) < maxCoordValuation (S.w d) a → S.w d (a t ^ 8) < maxCoordValuation (S.w d) a ^ 8 :=
    fun t h => by rw [map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
  have hK : S.w d (a u ^ 8 - a v ^ 8) < maxCoordValuation (S.w d) a ^ 8 :=
    heq ▸ lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (hMulLe33 k hk) (hMulLe33 l hl))
  have hK' : S.w d (a v ^ 8 - a u ^ 8) < maxCoordValuation (S.w d) a ^ 8 := by
    rw [Valuation.map_sub_swap]; exact hK
  have key : ∀ x y, S.w d (a x ^ 8 - a y ^ 8) < maxCoordValuation (S.w d) a ^ 8 →
      S.w d (a x) = maxCoordValuation (S.w d) a → S.w d (a y) = maxCoordValuation (S.w d) a := fun x y hxy hx => by
    by_contra hy
    have hy' := hMulLe33 y (lt_of_le_of_ne (hle y) hy)
    have e := Valuation.map_sub_eq_of_lt_left (S.w d)
      (show S.w d (a y ^ 8) < S.w d (a x ^ 8) by rw [map_pow (S.w d) (a x), hx]; exact hy')
    rw [e, map_pow, hx] at hxy
    exact lt_irrefl _ hxy
  obtain ⟨t, -, ht⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => S.w d (a i))
  have ht' : maxCoordValuation (S.w d) a = S.w d (a t) := ht
  have htop : S.w d (a u) = maxCoordValuation (S.w d) a ∧ S.w d (a v) = maxCoordValuation (S.w d) a := by
    rcases hBound158 t with rfl | rfl | rfl | rfl
    · exact absurd ht'.symm (ne_of_lt hk)
    · exact absurd ht'.symm (ne_of_lt hl)
    · exact ⟨ht'.symm, key _ v hK ht'.symm⟩
    · exact ⟨key _ u hK' ht'.symm, ht'.symm⟩
  have top : ∀ x y, x ≠ y → S.w d (a y) ≤ S.w d (a x) → S.projectedUnitValuation (a x) = maxCoordValuation S.projectedUnitValuation a :=
    fun x y hxy h => by
    by_contra hx
    have hlt : S.projectedUnitValuation (a x) < maxCoordValuation S.projectedUnitValuation a := lt_of_le_of_ne (hValLeMax x) hx
    have hy : S.projectedUnitValuation (a y) = maxCoordValuation S.projectedUnitValuation a := by
      rcases max_choice (S.projectedUnitValuation (a x)) (S.projectedUnitValuation (a y)) with e | e <;> rw [hPairMax x y hxy] at e
      · exact absurd e.symm (ne_of_lt hlt)
      · exact e.symm
    exact absurd h (not_le.mpr (charP_pow_val_lt S
      (show S.projectedUnitValuation (a x) < S.projectedUnitValuation (a y) by rw [hy]; exact hlt) d))
  obtain ⟨j, hjUV, hj0⟩ : ∃ j, (j = u ∨ j = v) ∧ S.projectedUnitValuation (a j) = maxCoordValuation S.projectedUnitValuation a := by
    rcases max_choice (S.projectedUnitValuation (a u)) (S.projectedUnitValuation (a v)) with e | e <;> rw [hPairMax u v huv] at e
    · exact ⟨u, Or.inl rfl, e.symm⟩
    · exact ⟨v, Or.inr rfl, e.symm⟩
  have hjMax : S.w d (a j) = maxCoordValuation (S.w d) a := by
    rcases hjUV with rfl | rfl
    exacts [htop.1, htop.2]
  rcases le_total (S.w d (a k)) (S.w d (a l)) with h | h
  · refine ⟨l, j, ?_, top l k (Ne.symm hPermCoord) h, hj0, hjMax, hl, max_eq_right h⟩
    rcases hjUV with rfl | rfl
    exacts [hlu, hlv]
  · refine ⟨k, j, ?_, top k l hPermCoord h, hj0, hjMax, hk, max_eq_left h⟩
    rcases hjUV with rfl | rfl
    exacts [hku, hkv]

theorem dir_val_octic_sub_eq_sq_quartic_sub {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (hN : maxCoordValuation S.projectedUnitValuation a ≠ 0)
    (hR : S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4) (d : S.Dir) :
    S.w d (a 0 ^ 8 - a 2 ^ 8) = S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 := by
  have hy : S.projectedUnitValuation ((a 0 ^ 4 - a 2 ^ 4) ^ 2) = maxCoordValuation S.projectedUnitValuation a ^ 8 := by rw [map_pow, hR, ← pow_mul]
  rw [← map_pow]
  exact ext_sum_val_eq S a _ _ (a 0 ^ 4 * a 2 ^ 4 - a 2 ^ 4 * a 2 ^ 4) hN hy
    (Valuation.map_sub_le _ (projected_quartic_mul_le_max_coord_valuation_pow S a 0 2) (projected_quartic_mul_le_max_coord_valuation_pow S a 2 2))
    (by ring) d

theorem ext_quot_val_eq {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (hNonzero : ∀ i, a i ≠ 0) (e : F)
    (he : S.projectedUnitValuation e * maxCoordValuation S.projectedUnitValuation a ^ 8 = normalizedBracketSup D S.projectedUnitValuation a ∧ ∀ i j, i ≠ j → S.projectedUnitValuation (a i) = maxCoordValuation S.projectedUnitValuation a →
      S.projectedUnitValuation (a j) = maxCoordValuation S.projectedUnitValuation a → S.projectedUnitValuation (a i ^ 8 + a j ^ 8) = maxCoordValuation S.projectedUnitValuation a ^ 8 ∧
        S.projectedUnitValuation (derivativeBracket D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < normalizedBracketSup D S.projectedUnitValuation a)
    (i j : Fin 4) (hij : i ≠ j) (hiMax : S.projectedUnitValuation (a i) = maxCoordValuation S.projectedUnitValuation a) (hj0 : S.projectedUnitValuation (a j) = maxCoordValuation S.projectedUnitValuation a)
    (d : S.Dir) (hjMax : S.w d (a j) = maxCoordValuation (S.w d) a) (hIdentity20 : S.w d (a i) < maxCoordValuation (S.w d) a) :
    S.w d e * maxCoordValuation (S.w d) a ^ 8 * S.w d (a i) * maxCoordValuation (S.w d) a ≤
      normalizedBracketSup D (S.w d) a * maxCoordValuation (S.w d) a ^ 2 := by
  have hl := ext_pow_val_le S a e he i j hij hiMax hj0 d
  have hs : S.w d (a i ^ 8 + a j ^ 8) = maxCoordValuation (S.w d) a ^ 8 := by
    rw [Valuation.map_add_eq_of_lt_right, map_pow, hjMax]
    rw [map_pow, map_pow, hjMax]
    exact pow_lt_pow_left₀ hIdentity20 zero_le (by norm_num)
  have hN : maxCoordValuation (S.w d) a ≠ 0 := by rw [← hjMax]; simpa using hNonzero j
  have hComboBound : S.w d (derivativeBracket D a i j) =
      S.w d e * maxCoordValuation (S.w d) a ^ 8 * S.w d (a i) * maxCoordValuation (S.w d) a := by
    have hm : a i * a j ≠ 0 := mul_ne_zero (hNonzero i) (hNonzero j)
    rw [map_mul, hs] at hl
    rw [← div_mul_cancel₀ (derivativeBracket D a i j) hm, map_mul, ← hl, map_mul, hjMax]
    simp only [mul_assoc]
  rw [← hComboBound]
  unfold normalizedBracketSup
  rw [div_mul_cancel₀ _ (pow_ne_zero _ hN)]
  exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (derivativeBracket D a q.1 q.2))
    (Finset.mem_univ (i, j))


theorem step_quot_bound (translationBound2 : DyadicOcticApproximationBounds) (choiceAxiom : Choice) (nondegeneracy4 : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X)
    (ho : IsSelectionBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) (hB : X ^ 2 = normalizedBracketSup D S.projectedUnitValuation a ^ 4)
    (hO : ¬ ∀ i j, S.projectedUnitValuation (a i - a j) < maxCoordValuation S.projectedUnitValuation a)
    (hPairMax : ∀ i j, i ≠ j → max (S.projectedUnitValuation (a i)) (S.projectedUnitValuation (a j)) = maxCoordValuation S.projectedUnitValuation a)
    (hX : X = normalizedBracketSup D S.projectedUnitValuation a ^ 2) (hjm : normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a ≤ normalizedBracketSup D S.projectedUnitValuation a)
    (hCVarLe2 : ∀ k, chartBound5 D S.projectedUnitValuation S.δ0 (kleinFourPermute k a) ≤ S.projectedUnitValuation 2 * normalizedBracketSup D S.projectedUnitValuation a ^ 2)
    (h1 : S.projectedUnitValuation (a 0 ^ 4 - a 1 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4 ∧ S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4 ∧
      S.projectedUnitValuation (a 1 ^ 4 - a 2 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4)
    (e : F) (he : S.projectedUnitValuation e * maxCoordValuation S.projectedUnitValuation a ^ 8 = normalizedBracketSup D S.projectedUnitValuation a ∧ ∀ i j, i ≠ j → S.projectedUnitValuation (a i) = maxCoordValuation S.projectedUnitValuation a →
      S.projectedUnitValuation (a j) = maxCoordValuation S.projectedUnitValuation a → S.projectedUnitValuation (a i ^ 8 + a j ^ 8) = maxCoordValuation S.projectedUnitValuation a ^ 8 ∧
        S.projectedUnitValuation (derivativeBracket D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < normalizedBracketSup D S.projectedUnitValuation a)
    (d : S.Dir)
    (s : Bool)
    (hr : IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (1, s)))
    (hc : firstPairMaxRatio (S.w d) (selectedColumn a (algebraMap K F z) (1, s)) < 1)
    (hDataZ : primaryBoundSquared D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (1, s)) ≤ X ^ 2)
    (hSecondaryBound : secondaryBound D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (1, s)) ≤ S.w d 2 * X) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hNonzero := hs.ne
  obtain ⟨hValEqMax, hELe20⟩ := ext_prod_val_lt D (S.w d) a z hz (1, s)
  have hMaxNeZero3 : maxCoordValuation S.projectedUnitValuation a ≠ 0 :=
    (lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hNonzero 0)))
      (Finset.le_sup (f := fun k => S.projectedUnitValuation (a k)) (Finset.mem_univ 0))).ne'
  have hle : ∀ t, S.w d (a t) ≤ maxCoordValuation (S.w d) a := fun t =>
    Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ t)
  have hNormEq42 : maxCoordValuation (S.w d) a ≠ 0 :=
    (lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hNonzero 0))) (hle 0)).ne'
  have hDiffNeZero2 : a 0 ^ 4 - a 2 ^ 4 ≠ 0 := by
    intro h
    have h' := h1.2.1
    rw [h, map_zero] at h'
    exact hMaxNeZero3 ((pow_eq_zero_iff (by norm_num)).mp h'.symm)
  have hc' : max (S.w d (selectedColumn a (algebraMap K F z) (1, s) 0))
      (S.w d (selectedColumn a (algebraMap K F z) (1, s) 1)) < maxCoordValuation (S.w d) a := by
    have h' := hc
    unfold firstPairMaxRatio at h'
    rwa [hValEqMax, div_lt_one₀ (zero_lt_iff.mpr hNormEq42)] at h'
  obtain ⟨i, j, hij, hiMax, hj0, hjMax, hIdentity20, hMaxEq16, hbe⟩ : ∃ i j, i ≠ j ∧
      S.projectedUnitValuation (a i) = maxCoordValuation S.projectedUnitValuation a ∧ S.projectedUnitValuation (a j) = maxCoordValuation S.projectedUnitValuation a ∧
      S.w d (a j) = maxCoordValuation (S.w d) a ∧ S.w d (a i) < maxCoordValuation (S.w d) a ∧
      max (S.w d (selectedColumn a (algebraMap K F z) (1, s) 0))
        (S.w d (selectedColumn a (algebraMap K F z) (1, s) 1)) = S.w d (a i) ∧
      S.w d (octicDifference (selectedColumn a (algebraMap K F z) (1, s))) = S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 := by
    cases s
    · have e0 : selectedColumn a (algebraMap K F z) (1, false) 0 = a 0 := by simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates]
      have e1 : selectedColumn a (algebraMap K F z) (1, false) 1 = a 2 := by simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates]
      have hNormEighth : octicDifference (selectedColumn a (algebraMap K F z) (1, false)) = a 0 ^ 8 - a 2 ^ 8 := by
        simp [octicDifference, selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates]
      rw [e0, e1] at hc' ⊢
      rw [hNormEighth, dir_val_octic_sub_eq_sq_quartic_sub S a hMaxNeZero3 h1.2.1 d]
      obtain ⟨i, j, h⟩ := ext_quot_val_le S a hPairMax d 0                      2 1 3 (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)    (by decide)
        (by linear_combination hs.eq) hc'
      exact ⟨i, j, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, rfl⟩
    · have e0 : selectedColumn a (algebraMap K F z) (1, true) 0 = a 1 := by simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]
      have e1 : selectedColumn a (algebraMap K F z) (1, true) 1 = a 3 := by simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]
      have hNormEighth : octicDifference (selectedColumn a (algebraMap K F z) (1, true)) = a 0 ^ 8 - a 2 ^ 8 := by
        simp only [octicDifference, selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, if_true]
        simp
        linear_combination (-1 : F) * hs.eq
      rw [e0, e1] at hc' ⊢
      rw [hNormEighth, dir_val_octic_sub_eq_sq_quartic_sub S a hMaxNeZero3 h1.2.1 d]
      obtain ⟨i, j, h⟩ := ext_quot_val_le S a hPairMax d                       1 3 0 2 (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)   (by decide)
        (by linear_combination (-1 : F) * hs.eq) hc'
      exact ⟨i, j, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, rfl⟩
  have hPairLeX2 : octicPairingBoundTerm D (S.w d) (selectedColumn a (algebraMap K F z) (1, s)) ≤ X ^ 2 :=
    le_trans (by unfold primaryBoundSquared; exact le_max_of_le_left (le_max_right _ _)) hDataZ
  unfold octicPairingBoundTerm firstPairMaxRatio at hPairLeX2
  rw [hELe20, hValEqMax, hMaxEq16] at hPairLeX2
  have hnb : normalizedOcticDifference (S.w d) (selectedColumn a (algebraMap K F z) (1, s)) * maxCoordValuation (S.w d) a ^ 8 =
      S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 := by
    unfold normalizedOcticDifference
    rw [hValEqMax, div_mul_cancel₀ _ (pow_ne_zero _ hNormEq42), hbe]
  have h4 : S.w d 4 * S.w d (a i) ^ 8 ≤ S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 := by
    have h2 : S.projectedUnitValuation (2 : F) < 1 := by
      have := S.small
      exact_mod_cast this
    have hFourLt4 : S.projectedUnitValuation (4 : F) < 1 := by
      rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' h2.le) h2
    have hlt : S.projectedUnitValuation (4 * a i ^ 8) < S.projectedUnitValuation ((a 0 ^ 4 - a 2 ^ 4) ^ 2) := by
      rw [map_mul, map_pow, map_pow, hiMax, h1.2.1, ← pow_mul]
      exact mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ hMaxNeZero3)) hFourLt4
    have h' := charP_pow_val_lt S hlt d
    rw [map_mul, map_pow, map_pow] at h'
    exact h'.le
  have hFourthPowBound5 : ∀ x y : Fin 4, S.w d (a x ^ 4 - a y ^ 4) ≤ maxCoordValuation (S.w d) a ^ 4 := fun x y =>
    Valuation.map_sub_le _ (by rw [map_pow]; exact pow_le_pow_left₀ zero_le (hle x) 4)
      (by rw [map_pow]; exact pow_le_pow_left₀ zero_le (hle y) 4)
  have hm0 : S.w d (a i) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hNonzero i)
  have hr0 : S.w d (a 0 ^ 4 - a 2 ^ 4) ≠ 0 := (Valuation.ne_zero_iff _).mpr hDiffNeZero2
  have hValIneq := gamma_scaled_bound (S.w d e) (maxCoordValuation (S.w d) a) (S.w d (a i))
    (S.w d (a 0 ^ 4 - a 2 ^ 4)) (S.w d (a 0 ^ 4 - a 1 ^ 4)) (S.w d (a 1 ^ 4 - a 2 ^ 4))
    (normalizedBracketSup D (S.w d) a) (normalizedOcticDifference (S.w d) (selectedColumn a (algebraMap K F z) (1, s))) (S.w d 4) X hNormEq42 hm0 hr0
    (ext_quot_val_eq S a hNonzero e he i j hij hiMax hj0 d hjMax hIdentity20) hnb h4 hPairLeX2
    (hFourthPowBound5 0 1) (hFourthPowBound5 1 2) (hFourthPowBound5 0 2)
  simp only [map_mul, map_pow]
  exact hValIneq

theorem val_x_quot_le {F : Type} [Field F] (w : Valuation F Γ) (x y u v : F)
    (N : Γ) (h : x ^ 8 + y ^ 8 = u ^ 8 + v ^ 8) (hx : w x < N) (hy : w y < N) (hu : w u ≤ N)
    (hWitness : w v ≤ N) (hN : w u = N ∨ w v = N) : w u = N ∧ w v = N := by
  have hs : w (u ^ 8 + v ^ 8) < N ^ 8 := by
    rw [← h]
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
    · rw [map_pow]; exact pow_lt_pow_left₀ hx zero_le (by norm_num)
    · rw [map_pow]; exact pow_lt_pow_left₀ hy zero_le (by norm_num)
  rcases hN with hu' | hv'
  · refine ⟨hu', ?_⟩
    by_contra hNonzero
    have hlt : w (v ^ 8) < w (u ^ 8) := by
      rw [map_pow, map_pow, hu']
      exact pow_lt_pow_left₀ (lt_of_le_of_ne hWitness hNonzero) zero_le (by norm_num)
    rw [Valuation.map_add_eq_of_lt_left _ hlt, map_pow, hu'] at hs
    exact lt_irrefl _ hs
  · refine ⟨?_, hv'⟩
    by_contra hNonzero
    have hlt : w (u ^ 8) < w (v ^ 8) := by
      rw [map_pow, map_pow, hv']
      exact pow_lt_pow_left₀ (lt_of_le_of_ne hu hNonzero) zero_le (by norm_num)
    rw [Valuation.map_add_eq_of_lt_right _ hlt, map_pow, hv'] at hs
    exact lt_irrefl _ hs

theorem val_x_quot_lt {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N : Γ)
    (hx : w x < N) (hy : w y = N) : w (x ^ 4 - y ^ 4) = N ^ 4 ∧ w (y ^ 4 - x ^ 4) = N ^ 4 := by
  have h : w (x ^ 4) < w (y ^ 4) := by
    rw [map_pow, map_pow, hy]
    exact pow_lt_pow_left₀ hx zero_le (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [Valuation.map_sub_eq_of_lt_right _ h, map_pow, hy]
  · rw [Valuation.map_sub_eq_of_lt_left _ h, map_pow, hy]

theorem charP_quot_val_eq {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem p K F D) (a : Fin 4 → F) (i j : Fin 4) (N : Γ)
    (hij : max (S.projectedUnitValuation (a i)) (S.projectedUnitValuation (a j)) = N) (d : S.Dir) :
    ∃ c, (c = i ∨ c = j) ∧ S.projectedUnitValuation (a c) = N ∧ S.w d (a c) = max (S.w d (a i)) (S.w d (a j)) := by
  have hi : S.projectedUnitValuation (a i) ≤ N := by rw [← hij]; exact le_max_left _ _
  have hj : S.projectedUnitValuation (a j) ≤ N := by rw [← hij]; exact le_max_right _ _
  have hIOrJMax : S.projectedUnitValuation (a i) = N ∨ S.projectedUnitValuation (a j) = N := by
    rcases max_choice (S.projectedUnitValuation (a i)) (S.projectedUnitValuation (a j)) with e | e <;> rw [hij] at e
    · exact Or.inl e.symm
    · exact Or.inr e.symm
  rcases le_total (S.w d (a j)) (S.w d (a i)) with h | h
  · by_cases hx : S.projectedUnitValuation (a i) = N
    · exact ⟨i, Or.inl rfl, hx, (max_eq_left h).symm⟩
    · have hy := hIOrJMax.resolve_left hx
      have hlt : S.projectedUnitValuation (a i) < S.projectedUnitValuation (a j) := by rw [hy]; exact lt_of_le_of_ne hi hx
      exact absurd h (not_le.mpr (charP_pow_val_lt S hlt d))
  · by_cases hy : S.projectedUnitValuation (a j) = N
    · exact ⟨j, Or.inr rfl, hy, (max_eq_right h).symm⟩
    · have hx := hIOrJMax.resolve_right hy
      have hlt : S.projectedUnitValuation (a j) < S.projectedUnitValuation (a i) := by rw [hx]; exact lt_of_le_of_ne hj hy
      exact absurd h (not_le.mpr (charP_pow_val_lt S hlt d))

theorem ext_quot_ne_zero {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hNonzero : ∀ i, a i ≠ 0) (X : Γ)
    (hPairMax : ∀ i j, i ≠ j → max (S.projectedUnitValuation (a i)) (S.projectedUnitValuation (a j)) = maxCoordValuation S.projectedUnitValuation a)
    (hQ : S.projectedUnitValuation (a 1 ^ 4 - a 2 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4)
    (e : F) (he : S.projectedUnitValuation e * maxCoordValuation S.projectedUnitValuation a ^ 8 = normalizedBracketSup D S.projectedUnitValuation a ∧ ∀ i j, i ≠ j → S.projectedUnitValuation (a i) = maxCoordValuation S.projectedUnitValuation a →
      S.projectedUnitValuation (a j) = maxCoordValuation S.projectedUnitValuation a → S.projectedUnitValuation (a i ^ 8 + a j ^ 8) = maxCoordValuation S.projectedUnitValuation a ^ 8 ∧
        S.projectedUnitValuation (derivativeBracket D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < normalizedBracketSup D S.projectedUnitValuation a)
    (d : S.Dir) (c1 c2 t1 t2 : Fin 4)
    (hidx : c1 = 0 ∧ c2 = 3 ∧ t1 = 1 ∧ t2 = 2 ∨ c1 = 2 ∧ c2 = 1 ∧ t1 = 0 ∧ t2 = 3)
    (hc : max (S.w d (a c1)) (S.w d (a c2)) < maxCoordValuation (S.w d) a)
    (hpos : normalizedBracketSup D (S.w d) a ^ 4 * (S.w d (a 1 ^ 8 + a 2 ^ 8) / maxCoordValuation (S.w d) a ^ 8) ^ 2 /
      ((max (S.w d (a c1)) (S.w d (a c2)) / maxCoordValuation (S.w d) a) ^ 4 *
        max (S.w d (a 1 ^ 8 + a 2 ^ 8) / maxCoordValuation (S.w d) a ^ 8)
          (S.w d 4 * (max (S.w d (a c1)) (S.w d (a c2)) / maxCoordValuation (S.w d) a) ^ 8)) ≤ X ^ 2) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hMaxNeZero3 : maxCoordValuation S.projectedUnitValuation a ≠ 0 :=
    (lt_of_lt_of_le (zero_lt_iff.mpr (by simpa using hNonzero 0))
      (Finset.le_sup (f := fun k => S.projectedUnitValuation (a k)) (Finset.mem_univ 0))).ne'
  have hNormEq42 : maxCoordValuation (S.w d) a ≠ 0 :=
    (lt_of_lt_of_le (zero_lt_iff.mpr (by simpa using hNonzero 0))
      (Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ 0))).ne'
  have hLeMax : ∀ i, S.w d (a i) ≤ maxCoordValuation (S.w d) a := fun i =>
    Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ i)
  have hc1 : S.w d (a c1) < maxCoordValuation (S.w d) a := lt_of_le_of_lt (le_max_left _ _) hc
  have hSelectEq2 : S.w d (a c2) < maxCoordValuation (S.w d) a := lt_of_le_of_lt (le_max_right _ _) hc
  obtain ⟨i0, -, hiMax⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun k => S.w d (a k))
  have hMaxAttained2 : maxCoordValuation (S.w d) a = S.w d (a i0) := hiMax
  have hBound158 : ∀ i, i = c1 ∨ i = c2 ∨ i = t1 ∨ i = t2 := by
    rcases hidx with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> intro i <;> fin_cases i <;>
      decide
  have hN' : S.w d (a t1) = maxCoordValuation (S.w d) a ∨ S.w d (a t2) = maxCoordValuation (S.w d) a := by
    rcases hBound158 i0 with h | h | h | h <;> subst h
    · exact absurd hMaxAttained2.symm (ne_of_lt hc1)
    · exact absurd hMaxAttained2.symm (ne_of_lt hSelectEq2)
    · exact Or.inl hMaxAttained2.symm
    · exact Or.inr hMaxAttained2.symm
  have heq' : a c1 ^ 8 + a c2 ^ 8 = a t1 ^ 8 + a t2 ^ 8 := by
    rcases hidx with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact heq
    · linear_combination -heq
  obtain ⟨hDeltaLt3, hWitnessSpec⟩ := val_x_quot_le (S.w d) _ _ _ _ _ heq' hc1 hSelectEq2 (hLeMax t1)
    (hLeMax t2) hN'
  have hPR : S.w d (a 0 ^ 4 - a 1 ^ 4) = maxCoordValuation (S.w d) a ^ 4 ∧
      S.w d (a 0 ^ 4 - a 2 ^ 4) = maxCoordValuation (S.w d) a ^ 4 := by
    rcases hidx with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact ⟨(val_x_quot_lt _ _ _ _ hc1 hDeltaLt3).1,
        (val_x_quot_lt _ _ _ _ hc1 hWitnessSpec).1⟩
    · exact ⟨(val_x_quot_lt _ _ _ _ hSelectEq2 hDeltaLt3).2,
        (val_x_quot_lt _ _ _ _ hc1 hDeltaLt3).2⟩
  have hC12Ne : c1 ≠ c2 := by rcases hidx with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> decide
  have hT12Ne : t1 ≠ t2 := by rcases hidx with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> decide
  obtain ⟨c, hcMem, hc0, hcd⟩ := charP_quot_val_eq S a c1 c2 _ (hPairMax c1 c2 hC12Ne) d
  obtain ⟨t, htm, hNeZero99, -⟩ := charP_quot_val_eq S a t1 t2 _ (hPairMax t1 t2 hT12Ne) d
  have hct : c ≠ t := by
    rcases hidx with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
      rcases hcMem with rfl | rfl <;> rcases htm with rfl | rfl <;> decide
  have htd : S.w d (a t) = maxCoordValuation (S.w d) a := by rcases htm with rfl | rfl <;> assumption
  set M := max (S.w d (a c1)) (S.w d (a c2)) with hMDef
  set maxVal2 := maxCoordValuation (S.w d) a with hMaxDef3
  have hM : M ≠ 0 := by rw [← hcd]; simpa using hNonzero c
  have hCoordCLt : S.w d (a c) < maxVal2 := by rw [hcd]; exact hc
  have hMulLe33 : S.w d (a c ^ 8) < S.w d (a t ^ 8) := by
    rw [map_pow, map_pow, htd]; exact pow_lt_pow_left₀ hCoordCLt zero_le (by norm_num)
  have hsum : S.w d (a c ^ 8 + a t ^ 8) = maxVal2 ^ 8 := by
    rw [Valuation.map_add_eq_of_lt_right _ hMulLe33, map_pow, htd]
  have hl := ext_pow_val_le S a e he c t hct hc0 hNeZero99 d
  rw [map_mul, hsum, map_div₀, map_mul, hcd, htd] at hl
  have hComboBound : S.w d (derivativeBracket D a c t) = S.w d e * maxVal2 ^ 8 * (M * maxVal2) := by
    rw [hl, div_mul_cancel₀ _ (mul_ne_zero hM hNormEq42)]
  have hep : S.w d e * maxVal2 ^ 7 * M ≤ normalizedBracketSup D (S.w d) a := by
    have h' : S.w d e * maxVal2 ^ 7 * M = S.w d (derivativeBracket D a c t) / maxVal2 ^ 2 := by
      rw [hComboBound]; field_simp
    rw [h']
    unfold normalizedBracketSup
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul'
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (derivativeBracket D a q.1 q.2))
        (Finset.mem_univ (c, t))) le_rfl
  have hnb := ext_sum_val_ne S a heq hMaxNeZero3 hQ 1 2 (Or.inl ⟨rfl, rfl⟩) d
  have hDiffNe : a 1 ^ 4 - a 2 ^ 4 ≠ 0 := by
    intro h0; rw [h0, map_zero] at hQ; exact pow_ne_zero 4 hMaxNeZero3 hQ.symm
  have hValDiffNeZero : S.w d (a 1 ^ 4 - a 2 ^ 4) ≠ 0 := by simpa using hDiffNe
  have h4 : S.projectedUnitValuation (4 : F) < 1 := by
    have h2 : S.projectedUnitValuation (2 : F) < 1 := by have := S.small; exact_mod_cast this
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' h2.le) h2
  have hFourLtSq : S.projectedUnitValuation (4 * a c ^ 8) < S.projectedUnitValuation ((a 1 ^ 4 - a 2 ^ 4) ^ 2) := by
    rw [map_mul, map_pow, map_pow, hc0, hQ, ← pow_mul]
    exact mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ hMaxNeZero3)) h4
  have hdir := charP_pow_val_lt S hFourLtSq d
  rw [map_mul, map_pow, map_pow, hcd] at hdir
  have hmax : max (S.w d (a 1 ^ 8 + a 2 ^ 8) / maxVal2 ^ 8) (S.w d 4 * (M / maxVal2) ^ 8) =
      S.w d (a 1 ^ 8 + a 2 ^ 8) / maxVal2 ^ 8 := by
    refine max_eq_left ?_
    rw [hnb, div_pow, ← mul_div_assoc, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul' hdir.le le_rfl
  rw [hmax, hnb] at hpos
  have hIdentity20 : (S.w d e * maxVal2 ^ 7 * M) ^ 4 * (S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 / maxVal2 ^ 8) ^ 2 /
      ((M / maxVal2) ^ 4 * (S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 / maxVal2 ^ 8)) =
      (S.w d e ^ 2 * (maxVal2 ^ 4) ^ 2 * maxVal2 ^ 4 * S.w d (a 1 ^ 4 - a 2 ^ 4)) ^ 2 := by
    field_simp
  have hle : (S.w d e ^ 2 * (maxVal2 ^ 4) ^ 2 * maxVal2 ^ 4 * S.w d (a 1 ^ 4 - a 2 ^ 4)) ^ 2 ≤ X ^ 2 := by
    rw [← hIdentity20]
    refine le_trans ?_ hpos
    rw [div_eq_mul_inv, div_eq_mul_inv (normalizedBracketSup D (S.w d) a ^ 4 * _)]
    exact mul_le_mul' (mul_le_mul' (pow_le_pow_left' hep 4) le_rfl) le_rfl
  have hG := (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp hle
  have e1 : S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) =
      S.w d e ^ 2 * (maxVal2 ^ 4) ^ 2 * maxVal2 ^ 4 * S.w d (a 1 ^ 4 - a 2 ^ 4) := by
    simp only [map_mul, map_pow, hPR.1, hPR.2]
  have e2 : S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) =
      S.w d e ^ 2 * (maxVal2 ^ 4) ^ 2 * maxVal2 ^ 4 * S.w d (a 1 ^ 4 - a 2 ^ 4) := by
    simp only [map_mul, map_pow, hPR.1, hPR.2]; ac_rfl
  exact ⟨e1 ▸ hG, e2 ▸ hG⟩

theorem step_ne_zero (translationBound2 : DyadicOcticApproximationBounds) (choiceAxiom : Choice) (nondegeneracy4 : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X)
    (ho : IsSelectionBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) (hB : X ^ 2 = normalizedBracketSup D S.projectedUnitValuation a ^ 4)
    (hO : ¬ ∀ i j, S.projectedUnitValuation (a i - a j) < maxCoordValuation S.projectedUnitValuation a)
    (hPairMax : ∀ i j, i ≠ j → max (S.projectedUnitValuation (a i)) (S.projectedUnitValuation (a j)) = maxCoordValuation S.projectedUnitValuation a)
    (hX : X = normalizedBracketSup D S.projectedUnitValuation a ^ 2) (hjm : normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a ≤ normalizedBracketSup D S.projectedUnitValuation a)
    (hCVarLe2 : ∀ k, chartBound5 D S.projectedUnitValuation S.δ0 (kleinFourPermute k a) ≤ S.projectedUnitValuation 2 * normalizedBracketSup D S.projectedUnitValuation a ^ 2)
    (h1 : S.projectedUnitValuation (a 0 ^ 4 - a 1 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4 ∧ S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4 ∧
      S.projectedUnitValuation (a 1 ^ 4 - a 2 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4)
    (e : F) (he : S.projectedUnitValuation e * maxCoordValuation S.projectedUnitValuation a ^ 8 = normalizedBracketSup D S.projectedUnitValuation a ∧ ∀ i j, i ≠ j → S.projectedUnitValuation (a i) = maxCoordValuation S.projectedUnitValuation a →
      S.projectedUnitValuation (a j) = maxCoordValuation S.projectedUnitValuation a → S.projectedUnitValuation (a i ^ 8 + a j ^ 8) = maxCoordValuation S.projectedUnitValuation a ^ 8 ∧
        S.projectedUnitValuation (derivativeBracket D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < normalizedBracketSup D S.projectedUnitValuation a)
    (d : S.Dir)
    (s : Bool)
    (hr : IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (2, s)))
    (hc : firstPairMaxRatio (S.w d) (selectedColumn a (algebraMap K F z) (2, s)) < 1)
    (hDataZ : primaryBoundSquared D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (2, s)) ≤ X ^ 2)
    (hSecondaryBound : secondaryBound D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (2, s)) ≤ S.w d 2 * X) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hu : S.w d (algebraMap K F z) = 1 := val_zeta_eq_of _ hz'
  obtain ⟨hnA, hep⟩ := ext_prod_val_lt D (S.w d) a z hz (2, s)
  have hpos : octicPairingBoundTerm D (S.w d) (selectedColumn a (algebraMap K F z) (2, s)) ≤ X ^ 2 :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hDataZ
  unfold octicPairingBoundTerm at hpos
  rw [hep] at hpos
  have hNormEq42 : maxCoordValuation (S.w d) a ≠ 0 :=
    (lt_of_lt_of_le (zero_lt_iff.mpr (by simpa using hs.ne 0))
      (Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ 0))).ne'
  cases s
  · have hBaseLe14 : selectedColumn a (algebraMap K F z) (2, false) 0 = a 0 := by simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates]
    have hb1 : selectedColumn a (algebraMap K F z) (2, false) 1 = algebraMap     K F z * a 3 := by
      simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates]
    have hbe : a 0 ^ 8 - (algebraMap K F z * a 3) ^ 8 = a 1 ^ 8 +         a 2 ^ 8 := by
      rw [mul_pow, hz']; linear_combination hs.eq
    have hem : firstPairMaxRatio (S.w d) (selectedColumn a (algebraMap K F z) (2, false)) =
        max (S.w d (a 0)) (S.w d (a 3)) / maxCoordValuation (S.w d) a := by
      unfold firstPairMaxRatio; rw [hBaseLe14, hb1, map_mul, hu, one_mul, hnA]
    have hnb : normalizedOcticDifference (S.w d) (selectedColumn a (algebraMap K F z) (2, false)) =
        S.w d (a 1 ^ 8 + a 2 ^ 8) / maxCoordValuation (S.w d) a ^ 8 := by
      unfold normalizedOcticDifference octicDifference; rw [hBaseLe14, hb1, hbe, hnA]
    rw [hem, hnb] at hpos
    rw [hem] at hc
    exact ext_quot_ne_zero S a hs.eq hs.ne X hPairMax h1.2.2                        e he d 0 3 1 2
      (Or.inl ⟨rfl, rfl, rfl, rfl⟩) ((div_lt_one₀ (zero_lt_iff.mpr        hNormEq42)).mp hc) hpos
  · have hBaseLe14 : selectedColumn a (algebraMap K F z) (2, true) 0 = a 2 := by simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]
    have hb1 : selectedColumn a (algebraMap K F z) (2, true) 1 = algebraMap     K F z * a 1 := by
      simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]
    have hbe : a 2 ^ 8 - (algebraMap K F z * a 1) ^ 8 = a 1 ^ 8          + a 2 ^ 8 := by
      rw [mul_pow, hz']; ring
    have hem : firstPairMaxRatio (S.w d) (selectedColumn a (algebraMap K F z) (2, true)) =
        max (S.w d (a 2)) (S.w d (a 1)) / maxCoordValuation (S.w d) a := by
      unfold firstPairMaxRatio; rw [hBaseLe14, hb1, map_mul, hu, one_mul, hnA]
    have hnb : normalizedOcticDifference (S.w d) (selectedColumn a (algebraMap K F z) (2, true)) =
        S.w d (a 1 ^ 8 + a 2 ^ 8) / maxCoordValuation (S.w d) a ^ 8 := by
      unfold normalizedOcticDifference octicDifference; rw [hBaseLe14, hb1, hbe, hnA]
    rw [hem, hnb] at hpos
    rw [hem] at hc
    exact ext_quot_ne_zero S a hs.eq hs.ne X hPairMax h1.2.2                       e he d 2 1 0 3
      (Or.inr ⟨rfl, rfl, rfl, rfl⟩) ((div_lt_one₀ (zero_lt_iff.mpr       hNormEq42)).mp hc) hpos

theorem val_x_ne_zero {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N : Γ)
    (hm : max (w x) (w y) = N) (h : w (x ^ 8 - y ^ 8) < N ^ 8) : w x = N ∧ w y = N := by
  have hx : w x ≤ N := hm ▸ le_max_left _ _
  have hy : w y ≤ N := hm ▸ le_max_right _ _
  rcases max_choice (w x) (w y) with e | e <;> rw [hm] at e
  · refine ⟨e.symm, le_antisymm hy (not_lt.mp fun hlt => ?_)⟩
    have hMulLe33 : w (y ^ 8) < w (x ^ 8) := by
      rw [map_pow, map_pow, ← e]; exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left _ hMulLe33, map_pow, ← e] at h
    exact lt_irrefl _ h
  · refine ⟨le_antisymm hx (not_lt.mp fun hlt => ?_), e.symm⟩
    have hMulLe33 : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow, ← e]; exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right _ hMulLe33, map_pow, ← e] at h
    exact lt_irrefl _ h

theorem val_c_ne_zero {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (hN : maxCoordValuation w c ≠ 0) (h : ¬ firstPairMaxRatio w c < 1) : max (w (c 0)) (w (c 1)) = maxCoordValuation w c := by
  have h0 : w (c 0) ≤ maxCoordValuation w c := Finset.le_sup (f := fun k => w (c k)) (Finset.mem_univ 0)
  have h1 : w (c 1) ≤ maxCoordValuation w c := Finset.le_sup (f := fun k => w (c k)) (Finset.mem_univ 1)
  refine le_antisymm (max_le h0 h1) (not_lt.mp fun hlt => h ?_)
  unfold firstPairMaxRatio
  exact (div_lt_one₀ (zero_lt_iff.mpr hN)).mpr hlt

theorem dim_pow_nsmul {γ : Γ} (h : γ ≠ 0) (n : ℕ) : size2 (γ ^ n) = n * size2 γ := by
  induction n with
  | zero => simp [size2]; rfl
  | succ n ih =>
    rw [pow_succ, (ord_mul2 (pow_ne_zero n h) h).2, ih]
    push_cast; ring

theorem ext_unit_val_eq {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (a b : Fin 4 → F) (δ : F → F) (X : Γ)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hNonzero : ∀ i, a i ≠ 0)
    (hP0 : a 0 ^ 4 - a 1 ^ 4 ≠ 0) (h2 : (2 : F) ≠ 0)
    (hPairMax : ∀ i j, i ≠ j → max (S.projectedUnitValuation (a i)) (S.projectedUnitValuation (a j)) = maxCoordValuation S.projectedUnitValuation a)
    (h1 : S.projectedUnitValuation (a 0 ^ 4 - a 1 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4 ∧ S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4 ∧
      S.projectedUnitValuation (a 1 ^ 4 - a 2 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4)
    (e : F) (he : S.projectedUnitValuation e * maxCoordValuation S.projectedUnitValuation a ^ 8 = normalizedBracketSup D S.projectedUnitValuation a ∧ ∀ i j, i ≠ j → S.projectedUnitValuation (a i) = maxCoordValuation S.projectedUnitValuation a →
      S.projectedUnitValuation (a j) = maxCoordValuation S.projectedUnitValuation a → S.projectedUnitValuation (a i ^ 8 + a j ^ 8) = maxCoordValuation S.projectedUnitValuation a ^ 8 ∧
        S.projectedUnitValuation (derivativeBracket D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < normalizedBracketSup D S.projectedUnitValuation a)
    (d : S.Dir)
    (hcFirst : max (S.w d (a 0)) (S.w d (a 1)) = maxCoordValuation (S.w d) a)
    (hcSecond : max (S.w d (a 2)) (S.w d (a 3)) = maxCoordValuation (S.w d) a)
    (hbe : S.w d (a 0 ^ 8 - a 1 ^ 8) < maxCoordValuation (S.w d) a ^ 8)
    (hDataZ : primaryBoundSquared D (S.w d) δ b ≤ X ^ 2) (hFactorEqOne : firstPairMaxRatio (S.w d) b = 1)
    (hNormEq16 : normalizedOcticDifference (S.w d) b = S.w d (a 0 ^ 8 - a 1 ^ 8) / maxCoordValuation (S.w d) a ^ 8)
    (hOrderEq29 : normalizedBracketPairMax D (S.w d) b =
      max (S.w d (derivativeBracket D a 0 1)) (S.w d (derivativeBracket D a 2 3)) / maxCoordValuation (S.w d) a ^ 2)
    (hMaxAux3 : normalizedBracketSup D (S.w d) b = normalizedBracketSup D (S.w d) a)
    (hoff : ¬ (S.w d (a 0 ^ 4 - a 1 ^ 4) < maxCoordValuation (S.w d) a ^ 4 ∧
      S.w d (a 0 ^ 4 - a 2 ^ 4) < maxCoordValuation (S.w d) a ^ 4 ∧
      S.w d (a 1 ^ 4 - a 2 ^ 4) < maxCoordValuation (S.w d) a ^ 4)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hMaxNeZero3 : maxCoordValuation S.projectedUnitValuation a ≠ 0 := by
    have : S.projectedUnitValuation (a 0) ≤ maxCoordValuation S.projectedUnitValuation a :=
      Finset.le_sup (f := fun k => S.projectedUnitValuation (a k)) (Finset.mem_univ 0)
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (by simpa using hNonzero 0)) this)
  have hEighthLt : S.w d (a 2 ^ 8 - a 3 ^ 8) < maxCoordValuation (S.w d) a ^ 8 := by
    rw [show a 2 ^ 8 - a 3 ^ 8 = a 0 ^ 8 - a 1 ^ 8 by linear_combination -heq]
    exact hbe
  obtain ⟨hFirstNe, hFirstVal⟩ := val_x_ne_zero (S.w d) _ _ _ hcFirst hbe
  obtain ⟨hSecondNe, hSecondVal⟩ := val_x_ne_zero (S.w d) _ _ _ hcSecond hEighthLt
  have hBound158 : ∀ i, S.w d (a i) = maxCoordValuation (S.w d) a := fun i => by fin_cases i <;> assumption
  have hN : maxCoordValuation (S.w d) a ≠ 0 := by rw [← hFirstNe]; simpa using hNonzero 0
  have hMaxPowPos3 : 0 < maxCoordValuation (S.w d) a := zero_lt_iff.mpr hN
  have hDimOne : size2 (1 : Γ) = 0 := by simp [size2]; rfl
  obtain ⟨⟨i0, maxIndex6, -, hiMax, -⟩, -, -⟩ := val_a_mul_b_le S.projectedUnitValuation a hPairMax
  have hDimMaxEq : size2 (maxCoordValuation (S.w d) a) = size2 (maxCoordValuation S.projectedUnitValuation a) := by rw [← hBound158 i0, ← hiMax, S.size]
  have hp0 : S.w d (a 0 ^ 4 - a 1 ^ 4) ≠ 0 := by simpa using hP0
  have hDimDiff01 : size2 (S.w d (a 0 ^ 4 - a 1 ^ 4)) = 4 * size2 (maxCoordValuation (S.w d) a) := by
    rw [S.size, h1.1, dim_pow_nsmul hMaxNeZero3, hDimMaxEq]; norm_num
  have hTwoSmall2 : S.w d 2 ≠ 0 := by simpa using h2
  have hDimTwoNeg : size2 (S.w d 2) < 0 := by
    have hs : S.projectedUnitValuation 2 < S.projectedUnitValuation 1 := by
      have := S.small
      rw [map_one]
      exact_mod_cast this
    have := size_projected_lt_of_projected_lt S h2 one_ne_zero hs
    rw [S.size]
    rwa [map_one, hDimOne] at this
  have hTwoA1Lt : S.w d (2 * a 1 ^ 4) < S.w d (a 0 ^ 4 - a 1 ^ 4) := by
    have hne2 : S.w d (2 * a 1 ^ 4) ≠ 0 := by
      rw [map_mul, map_pow]; exact mul_ne_zero hTwoSmall2 (pow_ne_zero 4 (by simpa using hNonzero 1))
    apply ne_of_dim_lt hne2 hp0
    rw [map_mul, map_pow, hBound158 1, (ord_mul2 hTwoSmall2 (pow_ne_zero 4 hN)).2,
      dim_pow_nsmul hN, hDimDiff01]
    push_cast
    linarith
  have hDiff8Eq : S.w d (a 0 ^ 8 - a 1 ^ 8) = S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 := by
    rw [show a 0 ^ 8 - a 1 ^ 8 = (a 0 ^ 4 - a 1 ^ 4) * ((a 0 ^ 4 - a 1 ^ 4) + 2 * a 1 ^ 4) by ring,
      map_mul, Valuation.map_add_eq_of_lt_left _ hTwoA1Lt, sq]
  have hDiffFourthLe : S.w d (a 0 ^ 4 - a 1 ^ 4) < maxCoordValuation (S.w d) a ^ 4 := by
    have : S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 < (maxCoordValuation (S.w d) a ^ 4) ^ 2 := by
      rw [← hDiff8Eq, ← pow_mul]; exact hbe
    exact lt_of_pow_lt_pow_left₀ 2 zero_le this
  have hL : ∀ i j, S.w d (derivativeBracket D a i j / (a i * a j)) = S.w d (derivativeBracket D a i j) / maxCoordValuation (S.w d) a ^ 2 :=
    fun i j => by rw [map_div₀, map_mul, hBound158, hBound158, sq]
  have hN2 : 0 < maxCoordValuation (S.w d) a ^ 2 := zero_lt_iff.mpr (pow_ne_zero 2 hN)
  have hNormalizedComboLe : ∀ i j, S.w d (derivativeBracket D a i j / (a i * a j)) ≤ normalizedBracketSup D (S.w d) a := fun i j => by
    rw [hL]
    exact (div_le_div_iff_of_pos_right hN2).mpr
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (derivativeBracket D a q.1 q.2))
        (Finset.mem_univ (i, j)))
  obtain ⟨⟨i, j, hij, hi, hj⟩, ⟨k, l, hPermCoord, hk, hl⟩, ⟨m, n, hmn, hm, hn⟩⟩ :=
    val_a_mul_b_le S.projectedUnitValuation a hPairMax
  have hijNe : i ≠ j := by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hklNe : k ≠ l := by rcases hPermCoord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hmnNe : m ≠ n := by rcases hmn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hExtValLe := ext_pow_val_le S a e he i j hijNe hi hj d
  have lR := ext_pow_val_le S a e he k l hklNe hk hl d
  have hExtMN := ext_pow_val_le S a e he m n hmnNe hm hn d
  rw [map_mul, dir_val_octic_add_eq_sq_first_pair S a heq hMaxNeZero3 h1.1 i j hij d] at hExtValLe
  rw [map_mul, dir_val_octic_add_eq_sq_cross_pair S a heq hMaxNeZero3 h1.2.1 k l hPermCoord d] at lR
  rw [map_mul, ext_sum_val_ne S a heq hMaxNeZero3 h1.2.2 m n hmn d] at hExtMN
  have hDiffLe9 : S.w d (a 0 ^ 4 - a 2 ^ 4) ≤ maxCoordValuation (S.w d) a ^ 4 :=
    Valuation.map_sub_le _ (by rw [map_pow, hBound158]) (by rw [map_pow, hBound158])
  have hq4 : S.w d (a 1 ^ 4 - a 2 ^ 4) ≤ maxCoordValuation (S.w d) a ^ 4 :=
    Valuation.map_sub_le _ (by rw [map_pow, hBound158]) (by rw [map_pow, hBound158])
  have hMax4Sq : (maxCoordValuation (S.w d) a ^ 4) ^ 2 = maxCoordValuation (S.w d) a ^ 8 := by rw [← pow_mul]
  have hBoundNeZero : S.w d e * maxCoordValuation (S.w d) a ^ 8 ≤ normalizedBracketSup D (S.w d) a := by
    by_cases hr : S.w d (a 0 ^ 4 - a 2 ^ 4) < maxCoordValuation (S.w d) a ^ 4
    · have hq : S.w d (a 1 ^ 4 - a 2 ^ 4) = maxCoordValuation (S.w d) a ^ 4 :=
        le_antisymm hq4 (not_lt.mp fun hq => hoff ⟨hDiffFourthLe, hr, hq⟩)
      rw [hq, hMax4Sq] at hExtMN
      rw [hExtMN]; exact hNormalizedComboLe m n
    · have hr' : S.w d (a 0 ^ 4 - a 2 ^ 4) = maxCoordValuation (S.w d) a ^ 4 := le_antisymm hDiffLe9 (not_lt.mp hr)
      rw [hr', hMax4Sq] at lR
      rw [lR]; exact hNormalizedComboLe k l
  unfold primaryBoundSquared at hDataZ
  have hA := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hDataZ
  have hB := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hDataZ
  rw [hOrderEq29, hMaxAux3] at hA
  unfold octicPairingBoundTerm at hB
  rw [hMaxAux3, hFactorEqOne, hNormEq16, hDiff8Eq] at hB
  simp only [one_pow, one_mul, mul_one] at hB
  have hMaxEighthPos : maxCoordValuation (S.w d) a ^ 8 ≠ 0 := pow_ne_zero 8 hN
  have hRatioNeZero4 : S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 / maxCoordValuation (S.w d) a ^ 8 ≠ 0 :=
    div_ne_zero (pow_ne_zero 2 hp0) hMaxEighthPos
  have hCancelNormPow : S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 / maxCoordValuation (S.w d) a ^ 8 * maxCoordValuation (S.w d) a ^ 8 =
      S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 := div_mul_cancel₀ _ hMaxEighthPos
  have h4 : S.w d 4 < S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 / maxCoordValuation (S.w d) a ^ 8 := by
    have hSqSq2 : (4 : F) = 2 * 2 := by norm_num
    rw [hSqSq2, map_mul]
    apply ne_of_dim_lt (mul_ne_zero hTwoSmall2 hTwoSmall2) hRatioNeZero4
    have hx := (ord_mul2 hRatioNeZero4 hMaxEighthPos).2
    rw [hCancelNormPow, dim_pow_nsmul hp0, dim_pow_nsmul hN, hDimDiff01] at hx
    rw [(ord_mul2 hTwoSmall2 hTwoSmall2).2]
    push_cast at hx
    linarith
  rw [max_eq_left (le_of_lt h4), sq (S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 / maxCoordValuation (S.w d) a ^ 8),
    ← mul_assoc, mul_div_cancel_right₀ _ hRatioNeZero4] at hB
  have hComboLe4 : S.w d (derivativeBracket D a i j / (a i * a j)) ≤
      max (S.w d (derivativeBracket D a 0 1)) (S.w d (derivativeBracket D a 2 3)) / maxCoordValuation (S.w d) a ^ 2 := by
    rw [hL]
    refine (div_le_div_iff_of_pos_right hN2).mpr ?_
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hDigitLe : S.w d (derivativeBracket D a i j / (a i * a j)) ≤
      S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 / maxCoordValuation (S.w d) a ^ 8 * normalizedBracketSup D (S.w d) a := by
    rw [← hExtValLe]
    calc S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2
        = S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 / maxCoordValuation (S.w d) a ^ 8 * (S.w d e * maxCoordValuation (S.w d) a ^ 8) := by
          rw [mul_left_comm, hCancelNormPow]
      _ ≤ _ := mul_le_mul' le_rfl hBoundNeZero
  refine ext_root_e_bound S a heq hMaxNeZero3 X h1 e he d i j k l m n hij hPermCoord hmn hi hj hk hl hm hn
    ?_ ?_
  · calc S.w d (derivativeBracket D a i j / (a i * a j)) ^ 2 * S.w d (derivativeBracket D a k l / (a k * a l)) *
          S.w d (derivativeBracket D a m n / (a m * a n))
        ≤ (max (S.w d (derivativeBracket D a 0 1)) (S.w d (derivativeBracket D a 2 3)) / maxCoordValuation (S.w d) a ^ 2) ^ 2 *
          normalizedBracketSup D (S.w d) a * normalizedBracketSup D (S.w d) a :=
          mul_le_mul' (mul_le_mul' (pow_le_pow_left' hComboLe4 2) (hNormalizedComboLe k l)) (hNormalizedComboLe m n)
      _ = _ := by rw [mul_pow, sq (normalizedBracketSup D (S.w d) a), mul_assoc]
      _ ≤ X ^ 2 := hA
  · calc S.w d (derivativeBracket D a i j / (a i * a j)) * S.w d (derivativeBracket D a k l / (a k * a l)) ^ 2 *
          S.w d (derivativeBracket D a m n / (a m * a n))
        ≤ S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 / maxCoordValuation (S.w d) a ^ 8 * normalizedBracketSup D (S.w d) a *
          normalizedBracketSup D (S.w d) a ^ 2 * normalizedBracketSup D (S.w d) a :=
          mul_le_mul' (mul_le_mul' hDigitLe (pow_le_pow_left' (hNormalizedComboLe k l) 2)) (hNormalizedComboLe m n)
      _ = normalizedBracketSup D (S.w d) a ^ 4 * (S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 / maxCoordValuation (S.w d) a ^ 8) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ X ^ 2 := hB


theorem step_unit_bound (translationBound2 : DyadicOcticApproximationBounds) (choiceAxiom : Choice) (nondegeneracy4 : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X)
    (ho : IsSelectionBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) (hB : X ^ 2 = normalizedBracketSup D S.projectedUnitValuation a ^ 4)
    (hO : ¬ ∀ i j, S.projectedUnitValuation (a i - a j) < maxCoordValuation S.projectedUnitValuation a)
    (hPairMax : ∀ i j, i ≠ j → max (S.projectedUnitValuation (a i)) (S.projectedUnitValuation (a j)) = maxCoordValuation S.projectedUnitValuation a)
    (hX : X = normalizedBracketSup D S.projectedUnitValuation a ^ 2) (hjm : normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a ≤ normalizedBracketSup D S.projectedUnitValuation a)
    (hCVarLe2 : ∀ k, chartBound5 D S.projectedUnitValuation S.δ0 (kleinFourPermute k a) ≤ S.projectedUnitValuation 2 * normalizedBracketSup D S.projectedUnitValuation a ^ 2)
    (h1 : S.projectedUnitValuation (a 0 ^ 4 - a 1 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4 ∧ S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4 ∧
      S.projectedUnitValuation (a 1 ^ 4 - a 2 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4)
    (e : F) (he : S.projectedUnitValuation e * maxCoordValuation S.projectedUnitValuation a ^ 8 = normalizedBracketSup D S.projectedUnitValuation a ∧ ∀ i j, i ≠ j → S.projectedUnitValuation (a i) = maxCoordValuation S.projectedUnitValuation a →
      S.projectedUnitValuation (a j) = maxCoordValuation S.projectedUnitValuation a → S.projectedUnitValuation (a i ^ 8 + a j ^ 8) = maxCoordValuation S.projectedUnitValuation a ^ 8 ∧
        S.projectedUnitValuation (derivativeBracket D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < normalizedBracketSup D S.projectedUnitValuation a)
    (d : S.Dir)
    (s : Bool)
    (hr : IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (0, s)))
    (hc : ¬ firstPairMaxRatio (S.w d) (selectedColumn a (algebraMap K F z) (0, s)) < 1)
    (hDataZ : primaryBoundSquared D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (0, s)) ≤ X ^ 2)
    (hSecondaryBound : secondaryBound D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (0, s)) ≤ S.w d 2 * X)
    (hoff : ¬ (S.w d (a 0 ^ 4 - a 1 ^ 4) < maxCoordValuation (S.w d) a ^ 4 ∧ S.w d (a 0 ^ 4 - a 2 ^ 4) < maxCoordValuation (S.w d) a ^ 4 ∧
      S.w d (a 1 ^ 4 - a 2 ^ 4) < maxCoordValuation (S.w d) a ^ 4)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hb : selectedColumn a (algebraMap K F z) (0, s) = homogeneous_vanish_of_generic s a := by simp [selectedColumn, reorderCoordinates]
  rw [hb] at hr hc hDataZ
  have h2 : (2 : F) ≠ 0 := by
    have h := (map_ne_zero (algebraMap K F)).mpr (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at h
  have hP0 : a 0 ^ 4 - a 1 ^ 4 ≠ 0 := fun h =>
    hs.off.1 (by linear_combination (a 0 ^ 4 + a 1 ^ 4) * h)
  have hMaxNe : maxCoordValuation (S.w d) a ≠ 0 := by
    have : S.w d (a 0) ≤ maxCoordValuation (S.w d) a :=
      Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ 0)
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (by simpa using hs.ne 0)) this)
  have hPermExists : selectedColumn a (algebraMap K F z) (0, true) = swapPairs3 a := by simp [selectedColumn, reorderCoordinates, homogeneous_vanish_of_generic]
  obtain ⟨hProdLt4, hFactorMax⟩ := ext_prod_val_lt D (S.w d) a z hz (0, true)
  rw [hPermExists] at hProdLt4 hFactorMax
  have hInvolutive2 : swapPairs3 (swapPairs3 a) = a := by funext i; fin_cases i <;> rfl
  have hd : a 2 ^ 8 - a 3 ^ 8 = a 0 ^ 8 - a 1 ^ 8 := by linear_combination -hs.eq
  unfold IsAdmissibleBlock at hr
  rw [if_neg hc] at hr
  obtain ⟨hrBound, hnb, -, -⟩ := hr
  have hMaxEighthPos : 0 < maxCoordValuation (S.w d) a ^ 8 := zero_lt_iff.mpr (pow_ne_zero 8 hMaxNe)
  cases s
  · simp only [homogeneous_vanish_of_generic, Bool.false_eq_true, if_false] at hrBound hnb hc hDataZ
    have hcFirst := val_c_ne_zero (S.w d) a hMaxNe hc
    have hcSecond := val_c_ne_zero (S.w d) (swapPairs3 a) (hProdLt4 ▸ hMaxNe)
      (by rw [hrBound]; exact lt_irrefl 1)
    rw [hProdLt4] at hcSecond
    refine ext_unit_val_eq S a a (S.δ d) X hs.eq hs.ne hP0 h2 hPairMax h1 e he d hcFirst
      hcSecond ?_ hDataZ ?_ rfl rfl rfl hoff
    · unfold normalizedOcticDifference octicDifference at hnb
      exact (div_lt_one₀ hMaxEighthPos).mp hnb
    · unfold firstPairMaxRatio
      rw [hcFirst, div_self hMaxNe]
  · simp only [homogeneous_vanish_of_generic, if_true] at hrBound hnb hc hDataZ
    rw [hInvolutive2] at hrBound
    have hcFirst := val_c_ne_zero (S.w d) a hMaxNe (by rw [hrBound]; exact lt_irrefl 1)
    have hcSecond := val_c_ne_zero (S.w d) (swapPairs3 a) (hProdLt4 ▸ hMaxNe) hc
    rw [hProdLt4] at hcSecond
    refine ext_unit_val_eq S a (swapPairs3 a) (S.δ d) X hs.eq hs.ne hP0 h2 hPairMax h1 e he d
      hcFirst hcSecond ?_ hDataZ ?_ ?_ ?_ hFactorMax hoff
    · unfold normalizedOcticDifference octicDifference at hnb
      rw [hProdLt4] at hnb
      rw [← hd]
      exact (div_lt_one₀ hMaxEighthPos).mp hnb
    · unfold firstPairMaxRatio
      rw [hProdLt4]
      exact (congrArg (· / maxCoordValuation (S.w d) a) hcSecond).trans (div_self hMaxNe)
    · unfold normalizedOcticDifference octicDifference
      rw [hProdLt4, ← hd]
      rfl
    · unfold normalizedBracketPairMax
      rw [hProdLt4, max_comm]
      rfl

theorem val_N_pow_le {F : Type} [Field F] (w : Valuation F Γ) (N : Γ) (x y : F)
    (hx : w x ≤ N) (hy : w y ≤ N) (hm : N ≤ max (w x) (w y)) (hMulLe33 : w (x ^ 8 - y ^ 8) < N ^ 8) :
    w x = N ∧ w y = N := by
  have key : ∀ u v : F, w u ≤ N → w v = N → w (u ^ 8 - v ^ 8) < N ^ 8 → w u = N := by
    intro u v hu hWitness h
    by_contra hNonzero
    have hlt : w (u ^ 8) < w (v ^ 8) := by
      rw [map_pow, map_pow, hWitness]
      exact pow_lt_pow_left₀ (lt_of_le_of_ne hu hNonzero) zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right _ hlt, map_pow, hWitness] at h
    exact lt_irrefl _ h
  rcases le_max_iff.mp hm with h | h
  · have ex : w x = N := le_antisymm hx h
    exact ⟨ex, key y x hy ex (by rw [Valuation.map_sub_swap]; exact hMulLe33)⟩
  · have hyEq : w y = N := le_antisymm hy h
    exact ⟨key x y hx hyEq hMulLe33, hyEq⟩

theorem ext_lift_val_le {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (hb : b 0 ≠ 0)
    (heq : b 0 ^ 8 - b 1 ^ 8 = b 2 ^ 8 - b 3 ^ 8) (hr : IsAdmissibleBlock D w δ b) (hc : ¬ firstPairMaxRatio w b < 1) :
    (∀ i, w (b i) = maxCoordValuation w b) ∧ w (b 0 ^ 8 - b 1 ^ 8) < maxCoordValuation w b ^ 8 := by
  have hle : ∀ i, w (b i) ≤ maxCoordValuation w b := fun i =>
    Finset.le_sup (f := fun k => w (b k)) (Finset.mem_univ i)
  have hN : maxCoordValuation w b ≠ 0 := by
    intro h
    have := hle 0
    rw [h, le_zero_iff] at this
    exact hb (by simpa using this)
  have hpos : 0 < maxCoordValuation w b := zero_lt_iff.mpr hN
  have hac : maxCoordValuation w (swapPairs3 b) = maxCoordValuation w b :=
    sup_univ_eq_of_equiv _ _ ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩
      fun i => by fin_cases i <;> rfl
  unfold IsAdmissibleBlock at hr
  simp only [hc, ↓reduceIte] at hr
  obtain ⟨h2, h3, -, -⟩ := hr
  unfold firstPairMaxRatio at hc h2
  unfold normalizedOcticDifference octicDifference at h3
  rw [div_lt_one₀ hpos, not_lt] at hc
  rw [hac, div_eq_one_iff_eq hN] at h2
  rw [div_lt_one₀ (pow_pos hpos 8)] at h3
  obtain ⟨e0, e1⟩ := val_N_pow_le w _ _ _ (hle 0) (hle 1) hc h3
  obtain ⟨e2, hValFactor⟩ := val_N_pow_le w _ _ _ (hle 2) (hle 3) h2.ge
    (by rw [← heq]; exact h3)
  refine ⟨fun i => ?_, h3⟩
  fin_cases i
  exacts [e0, e1, e2, hValFactor]

theorem ext_lift_val_lt {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (X : Γ)
    (ht : ∀ i, w (b i) = maxCoordValuation w b) (hN : maxCoordValuation w b ≠ 0) (h4 : w 4 < normalizedOcticDifference w b)
    (hDataZ : primaryBoundSquared D w δ b ≤ X ^ 2) :
    normalizedBracketSup D w b ^ 4 * normalizedOcticDifference w b ≤ X ^ 2 ∧ normalizedBracketPairMax D w b * normalizedBracketSup D w b ≤ X := by
  have hem : firstPairMaxRatio w b = 1 := by
    unfold firstPairMaxRatio
    rw [ht 0, ht 1, max_self, div_self hN]
  have hnb : normalizedOcticDifference w b ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h4)
  have hp : octicPairingBoundTerm D w b = normalizedBracketSup D w b ^ 4 * normalizedOcticDifference w b := by
    unfold octicPairingBoundTerm
    rw [hem, one_pow, one_pow, one_mul, mul_one, max_eq_left h4.le, pow_two, ← mul_assoc,
      mul_div_assoc, div_self hnb, mul_one]
  have hz := hDataZ
  unfold primaryBoundSquared at hz
  refine ⟨?_, ?_⟩
  · rw [← hp]
    exact le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hz
  · have := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hz
    exact (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp this

theorem ext_lift_val_eq {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (d : S.Dir)
    (htop : ∀ i, S.w d (a i) = maxCoordValuation (S.w d) a) (hNonzero : ∀ i, a i ≠ 0) :
    ∀ i, S.projectedUnitValuation (a i) = maxCoordValuation S.projectedUnitValuation a := by
  obtain ⟨m, -, hm⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun k => S.projectedUnitValuation (a k))
  intro i
  unfold maxCoordValuation
  rw [hm]
  exact eq_of_dim_eq_of_valuation_order_eq8 (by simpa using hNonzero i) (by simpa using hNonzero m)
    (by rw [← S.size d, ← S.size d, htop, htop]) (by rw [S.real2, S.real2])

theorem ext_lift_ne_zero {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (hN : maxCoordValuation S.projectedUnitValuation a ≠ 0)
    (hR : S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4) (d : S.Dir) :
    S.w d (a 0 ^ 8 - a 2 ^ 8) = S.w d ((a 0 ^ 4 - a 2 ^ 4) ^ 2) := by
  refine ext_sum_val_eq S a _ _ ((a 0 ^ 4 - a 2 ^ 4) * a 2 ^ 4) hN
    (by rw [map_pow, hR, ← pow_mul]) ?_ (by ring) d
  have h2 : S.projectedUnitValuation (a 2) ≤ maxCoordValuation S.projectedUnitValuation a := Finset.le_sup (f := fun k => S.projectedUnitValuation (a k)) (Finset.mem_univ 2)
  rw [map_mul, hR, map_pow, show 8 = 4 + 4 from rfl, pow_add]
  exact mul_le_mul_right (pow_le_pow_left' h2 4) _

theorem ext_lift_root {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (hs : NondegenerateSolution D a) (X : Γ)
    (h1 : S.projectedUnitValuation (a 0 ^ 4 - a 1 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4 ∧ S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4 ∧
      S.projectedUnitValuation (a 1 ^ 4 - a 2 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4)
    (e : F) (he : S.projectedUnitValuation e * maxCoordValuation S.projectedUnitValuation a ^ 8 = normalizedBracketSup D S.projectedUnitValuation a ∧ ∀ i j, i ≠ j → S.projectedUnitValuation (a i) = maxCoordValuation S.projectedUnitValuation a →
      S.projectedUnitValuation (a j) = maxCoordValuation S.projectedUnitValuation a → S.projectedUnitValuation (a i ^ 8 + a j ^ 8) = maxCoordValuation S.projectedUnitValuation a ^ 8 ∧
        S.projectedUnitValuation (derivativeBracket D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < normalizedBracketSup D S.projectedUnitValuation a)
    (d : S.Dir) (htop : ∀ i, S.w d (a i) = maxCoordValuation (S.w d) a) (hValEqMax2 : ∀ i, S.projectedUnitValuation (a i) = maxCoordValuation S.projectedUnitValuation a)
    (hDivPowLe : S.w d (a 0 ^ 8 - a 2 ^ 8) < maxCoordValuation (S.w d) a ^ 8)
    (hB : normalizedBracketSup D (S.w d) a ^ 4 * (S.w d (a 0 ^ 8 - a 2 ^ 8) / maxCoordValuation (S.w d) a ^ 8) ≤ X ^ 2)
    (hC : S.w d (derivativeBracket D a 0 2) / maxCoordValuation (S.w d) a ^ 2 * normalizedBracketSup D (S.w d) a ≤ X)
    (hoff : ¬ (S.w d (a 0 ^ 4 - a 1 ^ 4) < maxCoordValuation (S.w d) a ^ 4 ∧
      S.w d (a 0 ^ 4 - a 2 ^ 4) < maxCoordValuation (S.w d) a ^ 4 ∧
        S.w d (a 1 ^ 4 - a 2 ^ 4) < maxCoordValuation (S.w d) a ^ 4)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hMaxNeZero3 : maxCoordValuation S.projectedUnitValuation a ≠ 0 := by rw [← hValEqMax2 0]; simpa using hs.ne 0
  have hN : maxCoordValuation (S.w d) a ≠ 0 := by rw [← htop 0]; simpa using hs.ne 0
  have hM : maxCoordValuation (S.w d) a ^ 4 ≠ 0 := pow_ne_zero _ hN
  have hMax4Pos : 0 < maxCoordValuation (S.w d) a ^ 4 := zero_lt_iff.mpr hM
  have hMulLe33 : maxCoordValuation (S.w d) a ^ 8 = maxCoordValuation (S.w d) a ^ 4 * maxCoordValuation (S.w d) a ^ 4 := by rw [← pow_add]
  have hDiff02Eq : S.w d (a 0 ^ 8 - a 2 ^ 8) = S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 := by
    rw [← map_pow]; exact ext_lift_ne_zero S a hMaxNeZero3 h1.2.1 d
  have hr : S.w d (a 0 ^ 4 - a 2 ^ 4) < maxCoordValuation (S.w d) a ^ 4 := by
    have := hDivPowLe
    rw [hDiff02Eq, hMulLe33, ← pow_two] at this
    exact (pow_lt_pow_iff_left₀ zero_le zero_le two_ne_zero).mp this
  have hDiffLe : ∀ i j, S.w d (a i ^ 4 - a j ^ 4) ≤ maxCoordValuation (S.w d) a ^ 4 := fun i j => by
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_) <;> rw [map_pow, htop]
  have hPQ : S.w d (a 0 ^ 4 - a 1 ^ 4) = maxCoordValuation (S.w d) a ^ 4 ∧
      S.w d (a 1 ^ 4 - a 2 ^ 4) = maxCoordValuation (S.w d) a ^ 4 := by
    have hDiff01Split : a 0 ^ 4 - a 1 ^ 4 = (a 0 ^ 4 - a 2 ^ 4) - (a 1 ^ 4 - a 2 ^ 4) := by ring
    have hDiff12Split : a 1 ^ 4 - a 2 ^ 4 = (a 0 ^ 4 - a 2 ^ 4) - (a 0 ^ 4 - a 1 ^ 4) := by ring
    by_cases hp : S.w d (a 0 ^ 4 - a 1 ^ 4) < maxCoordValuation (S.w d) a ^ 4
    · have hq : ¬ S.w d (a 1 ^ 4 - a 2 ^ 4) < maxCoordValuation (S.w d) a ^ 4 := fun hq => hoff ⟨hp, hr, hq⟩
      have eq' : S.w d (a 1 ^ 4 - a 2 ^ 4) = maxCoordValuation (S.w d) a ^ 4 :=
        le_antisymm (hDiffLe 1 2) (not_lt.mp hq)
      refine ⟨?_, eq'⟩
      rw [hDiff01Split, Valuation.map_sub_eq_of_lt_right _ (by rw [eq']; exact hr), eq']
    · have eq' : S.w d (a 0 ^ 4 - a 1 ^ 4) = maxCoordValuation (S.w d) a ^ 4 :=
        le_antisymm (hDiffLe 0 1) (not_lt.mp hp)
      refine ⟨eq', ?_⟩
      rw [hDiff12Split, Valuation.map_sub_eq_of_lt_right _ (by rw [eq']; exact hr), eq']
  have hq : ∀ i j, S.w d (derivativeBracket D a i j / (a i * a j)) = S.w d (derivativeBracket D a i j) / maxCoordValuation (S.w d) a ^ 2 :=
    fun i j => by rw [map_div₀, map_mul, htop, htop, pow_two]
  have hep : ∀ i j, S.w d (derivativeBracket D a i j) / maxCoordValuation (S.w d) a ^ 2 ≤ normalizedBracketSup D (S.w d) a := fun i j => by
    unfold normalizedBracketSup
    exact div_le_div_of_nonneg_right (Finset.le_sup
      (f := fun q : Fin 4 × Fin 4 => S.w d (derivativeBracket D a q.1 q.2)) (Finset.mem_univ (i, j))) zero_le
  have hA : S.w d e * (maxCoordValuation (S.w d) a ^ 4 * maxCoordValuation (S.w d) a ^ 4) ≤ normalizedBracketSup D (S.w d) a := by
    have l := ext_pow_val_le S a e he 0 1 (by decide) (hValEqMax2 0) (hValEqMax2 1) d
    have u := dir_val_octic_add_eq_sq_first_pair S a hs.eq hMaxNeZero3 h1.1 0 1 (Or.inl ⟨rfl, rfl⟩) d
    rw [map_mul, u, hPQ.1, hq, pow_two] at l
    rw [l]; exact hep 0 1
  have hProdLeX : S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 * normalizedBracketSup D (S.w d) a ≤ X := by
    have l := ext_pow_val_le S a e he 0 2 (by decide) (hValEqMax2 0) (hValEqMax2 2) d
    have u := dir_val_octic_add_eq_sq_cross_pair S a hs.eq hMaxNeZero3 h1.2.1 0 2 (Or.inl ⟨rfl, rfl⟩) d
    rw [map_mul, u, hq] at l
    rw [l]; exact hC
  have hSqBound15 : normalizedBracketSup D (S.w d) a ^ 4 * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 ≤
      X ^ 2 * (maxCoordValuation (S.w d) a ^ 4 * maxCoordValuation (S.w d) a ^ 4) := by
    rw [hDiff02Eq, hMulLe33] at hB
    have := mul_le_mul_left hB (maxCoordValuation (S.w d) a ^ 4 * maxCoordValuation (S.w d) a ^ 4)
    rwa [mul_assoc, div_mul_cancel₀ _ (mul_ne_zero hM hM)] at this
  simp only [map_mul, map_pow, hPQ.1, hPQ.2]
  generalize S.w d e = E at hA hProdLeX hSqBound15 ⊢
  generalize S.w d (a 0 ^ 4 - a 2 ^ 4) = r at hProdLeX hSqBound15 ⊢
  generalize normalizedBracketSup D (S.w d) a = p at hA hProdLeX hSqBound15
  generalize maxCoordValuation (S.w d) a ^ 4 = M at hA hSqBound15 hMax4Pos hM ⊢
  constructor
  · have key : (E ^ 2 * M ^ 2 * r * M) ^ 2 * (M * M) = (E * (M * M)) ^ 4 * r ^ 2 := by
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    have h2 : (E ^ 2 * M ^ 2 * r * M) ^ 2 * (M * M) ≤ X ^ 2 * (M * M) := by
      rw [key]
      exact le_trans (mul_le_mul_left (pow_le_pow_left' hA 4) _) hSqBound15
    have h3 := (le_div_iff₀ (mul_pos hMax4Pos hMax4Pos)).mpr h2
    rw [mul_div_cancel_right₀ _ (mul_ne_zero hM hM)] at h3
    exact (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h3
  · calc E ^ 2 * M * r ^ 2 * M = (E * (M * M)) * (E * r ^ 2) := by
          simp only [pow_two]; ac_rfl
      _ ≤ p * (E * r ^ 2) := mul_le_mul_left hA _
      _ = E * r ^ 2 * p := mul_comm _ _
      _ ≤ X := hProdLeX

theorem step_lift_bound (translationBound2 : DyadicOcticApproximationBounds) (choiceAxiom : Choice) (nondegeneracy4 : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X)
    (ho : IsSelectionBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) (hB : X ^ 2 = normalizedBracketSup D S.projectedUnitValuation a ^ 4)
    (hO : ¬ ∀ i j, S.projectedUnitValuation (a i - a j) < maxCoordValuation S.projectedUnitValuation a)
    (hPairMax : ∀ i j, i ≠ j → max (S.projectedUnitValuation (a i)) (S.projectedUnitValuation (a j)) = maxCoordValuation S.projectedUnitValuation a)
    (hX : X = normalizedBracketSup D S.projectedUnitValuation a ^ 2) (hjm : normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a ≤ normalizedBracketSup D S.projectedUnitValuation a)
    (hCVarLe2 : ∀ k, chartBound5 D S.projectedUnitValuation S.δ0 (kleinFourPermute k a) ≤ S.projectedUnitValuation 2 * normalizedBracketSup D S.projectedUnitValuation a ^ 2)
    (h1 : S.projectedUnitValuation (a 0 ^ 4 - a 1 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4 ∧ S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4 ∧
      S.projectedUnitValuation (a 1 ^ 4 - a 2 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4)
    (e : F) (he : S.projectedUnitValuation e * maxCoordValuation S.projectedUnitValuation a ^ 8 = normalizedBracketSup D S.projectedUnitValuation a ∧ ∀ i j, i ≠ j → S.projectedUnitValuation (a i) = maxCoordValuation S.projectedUnitValuation a →
      S.projectedUnitValuation (a j) = maxCoordValuation S.projectedUnitValuation a → S.projectedUnitValuation (a i ^ 8 + a j ^ 8) = maxCoordValuation S.projectedUnitValuation a ^ 8 ∧
        S.projectedUnitValuation (derivativeBracket D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < normalizedBracketSup D S.projectedUnitValuation a)
    (d : S.Dir)
    (s : Bool)
    (hr : IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (1, s)))
    (hc : ¬ firstPairMaxRatio (S.w d) (selectedColumn a (algebraMap K F z) (1, s)) < 1)
    (hDataZ : primaryBoundSquared D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (1, s)) ≤ X ^ 2)
    (hSecondaryBound : secondaryBound D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (1, s)) ≤ S.w d 2 * X)
    (hoff : ¬ (S.w d (a 0 ^ 4 - a 1 ^ 4) < maxCoordValuation (S.w d) a ^ 4 ∧ S.w d (a 0 ^ 4 - a 2 ^ 4) < maxCoordValuation (S.w d) a ^ 4 ∧
      S.w d (a 1 ^ 4 - a 2 ^ 4) < maxCoordValuation (S.w d) a ^ 4)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  obtain ⟨hN, hE⟩ := ext_prod_val_lt D (S.w d) a z hz (1, s)
  generalize hb : selectedColumn a (algebraMap K F z) (1, s) = b at hr hc hDataZ hSecondaryBound hN hE
  have hbv : (b 0 = a 0 ∧ b 1 = a 2 ∧ b 2 = a 1 ∧ b 3 = a 3) ∨
      (b 0 = a 1 ∧ b 1 = a 3 ∧ b 2 = a 0 ∧ b 3 = a 2) := by
    rw [← hb]; cases s <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]
  have hDiffEq17 : b 0 ^ 8 - b 1 ^ 8 = a 0 ^ 8 - a 2 ^ 8 := by
    rcases hbv with ⟨h0, hSumLt8, -, -⟩ | ⟨h0, hSumLt8, -, -⟩ <;> rw [h0, hSumLt8]
    linear_combination (-1 : F) * hs.eq
  have heq : b 0 ^ 8 - b 1 ^ 8 = b 2 ^ 8 - b 3 ^ 8 := by
    rcases hbv with ⟨h0, hSumLt8, h2, h3⟩ | ⟨h0, hSumLt8, h2, h3⟩ <;> rw [h0, hSumLt8, h2, h3]
    · linear_combination hs.eq
    · linear_combination (-1 : F) * hs.eq
  have hBaseLe14 : b 0 ≠ 0 := by
    rcases hbv with ⟨h0, -⟩ | ⟨h0, -⟩ <;> rw [h0] <;> exact hs.ne _
  obtain ⟨hBound158, hDivPowLe⟩ := ext_lift_val_le D (S.w d) (S.δ d) b hBaseLe14 heq hr hc
  have htop : ∀ i, S.w d (a i) = maxCoordValuation (S.w d) a := by
    have e0 := hBound158 0
    have e1 := hBound158 1
    have e2 := hBound158 2
    have hValFactor := hBound158 3
    rw [hN] at e0 e1 e2 hValFactor
    rcases hbv with ⟨h0, hSumLt8, h2, h3⟩ | ⟨h0, hSumLt8, h2, h3⟩ <;> rw [h0] at e0 <;> rw [hSumLt8] at e1 <;>
      rw [h2] at e2 <;> rw [h3] at hValFactor <;> intro i <;> fin_cases i
    exacts [e0, e2, e1, hValFactor, e2, e0, hValFactor, e1]
  have hValEqMax2 := ext_lift_val_eq S a d htop hs.ne
  have hMaxNeZero3 : maxCoordValuation S.projectedUnitValuation a ≠ 0 := by rw [← hValEqMax2 0]; simpa using hs.ne 0
  have hNormEq42 : maxCoordValuation (S.w d) a ≠ 0 := by rw [← htop 0]; simpa using hs.ne 0
  have h4 : S.w d 4 < normalizedOcticDifference (S.w d) b := by
    unfold normalizedOcticDifference octicDifference
    rw [hDiffEq17, hN, lt_div_iff₀ (pow_pos (zero_lt_iff.mpr hNormEq42) 8)]
    have h2 : S.projectedUnitValuation 2 < 1 := by
      have := S.small
      exact_mod_cast this
    have hFourLt2 : S.projectedUnitValuation 4 < 1 := by
      rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
      calc S.projectedUnitValuation 2 * S.projectedUnitValuation 2 ≤ S.projectedUnitValuation 2 * 1 := mul_le_mul_right h2.le _
        _ = S.projectedUnitValuation 2 := mul_one _
        _ < 1 := h2
    have c : S.projectedUnitValuation (4 * a 0 ^ 8) < S.projectedUnitValuation ((a 0 ^ 4 - a 2 ^ 4) ^ 2) := by
      rw [map_mul, map_pow, map_pow, h1.2.1, hValEqMax2 0, ← pow_mul]
      exact mul_lt_of_lt_one_left (pow_pos (zero_lt_iff.mpr hMaxNeZero3) 8) hFourLt2
    have := charP_pow_val_lt S c d
    rw [map_mul, map_pow, htop 0, ← ext_lift_ne_zero S a hMaxNeZero3 h1.2.1 d] at this
    exact this
  obtain ⟨hZ1, hZ2⟩ := ext_lift_val_lt D (S.w d) (S.δ d) b X hBound158
    (by rw [hN]; exact hNormEq42) h4 hDataZ
  rw [hN] at hDivPowLe
  rw [hDiffEq17] at hDivPowLe
  refine ext_lift_root S a hs X h1 e he d htop hValEqMax2 hDivPowLe ?_ ?_ hoff
  · unfold normalizedOcticDifference octicDifference at hZ1
    rwa [hE, hDiffEq17, hN] at hZ1
  · unfold normalizedBracketPairMax at hZ2
    rw [hE, hN] at hZ2
    refine le_trans (mul_le_mul_left (div_le_div_of_nonneg_right ?_ zero_le) _) hZ2
    rcases hbv with ⟨h0, hSumLt8, h2, h3⟩ | ⟨h0, hSumLt8, h2, h3⟩
    · have ep' : derivativeBracket D b 0 1 = derivativeBracket D a 0 2 := by simp only [derivativeBracket, h0, hSumLt8]
      rw [ep']; exact le_max_left _ _
    · have ep' : derivativeBracket D b 2 3 = derivativeBracket D a 0 2 := by simp only [derivativeBracket, h2, h3]
      rw [ep']; exact le_max_right _ _

theorem val_x_pow_le {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N : Γ)
    (hm : max (w x) (w y) = N) (hs : w (x ^ 8 + y ^ 8) < N ^ 8) : w x = N ∧ w y = N := by
  rcases lt_trichotomy (w x) (w y) with h | h | h
  · exfalso
    have hy : w y = N := by rw [← hm, max_eq_right h.le]
    have hMulLe33 : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow]
      exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [add_comm, Valuation.map_add_eq_of_lt_left _ hMulLe33, map_pow, hy] at hs
    exact lt_irrefl _ hs
  · have hx : w x = N := by rw [← hm, h, max_self]
    refine ⟨hx, ?_⟩
    rw [← h]
    exact hx
  · exfalso
    have hx : w x = N := by rw [← hm, max_eq_left h.le]
    have hMulLe33 : w (y ^ 8) < w (x ^ 8) := by
      rw [map_pow, map_pow]
      exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [Valuation.map_add_eq_of_lt_left _ hMulLe33, map_pow, hx] at hs
    exact lt_irrefl _ hs

theorem first_pair_max_eq_of_not_ratio_lt {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (N : Γ) (hN : maxCoordValuation w b = N) (hMaxNeZero3 : N ≠ 0) (h : ¬ firstPairMaxRatio w b < 1) :
    max (w (b 0)) (w (b 1)) = N := by
  have h0 : w (b 0) ≤ maxCoordValuation w b := Finset.le_sup (f := fun k => w (b k)) (Finset.mem_univ 0)
  have h1 : w (b 1) ≤ maxCoordValuation w b := Finset.le_sup (f := fun k => w (b k)) (Finset.mem_univ 1)
  rw [hN] at h0 h1
  refine le_antisymm (max_le h0 h1) (not_lt.mp fun hlt => h ?_)
  rw [firstPairMaxRatio, hN]
  exact (div_lt_one₀ (zero_lt_iff.mpr hMaxNeZero3)).mpr hlt

theorem val_a_pow_le {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (ha : a 0 ≠ 0) : maxCoordValuation w a ≠ 0 := by
  intro h0
  have h : w (a 0) ≤ maxCoordValuation w a := Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ 0)
  rw [h0] at h
  exact ha ((Valuation.zero_iff _).mp (le_antisymm h zero_le))

theorem gamma_A_M_bound (A M r bracketScale X p q : Γ) (hM : M ≠ 0) (hp : p ≤ M) (hq : q ≤ M)
    (h1 : A * M ^ 2 ≤ bracketScale) (h2 : bracketScale ^ 4 * (r ^ 2 / M ^ 2) ≤ X ^ 2) :
    A ^ 2 * p ^ 2 * q * r ≤ X ∧ A ^ 2 * p * q ^ 2 * r ≤ X := by
  have e : (A * M ^ 2) ^ 4 * (r ^ 2 / M ^ 2) = (A ^ 2 * M ^ 2 * M * r) ^ 2 := by
    rw [← mul_div_assoc, div_eq_iff (pow_ne_zero 2 hM)]
    simp only [pow_succ, pow_zero, one_mul]
    ac_rfl
  have k : A ^ 2 * M ^ 2 * M * r ≤ X := by
    refine (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp ?_
    rw [← e]
    exact le_trans (mul_le_mul_left (pow_le_pow_left' h1 4) _) h2
  refine ⟨le_trans ?_ k, le_trans ?_ k⟩
  · exact mul_le_mul_left (mul_le_mul' (mul_le_mul_right (pow_le_pow_left' hp 2) _) hq) r
  · calc A ^ 2 * p * q ^ 2 * r ≤ A ^ 2 * M * M ^ 2 * r :=
        mul_le_mul_left (mul_le_mul' (mul_le_mul_right hp _) (pow_le_pow_left' hq 2)) r
      _ = A ^ 2 * M ^ 2 * M * r := by rw [mul_right_comm (A ^ 2) M]

theorem step_gamma_bound (translationBound2 : DyadicOcticApproximationBounds) (choiceAxiom : Choice) (nondegeneracy4 : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X)
    (ho : IsSelectionBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) (hB : X ^ 2 = normalizedBracketSup D S.projectedUnitValuation a ^ 4)
    (hO : ¬ ∀ i j, S.projectedUnitValuation (a i - a j) < maxCoordValuation S.projectedUnitValuation a)
    (hPairMax : ∀ i j, i ≠ j → max (S.projectedUnitValuation (a i)) (S.projectedUnitValuation (a j)) = maxCoordValuation S.projectedUnitValuation a)
    (hX : X = normalizedBracketSup D S.projectedUnitValuation a ^ 2) (hjm : normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a ≤ normalizedBracketSup D S.projectedUnitValuation a)
    (hCVarLe2 : ∀ k, chartBound5 D S.projectedUnitValuation S.δ0 (kleinFourPermute k a) ≤ S.projectedUnitValuation 2 * normalizedBracketSup D S.projectedUnitValuation a ^ 2)
    (h1 : S.projectedUnitValuation (a 0 ^ 4 - a 1 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4 ∧ S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4 ∧
      S.projectedUnitValuation (a 1 ^ 4 - a 2 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4)
    (e : F) (he : S.projectedUnitValuation e * maxCoordValuation S.projectedUnitValuation a ^ 8 = normalizedBracketSup D S.projectedUnitValuation a ∧ ∀ i j, i ≠ j → S.projectedUnitValuation (a i) = maxCoordValuation S.projectedUnitValuation a →
      S.projectedUnitValuation (a j) = maxCoordValuation S.projectedUnitValuation a → S.projectedUnitValuation (a i ^ 8 + a j ^ 8) = maxCoordValuation S.projectedUnitValuation a ^ 8 ∧
        S.projectedUnitValuation (derivativeBracket D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < normalizedBracketSup D S.projectedUnitValuation a)
    (d : S.Dir)
    (s : Bool)
    (hr : IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (2, s)))
    (hc : ¬ firstPairMaxRatio (S.w d) (selectedColumn a (algebraMap K F z) (2, s)) < 1)
    (hDataZ : primaryBoundSquared D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (2, s)) ≤ X ^ 2)
    (hSecondaryBound : secondaryBound D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (2, s)) ≤ S.w d 2 * X)
    (hoff : ¬ (S.w d (a 0 ^ 4 - a 1 ^ 4) < maxCoordValuation (S.w d) a ^ 4 ∧ S.w d (a 0 ^ 4 - a 2 ^ 4) < maxCoordValuation (S.w d) a ^ 4 ∧
      S.w d (a 1 ^ 4 - a 2 ^ 4) < maxCoordValuation (S.w d) a ^ 4)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hu : S.w d (algebraMap K F z) = 1 := val_zeta_eq_of (S.w d) hz'
  have heq := hs.eq
  have hMaxNeZero3 : maxCoordValuation S.projectedUnitValuation a ≠ 0 := val_a_pow_le S.projectedUnitValuation a (hs.ne 0)
  obtain ⟨hProdLt2, hProdSpec⟩ := ext_prod_val_lt D (S.w d) a z hz (2, s)
  have hMaxPreserved : maxCoordValuation (S.w d) (swapPairs3 (selectedColumn a (algebraMap K F z) (2, s))) = maxCoordValuation (S.w d) a := by
    cases s
    · exact (ext_prod_val_lt D (S.w d) a z hz (2, true)).1
    · have e : swapPairs3 (selectedColumn a (algebraMap K F z) (2, true)) = selectedColumn a (algebraMap K F z) (2, false) := by
        funext i
        fin_cases i <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]
      rw [e]
      exact (ext_prod_val_lt D (S.w d) a z hz (2, false)).1
  obtain ⟨N, hNDef17⟩ : ∃ N, maxCoordValuation (S.w d) a = N := ⟨_, rfl⟩
  rw [hNDef17] at hProdLt2 hMaxPreserved hoff
  have hNormEq42 : N ≠ 0 := hNDef17 ▸ val_a_pow_le (S.w d) a (hs.ne 0)
  have hr' : firstPairMaxRatio (S.w d) (swapPairs3 (selectedColumn a (algebraMap K F z) (2, s))) = 1 ∧
      normalizedOcticDifference (S.w d) (selectedColumn a (algebraMap K F z) (2, s)) < 1 := by
    have h := hr
    unfold IsAdmissibleBlock at h
    rw [if_neg hc] at h
    exact ⟨h.1, h.2.1⟩
  have hm1 := first_pair_max_eq_of_not_ratio_lt (S.w d) _ N hProdLt2 hNormEq42 hc
  have hem : firstPairMaxRatio (S.w d) (selectedColumn a (algebraMap K F z) (2, s)) = 1 := by
    rw [firstPairMaxRatio, hProdLt2, hm1, div_self hNormEq42]
  have hScaledEq7 : max (S.w d (swapPairs3 (selectedColumn a (algebraMap K F z) (2, s)) 0))
      (S.w d (swapPairs3 (selectedColumn a (algebraMap K F z) (2, s)) 1)) = N := by
    have h := hr'.1
    rw [firstPairMaxRatio, hMaxPreserved, div_eq_one_iff_eq hNormEq42] at h
    exact h
  have hMaxPairs : max (S.w d (a 0)) (S.w d (a 3)) = N ∧ max (S.w d (a 1)) (S.w d (a 2)) = N ∧
      octicDifference (selectedColumn a (algebraMap K F z) (2, s)) = a 1 ^ 8 + a 2 ^ 8 := by
    cases s
    · have e0 : selectedColumn a (algebraMap K F z) (2, false) 0 = a 0 := by simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates]
      have e1 : selectedColumn a (algebraMap K F z) (2, false) 1 = algebraMap K F z * a 3 := by
        simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates]
      have e2 : swapPairs3 (selectedColumn a (algebraMap K F z) (2, false)) 0 = a 2 := by
        simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]
      have hValFactor : swapPairs3 (selectedColumn a (algebraMap K F z) (2, false)) 1 = algebraMap K F z * a 1 := by
        simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]
      rw [e0, e1, map_mul, hu, one_mul] at hm1
      rw [e2, hValFactor, map_mul, hu, one_mul] at hScaledEq7
      refine ⟨hm1, by rw [max_comm]; exact hScaledEq7, ?_⟩
      rw [octicDifference, e0, e1]
      linear_combination heq - a 3 ^ 8 * hz'
    · have e0 : selectedColumn a (algebraMap K F z) (2, true) 0 = a 2 := by simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]
      have e1 : selectedColumn a (algebraMap K F z) (2, true) 1 = algebraMap K F z * a 1 := by
        simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]
      have e2 : swapPairs3 (selectedColumn a (algebraMap K F z) (2, true)) 0 = a 0 := by
        simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]
      have hValFactor : swapPairs3 (selectedColumn a (algebraMap K F z) (2, true)) 1 = algebraMap K F z * a 3 := by
        simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]
      rw [e0, e1, map_mul, hu, one_mul] at hm1
      rw [e2, hValFactor, map_mul, hu, one_mul] at hScaledEq7
      refine ⟨hScaledEq7, by rw [max_comm]; exact hm1, ?_⟩
      rw [octicDifference, e0, e1]
      linear_combination (-a 1 ^ 8) * hz'
  obtain ⟨hA, hB, hbe⟩ := hMaxPairs
  have hValDiffNeZero : S.w d (a 1 ^ 8 + a 2 ^ 8) = S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 :=
    ext_sum_val_ne S a heq hMaxNeZero3 h1.2.2 1 2 (Or.inl ⟨rfl, rfl⟩) d
  have hSymEq : normalizedOcticDifference (S.w d) (selectedColumn a (algebraMap K F z) (2, s)) =
      S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 / N ^ 8 := by
    rw [normalizedOcticDifference, hProdLt2, hbe, hValDiffNeZero]
  have hnb : S.w d (a 1 ^ 8 + a 2 ^ 8) < N ^ 8 := by
    have h := hr'.2
    rw [hSymEq, div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero _ hNormEq42)), ← hValDiffNeZero] at h
    exact h
  obtain ⟨hExistsBad, hTwoLtOne4⟩ := val_x_pow_le (S.w d) (a 1) (a 2) N hB hnb
  obtain ⟨h0d, h3d⟩ :=
    val_x_pow_le (S.w d) (a 0) (a 3) N hA (by rw [heq]; exact hnb)
  have hBound158 : ∀ i, S.w d (a i) = N := by
    intro i
    fin_cases i
    exacts [h0d, hExistsBad, hTwoLtOne4, h3d]
  have h4 : ∀ i, S.w d (a i ^ 4) = N ^ 4 := fun i => by rw [map_pow, hBound158 i]
  have hRs : S.w d (a 1 ^ 4 - a 2 ^ 4) < N ^ 4 := by
    have h := hnb
    rw [hValDiffNeZero, show N ^ 8 = (N ^ 4) ^ 2 by rw [← pow_mul]] at h
    exact (pow_lt_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h
  have hDiff01LeN4 : S.w d (a 0 ^ 4 - a 1 ^ 4) ≤ N ^ 4 :=
    (Valuation.map_sub _ _ _).trans (max_le (h4 0).le (h4 1).le)
  have hDiff02LeN4 : S.w d (a 0 ^ 4 - a 2 ^ 4) ≤ N ^ 4 :=
    (Valuation.map_sub _ _ _).trans (max_le (h4 0).le (h4 2).le)
  have hDiffValEq2 : S.w d (a 0 ^ 4 - a 1 ^ 4) = N ^ 4 := by
    by_contra hNonzero
    have hPl : S.w d (a 0 ^ 4 - a 1 ^ 4) < N ^ 4 := lt_of_le_of_ne hDiff01LeN4 hNonzero
    have hDiffValEqMax : S.w d (a 0 ^ 4 - a 2 ^ 4) = N ^ 4 :=
      le_antisymm hDiff02LeN4 (not_lt.mp fun hLtVal => hoff ⟨hPl, hLtVal, hRs⟩)
    have e : a 0 ^ 4 - a 1 ^ 4 = (a 0 ^ 4 - a 2 ^ 4) + -(a 1 ^ 4 - a 2 ^ 4) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_neg, hDiffValEqMax]; exact hRs), hDiffValEqMax]
      at hNonzero
    exact hNonzero rfl
  obtain ⟨⟨i, j, hij, hiMax, hj0⟩, -, -⟩ := val_a_mul_b_le S.projectedUnitValuation a hPairMax
  have hijNe : i ≠ j := by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hE : S.w d e * (N ^ 4) ^ 2 ≤ normalizedBracketSup D (S.w d) a := by
    have h := ext_pow_val_le S a e he i j hijNe hiMax hj0 d
    rw [map_mul, dir_val_octic_add_eq_sq_first_pair S a heq hMaxNeZero3 h1.1 i j hij d, hDiffValEq2, map_div₀, map_mul,
      hBound158 i, hBound158 j] at h
    rw [h, normalizedBracketSup, hNDef17, ← pow_two]
    exact div_le_div_of_nonneg_right
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (derivativeBracket D a q.1 q.2))
        (Finset.mem_univ (i, j))) zero_le
  have hTwoSmall3 : S.projectedUnitValuation 2 < 1 := by
    have := S.small
    exact_mod_cast this
  have hFourLtOne : S.projectedUnitValuation 4 < 1 := by
    have e : (4 : F) = 2 * 2 := by norm_num
    rw [e, map_mul]
    calc S.projectedUnitValuation 2 * S.projectedUnitValuation 2 ≤ S.projectedUnitValuation 2 * 1 := mul_le_mul_right hTwoSmall3.le _
      _ < 1 := by rw [mul_one]; exact hTwoSmall3
  have hValLt31 : S.projectedUnitValuation (4 * a 0 ^ 8) < S.projectedUnitValuation ((a 1 ^ 4 - a 2 ^ 4) ^ 2) := by
    have ha : S.projectedUnitValuation (a 0) ≤ maxCoordValuation S.projectedUnitValuation a := Finset.le_sup (f := fun k => S.projectedUnitValuation (a k)) (Finset.mem_univ 0)
    rw [map_mul, map_pow, map_pow, h1.2.2, ← pow_mul]
    calc S.projectedUnitValuation 4 * S.projectedUnitValuation (a 0) ^ 8 ≤ S.projectedUnitValuation 4 * maxCoordValuation S.projectedUnitValuation a ^ (4 * 2) :=
          mul_le_mul_right (pow_le_pow_left' ha _) _
      _ < maxCoordValuation S.projectedUnitValuation a ^ (4 * 2) := mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ hMaxNeZero3)) hFourLtOne
  have hlt := charP_pow_val_lt S hValLt31 d
  rw [map_mul, map_pow, map_pow, h0d] at hlt
  have hr0 : S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 ≠ 0 := (lt_of_le_of_lt zero_le hlt).ne'
  have hFourLeOne : S.w d 4 ≤ S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 / N ^ 8 :=
    (le_div_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hNormEq42))).mpr hlt.le
  have hRatioLt7 : S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 / N ^ 8 ≠ 0 := div_ne_zero hr0 (pow_ne_zero _ hNormEq42)
  have hZ2 : octicPairingBoundTerm D (S.w d) (selectedColumn a (algebraMap K F z) (2, s)) ≤ X ^ 2 := by
    have h := hDataZ
    unfold primaryBoundSquared at h
    exact le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h
  rw [octicPairingBoundTerm, hem, hProdSpec, hSymEq, one_pow, one_pow, mul_one, one_mul, max_eq_left hFourLeOne,
    pow_two (S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 / N ^ 8), ← mul_assoc,
    mul_div_cancel_right₀ _ hRatioLt7, show N ^ 8 = (N ^ 4) ^ 2 by rw [← pow_mul]] at hZ2
  have hF := gamma_A_M_bound (S.w d e) (N ^ 4) (S.w d (a 1 ^ 4 - a 2 ^ 4))
    (normalizedBracketSup D (S.w d) a) X _ _ (pow_ne_zero _ hNormEq42) hDiff01LeN4 hDiff02LeN4 hE hZ2
  simp only [map_mul, map_pow]
  exact hF

theorem val_eq_max_coord_valuation_of_two_quartic_sub_lt {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hP : w (a 0 ^ 4 - a 1 ^ 4) < maxCoordValuation w a ^ 4) (hR : w (a 0 ^ 4 - a 2 ^ 4) < maxCoordValuation w a ^ 4) :
    ∀ i, w (a i) = maxCoordValuation w a := by
  have hle : ∀ i, w (a i) ≤ maxCoordValuation w a := fun i =>
    Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ i)
  have hPowRootEq : ∀ (n : ℕ) (x : F), n ≠ 0 → w (x ^ n) = maxCoordValuation w a ^ n → w x = maxCoordValuation w a := by
    intro n x hn h
    rw [map_pow] at h
    exact le_antisymm (le_of_pow_le_pow_left₀ hn zero_le h.le)
      (le_of_pow_le_pow_left₀ hn zero_le h.ge)
  have tr : ∀ x y : F, w (y ^ 4 - x ^ 4) < maxCoordValuation w a ^ 4 → w x = maxCoordValuation w a → w y = maxCoordValuation w a := by
    intro x y h hx
    apply hPowRootEq 4 y (by norm_num)
    have hFourthVal : w (x ^ 4) = maxCoordValuation w a ^ 4 := by rw [map_pow, hx]
    rw [Valuation.map_eq_of_sub_lt w (by rw [hFourthVal]; exact h), hFourthVal]
  have hSymm20 : ∀ x y : F, w (x - y) = w (y - x) := fun x y => by
    rw [← Valuation.map_neg, neg_sub]
  have hP' : w (a 1 ^ 4 - a 0 ^ 4) < maxCoordValuation w a ^ 4 := by rw [hSymm20]; exact hP
  have hR' : w (a 2 ^ 4 - a 0 ^ 4) < maxCoordValuation w a ^ 4 := by rw [hSymm20]; exact hR
  have h0 : w (a 0) = maxCoordValuation w a := by
    by_contra h0
    have h1 : w (a 1) ≠ maxCoordValuation w a := fun h => h0 (tr _ _ hP h)
    have h2 : w (a 2) ≠ maxCoordValuation w a := fun h => h0 (tr _ _ hR h)
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun k => w (a k))
    have hk' : maxCoordValuation w a = w (a k) := hk
    have lt : ∀ i, w (a i) ≠ maxCoordValuation w a → w (a i ^ 8) < maxCoordValuation w a ^ 8 := fun i hi => by
      rw [map_pow]
      exact pow_lt_pow_left₀ (lt_of_le_of_ne (hle i) hi) zero_le (by norm_num)
    fin_cases k
    · exact h0 hk'.symm
    · exact h1 hk'.symm
    · exact h2 hk'.symm
    · have hValFactor : a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8 - a 0 ^ 8 := by rw [← heq]; ring
      have h3 : w (a 3 ^ 8) = maxCoordValuation w a ^ 8 := by rw [map_pow]; exact congrArg (· ^ 8) hk'.symm
      have : w (a 3 ^ 8) < maxCoordValuation w a ^ 8 := by
        rw [hValFactor]
        exact lt_of_le_of_lt (Valuation.map_sub _ _ _)
          (max_lt (lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (lt 1 h1) (lt 2 h2)))
            (lt 0 h0))
      exact absurd h3 (ne_of_lt this)
  have h1 : w (a 1) = maxCoordValuation w a := tr _ _ hP' h0
  have h2 : w (a 2) = maxCoordValuation w a := tr _ _ hR' h0
  have hN : maxCoordValuation w a ≠ 0 := by
    intro h
    rw [h] at hP
    simp at hP
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · show w (a 3) = maxCoordValuation w a
    apply hPowRootEq 8 _ (by norm_num)
    have hEighthVal : w (a 2 ^ 8) = maxCoordValuation w a ^ 8 := by rw [map_pow, h2]
    have hS : w (a 0 ^ 4 + a 1 ^ 4) ≤ maxCoordValuation w a ^ 4 := by
      refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_) <;> rw [map_pow]
      · exact pow_le_pow_left' (hle 0) 4
      · exact pow_le_pow_left' (hle 1) 4
    have hValFactor : a 3 ^ 8 - a 2 ^ 8 = -((a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 + a 1 ^ 4)) := by
      linear_combination heq
    have hlt : w (a 3 ^ 8 - a 2 ^ 8) < w (a 2 ^ 8) := by
      rw [hValFactor, Valuation.map_neg, map_mul, hEighthVal, show 8 = 4 + 4 from rfl, pow_add]
      calc w (a 0 ^ 4 - a 1 ^ 4) * w (a 0 ^ 4 + a 1 ^ 4)
          ≤ w (a 0 ^ 4 - a 1 ^ 4) * maxCoordValuation w a ^ 4 := mul_le_mul' le_rfl hS
        _ < maxCoordValuation w a ^ 4 * maxCoordValuation w a ^ 4 :=
          mul_lt_mul_of_pos_right hP (zero_lt_iff.mpr (pow_ne_zero _ hN))
    rw [Valuation.map_eq_of_sub_lt w hlt, hEighthVal]

theorem projected_eq_max_coord_valuation_of_forall_dir_val_eq {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (hNonzero : ∀ i, a i ≠ 0) (d : S.Dir)
    (h : ∀ i, S.w d (a i) = maxCoordValuation (S.w d) a) : ∀ i, S.projectedUnitValuation (a i) = maxCoordValuation S.projectedUnitValuation a := by
  have e : ∀ i, S.projectedUnitValuation (a i) = S.projectedUnitValuation (a 0) := fun i =>
    eq_of_dim_eq_of_valuation_order_eq8 (by simpa using hNonzero i) (by simpa using hNonzero 0)
      (by rw [← S.size d, ← S.size d, h, h]) (by rw [S.real2, S.real2])
  intro i
  rw [e i]
  unfold maxCoordValuation
  exact le_antisymm (Finset.le_sup (f := fun k => S.projectedUnitValuation (a k)) (Finset.mem_univ 0))
    (Finset.sup_le fun k _ => (e k).le)

theorem dir_val_bracket_eq_mul_sq_mul_sq {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (e Y : F) (d : S.Dir) (i j : Fin 4)
    (hNonzero : ∀ i, a i ≠ 0) (htop : ∀ i, S.w d (a i) = maxCoordValuation (S.w d) a)
    (hl : S.w d (e * (a i ^ 8 + a j ^ 8)) = S.w d (derivativeBracket D a i j / (a i * a j)))
    (hu : S.w d (a i ^ 8 + a j ^ 8) = S.w d Y ^ 2) :
    S.w d (derivativeBracket D a i j) = S.w d e * S.w d Y ^ 2 * maxCoordValuation (S.w d) a ^ 2 := by
  have e1 : derivativeBracket D a i j = derivativeBracket D a i j / (a i * a j) * (a i * a j) := by
    rw [div_mul_cancel₀ _ (mul_ne_zero (hNonzero i) (hNonzero j))]
  rw [e1, map_mul, ← hl]
  simp only [map_mul, htop, hu, sq, mul_assoc]

theorem ext_root_pow_eq {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1)
    (X : Γ) (hs : NondegenerateSolution D a) (hMaxNeZero3 : maxCoordValuation S.projectedUnitValuation a ≠ 0)
    (h1 : S.projectedUnitValuation (a 0 ^ 4 - a 1 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4 ∧ S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4 ∧
      S.projectedUnitValuation (a 1 ^ 4 - a 2 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4)
    (e : F) (he : S.projectedUnitValuation e * maxCoordValuation S.projectedUnitValuation a ^ 8 = normalizedBracketSup D S.projectedUnitValuation a ∧ ∀ i j, i ≠ j → S.projectedUnitValuation (a i) = maxCoordValuation S.projectedUnitValuation a →
      S.projectedUnitValuation (a j) = maxCoordValuation S.projectedUnitValuation a → S.projectedUnitValuation (a i ^ 8 + a j ^ 8) = maxCoordValuation S.projectedUnitValuation a ^ 8 ∧
        S.projectedUnitValuation (derivativeBracket D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < normalizedBracketSup D S.projectedUnitValuation a)
    (d : S.Dir) (s : Bool) (hBound158 : ∀ i, S.projectedUnitValuation (a i) = maxCoordValuation S.projectedUnitValuation a)
    (htop : ∀ i, S.w d (a i) = maxCoordValuation (S.w d) a)
    (hnx : normalizedBracketPairMax D (S.w d) (selectedColumn a (algebraMap K F z) (0, s)) *
      normalizedBracketSup D (S.w d) (selectedColumn a (algebraMap K F z) (0, s)) ≤ X) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hNonzero := hs.ne
  have heq := hs.eq
  have hN : maxCoordValuation (S.w d) a ≠ 0 := by rw [← htop 0]; simpa using hNonzero 0
  have hM : 0 < maxCoordValuation (S.w d) a ^ 2 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have hExtProdLt := ext_prod_val_lt D (S.w d) a z hz (0, s)
  rw [hExtProdLt.2] at hnx
  have hRoot01Lt := dir_val_bracket_eq_mul_sq_mul_sq S a e _ d 0 1 hNonzero htop
    (ext_pow_val_le S a e he 0 1 (by decide) (hBound158 0) (hBound158 1) d)
    (dir_val_octic_add_eq_sq_first_pair S a heq hMaxNeZero3 h1.1 0 1 (Or.inl ⟨rfl, rfl⟩) d)
  have hRoot02Lt := dir_val_bracket_eq_mul_sq_mul_sq S a e _ d 0 2 hNonzero htop
    (ext_pow_val_le S a e he 0 2 (by decide) (hBound158 0) (hBound158 2) d)
    (dir_val_octic_add_eq_sq_cross_pair S a heq hMaxNeZero3 h1.2.1 0 2 (Or.inl ⟨rfl, rfl⟩) d)
  have hRootPow7 := dir_val_bracket_eq_mul_sq_mul_sq S a e _ d 1 2 hNonzero htop
    (ext_pow_val_le S a e he 1 2 (by decide) (hBound158 1) (hBound158 2) d)
    (ext_sum_val_ne S a heq hMaxNeZero3 h1.2.2 1 2 (Or.inl ⟨rfl, rfl⟩) d)
  have hep : ∀ q : Fin 4 × Fin 4,
      S.w d (derivativeBracket D a q.1 q.2) ≤ normalizedBracketSup D (S.w d) a * maxCoordValuation (S.w d) a ^ 2 := by
    intro q
    unfold normalizedBracketSup
    rw [div_mul_cancel₀ _ (pow_ne_zero _ hN)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (derivativeBracket D a q.1 q.2)) (Finset.mem_univ q)
  have hnn : S.w d (derivativeBracket D a 0 1) ≤
      normalizedBracketPairMax D (S.w d) (selectedColumn a (algebraMap K F z) (0, s)) * maxCoordValuation (S.w d) a ^ 2 := by
    unfold normalizedBracketPairMax
    rw [hExtProdLt.1, div_mul_cancel₀ _ (pow_ne_zero _ hN)]
    cases s <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, derivativeBracket]
  have hA := le_of_mul_le_mul_right (hRoot01Lt ▸ hnn) hM
  have hB := le_of_mul_le_mul_right (hRoot02Lt ▸ hep (0, 2)) hM
  have hC := le_of_mul_le_mul_right (hRootPow7 ▸ hep (1, 2)) hM
  apply le_of_pow_le_pow_left₀ two_ne_zero zero_le
  calc S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ^ 2
      = (S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2) ^ 2 *
          ((S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2) *
            (S.w d e * S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2)) := by
        simp only [map_mul, pow_succ, pow_zero, one_mul]
        ac_rfl
    _ ≤ normalizedBracketPairMax D (S.w d) (selectedColumn a (algebraMap K F z) (0, s)) ^ 2 * (normalizedBracketSup D (S.w d) a * normalizedBracketSup D (S.w d) a) :=
        mul_le_mul' (pow_le_pow_left' hA 2) (mul_le_mul' hB hC)
    _ = (normalizedBracketPairMax D (S.w d) (selectedColumn a (algebraMap K F z) (0, s)) * normalizedBracketSup D (S.w d) a) ^ 2 := by
        simp only [pow_succ, pow_zero, one_mul]
        ac_rfl
    _ ≤ X ^ 2 := pow_le_pow_left' hnx 2


theorem charZero_root_pow_ne {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (h1 : b 1 ≠ 0) (h3 : b 3 ≠ 0)
    (hbe : octicDifference b ≠ 0) :
    weightedSymbol D δ b = b 3 ^ 5 * lam D b / b 1 ^ 5 *
      ((((b 2 / b 3) ^ 4 - 1) + (δ ((b 2 / b 3) ^ 8 - 1) / 2 - 4 * (b 2 / b 3) ^ 7 * δ (b 2 / b 3) -
        ((b 2 / b 3) ^ 4 - 1))) * D (b 1 / b 3) +
        (b 2 / b 3) ^ 7 *
          (4 * (δ (b 2 / b 3) * D (b 1 / b 3) - δ (b 1 / b 3) * D (b 2 / b 3)))) := by
  have h2 : (2 : F) ≠ 0 := by
    have : (algebraMap K F 2) ≠ 0 := (map_ne_zero _).mpr two_ne_zero
    rwa [map_ofNat] at this
  have hg : octicDifference b / b 3 ^ 8 = (b 2 / b 3) ^ 8 - 1 := by
    unfold octicDifference
    field_simp
    linear_combination heq
  have hEighthLt : octicDifference b = ((b 2 / b 3) ^ 8 - 1) * b 3 ^ 8 := by
    rw [← hg, div_mul_cancel₀ _ (pow_ne_zero _ h3)]
  have hD : D ((b 2 / b 3) ^ 8 - 1) = 8 * (b 2 / b 3) ^ 7 * D (b 2 / b 3) := by
    rw [map_sub, Derivation.map_one_eq_zero, sub_zero, Derivation.leibniz_pow]
    simp only [nsmul_eq_mul, smul_eq_mul]
    push_cast
    ring
  have hB : (b 2 / b 3) ^ 8 - 1 ≠ 0 := by
    rw [← hg]
    exact div_ne_zero hbe (pow_ne_zero _ h3)
  have hh : b 1 / b 3 ≠ 0 := div_ne_zero h1 h3
  unfold weightedSymbol symbol
  rw [hg, hD, hEighthLt]
  generalize δ ((b 2 / b 3) ^ 8 - 1) = u1
  generalize δ (b 1 / b 3) = hLeMul3
  generalize δ (b 2 / b 3) = hLeU
  generalize D (b 1 / b 3) = u4
  generalize D (b 2 / b 3) = hComparison
  generalize b 2 / b 3 = B at hB ⊢
  field_simp
  ring

theorem ext_root_pow_ne {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) (h3 : b 3 ≠ 0) :
    scaledDeletedRowMinor D δ b 0 = b 3 ^ 3 * (4 * (δ (b 2 / b 3) * D (b 1 / b 3) - δ (b 1 / b 3) * D (b 2 / b 3))) +
      4 * b 3 ^ 2 * (D (b 1 / b 3) * (δ (b 2) - (b 2 / b 3 * δ (b 3) + b 3 * δ (b 2 / b 3))) -
        D (b 2 / b 3) * (δ (b 1) - (b 1 / b 3 * δ (b 3) + b 3 * δ (b 1 / b 3)))) := by
  have hq : ∀ x, D (x / b 3) = (b 3 * D x - x * D (b 3)) / b 3 ^ 2 := fun x => by
    rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    field_simp
  unfold scaledDeletedRowMinor deletedRowDerivativeMinor
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Function.comp_apply, hq]
  have hValFactor : (Fin.succ (2 : Fin 3) : Fin 4) = 3 := rfl
  simp only [Fin.succAbove_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, hValFactor,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  generalize δ (b 1 / b 3) = hLeMul3
  generalize δ (b 2 / b 3) = hLeU
  field_simp
  ring

theorem charZero_deriv_root_ne {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (w : Valuation F Γ) (b : Fin 4 → F) (N : Γ)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (h1 : b 1 ≠ 0) (h3 : b 3 ≠ 0)
    (hbe : octicDifference b ≠ 0) (hN : ∀ i, w (b i) = N) (r : F)
    (hr : r = (((b 2 / b 3) ^ 4 - 1) + (δ ((b 2 / b 3) ^ 8 - 1) / 2 -
        4 * (b 2 / b 3) ^ 7 * δ (b 2 / b 3) - ((b 2 / b 3) ^ 4 - 1))) * D (b 1 / b 3) -
        (b 2 / b 3) ^ 7 * (4 * b 3 ^ 2 *
          (D (b 1 / b 3) * (δ (b 2) - (b 2 / b 3 * δ (b 3) + b 3 * δ (b 2 / b 3))) -
            D (b 2 / b 3) * (δ (b 1) - (b 1 / b 3 * δ (b 3) + b 3 * δ (b 1 / b 3))))) / b 3 ^ 3)
    (hExprBound2 : w r < w ((b 2 / b 3) ^ 7 * scaledDeletedRowMinor D δ b 0 / b 3 ^ 3)) :
    w (weightedSymbol D δ b) * N ^ 3 = w (lam D b) * w (scaledDeletedRowMinor D δ b 0) := by
  have hMaxNeZero3 : N ≠ 0 := by rw [← hN 3]; simpa using h3
  have hB : w (b 2 / b 3) = 1 := by rw [map_div₀, hN, hN, div_self hMaxNeZero3]
  have h31 : w (b 3 / b 1) = 1 := by rw [map_div₀, hN, hN, div_self hMaxNeZero3]
  have key : (((b 2 / b 3) ^ 4 - 1) + (δ ((b 2 / b 3) ^ 8 - 1) / 2 -
      4 * (b 2 / b 3) ^ 7 * δ (b 2 / b 3) - ((b 2 / b 3) ^ 4 - 1))) * D (b 1 / b 3) +
      (b 2 / b 3) ^ 7 * (4 * (δ (b 2 / b 3) * D (b 1 / b 3) - δ (b 1 / b 3) * D (b 2 / b 3))) =
      (b 2 / b 3) ^ 7 * scaledDeletedRowMinor D δ b 0 / b 3 ^ 3 + r := by
    rw [hr, ext_root_pow_ne D δ b h3]
    field_simp
    ring
  have eA : b 3 ^ 5 * lam D b / b 1 ^ 5 = (b 3 / b 1) ^ 5 * lam D b := by
    field_simp
  have hCancel : (b 2 / b 3) ^ 7 * scaledDeletedRowMinor D δ b 0 / b 3 ^ 3 * b 3 ^ 3 = (b 2 / b 3) ^ 7 * scaledDeletedRowMinor D δ b 0 := by
    field_simp
  rw [charZero_root_pow_ne D δ b heq h1 h3 hbe, key, eA, map_mul, map_mul, map_pow, h31,
    one_pow, one_mul, Valuation.map_add_eq_of_lt_left _ hExprBound2, mul_assoc, ← hN 3, ← map_pow,
    ← map_mul, hCancel, map_mul, map_pow, hB, one_pow, one_mul]

theorem ext_deriv_root_val {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a : Fin 4 → F) (i j : Fin 4) : derivativeBracket D a i j = - derivativeBracket D a j i := by
  unfold derivativeBracket
  ring

theorem ext_deriv_root_lt {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (hs : NondegenerateSolution D a)
    (hMaxNeZero3 : maxCoordValuation S.projectedUnitValuation a ≠ 0)
    (h1 : S.projectedUnitValuation (a 0 ^ 4 - a 1 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4 ∧ S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4 ∧
      S.projectedUnitValuation (a 1 ^ 4 - a 2 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4)
    (e : F) (he : S.projectedUnitValuation e * maxCoordValuation S.projectedUnitValuation a ^ 8 = normalizedBracketSup D S.projectedUnitValuation a ∧ ∀ i j, i ≠ j → S.projectedUnitValuation (a i) = maxCoordValuation S.projectedUnitValuation a →
      S.projectedUnitValuation (a j) = maxCoordValuation S.projectedUnitValuation a → S.projectedUnitValuation (a i ^ 8 + a j ^ 8) = maxCoordValuation S.projectedUnitValuation a ^ 8 ∧
        S.projectedUnitValuation (derivativeBracket D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < normalizedBracketSup D S.projectedUnitValuation a)
    (d : S.Dir) (hBound158 : ∀ i, S.projectedUnitValuation (a i) = maxCoordValuation S.projectedUnitValuation a)
    (htop : ∀ i, S.w d (a i) = maxCoordValuation (S.w d) a) (q : Fin 4 × Fin 4) :
    S.w d (derivativeBracket D a q.1 q.2) ≤ S.w d e * max (max (S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2)
      (S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2)) (S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2) * maxCoordValuation (S.w d) a ^ 2 := by
  have hNonzero := hs.ne
  have heq := hs.eq
  have hRoot01Lt := dir_val_bracket_eq_mul_sq_mul_sq S a e _ d 0 1 hNonzero htop
    (ext_pow_val_le S a e he 0 1 (by decide) (hBound158 0) (hBound158 1) d)
    (dir_val_octic_add_eq_sq_first_pair S a heq hMaxNeZero3 h1.1 0 1 (Or.inl ⟨rfl, rfl⟩) d)
  have hRoot23Lt := dir_val_bracket_eq_mul_sq_mul_sq S a e _ d 2 3 hNonzero htop
    (ext_pow_val_le S a e he 2 3 (by decide) (hBound158 2) (hBound158 3) d)
    (dir_val_octic_add_eq_sq_first_pair S a heq hMaxNeZero3 h1.1 2 3 (Or.inr ⟨rfl, rfl⟩) d)
  have hRoot02Lt := dir_val_bracket_eq_mul_sq_mul_sq S a e _ d 0 2 hNonzero htop
    (ext_pow_val_le S a e he 0 2 (by decide) (hBound158 0) (hBound158 2) d)
    (dir_val_octic_add_eq_sq_cross_pair S a heq hMaxNeZero3 h1.2.1 0 2 (Or.inl ⟨rfl, rfl⟩) d)
  have hRoot13Lt := dir_val_bracket_eq_mul_sq_mul_sq S a e _ d 1 3 hNonzero htop
    (ext_pow_val_le S a e he 1 3 (by decide) (hBound158 1) (hBound158 3) d)
    (dir_val_octic_add_eq_sq_cross_pair S a heq hMaxNeZero3 h1.2.1 1 3 (Or.inr ⟨rfl, rfl⟩) d)
  have hRootPow7 := dir_val_bracket_eq_mul_sq_mul_sq S a e _ d 1 2 hNonzero htop
    (ext_pow_val_le S a e he 1 2 (by decide) (hBound158 1) (hBound158 2) d)
    (ext_sum_val_ne S a heq hMaxNeZero3 h1.2.2 1 2 (Or.inl ⟨rfl, rfl⟩) d)
  have hRoot03Lt := dir_val_bracket_eq_mul_sq_mul_sq S a e _ d 0 3 hNonzero htop
    (ext_pow_val_le S a e he 0 3 (by decide) (hBound158 0) (hBound158 3) d)
    (ext_sum_val_ne S a heq hMaxNeZero3 h1.2.2 0 3 (Or.inr ⟨rfl, rfl⟩) d)
  have hSymm20 : ∀ i j, S.w d (derivativeBracket D a i j) = S.w d (derivativeBracket D a j i) := fun i j => by
    rw [ext_deriv_root_val D a i j, Valuation.map_neg]
  have hBound01 : S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 * maxCoordValuation (S.w d) a ^ 2 ≤ S.w d e *
      max (max (S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2) (S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2))
        (S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2) * maxCoordValuation (S.w d) a ^ 2 :=
    mul_le_mul' (mul_le_mul' le_rfl (le_trans (le_max_left _ _) (le_max_left _ _))) le_rfl
  have hBound02 : S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 * maxCoordValuation (S.w d) a ^ 2 ≤ S.w d e *
      max (max (S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2) (S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2))
        (S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2) * maxCoordValuation (S.w d) a ^ 2 :=
    mul_le_mul' (mul_le_mul' le_rfl (le_trans (le_max_right _ _) (le_max_left _ _))) le_rfl
  have bQ : S.w d e * S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 * maxCoordValuation (S.w d) a ^ 2 ≤ S.w d e *
      max (max (S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2) (S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2))
        (S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2) * maxCoordValuation (S.w d) a ^ 2 :=
    mul_le_mul' (mul_le_mul' le_rfl (le_max_right _ _)) le_rfl
  obtain ⟨i, j⟩ := q
  fin_cases i <;> fin_cases j
  all_goals first
    | (show S.w d (derivativeBracket D a 0 0) ≤ _; simp [derivativeBracket])
    | (show S.w d (derivativeBracket D a 0 1) ≤ _; rw [hRoot01Lt]; exact hBound01)
    | (show S.w d (derivativeBracket D a 0 2) ≤ _; rw [hRoot02Lt]; exact hBound02)
    | (show S.w d (derivativeBracket D a 0 3) ≤ _; rw [hRoot03Lt]; exact bQ)
    | (show S.w d (derivativeBracket D a 1 0) ≤ _; rw [hSymm20, hRoot01Lt]; exact hBound01)
    | (show S.w d (derivativeBracket D a 1 1) ≤ _; simp [derivativeBracket])
    | (show S.w d (derivativeBracket D a 1 2) ≤ _; rw [hRootPow7]; exact bQ)
    | (show S.w d (derivativeBracket D a 1 3) ≤ _; rw [hRoot13Lt]; exact hBound02)
    | (show S.w d (derivativeBracket D a 2 0) ≤ _; rw [hSymm20, hRoot02Lt]; exact hBound02)
    | (show S.w d (derivativeBracket D a 2 1) ≤ _; rw [hSymm20, hRootPow7]; exact bQ)
    | (show S.w d (derivativeBracket D a 2 2) ≤ _; simp [derivativeBracket])
    | (show S.w d (derivativeBracket D a 2 3) ≤ _; rw [hRoot23Lt]; exact hBound01)
    | (show S.w d (derivativeBracket D a 3 0) ≤ _; rw [hSymm20, hRoot03Lt]; exact bQ)
    | (show S.w d (derivativeBracket D a 3 1) ≤ _; rw [hSymm20, hRoot13Lt]; exact hBound02)
    | (show S.w d (derivativeBracket D a 3 2) ≤ _; rw [hSymm20, hRoot23Lt]; exact hBound01)
    | (show S.w d (derivativeBracket D a 3 3) ≤ _; simp [derivativeBracket])

theorem charZero_deriv_root_val {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1)
    (hs : NondegenerateSolution D a) (hMaxNeZero3 : maxCoordValuation S.projectedUnitValuation a ≠ 0)
    (h1 : S.projectedUnitValuation (a 0 ^ 4 - a 1 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4 ∧ S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4 ∧
      S.projectedUnitValuation (a 1 ^ 4 - a 2 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4)
    (e : F) (he : S.projectedUnitValuation e * maxCoordValuation S.projectedUnitValuation a ^ 8 = normalizedBracketSup D S.projectedUnitValuation a ∧ ∀ i j, i ≠ j → S.projectedUnitValuation (a i) = maxCoordValuation S.projectedUnitValuation a →
      S.projectedUnitValuation (a j) = maxCoordValuation S.projectedUnitValuation a → S.projectedUnitValuation (a i ^ 8 + a j ^ 8) = maxCoordValuation S.projectedUnitValuation a ^ 8 ∧
        S.projectedUnitValuation (derivativeBracket D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < normalizedBracketSup D S.projectedUnitValuation a)
    (d : S.Dir) (s : Bool) (hBound158 : ∀ i, S.projectedUnitValuation (a i) = maxCoordValuation S.projectedUnitValuation a)
    (htop : ∀ i, S.w d (a i) = maxCoordValuation (S.w d) a) (b : Fin 4 → F)
    (hb : b = selectedColumn a (algebraMap K F z) (0, s))
    (hnn : normalizedBracketPairMax D (S.w d) b < normalizedBracketSup D (S.w d) b)
    (hmi : S.w d (scaledDeletedRowMinor D (S.δ d) b 0) =
      S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 - a 2 ^ 4) * maxCoordValuation (S.w d) a ^ 3)
    (hExprBound2 : S.w d ((((b 2 / b 3) ^ 4 - 1) + (S.δ d ((b 2 / b 3) ^ 8 - 1) / 2 -
        4 * (b 2 / b 3) ^ 7 * S.δ d (b 2 / b 3) - ((b 2 / b 3) ^ 4 - 1))) * D (b 1 / b 3) -
        (b 2 / b 3) ^ 7 * (4 * b 3 ^ 2 *
          (D (b 1 / b 3) * (S.δ d (b 2) -
            (b 2 / b 3 * S.δ d (b 3) + b 3 * S.δ d (b 2 / b 3))) -
            D (b 2 / b 3) * (S.δ d (b 1) -
              (b 1 / b 3 * S.δ d (b 3) + b 3 * S.δ d (b 1 / b 3))))) / b 3 ^ 3) <
      S.w d ((b 2 / b 3) ^ 7 * scaledDeletedRowMinor D (S.δ d) b 0 / b 3 ^ 3)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤
      S.w d (weightedSymbol D (S.δ d) b) := by
  have hNonzero := hs.ne
  have heq := hs.eq
  have hN : maxCoordValuation (S.w d) a ≠ 0 := by rw [← htop 0]; simpa using hNonzero 0
  have hM : 0 < maxCoordValuation (S.w d) a ^ 2 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have hExtProdLt := ext_prod_val_lt D (S.w d) a z hz (0, s)
  rw [← hb] at hExtProdLt
  have hOcticEq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8 := by
    rw [hb]
    cases s
    · simpa [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates] using heq
    · simp only [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, if_true]
      simp
      linear_combination (-1 : F) * heq
  have hValEq78 : ∀ i, S.w d (b i) = maxCoordValuation (S.w d) a := by
    intro i
    rw [hb]
    cases s <;> fin_cases i <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, htop]
  have hBaseLe14 : ∀ i, b i ≠ 0 := by
    intro i
    rw [hb]
    cases s <;> fin_cases i <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, hNonzero]
  have hbe : octicDifference b ≠ 0 := by
    rw [hb]
    unfold octicDifference
    cases s
    · simpa [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, sub_eq_zero] using hs.off.1
    · simp only [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, if_true]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
      intro h
      apply hs.off.1
      linear_combination h + heq
  have hA := charZero_deriv_root_ne D (S.δ d) (S.w d) b (maxCoordValuation (S.w d) a) hOcticEq (hBaseLe14 1) (hBaseLe14 3)
    hbe hValEq78 _ rfl hExprBound2
  have hRoot01Lt := dir_val_bracket_eq_mul_sq_mul_sq S a e _ d 0 1 hNonzero htop
    (ext_pow_val_le S a e he 0 1 (by decide) (hBound158 0) (hBound158 1) d)
    (dir_val_octic_add_eq_sq_first_pair S a heq hMaxNeZero3 h1.1 0 1 (Or.inl ⟨rfl, rfl⟩) d)
  have hRoot13Lt := dir_val_bracket_eq_mul_sq_mul_sq S a e _ d 1 3 hNonzero htop
    (ext_pow_val_le S a e he 1 3 (by decide) (hBound158 1) (hBound158 3) d)
    (dir_val_octic_add_eq_sq_cross_pair S a heq hMaxNeZero3 h1.2.1 1 3 (Or.inr ⟨rfl, rfl⟩) d)
  have hLamLe10 : S.w d (lam D b) = S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 := by
    have e1 : S.w d (lam D b) * (S.w d (b 1) * S.w d (b 3)) = S.w d (derivativeBracket D a 1 3) := by
      rw [← map_mul, ← map_mul]
      unfold lam
      rw [div_mul_cancel₀ _ (mul_ne_zero (hBaseLe14 1) (hBaseLe14 3)), hb]
      cases s
      · simp only [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates]
        simp only [Bool.false_eq_true, if_false, Matrix.cons_val_zero]
        rw [ext_deriv_root_val, Valuation.map_neg]
      · simp only [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, if_true]
        simp [derivativeBracket]
    rw [hValEq78, hValEq78, ← sq, hRoot13Lt] at e1
    exact mul_right_cancel₀ (pow_ne_zero _ hN) e1
  have hSymbolBound : S.w d (weightedSymbol D (S.δ d) b) =
      S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 *
        (S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 - a 2 ^ 4)) := by
    rw [hLamLe10, hmi] at hA
    apply mul_right_cancel₀ (pow_ne_zero 3 hN)
    rw [hA]
    simp only [mul_assoc]
  have hQR : S.w d (a 1 ^ 4 - a 2 ^ 4) ≤ S.w d (a 0 ^ 4 - a 2 ^ 4) := by
    by_contra hlt
    rw [not_le] at hlt
    have hPQ : S.w d (a 0 ^ 4 - a 1 ^ 4) = S.w d (a 1 ^ 4 - a 2 ^ 4) := by
      have e2 : a 0 ^ 4 - a 1 ^ 4 = -((a 1 ^ 4 - a 2 ^ 4) - (a 0 ^ 4 - a 2 ^ 4)) := by ring
      rw [e2, Valuation.map_neg, Valuation.map_sub_eq_of_lt_left _ hlt]
    have hmax : max (max (S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2) (S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2))
        (S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2) = S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 := by
      rw [hPQ, max_eq_left (pow_le_pow_left' hlt.le 2), max_self]
    have hep : normalizedBracketSup D (S.w d) a * maxCoordValuation (S.w d) a ^ 2 ≤
        S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 * maxCoordValuation (S.w d) a ^ 2 := by
      unfold normalizedBracketSup
      rw [div_mul_cancel₀ _ (pow_ne_zero _ hN)]
      refine Finset.sup_le fun q _ => ?_
      have := ext_deriv_root_lt S a hs hMaxNeZero3 h1 e he d hBound158 htop q
      rwa [hmax] at this
    have hDigit01Le : S.w d (derivativeBracket D a 0 1) ≤ normalizedBracketPairMax D (S.w d) b * maxCoordValuation (S.w d) a ^ 2 := by
      unfold normalizedBracketPairMax
      rw [hExtProdLt.1, div_mul_cancel₀ _ (pow_ne_zero _ hN), hb]
      cases s <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, derivativeBracket]
    rw [hRoot01Lt] at hDigit01Le
    rw [hExtProdLt.2] at hnn
    have := lt_of_le_of_lt (le_of_mul_le_mul_right (le_trans hep hDigit01Le) hM) hnn
    exact lt_irrefl _ this
  rw [hSymbolBound]
  simp only [map_mul, map_pow]
  calc S.w d e ^ 2 * S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 *
        S.w d (a 1 ^ 4 - a 2 ^ 4)
      ≤ S.w d e ^ 2 * S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 *
        S.w d (a 0 ^ 4 - a 2 ^ 4) := mul_le_mul' le_rfl hQR
    _ = S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 *
        (S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 - a 2 ^ 4)) := by
      simp only [pow_succ, pow_zero, one_mul]
      ac_rfl

theorem val_delta_add_le {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hA : IsApproximateDerivation2 2 w δ) (x y : F) (hy : y ≠ 0) :
    w (δ x - (x / y * δ y + y * δ (x / y))) ≤ w 2 * (w (x / y) * w y) := by
  have h := hA.mul (x / y) y
  rw [div_mul_cancel₀ _ hy] at h
  have e : δ x - (x / y * δ y + y * δ (x / y)) = δ x - x / y * δ y - y * δ (x / y) := by ring
  rw [e]
  simpa using h

theorem height_lift_bound (translationBound2 : DyadicOcticApproximationBounds) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (d : S.Dir)
    (b : Fin 4 → F) (T : F) (N : Γ) (hValEq78 : ∀ i, S.w d (b i) = N) (hBaseLe14 : ∀ i, b i ≠ 0)
    (hValEq76 : S.w d ((b 2 / b 3) ^ 7 * scaledDeletedRowMinor D (S.δ d) b 0 / b 3 ^ 3) = S.w d T)
    (hDerivDiv : S.w d (2 * D (b 1 / b 3)) < S.w d T) (hDerivZero21 : S.w d (2 * D (b 2 / b 3)) < S.w d T)
    (hQ : S.w d (((b 2 / b 3) ^ 4 - 1) * D (b 1 / b 3)) < S.w d T)
    (hFourthSubLt : S.w d ((b 2 / b 3) ^ 4 - 1) < 1) :
    S.w d ((((b 2 / b 3) ^ 4 - 1) + (S.δ d ((b 2 / b 3) ^ 8 - 1) / 2 -
        4 * (b 2 / b 3) ^ 7 * S.δ d (b 2 / b 3) - ((b 2 / b 3) ^ 4 - 1))) * D (b 1 / b 3) -
        (b 2 / b 3) ^ 7 * (4 * b 3 ^ 2 *
          (D (b 1 / b 3) * (S.δ d (b 2) -
            (b 2 / b 3 * S.δ d (b 3) + b 3 * S.δ d (b 2 / b 3))) -
            D (b 2 / b 3) * (S.δ d (b 1) -
              (b 1 / b 3 * S.δ d (b 3) + b 3 * S.δ d (b 1 / b 3))))) / b 3 ^ 3) <
      S.w d ((b 2 / b 3) ^ 7 * scaledDeletedRowMinor D (S.δ d) b 0 / b 3 ^ 3) := by
  rw [hValEq76]
  set w := S.w d with hw
  set δ := S.δ d with hδ
  have hMaxNeZero3 : N ≠ 0 := by rw [← hValEq78 0]; simpa using hBaseLe14 0
  have hMaxPowPos3 : 0 < N := zero_lt_iff.mpr hMaxNeZero3
  have hB : w (b 2 / b 3) = 1 := by rw [map_div₀, hValEq78, hValEq78, div_self hMaxNeZero3]
  have hh : w (b 1 / b 3) = 1 := by rw [map_div₀, hValEq78, hValEq78, div_self hMaxNeZero3]
  have h2 : w 2 < 1 := dir_val_two_lt_one S d
  have hTwoLeOne2 : w 2 ≤ 1 := h2.le
  have h4 : w 4 ≤ w 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mul_le_of_le_one_left' hTwoLeOne2
  have hB1 : w (b 2 / b 3 - 1) < 1 := by
    have e : (b 2 / b 3 - 1) ^ 4 = ((b 2 / b 3) ^ 4 - 1) +
        2 * (-2 * (b 2 / b 3) ^ 3 + 3 * (b 2 / b 3) ^ 2 - 2 * (b 2 / b 3) + 1) := by ring
    have hc : w (-2 * (b 2 / b 3) ^ 3 + 3 * (b 2 / b 3) ^ 2 - 2 * (b 2 / b 3) + 1) ≤ 1 := by
      have hi : ∀ n : ℕ, w (2 * (b 2 / b 3) ^ n) ≤ 1 := fun n => by
        rw [map_mul, map_pow, hB, one_pow, mul_one]
        exact hTwoLeOne2
      have hj : ∀ n : ℕ, w ((b 2 / b 3) ^ n) ≤ 1 := fun n => by
        rw [map_pow, hB, one_pow]
      have e' : -2 * (b 2 / b 3) ^ 3 + 3 * (b 2 / b 3) ^ 2 - 2 * (b 2 / b 3) + 1 =
          -(2 * (b 2 / b 3) ^ 3) + (2 * (b 2 / b 3) ^ 2 + (b 2 / b 3) ^ 2) -
            2 * (b 2 / b 3) ^ 1 + (b 2 / b 3) ^ 0 := by ring
      rw [e']
      exact Valuation.map_add_le w (Valuation.map_sub_le w (Valuation.map_add_le w
        (by rw [Valuation.map_neg]; exact hi 3) (Valuation.map_add_le w (hi 2) (hj 2))) (hi 1))
        (hj 0)
    have hFourLt4 : w ((b 2 / b 3 - 1) ^ 4) < 1 := by
      rw [e]
      refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hFourthSubLt ?_)
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' hc) h2
    rw [map_pow] at hFourLt4
    exact (pow_lt_one_iff_of_nonneg zero_le (by norm_num)).mp hFourLt4
  have hRelBound2 := (translationBound2 K F w δ h2 (S.ap d)).2 (b 2 / b 3) hB1
  have hSqLt6 := val_delta_add_le w δ (S.ap d) (b 1) (b 3) (hBaseLe14 3)
  have hBoundPos3 := val_delta_add_le w δ (S.ap d) (b 2) (b 3) (hBaseLe14 3)
  rw [hh, hValEq78 3, one_mul] at hSqLt6
  rw [hB, hValEq78 3, one_mul] at hBoundPos3
  have hD1Lt : w 2 * w (D (b 1 / b 3)) < w T := by rw [← map_mul]; exact hDerivDiv
  have hD2Lt : w 2 * w (D (b 2 / b 3)) < w T := by rw [← map_mul]; exact hDerivZero21
  have hε : w ((δ ((b 2 / b 3) ^ 8 - 1) / 2 - 4 * (b 2 / b 3) ^ 7 * δ (b 2 / b 3) -
      ((b 2 / b 3) ^ 4 - 1)) * D (b 1 / b 3)) < w T := by
    rw [map_mul]
    refine lt_of_le_of_lt (mul_le_mul' hRelBound2 le_rfl) ?_
    rcases le_total (w (2 * ((b 2 / b 3) ^ 2 - 1))) (max (w 4) (w ((b 2 / b 3) ^ 8 - 1))) with
      hm | hm
    · rw [max_eq_right hm]
      rcases le_total (w 4) (w ((b 2 / b 3) ^ 8 - 1)) with hm' | hm'
      · rw [max_eq_right hm']
        have e : (b 2 / b 3) ^ 8 - 1 = ((b 2 / b 3) ^ 4 - 1) * ((b 2 / b 3) ^ 4 + 1) := by ring
        have hp : w ((b 2 / b 3) ^ 4 + 1) ≤ 1 := by
          refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
          · rw [map_pow, hB, one_pow]
          · rw [map_one]
        rw [e, map_mul]
        refine lt_of_le_of_lt ?_ hQ
        rw [map_mul, mul_assoc, mul_comm (w ((b 2 / b 3) ^ 4 + 1)), ← mul_assoc]
        exact mul_le_of_le_one_right' hp
      · rw [max_eq_left hm']
        exact lt_of_le_of_lt (mul_le_mul' h4 le_rfl) hD1Lt
    · rw [max_eq_left hm, map_mul]
      have hp : w ((b 2 / b 3) ^ 2 - 1) ≤ 1 := by
        refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_)
        · rw [map_pow, hB, one_pow]
        · rw [map_one]
      refine lt_of_le_of_lt ?_ hD1Lt
      exact mul_le_mul' (mul_le_of_le_one_right' hp) le_rfl
  have hL : w ((b 2 / b 3) ^ 7 * (4 * b 3 ^ 2 *
      (D (b 1 / b 3) * (δ (b 2) - (b 2 / b 3 * δ (b 3) + b 3 * δ (b 2 / b 3))) -
        D (b 2 / b 3) * (δ (b 1) - (b 1 / b 3 * δ (b 3) + b 3 * δ (b 1 / b 3))))) / b 3 ^ 3) <
      w T := by
    have e : (b 2 / b 3) ^ 7 * (4 * b 3 ^ 2 *
        (D (b 1 / b 3) * (δ (b 2) - (b 2 / b 3 * δ (b 3) + b 3 * δ (b 2 / b 3))) -
          D (b 2 / b 3) * (δ (b 1) - (b 1 / b 3 * δ (b 3) + b 3 * δ (b 1 / b 3))))) / b 3 ^ 3 =
        (b 2 / b 3) ^ 7 * 4 *
        (D (b 1 / b 3) * (δ (b 2) - (b 2 / b 3 * δ (b 3) + b 3 * δ (b 2 / b 3))) -
          D (b 2 / b 3) * (δ (b 1) - (b 1 / b 3 * δ (b 3) + b 3 * δ (b 1 / b 3)))) / b 3 := by
      field_simp
    rw [e, map_div₀, map_mul, map_mul, map_pow, hB, one_pow, one_mul, hValEq78 3]
    rw [div_lt_iff₀ hMaxPowPos3]
    refine lt_of_le_of_lt (mul_le_mul' le_rfl (Valuation.map_sub _ _ _)) ?_
    have hMaxLeFirstPair : w (D (b 1 / b 3) * (δ (b 2) - (b 2 / b 3 * δ (b 3) + b 3 * δ (b 2 / b 3)))) ≤
        w 2 * w (D (b 1 / b 3)) * N := by
      rw [map_mul, mul_comm (w 2), mul_assoc]
      exact mul_le_mul' le_rfl hBoundPos3
    have hMaxLeLastPair : w (D (b 2 / b 3) * (δ (b 1) - (b 1 / b 3 * δ (b 3) + b 3 * δ (b 1 / b 3)))) ≤
        w 2 * w (D (b 2 / b 3)) * N := by
      rw [map_mul, mul_comm (w 2), mul_assoc]
      exact mul_le_mul' le_rfl hSqLt6
    have hFourLeOne : w 4 ≤ 1 := le_trans h4 hTwoLeOne2
    rcases le_total (w (D (b 1 / b 3) * (δ (b 2) - (b 2 / b 3 * δ (b 3) + b 3 * δ (b 2 / b 3)))))
      (w (D (b 2 / b 3) * (δ (b 1) - (b 1 / b 3 * δ (b 3) + b 3 * δ (b 1 / b 3))))) with hm | hm
    · rw [max_eq_right hm]
      calc w 4 * w (D (b 2 / b 3) * (δ (b 1) - (b 1 / b 3 * δ (b 3) + b 3 * δ (b 1 / b 3))))
          ≤ w (D (b 2 / b 3) * (δ (b 1) - (b 1 / b 3 * δ (b 3) + b 3 * δ (b 1 / b 3)))) :=
            mul_le_of_le_one_left' hFourLeOne
        _ ≤ w 2 * w (D (b 2 / b 3)) * N := hMaxLeLastPair
        _ < w T * N := mul_lt_mul_of_pos_right hD2Lt hMaxPowPos3
    · rw [max_eq_left hm]
      calc w 4 * w (D (b 1 / b 3) * (δ (b 2) - (b 2 / b 3 * δ (b 3) + b 3 * δ (b 2 / b 3))))
          ≤ w (D (b 1 / b 3) * (δ (b 2) - (b 2 / b 3 * δ (b 3) + b 3 * δ (b 2 / b 3)))) :=
            mul_le_of_le_one_left' hFourLeOne
        _ ≤ w 2 * w (D (b 1 / b 3)) * N := hMaxLeFirstPair
        _ < w T * N := mul_lt_mul_of_pos_right hD1Lt hMaxPowPos3
  have hExprVal : w ((((b 2 / b 3) ^ 4 - 1) + (δ ((b 2 / b 3) ^ 8 - 1) / 2 -
      4 * (b 2 / b 3) ^ 7 * δ (b 2 / b 3) - ((b 2 / b 3) ^ 4 - 1))) * D (b 1 / b 3)) < w T := by
    rw [add_mul]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hQ hε)
  exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hExprVal hL)

theorem ext_height_val_le {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hMaxNeZero3 : maxCoordValuation S.projectedUnitValuation a ≠ 0)
    (hP : S.projectedUnitValuation (a 0 ^ 4 - a 1 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4) (hBound158 : ∀ i, S.projectedUnitValuation (a i) = maxCoordValuation S.projectedUnitValuation a)
    (d : S.Dir) :
    S.w d (a 2 ^ 4 - a 3 ^ 4) ≤ S.w d (a 0 ^ 4 - a 1 ^ 4) := by
  have hTwoSmall3 : S.projectedUnitValuation 2 < 1 := by
    have := S.small
    exact_mod_cast this
  have hMulLt : ∀ i, S.w d (2 * a i ^ 4) < S.w d (a 0 ^ 4 - a 1 ^ 4) := fun i => by
    refine charP_pow_val_lt S ?_ d
    rw [map_mul, map_pow, hBound158, hP]
    exact mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ hMaxNeZero3)) hTwoSmall3
  have hs1 : S.w d (a 0 ^ 4 + a 1 ^ 4) = S.w d (a 0 ^ 4 - a 1 ^ 4) := by
    rw [show a 0 ^ 4 + a 1 ^ 4 = (a 0 ^ 4 - a 1 ^ 4) + 2 * a 1 ^ 4 by ring,
      Valuation.map_add_eq_of_lt_left _ (hMulLt 1)]
  by_contra hlt
  rw [not_le] at hlt
  have hDivBound8 : S.w d (a 2 ^ 4 + a 3 ^ 4) = S.w d (a 2 ^ 4 - a 3 ^ 4) := by
    rw [show a 2 ^ 4 + a 3 ^ 4 = (a 2 ^ 4 - a 3 ^ 4) + 2 * a 3 ^ 4 by ring,
      Valuation.map_add_eq_of_lt_left _ (lt_trans (hMulLt 3) hlt)]
  have prod : S.w d (a 2 ^ 4 - a 3 ^ 4) * S.w d (a 2 ^ 4 + a 3 ^ 4) =
      S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 + a 1 ^ 4) := by
    rw [← map_mul, ← map_mul]
    congr 1
    linear_combination (-1 : F) * heq
  rw [hs1, hDivBound8, ← sq, ← sq] at prod
  exact absurd prod (ne_of_gt (pow_lt_pow_left₀ hlt zero_le (by norm_num)))

theorem height_eval_bound (translationBound2 : DyadicOcticApproximationBounds) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1)
    (hs : NondegenerateSolution D a) (hMaxNeZero3 : maxCoordValuation S.projectedUnitValuation a ≠ 0) (hFactorNeZero11 : normalizedBracketSup D S.projectedUnitValuation a ≠ 0)
    (h1 : S.projectedUnitValuation (a 0 ^ 4 - a 1 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4 ∧ S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4 ∧
      S.projectedUnitValuation (a 1 ^ 4 - a 2 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4)
    (e : F) (he : S.projectedUnitValuation e * maxCoordValuation S.projectedUnitValuation a ^ 8 = normalizedBracketSup D S.projectedUnitValuation a ∧ ∀ i j, i ≠ j → S.projectedUnitValuation (a i) = maxCoordValuation S.projectedUnitValuation a →
      S.projectedUnitValuation (a j) = maxCoordValuation S.projectedUnitValuation a → S.projectedUnitValuation (a i ^ 8 + a j ^ 8) = maxCoordValuation S.projectedUnitValuation a ^ 8 ∧
        S.projectedUnitValuation (derivativeBracket D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < normalizedBracketSup D S.projectedUnitValuation a)
    (d : S.Dir) (s : Bool) (hBound158 : ∀ i, S.projectedUnitValuation (a i) = maxCoordValuation S.projectedUnitValuation a)
    (htop : ∀ i, S.w d (a i) = maxCoordValuation (S.w d) a)
    (hon : S.w d (a 0 ^ 4 - a 1 ^ 4) < maxCoordValuation (S.w d) a ^ 4 ∧
      S.w d (a 0 ^ 4 - a 2 ^ 4) < maxCoordValuation (S.w d) a ^ 4) (b : Fin 4 → F)
    (hb : b = selectedColumn a (algebraMap K F z) (0, s))
    (hnn : normalizedBracketPairMax D (S.w d) b < normalizedBracketSup D (S.w d) b)
    (hmi : S.w d (scaledDeletedRowMinor D (S.δ d) b 0) =
      S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 - a 2 ^ 4) * maxCoordValuation (S.w d) a ^ 3)
    (hQb : S.w d (b 2 ^ 4 - b 3 ^ 4) ≤ S.w d (a 0 ^ 4 - a 1 ^ 4)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤
      S.w d (weightedSymbol D (S.δ d) b) := by
  have hNonzero := hs.ne
  have heq := hs.eq
  have hN : maxCoordValuation (S.w d) a ≠ 0 := by rw [← htop 0]; simpa using hNonzero 0
  have hMaxFourthNeZero : 0 < maxCoordValuation (S.w d) a ^ 4 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have hValEq78 : ∀ i, S.w d (b i) = maxCoordValuation (S.w d) a := by
    intro i
    rw [hb]
    cases s <;> fin_cases i <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, htop]
  have hbMax : ∀ i, S.projectedUnitValuation (b i) = maxCoordValuation S.projectedUnitValuation a := by
    intro i
    rw [hb]
    cases s <;> fin_cases i <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, hBound158]
  have hBaseLe14 : ∀ i, b i ≠ 0 := by
    intro i
    rw [hb]
    cases s <;> fin_cases i <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, hNonzero]
  have hTwoSmall3 : S.projectedUnitValuation 2 < 1 := by
    have := S.small
    exact_mod_cast this
  have hNormData := ext_prod_val_lt D S.projectedUnitValuation a z hz (0, s)
  rw [← hb] at hNormData
  have he0 : e ≠ 0 := by
    rintro rfl
    apply hFactorNeZero11
    rw [← he.1, map_zero, zero_mul]
  have hP0 : a 0 ^ 4 - a 1 ^ 4 ≠ 0 := fun h => pow_ne_zero 4 hMaxNeZero3 (by rw [← h1.1, h, map_zero])
  have hDiffNeZero2 : a 0 ^ 4 - a 2 ^ 4 ≠ 0 := fun h => pow_ne_zero 4 hMaxNeZero3 (by rw [← h1.2.1, h, map_zero])
  have hT : S.projectedUnitValuation (e * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4)) = normalizedBracketSup D S.projectedUnitValuation a := by
    rw [map_mul, map_mul, h1.1, h1.2.1, ← he.1, mul_assoc, ← pow_add]
  have hDQuot : ∀ i, D (b i / b 3) = derivativeBracket D b 3 i / b 3 ^ 2 := fun i => by
    rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    unfold derivativeBracket
    field_simp
  have hDcZero2 : ∀ i, S.w d (2 * D (b i / b 3)) <
      S.w d (e * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4)) := fun i => by
    refine charP_pow_val_lt S ?_ d
    rw [hT, map_mul, hDQuot, map_div₀, map_pow, hbMax]
    have hle : S.projectedUnitValuation (derivativeBracket D b 3 i) / maxCoordValuation S.projectedUnitValuation a ^ 2 ≤ normalizedBracketSup D S.projectedUnitValuation a := by
      rw [div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hMaxNeZero3)), ← hNormData.2, ← hNormData.1]
      unfold normalizedBracketSup
      rw [div_mul_cancel₀ _ (pow_ne_zero _ (by rw [hNormData.1]; exact hMaxNeZero3))]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.projectedUnitValuation (derivativeBracket D b q.1 q.2))
        (Finset.mem_univ (3, i))
    calc S.projectedUnitValuation 2 * (S.projectedUnitValuation (derivativeBracket D b 3 i) / maxCoordValuation S.projectedUnitValuation a ^ 2) ≤ S.projectedUnitValuation 2 * normalizedBracketSup D S.projectedUnitValuation a :=
          mul_le_mul' le_rfl hle
      _ < normalizedBracketSup D S.projectedUnitValuation a := mul_lt_of_lt_one_left (zero_lt_iff.mpr hFactorNeZero11) hTwoSmall3
  have hDerivDiv : S.w d (D (b 1 / b 3)) = S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 := by
    have hRoot13Lt := dir_val_bracket_eq_mul_sq_mul_sq S a e _ d 1 3 hNonzero htop
      (ext_pow_val_le S a e he 1 3 (by decide) (hBound158 1) (hBound158 3) d)
      (dir_val_octic_add_eq_sq_cross_pair S a hs.eq hMaxNeZero3 h1.2.1 1 3 (Or.inr ⟨rfl, rfl⟩) d)
    have e1 : S.w d (derivativeBracket D b 3 1) = S.w d (derivativeBracket D a 1 3) := by
      rw [hb]
      cases s
      · simp only [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates]
        simp only [Bool.false_eq_true, if_false, Matrix.cons_val_zero]
        rw [ext_deriv_root_val, Valuation.map_neg]
      · simp only [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, if_true]
        simp [derivativeBracket]
    rw [hDQuot, map_div₀, map_pow, hValEq78, e1, hRoot13Lt, mul_div_assoc, div_self (pow_ne_zero _ hN),
      mul_one]
  have hRatioFourthDiff : S.w d ((b 2 / b 3) ^ 4 - 1) * maxCoordValuation (S.w d) a ^ 4 = S.w d (b 2 ^ 4 - b 3 ^ 4) := by
    rw [← hValEq78 3, ← map_pow, ← map_mul]
    congr 1
    have h3 := hBaseLe14 3
    field_simp
  have hpos : 0 < S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 - a 2 ^ 4) := by
    simp only [← map_mul]
    exact zero_lt_iff.mpr (by simpa using mul_ne_zero (mul_ne_zero he0 hP0) hDiffNeZero2)
  have hQ : S.w d (((b 2 / b 3) ^ 4 - 1) * D (b 1 / b 3)) <
      S.w d (e * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4)) := by
    rw [map_mul, hDerivDiv, ← mul_lt_mul_iff_of_pos_right hMaxFourthNeZero]
    calc S.w d ((b 2 / b 3) ^ 4 - 1) * (S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2) *
          maxCoordValuation (S.w d) a ^ 4
        = S.w d (b 2 ^ 4 - b 3 ^ 4) * (S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2) := by
          rw [← hRatioFourthDiff]; simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ S.w d (a 0 ^ 4 - a 1 ^ 4) * (S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2) :=
          mul_le_mul' hQb le_rfl
      _ = (S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 - a 2 ^ 4)) *
            S.w d (a 0 ^ 4 - a 2 ^ 4) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ < (S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 - a 2 ^ 4)) *
            maxCoordValuation (S.w d) a ^ 4 := mul_lt_mul_of_pos_left hon.2 hpos
      _ = S.w d (e * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4)) * maxCoordValuation (S.w d) a ^ 4 := by
          simp only [map_mul]
  have hFourthSubLt : S.w d ((b 2 / b 3) ^ 4 - 1) < 1 := by
    rw [← mul_lt_mul_iff_of_pos_right hMaxFourthNeZero, hRatioFourthDiff, one_mul]
    exact lt_of_le_of_lt hQb hon.1
  have hValEq76 : S.w d ((b 2 / b 3) ^ 7 * scaledDeletedRowMinor D (S.δ d) b 0 / b 3 ^ 3) =
      S.w d (e * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4)) := by
    have hB : S.w d (b 2 / b 3) = 1 := by rw [map_div₀, hValEq78, hValEq78, div_self hN]
    rw [map_div₀, map_mul, map_pow, hB, one_pow, one_mul, hmi, map_pow, hValEq78 3, mul_div_assoc,
      div_self (pow_ne_zero _ hN), mul_one]
    simp only [map_mul]
  exact charZero_deriv_root_val D S a z hz hs hMaxNeZero3 h1 e he d s hBound158 htop b hb hnn hmi
    (height_lift_bound translationBound2 D S d b _ _ hValEq78 hBaseLe14 hValEq76 (hDcZero2 1) (hDcZero2 2) hQ hFourthSubLt)

theorem scaled_deleted_row_minor_zero_sub_eq2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ δ' : F → F) (φ : F) (c : Fin 4 → F) :
    scaledDeletedRowMinor D δ' c 0 - scaledDeletedRowMinor D δ c 0 = 4 * ((δ' (c 1) - δ (c 1) - φ * D (c 1)) * derivativeBracket D c 2 3 -
      (δ' (c 2) - δ (c 2) - φ * D (c 2)) * derivativeBracket D c 1 3 +
      (δ' (c 3) - δ (c 3) - φ * D (c 3)) * derivativeBracket D c 1 2) := by
  have hValFactor : (Fin.succ (2 : Fin 3) : Fin 4) = 3 := rfl
  unfold scaledDeletedRowMinor deletedRowDerivativeMinor derivativeBracket
  rw [Matrix.det_fin_three, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Function.comp_apply]
  simp only [Fin.succAbove_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, hValFactor,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  ring

theorem ext_height_val_eq {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (c : Fin 4 → F) (e g : F) (maxVal factorVal : Γ)
    (hMaxNeZero3 : maxVal ≠ 0) (hFactorNeZero10 : factorVal ≠ 0) (hValConst3 : ∀ i, S.projectedUnitValuation (c i) = maxVal) (hc0 : ∀ i, c i ≠ 0)
    (hP : S.projectedUnitValuation (c 0 ^ 4 - c 1 ^ 4) = maxVal ^ 4) (hR : S.projectedUnitValuation (c 0 ^ 4 - c 2 ^ 4) = maxVal ^ 4)
    (hComboBound : ∀ i j, S.projectedUnitValuation (derivativeBracket D c i j) ≤ factorVal * maxVal ^ 2)
    (he0 : S.projectedUnitValuation e * maxVal ^ 8 = factorVal)
    (hStrictBound8 : S.projectedUnitValuation (derivativeBracket D c 1 3 / (c 1 * c 3) - e * (c 1 ^ 8 + c 3 ^ 8)) < factorVal)
    (hStepSq : S.projectedUnitValuation (scaledDeletedRowMinor D S.δ0 c 0 * (c 0 ^ 4 - c 2 ^ 4) - (c 0 ^ 4 - c 1 ^ 4) * (c 2 * derivativeBracket D c 1 3)) <
      factorVal * maxVal ^ 7)
    (hg : c 1 ^ 8 + c 3 ^ 8 - (c 0 ^ 4 - c 2 ^ 4) ^ 2 = 2 * g) (hValLe42 : S.projectedUnitValuation g ≤ maxVal ^ 8)
    (d : S.Dir) :
    S.w d (scaledDeletedRowMinor D (S.δ d) c 0 * (c 0 ^ 4 - c 2 ^ 4)) =
      S.w d (e * (c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) ^ 2 * (c 1 * c 2 * c 3)) := by
  have hTwoSmall3 : S.projectedUnitValuation 2 < 1 := by
    have := S.small
    exact_mod_cast this
  have hpos : 0 < factorVal * maxVal ^ 7 := zero_lt_iff.mpr (mul_ne_zero hFactorNeZero10 (pow_ne_zero _ hMaxNeZero3))
  have hNPos12 : 0 < maxVal := zero_lt_iff.mpr hMaxNeZero3
  obtain ⟨φ, hφ⟩ := S.compat d
  have hη : ∀ i, S.projectedUnitValuation (S.δ d (c i) - S.δ0 (c i) - φ * D (c i)) ≤ S.projectedUnitValuation 2 * maxVal := fun i => by
    rw [← hValConst3 i]; exact hφ (c i)
  have hDeltaLt3 : S.projectedUnitValuation ((scaledDeletedRowMinor D (S.δ d) c 0 - scaledDeletedRowMinor D S.δ0 c 0) * (c 0 ^ 4 - c 2 ^ 4)) < factorVal * maxVal ^ 7 := by
    rw [scaled_deleted_row_minor_zero_sub_eq2, map_mul, map_mul, hR]
    have hComboTermBound : ∀ i j k, S.projectedUnitValuation ((S.δ d (c i) - S.δ0 (c i) - φ * D (c i)) * derivativeBracket D c j k) ≤
        S.projectedUnitValuation 2 * maxVal * (factorVal * maxVal ^ 2) := fun i j k => by
      rw [map_mul]; exact mul_le_mul' (hη i) (hComboBound j k)
    have hsum := Valuation.map_add_le S.projectedUnitValuation (Valuation.map_sub_le S.projectedUnitValuation (hComboTermBound 1 2 3) (hComboTermBound 2 1 3))
      (hComboTermBound 3 1 2)
    have h4 : S.projectedUnitValuation 4 ≤ 1 := by
      rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
      exact mul_le_one' hTwoSmall3.le hTwoSmall3.le
    calc S.projectedUnitValuation 4 * S.projectedUnitValuation ((S.δ d (c 1) - S.δ0 (c 1) - φ * D (c 1)) * derivativeBracket D c 2 3 -
          (S.δ d (c 2) - S.δ0 (c 2) - φ * D (c 2)) * derivativeBracket D c 1 3 +
          (S.δ d (c 3) - S.δ0 (c 3) - φ * D (c 3)) * derivativeBracket D c 1 2) * maxVal ^ 4
        ≤ 1 * (S.projectedUnitValuation 2 * maxVal * (factorVal * maxVal ^ 2)) * maxVal ^ 4 := mul_le_mul' (mul_le_mul' h4 hsum) le_rfl
      _ = S.projectedUnitValuation 2 * (factorVal * maxVal ^ 7) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ < factorVal * maxVal ^ 7 := mul_lt_of_lt_one_left hpos hTwoSmall3
  have hProdLt : S.projectedUnitValuation ((c 0 ^ 4 - c 1 ^ 4) * c 2 * (c 1 * c 3) *
      (derivativeBracket D c 1 3 / (c 1 * c 3) - e * (c 1 ^ 8 + c 3 ^ 8))) < factorVal * maxVal ^ 7 := by
    rw [map_mul, map_mul, map_mul, map_mul, hP, hValConst3, hValConst3, hValConst3]
    calc maxVal ^ 4 * maxVal * (maxVal * maxVal) * S.projectedUnitValuation (derivativeBracket D c 1 3 / (c 1 * c 3) - e * (c 1 ^ 8 + c 3 ^ 8))
        < maxVal ^ 4 * maxVal * (maxVal * maxVal) * factorVal :=
          mul_lt_mul_of_pos_left hStrictBound8 (by
            exact zero_lt_iff.mpr (by simp [hMaxNeZero3]))
      _ = factorVal * maxVal ^ 7 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hProdLtBound : S.projectedUnitValuation ((c 0 ^ 4 - c 1 ^ 4) * (c 1 * c 2 * c 3) * e * (2 * g)) < factorVal * maxVal ^ 7 := by
    rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, hP, hValConst3, hValConst3, hValConst3]
    calc maxVal ^ 4 * (maxVal * maxVal * maxVal) * S.projectedUnitValuation e * (S.projectedUnitValuation 2 * S.projectedUnitValuation g)
        ≤ maxVal ^ 4 * (maxVal * maxVal * maxVal) * S.projectedUnitValuation e * (S.projectedUnitValuation 2 * maxVal ^ 8) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl hValLe42)
      _ = S.projectedUnitValuation 2 * ((S.projectedUnitValuation e * maxVal ^ 8) * maxVal ^ 7) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ < factorVal * maxVal ^ 7 := by rw [he0]; exact mul_lt_of_lt_one_left hpos hTwoSmall3
  have hsplit : scaledDeletedRowMinor D (S.δ d) c 0 * (c 0 ^ 4 - c 2 ^ 4) -
      e * (c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) ^ 2 * (c 1 * c 2 * c 3) =
      (scaledDeletedRowMinor D (S.δ d) c 0 - scaledDeletedRowMinor D S.δ0 c 0) * (c 0 ^ 4 - c 2 ^ 4) +
      (scaledDeletedRowMinor D S.δ0 c 0 * (c 0 ^ 4 - c 2 ^ 4) - (c 0 ^ 4 - c 1 ^ 4) * (c 2 * derivativeBracket D c 1 3)) +
      (c 0 ^ 4 - c 1 ^ 4) * c 2 * (c 1 * c 3) *
        (derivativeBracket D c 1 3 / (c 1 * c 3) - e * (c 1 ^ 8 + c 3 ^ 8)) +
      (c 0 ^ 4 - c 1 ^ 4) * (c 1 * c 2 * c 3) * e * (2 * g) := by
    rw [← hg]
    have h1 := hc0 1
    have h3 := hc0 3
    field_simp
    ring
  have hT : S.projectedUnitValuation (e * (c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) ^ 2 * (c 1 * c 2 * c 3)) =
      factorVal * maxVal ^ 7 := by
    rw [map_mul, map_mul, map_mul, map_pow, hP, hR, map_mul, map_mul, hValConst3, hValConst3, hValConst3, ← he0]
    simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  refine dir_val_eq_of_projected_sub_lt S ?_ d
  rw [hsplit, hT]
  exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (lt_of_le_of_lt (Valuation.map_add _ _ _)
    (max_lt (lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hDeltaLt3 hStepSq)) hProdLt)) hProdLtBound)

theorem dir_val_second_pair_quartic_sub_eq_first_pair {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hMaxNeZero3 : maxCoordValuation S.projectedUnitValuation a ≠ 0)
    (hP : S.projectedUnitValuation (a 0 ^ 4 - a 1 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4) (hBound158 : ∀ i, S.projectedUnitValuation (a i) = maxCoordValuation S.projectedUnitValuation a)
    (d : S.Dir) :
    S.w d (a 2 ^ 4 - a 3 ^ 4) = S.w d (a 0 ^ 4 - a 1 ^ 4) := by
  refine le_antisymm (ext_height_val_le S a heq hMaxNeZero3 hP hBound158 d) ?_
  have hTwoSmall3 : S.projectedUnitValuation 2 < 1 := by
    have := S.small
    exact_mod_cast this
  have hMulLt : ∀ i, S.w d (2 * a i ^ 4) < S.w d (a 0 ^ 4 - a 1 ^ 4) := fun i => by
    refine charP_pow_val_lt S ?_ d
    rw [map_mul, map_pow, hBound158, hP]
    exact mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ hMaxNeZero3)) hTwoSmall3
  have hs1 : S.w d (a 0 ^ 4 + a 1 ^ 4) = S.w d (a 0 ^ 4 - a 1 ^ 4) := by
    rw [show a 0 ^ 4 + a 1 ^ 4 = (a 0 ^ 4 - a 1 ^ 4) + 2 * a 1 ^ 4 by ring,
      Valuation.map_add_eq_of_lt_left _ (hMulLt 1)]
  by_contra hlt
  rw [not_le] at hlt
  have hDivBound8 : S.w d (a 2 ^ 4 + a 3 ^ 4) < S.w d (a 0 ^ 4 - a 1 ^ 4) := by
    rw [show a 2 ^ 4 + a 3 ^ 4 = (a 2 ^ 4 - a 3 ^ 4) + 2 * a 3 ^ 4 by ring]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hlt (hMulLt 3))
  have prod : S.w d (a 2 ^ 4 - a 3 ^ 4) * S.w d (a 2 ^ 4 + a 3 ^ 4) =
      S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 + a 1 ^ 4) := by
    rw [← map_mul, ← map_mul]
    congr 1
    linear_combination (-1 : F) * heq
  rw [hs1] at prod
  exact absurd prod (ne_of_lt (Decidable.mul_lt_mul'' hlt hDivBound8 zero_le zero_le))

theorem projected_second_pair_quartic_sub_eq {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hMaxNeZero3 : maxCoordValuation S.projectedUnitValuation a ≠ 0)
    (hP : S.projectedUnitValuation (a 0 ^ 4 - a 1 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4) (hBound158 : ∀ i, S.projectedUnitValuation (a i) = maxCoordValuation S.projectedUnitValuation a) :
    S.projectedUnitValuation (a 2 ^ 4 - a 3 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4 := by
  have hTwoSmall3 : S.projectedUnitValuation 2 < 1 := by
    have := S.small
    exact_mod_cast this
  have hle : ∀ x y : Fin 4, ∀ t : F, t = 1 ∨ t = -1 →
      S.projectedUnitValuation (a x ^ 4 + t * a y ^ 4) ≤ maxCoordValuation S.projectedUnitValuation a ^ 4 :=
    fun x y t ht => by
      refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
      · rw [map_pow, hBound158]
      · rcases ht with rfl | rfl <;> simp [hBound158]
  have hs1 : S.projectedUnitValuation (a 0 ^ 4 + a 1 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4 := by
    rw [show a 0 ^ 4 + a 1 ^ 4 = (a 0 ^ 4 - a 1 ^ 4) + 2 * a 1 ^ 4 by ring,
      Valuation.map_add_eq_of_lt_left _ (by
        rw [map_mul, map_pow, hBound158, hP]
        exact mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ hMaxNeZero3)) hTwoSmall3), hP]
  have hQ := hle 2 3 (-1) (Or.inr rfl)
  have hS := hle 2 3 1 (Or.inl rfl)
  simp only [neg_one_mul, ← sub_eq_add_neg, one_mul] at hQ hS
  refine le_antisymm hQ ?_
  by_contra hlt
  rw [not_le] at hlt
  have prod : S.projectedUnitValuation (a 2 ^ 4 - a 3 ^ 4) * S.projectedUnitValuation (a 2 ^ 4 + a 3 ^ 4) =
      S.projectedUnitValuation (a 0 ^ 4 - a 1 ^ 4) * S.projectedUnitValuation (a 0 ^ 4 + a 1 ^ 4) := by
    rw [← map_mul, ← map_mul]
    congr 1
    linear_combination (-1 : F) * heq
  rw [hP, hs1] at prod
  have : S.projectedUnitValuation (a 2 ^ 4 - a 3 ^ 4) * S.projectedUnitValuation (a 2 ^ 4 + a 3 ^ 4) < maxCoordValuation S.projectedUnitValuation a ^ 4 * maxCoordValuation S.projectedUnitValuation a ^ 4 :=
    lt_of_le_of_lt (mul_le_mul' le_rfl hS)
      (mul_lt_mul_of_pos_right hlt (zero_lt_iff.mpr (pow_ne_zero _ hMaxNeZero3)))
  exact absurd prod (ne_of_lt this)

theorem step_height_root (translationBound2 : DyadicOcticApproximationBounds) (choiceAxiom : Choice) (nondegeneracy4 : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X)
    (ho : IsSelectionBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) (hB : X ^ 2 = normalizedBracketSup D S.projectedUnitValuation a ^ 4)
    (hO : ¬ ∀ i j, S.projectedUnitValuation (a i - a j) < maxCoordValuation S.projectedUnitValuation a)
    (hPairMax : ∀ i j, i ≠ j → max (S.projectedUnitValuation (a i)) (S.projectedUnitValuation (a j)) = maxCoordValuation S.projectedUnitValuation a)
    (hX : X = normalizedBracketSup D S.projectedUnitValuation a ^ 2) (hjm : normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a ≤ normalizedBracketSup D S.projectedUnitValuation a)
    (hCVarLe2 : ∀ k, chartBound5 D S.projectedUnitValuation S.δ0 (kleinFourPermute k a) ≤ S.projectedUnitValuation 2 * normalizedBracketSup D S.projectedUnitValuation a ^ 2)
    (h1 : S.projectedUnitValuation (a 0 ^ 4 - a 1 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4 ∧ S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4 ∧
      S.projectedUnitValuation (a 1 ^ 4 - a 2 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4)
    (e : F) (he : S.projectedUnitValuation e * maxCoordValuation S.projectedUnitValuation a ^ 8 = normalizedBracketSup D S.projectedUnitValuation a ∧ ∀ i j, i ≠ j → S.projectedUnitValuation (a i) = maxCoordValuation S.projectedUnitValuation a →
      S.projectedUnitValuation (a j) = maxCoordValuation S.projectedUnitValuation a → S.projectedUnitValuation (a i ^ 8 + a j ^ 8) = maxCoordValuation S.projectedUnitValuation a ^ 8 ∧
        S.projectedUnitValuation (derivativeBracket D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < normalizedBracketSup D S.projectedUnitValuation a)
    (d : S.Dir)
    (s : Bool)
    (hr : IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (0, s)))
    (hc : ¬ firstPairMaxRatio (S.w d) (selectedColumn a (algebraMap K F z) (0, s)) < 1)
    (hDataZ : primaryBoundSquared D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (0, s)) ≤ X ^ 2)
    (hSecondaryBound : secondaryBound D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (0, s)) ≤ S.w d 2 * X)
    (hon : S.w d (a 0 ^ 4 - a 1 ^ 4) < maxCoordValuation (S.w d) a ^ 4 ∧ S.w d (a 0 ^ 4 - a 2 ^ 4) < maxCoordValuation (S.w d) a ^ 4 ∧
      S.w d (a 1 ^ 4 - a 2 ^ 4) < maxCoordValuation (S.w d) a ^ 4) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hNonzero := hs.ne
  have htop := val_eq_max_coord_valuation_of_two_quartic_sub_lt (S.w d) a hs.eq hon.1 hon.2.1
  have hBound158 := projected_eq_max_coord_valuation_of_forall_dir_val_eq S a hNonzero d htop
  have hMaxNeZero3 : maxCoordValuation S.projectedUnitValuation a ≠ 0 := by rw [← hBound158 0]; simpa using hNonzero 0
  have hem : 1 ≤ firstPairMaxRatio (S.w d) (selectedColumn a (algebraMap K F z) (0, s)) := not_lt.mp hc
  have hR := hr
  unfold IsAdmissibleBlock at hR
  rw [if_neg hc] at hR
  have hnb : normalizedOcticDifference (S.w d) (selectedColumn a (algebraMap K F z) (0, s)) <
      firstPairMaxRatio (S.w d) (selectedColumn a (algebraMap K F z) (0, s)) ^ 8 :=
    lt_of_lt_of_le hR.2.1 (one_le_pow₀ hem)
  have hZ' := hDataZ
  unfold primaryBoundSquared at hZ'
  rw [if_pos hnb] at hZ'
  have hnx : normalizedBracketPairMax D (S.w d) (selectedColumn a (algebraMap K F z) (0, s)) *
      normalizedBracketSup D (S.w d) (selectedColumn a (algebraMap K F z) (0, s)) ≤ X :=
    le_of_pow_le_pow_left₀ two_ne_zero zero_le
      (le_trans (by rw [mul_pow]; exact le_trans (le_max_left _ _) (le_max_left _ _)) hZ')
  have hSymbolBound : S.w d (weightedSymbol D (S.δ d) (selectedColumn a (algebraMap K F z) (0, s))) ≤ X :=
    le_of_pow_le_pow_left₀ two_ne_zero zero_le (le_trans (le_max_right _ _) hZ')
  refine ⟨ext_root_pow_eq S a z hz X hs hMaxNeZero3 h1 e he d s hBound158 htop hnx, ?_⟩
  have hFactorNeZero11 : normalizedBracketSup D S.projectedUnitValuation a ≠ 0 := fun h => ht.1.1 (by rw [hX, h]; exact zero_pow two_ne_zero)
  refine le_trans (height_eval_bound translationBound2 D S a z hz hs hMaxNeZero3 hFactorNeZero11 h1 e he d s hBound158 htop
    ⟨hon.1, hon.2.1⟩ _ rfl hR.2.2.1 ?_ ?_) hSymbolBound
  · have hStepSq := Construction13.step_sq_bound translationBound2 choiceAxiom nondegeneracy4 D S a z X hz hs ht ho hA hB hO
      hPairMax hX hjm hCVarLe2 hBound158
    have hN : maxCoordValuation (S.w d) a ≠ 0 := by rw [← htop 0]; simpa using hNonzero 0
    have hNormData := ext_prod_val_lt D S.projectedUnitValuation a z hz (0, s)
    have hComboBound : ∀ i j, S.projectedUnitValuation (derivativeBracket D (selectedColumn a (algebraMap K F z) (0, s)) i j) ≤
        normalizedBracketSup D S.projectedUnitValuation a * maxCoordValuation S.projectedUnitValuation a ^ 2 := fun i j => by
      rw [← hNormData.2, ← hNormData.1]
      unfold normalizedBracketSup
      rw [div_mul_cancel₀ _ (pow_ne_zero _ (by rw [hNormData.1]; exact hMaxNeZero3))]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 =>
        S.projectedUnitValuation (derivativeBracket D (selectedColumn a (algebraMap K F z) (0, s)) q.1 q.2)) (Finset.mem_univ (i, j))
    have hFactorNeZero10 : normalizedBracketSup D S.projectedUnitValuation a ≠ 0 := fun h => ht.1.1 (by rw [hX, h]; exact zero_pow two_ne_zero)
    have hValLe42 : S.projectedUnitValuation (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) ≤ maxCoordValuation S.projectedUnitValuation a ^ 8 := by
      refine le_trans (Valuation.map_add _ _ _) (max_le (le_trans (Valuation.map_sub _ _ _)
        (max_le ?_ ?_)) ?_)
      · rw [map_pow, hBound158]
      · rw [map_pow, hBound158]
      · rw [map_mul, map_pow, map_pow, hBound158, hBound158, ← pow_add]
    have hDiffValEqMax : S.w d (a 0 ^ 4 - a 2 ^ 4) ≠ 0 := by
      intro h0
      have hValNeZero20 : a 0 ^ 4 - a 2 ^ 4 = 0 := by simpa using h0
      apply pow_ne_zero 4 hMaxNeZero3
      rw [← h1.2.1, hValNeZero20, map_zero]
    cases s
    · have hk : kleinFourPermute 0 a = selectedColumn a (algebraMap K F z) (0, false) := by
        funext i; fin_cases i <;> simp [kleinFourPermute, selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates]
      have hm := ext_height_val_eq S (selectedColumn a (algebraMap K F z) (0, false)) e
        (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) (maxCoordValuation S.projectedUnitValuation a) (normalizedBracketSup D S.projectedUnitValuation a) hMaxNeZero3 hFactorNeZero10
        (fun i => by fin_cases i <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, hBound158])
        (fun i => by fin_cases i <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, hNonzero])
        (by simpa [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates] using h1.1) (by simpa [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates] using h1.2.1) hComboBound he.1
        (by simpa [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates] using (he.2 1 3 (by decide) (hBound158 1) (hBound158 3)).2)
        (by rw [← hk]; exact ((hStepSq 0).2))
        (by simp only [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates]; simp; linear_combination hs.eq) hValLe42 d
      have e0 : selectedColumn a (algebraMap K F z) (0, false) 0 = a 0 := by simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates]
      have e1 : selectedColumn a (algebraMap K F z) (0, false) 1 = a 1 := by simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates]
      have e2 : selectedColumn a (algebraMap K F z) (0, false) 2 = a 2 := by simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates]
      have hValFactor : selectedColumn a (algebraMap K F z) (0, false) 3 = a 3 := by simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates]
      rw [e0, e1, e2, hValFactor] at hm
      rw [map_mul, map_mul, map_mul, map_mul, map_pow, map_mul, map_mul, htop, htop, htop] at hm
      apply mul_right_cancel₀ hDiffValEqMax
      rw [hm]
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · have hk : kleinFourPermute 2 a = selectedColumn a (algebraMap K F z) (0, true) := by
        funext i; fin_cases i <;> simp [kleinFourPermute, selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]
      have hm := ext_height_val_eq S (selectedColumn a (algebraMap K F z) (0, true)) e
        (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) (maxCoordValuation S.projectedUnitValuation a) (normalizedBracketSup D S.projectedUnitValuation a) hMaxNeZero3 hFactorNeZero10
        (fun i => by fin_cases i <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, hBound158])
        (fun i => by fin_cases i <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, hNonzero])
        (by simpa [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3] using
          projected_second_pair_quartic_sub_eq S a hs.eq hMaxNeZero3 h1.1 hBound158)
        (by
          have : S.projectedUnitValuation (a 2 ^ 4 - a 0 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4 := by
            rw [← Valuation.map_neg, neg_sub]; exact h1.2.1
          simpa [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3] using this) hComboBound he.1
        (by simpa [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, derivativeBracket] using (he.2 3 1 (by decide) (hBound158 3) (hBound158 1)).2)
        (by rw [← hk]; exact ((hStepSq 2).2))
        (by simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]; linear_combination hs.eq) hValLe42 d
      have hDiffValEq2 := dir_val_second_pair_quartic_sub_eq_first_pair S a hs.eq hMaxNeZero3 h1.1 hBound158 d
      have hSubSwap : S.w d (a 2 ^ 4 - a 0 ^ 4) = S.w d (a 0 ^ 4 - a 2 ^ 4) := by
        rw [← Valuation.map_neg, neg_sub]
      have e0 : selectedColumn a (algebraMap K F z) (0, true) 0 = a 2 := by simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]
      have e1 : selectedColumn a (algebraMap K F z) (0, true) 1 = a 3 := by simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]
      have e2 : selectedColumn a (algebraMap K F z) (0, true) 2 = a 0 := by simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]
      have hValFactor : selectedColumn a (algebraMap K F z) (0, true) 3 = a 1 := by simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]
      rw [e0, e1, e2, hValFactor] at hm
      rw [map_mul, map_mul, map_mul, map_mul, map_pow, map_mul, map_mul, htop, htop, htop, hDiffValEq2,
        hSubSwap] at hm
      apply mul_right_cancel₀ hDiffValEqMax
      rw [hm]
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  · cases s
    · exact ext_height_val_le S a hs.eq hMaxNeZero3 h1.1 hBound158 d
    · simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]

theorem val_eq_max_coord_valuation_of_three_quartic_sub_lt {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hon : w (a 0 ^ 4 - a 1 ^ 4) < maxCoordValuation w a ^ 4 ∧ w (a 0 ^ 4 - a 2 ^ 4) < maxCoordValuation w a ^ 4 ∧
      w (a 1 ^ 4 - a 2 ^ 4) < maxCoordValuation w a ^ 4) :
    ∀ i, w (a i) = maxCoordValuation w a := by
  have hle : ∀ i, w (a i) ≤ maxCoordValuation w a := fun i =>
    Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ i)
  have h4 : ∀ i, w (a i) ^ 4 = maxCoordValuation w a ^ 4 → w (a i) = maxCoordValuation w a := fun i h =>
    le_antisymm (hle i) ((pow_le_pow_iff_left₀ zero_le zero_le (by norm_num : 4 ≠ 0)).mp h.ge)
  have hp : ∀ i j, w (a i ^ 4 - a j ^ 4) < maxCoordValuation w a ^ 4 → w (a i) = maxCoordValuation w a →
      w (a j) = maxCoordValuation w a := by
    intro i j hd hi
    apply h4
    have hAi4Eq : w (a i ^ 4) = maxCoordValuation w a ^ 4 := by rw [map_pow, hi]
    have e : a j ^ 4 = a i ^ 4 - (a i ^ 4 - a j ^ 4) := by ring
    rw [← map_pow, e, Valuation.map_sub_eq_of_lt_left _ (by rw [hAi4Eq]; exact hd), hAi4Eq]
  have hSymLt : ∀ i j, w (a i ^ 4 - a j ^ 4) < maxCoordValuation w a ^ 4 → w (a j ^ 4 - a i ^ 4) < maxCoordValuation w a ^ 4 :=
    fun i j h => by rwa [Valuation.map_sub_swap]
  have hPowLt8 : ∀ i, w (a i) < maxCoordValuation w a → w (a i ^ 8) < maxCoordValuation w a ^ 8 := fun i h => by
    rw [map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
  obtain ⟨hComboFirstLe, hStepAux27, h12⟩ := hon
  have h0 : w (a 0) = maxCoordValuation w a := by
    by_contra h0
    have hFirstLt2 := lt_of_le_of_ne (hle 0) h0
    have l1 := lt_of_le_of_ne (hle 1) fun h => h0 (hp 1 0 (hSymLt 0 1 hComboFirstLe) h)
    have hTwoLe32 := lt_of_le_of_ne (hle 2) fun h => h0 (hp 2 0 (hSymLt 0 2 hStepAux27) h)
    have hThreeLt2 : w (a 3) < maxCoordValuation w a := by
      refine lt_of_le_of_ne (hle 3) fun h3 => ?_
      have e : a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8 - a 0 ^ 8 := by linear_combination heq
      have hlt : w (a 1 ^ 8 + a 2 ^ 8 - a 0 ^ 8) < maxCoordValuation w a ^ 8 :=
        lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (lt_of_le_of_lt (Valuation.map_add _ _ _)
          (max_lt (hPowLt8 1 l1) (hPowLt8 2 hTwoLe32))) (hPowLt8 0 hFirstLt2))
      rw [← e, map_pow, h3] at hlt
      exact lt_irrefl _ hlt
    obtain ⟨t, -, ht⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun k => w (a k))
    have ht' : maxCoordValuation w a = w (a t) := ht
    have hBound158 : ∀ t, w (a t) < maxCoordValuation w a := by intro t; fin_cases t <;> assumption
    have hlt := hBound158 t
    rw [← ht'] at hlt
    exact lt_irrefl _ hlt
  have h1 := hp 0 1 hComboFirstLe h0
  have h2 := hp 0 2 hStepAux27 h0
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · have hpos : 0 < maxCoordValuation w a ^ 4 := lt_of_le_of_lt zero_le hComboFirstLe
    have hP : w ((a 1 ^ 4 - a 0 ^ 4) * (a 1 ^ 4 + a 0 ^ 4)) < maxCoordValuation w a ^ 8 := by
      have hy : w (a 1 ^ 4 + a 0 ^ 4) ≤ maxCoordValuation w a ^ 4 :=
        le_trans (Valuation.map_add _ _ _)
          (max_le (by rw [map_pow]; exact pow_le_pow_left' (hle 1) 4)
          (by rw [map_pow]; exact pow_le_pow_left' (hle 0) 4))
      rw [map_mul, show 8 = 4 + 4 from rfl, pow_add]
      calc w (a 1 ^ 4 - a 0 ^ 4) * w (a 1 ^ 4 + a 0 ^ 4)
          ≤ w (a 1 ^ 4 - a 0 ^ 4) * maxCoordValuation w a ^ 4 := mul_le_mul' le_rfl hy
        _ < maxCoordValuation w a ^ 4 * maxCoordValuation w a ^ 4 := mul_lt_mul_of_pos_right (hSymLt 0 1 hComboFirstLe) hpos
    have hEighthVal : w (a 2 ^ 8) = maxCoordValuation w a ^ 8 := by rw [map_pow, h2]
    have e : a 3 ^ 8 = a 2 ^ 8 + (a 1 ^ 4 - a 0 ^ 4) * (a 1 ^ 4 + a 0 ^ 4) := by
      linear_combination heq
    have hA3Pow8 : w (a 3) ^ 8 = maxCoordValuation w a ^ 8 := by
      rw [← map_pow, e, Valuation.map_add_eq_of_lt_left _ (by rw [hEighthVal]; exact hP), hEighthVal]
    exact le_antisymm (hle 3)
      ((pow_le_pow_iff_left₀ zero_le zero_le (by norm_num : 8 ≠ 0)).mp hA3Pow8.ge)

theorem normalized_bracket_pair_max_selected_column_one {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1)
    (s : Bool) :
    normalizedBracketPairMax D w (selectedColumn a (algebraMap K F z) (1, s)) =
      max (w (derivativeBracket D a 0 2)) (w (derivativeBracket D a 1 3)) / maxCoordValuation w a ^ 2 := by
  have hA := (ext_prod_val_lt D w a z hz (1, s)).1
  unfold normalizedBracketPairMax
  rw [hA]
  cases s
  · rfl
  · exact congrArg (· / maxCoordValuation w a ^ 2) (max_comm _ _)

theorem projected_eq_max_coord_valuation_of_forall_dir_val_eq2 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (d : S.Dir)
    (htop : ∀ i, S.w d (a i) = maxCoordValuation (S.w d) a) : ∀ i, S.projectedUnitValuation (a i) = maxCoordValuation S.projectedUnitValuation a := by
  obtain ⟨t, -, ht⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k => S.projectedUnitValuation (a k))
  intro i
  have hle : S.projectedUnitValuation (a i) ≤ maxCoordValuation S.projectedUnitValuation a := Finset.le_sup (f := fun k => S.projectedUnitValuation (a k)) (Finset.mem_univ i)
  refine le_antisymm hle (not_lt.mp fun hlt => ?_)
  have ht' : maxCoordValuation S.projectedUnitValuation a = S.projectedUnitValuation (a t) := ht
  rw [ht'] at hlt
  have h := charP_pow_val_lt S hlt d
  rw [htop i, htop t] at h
  exact lt_irrefl _ h

theorem dir_val_weighted_symbol_le_of_primary_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ) (d : S.Dir)
    (s : Bool) (hr : IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (1, s)))
    (hc : ¬ firstPairMaxRatio (S.w d) (selectedColumn a (algebraMap K F z) (1, s)) < 1)
    (hDataZ : primaryBoundSquared D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (1, s)) ≤ X ^ 2) :
    S.w d (weightedSymbol D (S.δ d) (selectedColumn a (algebraMap K F z) (1, s))) ≤ X := by
  unfold IsAdmissibleBlock at hr
  rw [if_neg hc] at hr
  have hnb : normalizedOcticDifference (S.w d) (selectedColumn a (algebraMap K F z) (1, s)) <
      firstPairMaxRatio (S.w d) (selectedColumn a (algebraMap K F z) (1, s)) ^ 8 :=
    lt_of_lt_of_le hr.2.1 (one_le_pow_of_one_le' (not_lt.mp hc) 8)
  have h2 : S.w d (weightedSymbol D (S.δ d) (selectedColumn a (algebraMap K F z) (1, s))) ^ 2 ≤ X ^ 2 := by
    refine le_trans ?_ hDataZ
    unfold primaryBoundSquared
    rw [if_pos hnb]
    exact le_max_right _ _
  exact (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h2

theorem ext_add_val_ne {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hN : maxCoordValuation S.projectedUnitValuation a ≠ 0)
    (hPairMax : ∀ i j, i ≠ j → max (S.projectedUnitValuation (a i)) (S.projectedUnitValuation (a j)) = maxCoordValuation S.projectedUnitValuation a)
    (h1 : S.projectedUnitValuation (a 0 ^ 4 - a 1 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4 ∧ S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4 ∧
      S.projectedUnitValuation (a 1 ^ 4 - a 2 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4)
    (e : F) (he : S.projectedUnitValuation e * maxCoordValuation S.projectedUnitValuation a ^ 8 = normalizedBracketSup D S.projectedUnitValuation a ∧ ∀ i j, i ≠ j → S.projectedUnitValuation (a i) = maxCoordValuation S.projectedUnitValuation a →
      S.projectedUnitValuation (a j) = maxCoordValuation S.projectedUnitValuation a → S.projectedUnitValuation (a i ^ 8 + a j ^ 8) = maxCoordValuation S.projectedUnitValuation a ^ 8 ∧
        S.projectedUnitValuation (derivativeBracket D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < normalizedBracketSup D S.projectedUnitValuation a)
    (d : S.Dir) (s : Bool)
    (hDataZ : primaryBoundSquared D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (1, s)) ≤ X ^ 2)
    (hon : S.w d (a 0 ^ 4 - a 1 ^ 4) < maxCoordValuation (S.w d) a ^ 4 ∧
      S.w d (a 0 ^ 4 - a 2 ^ 4) < maxCoordValuation (S.w d) a ^ 4 ∧ S.w d (a 1 ^ 4 - a 2 ^ 4) < maxCoordValuation (S.w d) a ^ 4)
    (hCaseBound : S.w d (a 0 ^ 4 - a 2 ^ 4) < S.w d (a 0 ^ 4 - a 1 ^ 4) →
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  obtain ⟨⟨i, j, hij, hi, hj⟩, ⟨k, l, hPermCoord, hk, hl⟩, ⟨m, n, hmn, hm, hn⟩⟩ :=
    val_a_mul_b_le S.projectedUnitValuation a hPairMax
  have hijNe : i ≠ j := by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hklNe : k ≠ l := by rcases hPermCoord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hmnNe : m ≠ n := by rcases hmn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have htop := val_eq_max_coord_valuation_of_three_quartic_sub_lt (S.w d) a heq hon
  have hL : ∀ u v, S.w d (derivativeBracket D a u v / (a u * a v)) = S.w d (derivativeBracket D a u v) * (maxCoordValuation (S.w d) a ^ 2)⁻¹ :=
    fun u v => by rw [map_div₀, map_mul, htop u, htop v, sq, div_eq_mul_inv]
  have hDigitLeAll : ∀ u v, S.w d (derivativeBracket D a u v / (a u * a v)) ≤ normalizedBracketSup D (S.w d) a := fun u v => by
    rw [hL, normalizedBracketSup, div_eq_mul_inv]
    exact mul_le_mul' (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (derivativeBracket D a q.1 q.2))
      (Finset.mem_univ (u, v))) le_rfl
  set pairBound := normalizedBracketPairMax D (S.w d) (selectedColumn a (algebraMap K F z) (1, s)) with hnc
  have hDigitLeBound : S.w d (derivativeBracket D a k l / (a k * a l)) ≤ pairBound := by
    rw [hL, hnc, normalized_bracket_pair_max_selected_column_one D (S.w d) a z hz s, div_eq_mul_inv]
    refine mul_le_mul' ?_ le_rfl
    rcases hPermCoord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hZ' : (pairBound * normalizedBracketSup D (S.w d) a) ^ 2 ≤ X ^ 2 := by
    refine le_trans ?_ hDataZ
    rw [← (ext_prod_val_lt D (S.w d) a z hz (1, s)).2]
    unfold primaryBoundSquared
    exact le_max_of_le_left (le_max_left _ _)
  obtain ⟨s1, s2⟩ := val_e_lt_one (S.w d) e _ _ _ _ _ _ _ _ _
    (ext_pow_val_le S a e he i j hijNe hi hj d)
    (ext_pow_val_le S a e he k l hklNe hk hl d)
    (ext_pow_val_le S a e he m n hmnNe hm hn d)
    (dir_val_octic_add_eq_sq_first_pair S a heq hN h1.1 i j hij d)
    (dir_val_octic_add_eq_sq_cross_pair S a heq hN h1.2.1 k l hPermCoord d)
    (ext_sum_val_ne S a heq hN h1.2.2 m n hmn d)
  have sq_le : ∀ γ : Γ, γ ^ 2 ≤ X ^ 2 → γ ≤ X := fun γ h =>
    (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h
  refine ⟨?_, ?_⟩
  · by_cases hc : S.w d (a 0 ^ 4 - a 2 ^ 4) < S.w d (a 0 ^ 4 - a 1 ^ 4)
    · exact hCaseBound hc
    · replace hc := not_lt.mp hc
      have hA : S.w d (derivativeBracket D a i j / (a i * a j)) ≤ S.w d (derivativeBracket D a k l / (a k * a l)) := by
        rw [← ext_pow_val_le S a e he i j hijNe hi hj d,
          ← ext_pow_val_le S a e he k l hklNe hk hl d, map_mul, map_mul,
          dir_val_octic_add_eq_sq_first_pair S a heq hN h1.1 i j hij d,
          dir_val_octic_add_eq_sq_cross_pair S a heq hN h1.2.1 k l hPermCoord d]
        exact mul_le_mul' le_rfl (pow_le_pow_left' hc 2)
      apply sq_le
      rw [s1]
      calc S.w d (derivativeBracket D a i j / (a i * a j)) ^ 2 * S.w d (derivativeBracket D a k l / (a k * a l)) *
            S.w d (derivativeBracket D a m n / (a m * a n))
          ≤ normalizedBracketSup D (S.w d) a * pairBound * pairBound * normalizedBracketSup D (S.w d) a := by
            rw [sq]
            exact mul_le_mul' (mul_le_mul' (mul_le_mul' (hDigitLeAll i j) (hA.trans hDigitLeBound)) hDigitLeBound) (hDigitLeAll m n)
        _ = (pairBound * normalizedBracketSup D (S.w d) a) ^ 2 := by rw [sq]; ac_rfl
        _ ≤ X ^ 2 := hZ'
  · apply sq_le
    rw [s2]
    calc S.w d (derivativeBracket D a i j / (a i * a j)) * S.w d (derivativeBracket D a k l / (a k * a l)) ^ 2 *
          S.w d (derivativeBracket D a m n / (a m * a n))
        ≤ normalizedBracketSup D (S.w d) a * (pairBound * pairBound) * normalizedBracketSup D (S.w d) a := by
          rw [sq]
          exact mul_le_mul' (mul_le_mul' (hDigitLeAll i j) (mul_le_mul' hDigitLeBound hDigitLeBound)) (hDigitLeAll m n)
      _ = (pairBound * normalizedBracketSup D (S.w d) a) ^ 2 := by rw [sq]; ac_rfl
      _ ≤ X ^ 2 := hZ'


theorem val_delta_add_lt {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hA : IsApproximateDerivation2 2 w δ) (h2 : w 2 ≤ 1) (h : F) :
    w (δ (h ^ 8) - 8 * h ^ 7 * δ h) ≤ w 2 * w h ^ 8 := by
  have m1 := hA.mul h h
  have valueTwo := hA.mul (h ^ 2) (h ^ 2)
  have hMulPair2 := hA.mul (h ^ 4) (h ^ 4)
  have a1 : h ^ 4 * h ^ 4 = h ^ 8 := by ring
  have a2 : h ^ 2 * h ^ 2 = h ^ 4 := by ring
  have a3 : h * h = h ^ 2 := by ring
  rw [a1] at hMulPair2
  rw [a2] at valueTwo
  rw [a3] at m1
  simp only [Nat.cast_ofNat] at m1 valueTwo hMulPair2
  have e : δ (h ^ 8) - 8 * h ^ 7 * δ h = (δ (h ^ 8) - h ^ 4 * δ (h ^ 4) - h ^ 4 * δ (h ^ 4)) +
      2 * h ^ 4 * (δ (h ^ 4) - h ^ 2 * δ (h ^ 2) - h ^ 2 * δ (h ^ 2)) +
      2 * 2 * h ^ 6 * (δ (h ^ 2) - h * δ h - h * δ h) := by ring
  have h4 : w (2 * 2 : F) ≤ 1 := by rw [map_mul]; exact mul_le_one' h2 h2
  rw [e]
  refine Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_
  · refine hMulPair2.trans (le_of_eq ?_)
    simp only [map_pow, ← pow_add]
  · rw [map_mul, map_mul, map_pow]
    calc w 2 * w h ^ 4 * w (δ (h ^ 4) - h ^ 2 * δ (h ^ 2) - h ^ 2 * δ (h ^ 2))
        ≤ 1 * w h ^ 4 * (w 2 * (w (h ^ 2) * w (h ^ 2))) := mul_le_mul' (mul_le_mul' h2 le_rfl) valueTwo
      _ = w 2 * w h ^ 8 := by
          simp only [map_pow, one_mul, ← pow_add]
          rw [mul_comm]; simp only [mul_assoc, ← pow_add]
  · rw [map_mul, map_mul, map_pow]
    calc w (2 * 2 : F) * w h ^ 6 * w (δ (h ^ 2) - h * δ h - h * δ h)
        ≤ 1 * w h ^ 6 * (w 2 * (w h * w h)) := mul_le_mul' (mul_le_mul' h4 le_rfl) m1
      _ = w 2 * w h ^ 8 := by
          rw [one_mul, ← sq, mul_comm, mul_assoc, ← pow_add]

theorem eval_mem_adjoin_combine {F : Type} [Field F]
    (derivAux2 deltaRatio DerivationBasis deltaNum deltaE deltaHPow deltaProduct2 errSum deltaDenom h B E e1 e2 ρ : F) (hh : h ≠ 0) (hB : B ≠ 0) (hE : E ≠ 0)
    (h2 : (2 : F) ≠ 0) (r1 : deltaProduct2 = h ^ 8 * deltaE + E * deltaHPow + e1) (r2 : deltaHPow = 8 * h ^ 7 * deltaRatio + e2)
    (hDeltaEDef : deltaE = 2 * (4 * B ^ 7 * derivAux2 + (B ^ 4 - 1) + ρ)) (hErrSumEq : errSum = 8 * B ^ 7 * DerivationBasis)
    (hDeltaDenomDef : deltaDenom = h ^ 8 * errSum + E * (8 * h ^ 7 * deltaNum)) :
    h ^ 4 * E * (deltaNum / h) * ((deltaProduct2 * deltaNum - deltaRatio * deltaDenom) / (h ^ 8 * E * h)) / 2 =
      h ^ 4 * (deltaNum / h) * (B ^ 8 * (4 * ((derivAux2 * deltaNum - deltaRatio * DerivationBasis) / (B * h))) +
        ((B ^ 4 - 1) * (deltaNum / h) + ρ * (deltaNum / h) + (E * e2 + e1) * (deltaNum / h) / (2 * h ^ 8))) := by
  subst r1 r2 hDeltaEDef hErrSumEq hDeltaDenomDef
  field_simp
  ring

theorem ext_adjoin_val_le {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : IsApproximateDerivation2 2 w δ) (h2 : w 2 < 1)
    (hTwoNeZero6 : (2 : F) ≠ 0)
    (hrel : ∀ B : F, w (B - 1) < 1 → w (δ (B ^ 8 - 1) / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) ≤
      max (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1))))
    (b : Fin 4 → F) (hb1 : b 1 ≠ 0) (hThirdNeZero2 : b 3 ≠ 0) (hw : w (b 1) = w (b 3))
    (c : F) (hEightLe : c ^ 8 = 1) (hB : w (c * (b 0 / b 1) - 1) < 1)
    (hE : (c * (b 0 / b 1)) ^ 8 - 1 ≠ 0)
    (hMaxLeFirstPair : w (((c * (b 0 / b 1)) ^ 4 - 1) * lam D b) <
      w (4 * symbol D δ (c * (b 0 / b 1)) (b 1 / b 3)))
    (hMaxLeLastPair : w (2 * lam D b) < w (4 * symbol D δ (c * (b 0 / b 1)) (b 1 / b 3)))
    (hMaxLeFirstThird : w (((c * (b 0 / b 1)) ^ 8 - 1) * lam D b) <
      w (4 * symbol D δ (c * (b 0 / b 1)) (b 1 / b 3))) :
    w (weightedSymbol D δ b) = w (lam D b) * w (4 * symbol D δ (c * (b 0 / b 1)) (b 1 / b 3)) := by
  have hL : lam D b = D (b 1 / b 3) / (b 1 / b 3) := by
    unfold lam derivativeBracket
    rw [Derivation.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
  have hbe : octicDifference b / b 3 ^ 8 = (b 1 / b 3) ^ 8 * ((c * (b 0 / b 1)) ^ 8 - 1) := by
    unfold octicDifference
    rw [mul_pow, hEightLe, one_mul]
    field_simp
  have hQuotEq : octicDifference b / (2 * b 1 ^ 4 * b 3 ^ 4) =
      (b 1 / b 3) ^ 4 * ((c * (b 0 / b 1)) ^ 8 - 1) / 2 := by
    unfold octicDifference
    rw [mul_pow, hEightLe, one_mul]
    field_simp
  have hRatioVal : w (b 1 / b 3) = 1 := by
    rw [map_div₀, hw, div_self (by simpa using hThirdNeZero2)]
  have hValNeZero19 : b 1 / b 3 ≠ 0 := div_ne_zero hb1 hThirdNeZero2
  have hCoverEq3 : weightedSymbol D δ b = octicDifference b / (2 * b 1 ^ 4 * b 3 ^ 4) * lam D b *
      symbol D δ (octicDifference b / b 3 ^ 8) (b 1 / b 3) := by
    unfold weightedSymbol; ring
  rw [hCoverEq3, hQuotEq, hbe, hL]
  rw [hL] at hMaxLeFirstPair hMaxLeLastPair hMaxLeFirstThird
  generalize c * (b 0 / b 1) = B at *
  generalize b 1 / b 3 = h at *
  have hwB : w B = 1 := by
    have e : B = 1 + (B - 1) := by ring
    rw [e]; exact Valuation.map_one_add_of_lt _ hB
  have hB0 : B ≠ 0 := by intro h0; rw [h0, map_zero] at hwB; exact zero_ne_one hwB
  set E := B ^ 8 - 1 with hSupEq11
  set L := D h / h with hLDef
  set J := 4 * symbol D δ B h with hJDef2
  have hρ := hrel B hB
  have he1 := hA.mul (h ^ 8) E
  have hSqLt7 := val_delta_add_lt w δ hA h2.le h
  simp only [Nat.cast_ofNat] at he1
  have hIdentity20 := eval_mem_adjoin_combine (δ B) (δ h) (D B) (D h) (δ E) (δ (h ^ 8)) (δ (h ^ 8 * E))
    (D E) (D (h ^ 8 * E)) h B E (δ (h ^ 8 * E) - h ^ 8 * δ E - E * δ (h ^ 8))
    (δ (h ^ 8) - 8 * h ^ 7 * δ h) (δ E / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) hValNeZero19 hB0 hE hTwoNeZero6
    (by ring) (by ring) (by field_simp; ring)
    (by rw [hSupEq11, map_sub, Derivation.leibniz_pow, Derivation.map_one_eq_zero, sub_zero]
        simp only [nsmul_eq_mul, smul_eq_mul]; push_cast; ring)
    (by rw [Derivation.leibniz, Derivation.leibniz_pow]
        simp only [nsmul_eq_mul, smul_eq_mul]; push_cast; ring)
  have hValEq76 : h ^ 4 * E / 2 * L * symbol D δ (h ^ 8 * E) h =
      h ^ 4 * L * (B ^ 8 * J + (((B ^ 4 - 1) * L + (δ E / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) * L) +
        (E * (δ (h ^ 8) - 8 * h ^ 7 * δ h) + (δ (h ^ 8 * E) - h ^ 8 * δ E - E * δ (h ^ 8))) * L /
          (2 * h ^ 8))) := by
    rw [hLDef, hJDef2]; unfold symbol
    rw [← hIdentity20]; ring
  rw [hValEq76]
  have hTwoValNeZero2 : w 2 ≠ 0 := by simpa using hTwoNeZero6
  have hJNeZero11 : w J ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hMaxLeLastPair)
  have hEighthValOne : w (B ^ 8 * J) = w J := by rw [map_mul, map_pow, hwB, one_pow, one_mul]
  have t2 : w ((δ E / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) * L) < w J := by
    rw [map_mul]
    refine lt_of_le_of_lt (mul_le_mul' hρ le_rfl) ?_
    have hBSqSub : w (B ^ 2 - 1) ≤ 1 :=
      Valuation.map_sub_le _ (by rw [map_pow, hwB, one_pow]) (by rw [map_one])
    have a1 : w (2 * (B ^ 2 - 1)) * w L < w J := by
      refine lt_of_le_of_lt ?_ hMaxLeLastPair
      rw [map_mul, map_mul]
      exact mul_le_mul' (by simpa using mul_le_mul' (le_refl (w 2)) hBSqSub) le_rfl
    have a2 : w 4 * w L < w J := by
      refine lt_of_le_of_lt ?_ hMaxLeLastPair
      rw [map_mul, show (4 : F) = 2 * 2 by norm_num, map_mul]
      exact mul_le_mul' (by simpa using mul_le_mul' (le_refl (w 2)) h2.le) le_rfl
    have a3 : w (B ^ 8 - 1) * w L < w J := by rw [← map_mul]; exact hMaxLeFirstThird
    rcases max_choice (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1))) with hm | hm <;> rw [hm]
    · exact a1
    · rcases max_choice (w 4) (w (B ^ 8 - 1)) with hm' | hm' <;> rw [hm']
      · exact a2
      · exact a3
  have hTermLe20 : w ((E * (δ (h ^ 8) - 8 * h ^ 7 * δ h) + (δ (h ^ 8 * E) - h ^ 8 * δ E - E * δ (h ^ 8))) *
      L / (2 * h ^ 8)) < w J := by
    have e : (E * (δ (h ^ 8) - 8 * h ^ 7 * δ h) + (δ (h ^ 8 * E) - h ^ 8 * δ E - E * δ (h ^ 8))) *
        L / (2 * h ^ 8) = ((E * (δ (h ^ 8) - 8 * h ^ 7 * δ h) +
          (δ (h ^ 8 * E) - h ^ 8 * δ E - E * δ (h ^ 8))) / 2) * L * (h ^ 8)⁻¹ := by
      field_simp
    rw [e, map_mul, map_mul, map_inv₀, map_pow, hRatioVal, one_pow, inv_one, mul_one]
    refine lt_of_le_of_lt (mul_le_mul' ?_ le_rfl) (show w E * w L < w J by rw [← map_mul]; exact hMaxLeFirstThird)
    have H : w (E * (δ (h ^ 8) - 8 * h ^ 7 * δ h) + (δ (h ^ 8 * E) - h ^ 8 * δ E - E * δ (h ^ 8)))
        ≤ w 2 * w E := by
      refine Valuation.map_add_le _ ?_ ?_
      · rw [map_mul]
        calc w E * w (δ (h ^ 8) - 8 * h ^ 7 * δ h) ≤ w E * (w 2 * w h ^ 8) := mul_le_mul' le_rfl hSqLt7
          _ = w 2 * w E := by rw [hRatioVal, one_pow, mul_one, mul_comm]
      · refine he1.trans (le_of_eq ?_)
        rw [map_pow, hRatioVal, one_pow, one_mul]
    have e2 : (E * (δ (h ^ 8) - 8 * h ^ 7 * δ h) + (δ (h ^ 8 * E) - h ^ 8 * δ E - E * δ (h ^ 8))) =
        2 * ((E * (δ (h ^ 8) - 8 * h ^ 7 * δ h) +
          (δ (h ^ 8 * E) - h ^ 8 * δ E - E * δ (h ^ 8))) / 2) := by
      field_simp
    rw [e2, map_mul] at H
    have := mul_le_mul' (le_refl (w 2)⁻¹) H
    rwa [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hTwoValNeZero2, one_mul, one_mul] at this
  have hExprBound2 : w (((B ^ 4 - 1) * L + (δ E / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) * L) +
      (E * (δ (h ^ 8) - 8 * h ^ 7 * δ h) + (δ (h ^ 8 * E) - h ^ 8 * δ E - E * δ (h ^ 8))) * L /
        (2 * h ^ 8)) < w (B ^ 8 * J) := by
    rw [hEighthValOne]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (lt_of_le_of_lt (Valuation.map_add _ _ _)
      (max_lt hMaxLeFirstPair t2)) hTermLe20)
  rw [map_mul, map_mul, Valuation.map_add_eq_of_lt_left _ hExprBound2, hEighthValOne, map_pow, hRatioVal, one_pow,
    one_mul]

theorem val_delta_sub_le {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hA : IsApproximateDerivation2 2 w δ) (h2 : w 2 ≤ 1) (c : F) (hcFourth : c ^ 4 = 1) : w (4 * δ c) ≤ w 2 := by
  have hwc : w c = 1 := by
    have h : w c ^ 4 = 1 := by rw [← map_pow, hcFourth, map_one]
    exact (pow_eq_one_iff.mp h).resolve_right (by norm_num)
  have m1 := hA.mul c c
  have valueTwo := hA.mul (c ^ 2) (c ^ 2)
  have m0 := hA.mul 1 1
  simp only [Nat.cast_ofNat, map_one, mul_one, one_mul] at m1 valueTwo m0
  rw [show c * c = c ^ 2 by ring] at m1
  rw [show c ^ 2 * c ^ 2 = c ^ 4 by ring, hcFourth] at valueTwo
  have e : 4 * δ c = c⁻¹ ^ 3 * (-(δ 1 - δ 1 - δ 1) - (δ 1 - c ^ 2 * δ (c ^ 2) - c ^ 2 * δ (c ^ 2)) -
      2 * c ^ 2 * (δ (c ^ 2) - c * δ c - c * δ c)) := by
    have hc0 : c ≠ 0 := by rintro rfl; norm_num at hcFourth
    field_simp
    ring
  rw [e, map_mul, map_pow, map_inv₀, hwc, inv_one, one_pow, one_mul]
  refine Valuation.map_sub_le _ (Valuation.map_sub_le _ ?_ ?_) ?_
  · rw [Valuation.map_neg]; exact m0
  · refine valueTwo.trans (le_of_eq ?_)
    rw [map_pow, hwc, one_pow, mul_one, mul_one]
  · rw [map_mul, map_mul, map_pow, hwc, one_pow, mul_one]
    calc w 2 * w (δ (c ^ 2) - c * δ c - c * δ c) ≤ w 2 * (w 2 * (w c * w c)) :=
          mul_le_mul' le_rfl m1
      _ ≤ 1 * w 2 := by rw [hwc, mul_one, mul_one]; exact mul_le_mul' h2 le_rfl
      _ = w 2 := one_mul _

theorem field_delta_identity {F : Type} [Field F]
    (x y t c hDelta8 hDeltaY hDeltaLeT2 hDeltaCoeff deltaLift deltaRatio deltaLiftProduct deltaScaledRatio deltaYRatio φ derivCoeffs3 hYBound8 Datum2 Q : F) (hx : x ≠ 0) (hy : y ≠ 0)
    (ht : t ≠ 0) (hc : c ≠ 0) :
    4 * ((deltaScaledRatio * ((t * hYBound8 - y * Datum2) / t ^ 2) - deltaYRatio * (c * ((y * derivCoeffs3 - x * hYBound8) / y ^ 2))) /
      (c * (x / y) * (y / t))) - Q =
      (4 * (x * (Datum2 * hDeltaY - hDeltaLeT2 * hYBound8) - derivCoeffs3 * (t * hDeltaY - hDeltaLeT2 * y) + hDelta8 * (t * hYBound8 - Datum2 * y)) -
        Q * (x * y * t)) / (x * y * t) +
      4 * ((deltaScaledRatio - deltaLiftProduct - φ * (c * ((y * derivCoeffs3 - x * hYBound8) / y ^ 2))) / (c * (x / y))) *
        (((t * hYBound8 - y * Datum2) / t ^ 2) / (y / t)) -
      4 * ((deltaYRatio - deltaRatio - φ * ((t * hYBound8 - y * Datum2) / t ^ 2)) / (y / t)) *
        (((y * derivCoeffs3 - x * hYBound8) / y ^ 2) / (x / y)) +
      4 * ((deltaLiftProduct - c * deltaLift - x / y * hDeltaCoeff) / (c * (x / y))) * (((t * hYBound8 - y * Datum2) / t ^ 2) / (y / t)) +
      4 * hDeltaCoeff / c * (((t * hYBound8 - y * Datum2) / t ^ 2) / (y / t)) -
      4 * ((hDelta8 - x / y * hDeltaY - y * deltaLift) / x) * (((t * hYBound8 - y * Datum2) / t ^ 2) / (y / t)) +
      4 * ((hDeltaY - y / t * hDeltaLeT2 - t * deltaRatio) / y) * (((y * derivCoeffs3 - x * hYBound8) / y ^ 2) / (x / y)) := by
  field_simp
  ring

theorem val_eps_lt_one {F : Type} [Field F] (w : Valuation F Γ) (ε den d : F) (Λ : Γ)
    (h2 : w 2 ≤ 1) (hden : den ≠ 0) (hε : w ε ≤ w 2 * w den) (hd : w d ≤ Λ) :
    w (4 * (ε / den) * d) ≤ w 2 * Λ := by
  have hw0 : w den ≠ 0 := by simpa using hden
  have h4 : w (4 : F) ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' h2 h2
  have hq : w (ε / den) ≤ w 2 := by
    rw [map_div₀, div_eq_mul_inv]
    have := mul_le_mul' hε (le_refl (w den)⁻¹)
    rwa [mul_assoc, mul_inv_cancel₀ hw0, mul_one] at this
  rw [map_mul, map_mul]
  calc w 4 * w (ε / den) * w d ≤ 1 * w 2 * Λ := mul_le_mul' (mul_le_mul' h4 hq) hd
    _ = w 2 * Λ := by rw [one_mul]

theorem ext_eps_val_lt {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ δ' : F → F) (hA : IsApproximateDerivation2 2 w δ)
    (φ : F) (hφ : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (h2 : w 2 < 1)
    (x y t c Q : F) (hx : x ≠ 0) (hy : y ≠ 0) (ht : t ≠ 0) (hcFourth : c ^ 4 = 1) (hDcZero2 : D c = 0)
    (Λ : Γ) (hΛ : Λ ≠ 0) (l1 : w (D x / x - D y / y) ≤ Λ) (hTwoLe32 : w (D y / y - D t / t) ≤ Λ)
    (hn : w (4 * (x * (D t * δ y - δ t * D y) - D x * (t * δ y - δ t * y) +
      δ x * (t * D y - D t * y)) - Q * (x * y * t)) < Λ * w (x * y * t)) :
    w (4 * symbol D δ' (c * (x / y)) (y / t) - Q) < Λ := by
  have hc : c ≠ 0 := by rintro rfl; norm_num at hcFourth
  have hwc : w c = 1 := by
    have h : w c ^ 4 = 1 := by rw [← map_pow, hcFourth, map_one]
    exact (pow_eq_one_iff.mp h).resolve_right (by norm_num)
  have hDA : D (x / y) = (y * D x - x * D y) / y ^ 2 := by
    rw [Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp
  have hDerivDiv : D (y / t) = (t * D y - y * D t) / t ^ 2 := by
    rw [Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp
  have hDerivScaledRatio : D (c * (x / y)) = c * ((y * D x - x * D y) / y ^ 2) := by
    rw [Derivation.leibniz, hDcZero2, hDA]; simp only [smul_eq_mul, mul_zero, add_zero]
  have quotDeriv : ((t * D y - y * D t) / t ^ 2) / (y / t) = D y / y - D t / t := by field_simp
  have dA : ((y * D x - x * D y) / y ^ 2) / (x / y) = D x / x - D y / y := by field_simp
  have h2' := h2.le
  have hTwoLambda : w 2 * Λ < Λ := mul_lt_of_lt_one_left (zero_lt_iff.mpr hΛ) h2
  have hφ1 := hφ (c * (x / y))
  rw [hDerivScaledRatio] at hφ1
  have hφ2 := hφ (y / t)
  rw [hDerivDiv] at hφ2
  have hMulPair2 := hA.mul c (x / y)
  have hMulXY := hA.mul (x / y) y
  rw [div_mul_cancel₀ x hy] at hMulXY
  have hMulYT := hA.mul (y / t) t
  rw [div_mul_cancel₀ y ht] at hMulYT
  simp only [Nat.cast_ofNat] at hMulPair2 hMulXY hMulYT
  unfold symbol
  rw [hDerivDiv, hDerivScaledRatio, field_delta_identity x y t c (δ x) (δ y) (δ t) (δ c) (δ (x / y)) (δ (y / t))
    (δ (c * (x / y))) (δ' (c * (x / y))) (δ' (y / t)) φ (D x) (D y) (D t) Q hx hy ht hc, quotDeriv, dA]
  have hValTriple : x * y * t ≠ 0 := mul_ne_zero (mul_ne_zero hx hy) ht
  have t0 : w ((4 * (x * (D t * δ y - δ t * D y) - D x * (t * δ y - δ t * y) +
      δ x * (t * D y - D t * y)) - Q * (x * y * t)) / (x * y * t)) < Λ := by
    have hw0 : w (x * y * t) ≠ 0 := by simpa using hValTriple
    rw [map_div₀, div_eq_mul_inv]
    calc _ < Λ * w (x * y * t) * (w (x * y * t))⁻¹ :=
          mul_lt_mul_of_pos_right hn (zero_lt_iff.mpr (inv_ne_zero hw0))
      _ = Λ := by rw [mul_assoc, mul_inv_cancel₀ hw0, mul_one]
  have t1 := val_eps_lt_one w _ _ _ Λ h2' (mul_ne_zero hc (div_ne_zero hx hy)) hφ1 hTwoLe32
  have t2 := val_eps_lt_one w _ _ _ Λ h2' (div_ne_zero hy ht) hφ2 l1
  have hTermLe20 := val_eps_lt_one w _ _ _ Λ h2' (mul_ne_zero hc (div_ne_zero hx hy))
    (hMulPair2.trans (le_of_eq (by rw [map_mul]))) hTwoLe32
  have hBoundLe21 := val_eps_lt_one w _ _ (D y / y - D t / t) Λ h2' hx
    (hMulXY.trans (le_of_eq (by rw [← map_mul, div_mul_cancel₀ x hy]))) hTwoLe32
  have hLogDerivBound := val_eps_lt_one w _ _ (D x / x - D y / y) Λ h2' hy
    (hMulYT.trans (le_of_eq (by rw [← map_mul, div_mul_cancel₀ y ht]))) l1
  have hTermLe19 : w (4 * δ c / c * (D y / y - D t / t)) ≤ w 2 * Λ := by
    rw [map_mul, map_div₀, hwc, div_one]
    exact mul_le_mul' (val_delta_sub_le w δ hA h2' c hcFourth) hTwoLe32
  have L := fun {u v : F} (hu : w u < Λ) (hWitness : w v < Λ) =>
    (⟨lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hu hWitness),
      lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hu hWitness)⟩ : w (u + v) < Λ ∧ w (u - v) < Λ)
  exact (L (L (L (L (L (L t0 (t1.trans_lt hTwoLambda)).1 (t2.trans_lt hTwoLambda)).2 (hTermLe20.trans_lt hTwoLambda)).1
    (hTermLe19.trans_lt hTwoLambda)).1 (hBoundLe21.trans_lt hTwoLambda)).2 (hLogDerivBound.trans_lt hTwoLambda)).1

theorem ext_eps_val_le {K F : Type} [Field K] [Field F] [Algebra K F]
    (w : Valuation F Γ) (z : K) (hz : z ^ 8 = -1) (A : F) (hA : w (A ^ 4 - 1) < 1) :
    ∃ κ : K, κ ^ 4 = 1 ∧ w (algebraMap K F κ * A - 1) < 1 := by
  set ι := z ^ 4 with hι
  have hIotaEq5 : ι ^ 2 = -1 := by rw [hι, ← pow_mul]; exact hz
  have hι' : (algebraMap K F ι) ^ 2 = -1 := by rw [← map_pow, hIotaEq5, map_neg, map_one]
  by_contra hno
  push_neg at hno
  have h1 := hno 1 (by norm_num)
  have h2 := hno (-1) (by norm_num)
  have h3 := hno ι (by rw [show 4 = 2 * 2 from rfl, pow_mul, hIotaEq5]; norm_num)
  have h4 := hno (-ι) (by rw [show 4 = 2 * 2 from rfl, pow_mul, neg_sq, hIotaEq5]; norm_num)
  have e : (algebraMap K F 1 * A - 1) * (algebraMap K F (-1) * A - 1) *
      ((algebraMap K F ι * A - 1) * (algebraMap K F (-ι) * A - 1)) = -(A ^ 4 - 1) := by
    simp only [map_one, map_neg]
    linear_combination (A ^ 2 - 1) * A ^ 2 * hι'
  have := one_le_mul (one_le_mul h1 h2) (one_le_mul h3 h4)
  have hA' : w (-(A ^ 4 - 1)) < 1 := by rwa [Valuation.map_neg]
  rw [← e, map_mul, map_mul, map_mul] at hA'
  exact absurd hA' (not_lt.mpr this)

theorem height_eps_bound (translationBound2 : DyadicOcticApproximationBounds) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D)
    (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1) (b : Fin 4 → F) (hBaseLe14 : b 0 ≠ 0) (hb1 : b 1 ≠ 0)
    (hThirdNeZero2 : b 3 ≠ 0) (Q : F) (hQ : S.projectedUnitValuation Q = normalizedBracketSup D S.projectedUnitValuation a) (hep : normalizedBracketSup D S.projectedUnitValuation a ≠ 0)
    (hn : S.projectedUnitValuation (4 * (b 0 * (D (b 3) * S.δ0 (b 1) - S.δ0 (b 3) * D (b 1)) -
      D (b 0) * (b 3 * S.δ0 (b 1) - S.δ0 (b 3) * b 1) + S.δ0 (b 0) * (b 3 * D (b 1) -
        D (b 3) * b 1)) - Q * (b 0 * b 1 * b 3)) < normalizedBracketSup D S.projectedUnitValuation a * S.projectedUnitValuation (b 0 * b 1 * b 3))
    (l1 : S.projectedUnitValuation (D (b 0) / b 0 - D (b 1) / b 1) ≤ normalizedBracketSup D S.projectedUnitValuation a)
    (hTwoLe32 : S.projectedUnitValuation (D (b 1) / b 1 - D (b 3) / b 3) ≤ normalizedBracketSup D S.projectedUnitValuation a)
    (hLamLe9 : S.projectedUnitValuation (lam D b) ≤ normalizedBracketSup D S.projectedUnitValuation a) (d : S.Dir) (hw : S.w d (b 1) = S.w d (b 3))
    (hFourthVal2 : S.w d ((b 0 / b 1) ^ 4 - 1) < 1) (hE : (b 0 / b 1) ^ 8 - 1 ≠ 0)
    (hProdLt8 : S.w d ((b 0 / b 1) ^ 4 - 1) * S.w d (lam D b) < S.w d Q) :
    S.w d (weightedSymbol D (S.δ d) b) = S.w d (lam D b) * S.w d Q := by
  have hTwoNeZero6 : (2 : F) ≠ 0 := by
    have := (algebraMap K F).injective.ne (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat, map_zero] at this
  have hs0 : S.projectedUnitValuation 2 < 1 := by have := S.small; exact_mod_cast this
  obtain ⟨φ, hφ⟩ := S.compat d
  simp only [Nat.cast_ofNat] at hφ
  obtain ⟨κ, hKappa, hB⟩ := ext_eps_val_le (S.w d) z hz (b 0 / b 1) hFourthVal2
  set c := algebraMap K F κ with hcDef16
  have hcFourth : c ^ 4 = 1 := by rw [hcDef16, ← map_pow, hKappa, map_one]
  have hEightLe : c ^ 8 = 1 := by rw [show 8 = 4 * 2 from rfl, pow_mul, hcFourth, one_pow]
  have hDcZero2 : D c = 0 := Derivation.map_algebraMap D κ
  have generatorPencil2 := S.generatorPencil2
  have hJNeZero11 := ext_eps_val_lt D S.projectedUnitValuation S.δ0 (S.δ d) generatorPencil2 φ hφ hs0 (b 0) (b 1) (b 3) c Q
    hBaseLe14 hb1 hThirdNeZero2 hcFourth hDcZero2 (normalizedBracketSup D S.projectedUnitValuation a) hep l1 hTwoLe32 hn
  set J := 4 * symbol D (S.δ d) (c * (b 0 / b 1)) (b 1 / b 3) with hJDef2
  have hJVal : S.projectedUnitValuation J = normalizedBracketSup D S.projectedUnitValuation a := by
    rw [← hQ]; exact Valuation.map_eq_of_sub_lt _ (by rw [hQ]; exact hJNeZero11)
  have hJEqQ : S.w d J = S.w d Q := dir_val_eq_of_projected_sub_lt S (by rw [hQ]; exact hJNeZero11) d
  have hwB : S.w d (c * (b 0 / b 1)) = 1 := by
    have e : c * (b 0 / b 1) = 1 + (c * (b 0 / b 1) - 1) := by ring
    rw [e]; exact Valuation.map_one_add_of_lt _ hB
  have hFourthSubLt : (c * (b 0 / b 1)) ^ 4 - 1 = (b 0 / b 1) ^ 4 - 1 := by rw [mul_pow, hcFourth, one_mul]
  have hMaxLeFirstPair : S.w d (((c * (b 0 / b 1)) ^ 4 - 1) * lam D b) < S.w d J := by
    rw [hFourthSubLt, map_mul, hJEqQ]; exact hProdLt8
  have hMaxLeLastPair : S.w d (2 * lam D b) < S.w d J := by
    refine charP_pow_val_lt S ?_ d
    rw [hJVal, map_mul]
    calc S.projectedUnitValuation 2 * S.projectedUnitValuation (lam D b) ≤ S.projectedUnitValuation 2 * normalizedBracketSup D S.projectedUnitValuation a := mul_le_mul' le_rfl hLamLe9
      _ < normalizedBracketSup D S.projectedUnitValuation a := mul_lt_of_lt_one_left (zero_lt_iff.mpr hep) hs0
  have hMaxLeFirstThird : S.w d (((c * (b 0 / b 1)) ^ 8 - 1) * lam D b) < S.w d J := by
    refine lt_of_le_of_lt ?_ hMaxLeFirstPair
    have e : (c * (b 0 / b 1)) ^ 8 - 1 =
        ((c * (b 0 / b 1)) ^ 4 - 1) * ((c * (b 0 / b 1)) ^ 4 + 1) := by
      ring
    have hFourthAddLe : S.w d ((c * (b 0 / b 1)) ^ 4 + 1) ≤ 1 :=
      Valuation.map_add_le _ (by rw [map_pow, hwB, one_pow]) (by rw [map_one])
    rw [e, map_mul, map_mul, map_mul]
    calc S.w d ((c * (b 0 / b 1)) ^ 4 - 1) * S.w d ((c * (b 0 / b 1)) ^ 4 + 1) * S.w d (lam D b)
        ≤ S.w d ((c * (b 0 / b 1)) ^ 4 - 1) * 1 * S.w d (lam D b) :=
          mul_le_mul' (mul_le_mul' le_rfl hFourthAddLe) le_rfl
      _ = _ := by rw [mul_one]
  have hEDef30 : (c * (b 0 / b 1)) ^ 8 - 1 ≠ 0 := by rw [mul_pow, hEightLe, one_mul]; exact hE
  have hrel := (translationBound2 K F (S.w d) (S.δ d) (dir_val_two_lt_one S d) (S.ap d)).2
  rw [ext_adjoin_val_le D (S.w d) (S.δ d) (S.ap d) (dir_val_two_lt_one S d) hTwoNeZero6 hrel b
    hb1 hThirdNeZero2 hw c hEightLe hB hEDef30 hMaxLeFirstPair hMaxLeLastPair hMaxLeFirstThird, hJEqQ]

theorem scaled_deleted_row_minor_klein_four_permute_one {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) :
    scaledDeletedRowMinor D δ (kleinFourPermute 1 a) 0 = 4 * (a 0 * (D (a 3) * δ (a 2) - δ (a 3) * D (a 2)) -
      D (a 0) * (a 3 * δ (a 2) - δ (a 3) * a 2) + δ (a 0) * (a 3 * D (a 2) - D (a 3) * a 2)) := by
  unfold scaledDeletedRowMinor deletedRowDerivativeMinor kleinFourPermute
  congr 1
  simp [Matrix.det_fin_three, Fin.succAbove] <;> ring

theorem scaled_deleted_row_minor_klein_four_permute_zero {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) :
    scaledDeletedRowMinor D δ (kleinFourPermute 0 a) 0 = 4 * (a 1 * (D (a 2) * δ (a 3) - δ (a 2) * D (a 3)) -
      D (a 1) * (a 2 * δ (a 3) - δ (a 2) * a 3) + δ (a 1) * (a 2 * D (a 3) - D (a 2) * a 3)) := by
  unfold scaledDeletedRowMinor deletedRowDerivativeMinor kleinFourPermute
  congr 1
  simp [Matrix.det_fin_three, Fin.succAbove] <;> ring

theorem gamma_rpeN_bound (r p e N : Γ) (hr : r ≠ 0) (he : e ≠ 0) (hp : p ≠ 0)
    (hN : N ≠ 0) (h : p < N ^ 4) : r / N ^ 4 * (e * p ^ 2) < p * e * r := by
  have hMaxFourthNeZero : N ^ 4 ≠ 0 := pow_ne_zero _ hN
  have e1 : r / N ^ 4 * (e * p ^ 2) = p * e * r * (p * (N ^ 4)⁻¹) := by
    rw [div_eq_mul_inv, sq]; ac_rfl
  have hlt : p * (N ^ 4)⁻¹ < 1 := by
    calc p * (N ^ 4)⁻¹ < N ^ 4 * (N ^ 4)⁻¹ :=
          mul_lt_mul_of_pos_right h (zero_lt_iff.mpr (inv_ne_zero hMaxFourthNeZero))
      _ = 1 := mul_inv_cancel₀ hMaxFourthNeZero
  rw [e1]
  exact mul_lt_of_lt_one_right (zero_lt_iff.mpr (mul_ne_zero (mul_ne_zero hp he) hr)) hlt

theorem val_N_mul_le {F : Type} [Field F] (w : Valuation F Γ) (N bracketScale : Γ)
    (n R P e m u s x y t : F) (hN : N ≠ 0) (h2 : w 2 < 1) (hR : w R = N ^ 4) (hP : w P = N ^ 4)
    (he : w e * N ^ 8 = bracketScale) (hep : bracketScale ≠ 0) (hx : w x = N) (hy : w y = N) (ht : w t = N)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hStepSq : w (n * R - P * (t * m)) < bracketScale * N ^ 7) (hm : w (m / (x * y) - e * u) < bracketScale)
    (hu : u - R ^ 2 = 2 * s) (hs : w s ≤ N ^ 8) :
    w (n - P * e * R * (x * y * t)) < bracketScale * w (x * y * t) := by
  have hDiffNeZero2 : R ≠ 0 := by intro h0; rw [h0, map_zero] at hR; exact pow_ne_zero 4 hN hR.symm
  have hValTriple : w (x * y * t) = N ^ 3 := by
    rw [map_mul, map_mul, hx, hy, ht]; simp only [pow_succ, pow_zero, one_mul]
  have key : n - P * e * R * (x * y * t) = ((n * R - P * (t * m)) +
      P * t * (x * y) * (m / (x * y) - e * u) + P * (x * y * t) * e * (2 * s)) / R := by
    rw [← hu]; field_simp; ring
  have hScalePowPos : 0 < bracketScale * N ^ 7 := zero_lt_iff.mpr (mul_ne_zero hep (pow_ne_zero _ hN))
  have hProdLt5 : w (P * t * (x * y) * (m / (x * y) - e * u)) < bracketScale * N ^ 7 := by
    rw [map_mul, map_mul, map_mul, map_mul, hP, ht, hx, hy]
    calc N ^ 4 * N * (N * N) * w (m / (x * y) - e * u) = N ^ 7 * w (m / (x * y) - e * u) := by
          simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      _ < N ^ 7 * bracketScale := mul_lt_mul_of_pos_left hm (zero_lt_iff.mpr (pow_ne_zero _ hN))
      _ = bracketScale * N ^ 7 := mul_comm _ _
  have numScale : w (P * (x * y * t) * e * (2 * s)) < bracketScale * N ^ 7 := by
    rw [map_mul, map_mul, map_mul, hP, hValTriple, map_mul]
    calc N ^ 4 * N ^ 3 * w e * (w 2 * w s) ≤ N ^ 4 * N ^ 3 * w e * (w 2 * N ^ 8) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl hs)
      _ = w 2 * (bracketScale * N ^ 7) := by
          rw [← he]; simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ < bracketScale * N ^ 7 := mul_lt_of_lt_one_left hScalePowPos h2
  have hsum : w ((n * R - P * (t * m)) + P * t * (x * y) * (m / (x * y) - e * u) +
      P * (x * y * t) * e * (2 * s)) < bracketScale * N ^ 7 :=
    lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (lt_of_le_of_lt (Valuation.map_add _ _ _)
      (max_lt hStepSq hProdLt5)) numScale)
  rw [key, map_div₀, hR, hValTriple, div_eq_mul_inv]
  have hMaxFourthNeZero : N ^ 4 ≠ 0 := pow_ne_zero _ hN
  calc _ < bracketScale * N ^ 7 * (N ^ 4)⁻¹ :=
        mul_lt_mul_of_pos_right hsum (zero_lt_iff.mpr (inv_ne_zero hMaxFourthNeZero))
    _ = bracketScale * N ^ 3 := by
      rw [show N ^ 7 = N ^ 3 * N ^ 4 by rw [← pow_add], ← mul_assoc, mul_assoc _ (N ^ 4),
        mul_inv_cancel₀ hMaxFourthNeZero, mul_one]

theorem val_a_mul_le {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) (N : Γ)
    (hN : N ≠ 0) (h2 : w 2 < 1) (hle : ∀ i, w (a i) ≤ N)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hR : w (a 0 ^ 4 - a 2 ^ 4) = N ^ 4) :
    w ((a 1 ^ 4 - a 3 ^ 4) - (a 0 ^ 4 - a 2 ^ 4)) < N ^ 4 := by
  set x := (a 1 ^ 4 - a 3 ^ 4) - (a 0 ^ 4 - a 2 ^ 4) with hxDef
  have h4 : ∀ i j, w (a i ^ 4 * a j ^ 4) ≤ N ^ 8 := fun i j => by
    rw [map_mul, map_pow, map_pow, show 8 = 4 + 4 from rfl, pow_add]
    exact mul_le_mul' (pow_le_pow_left' (hle i) 4) (pow_le_pow_left' (hle j) 4)
  have hxLeN4 : w x ≤ N ^ 4 := by
    have hFourLt4 : ∀ i, w (a i ^ 4) ≤ N ^ 4 := fun i => by
      rw [map_pow]; exact pow_le_pow_left' (hle i) 4
    exact Valuation.map_sub_le _ (Valuation.map_sub_le _ (hFourLt4 1) (hFourLt4 3))
      (Valuation.map_sub_le _ (hFourLt4 0) (hFourLt4 2))
  refine lt_of_le_of_ne hxLeN4 fun hx => ?_
  have e : x ^ 2 + 2 * ((a 0 ^ 4 - a 2 ^ 4) * x) =
      2 * (a 0 ^ 4 * a 2 ^ 4 - a 1 ^ 4 * a 3 ^ 4 - (a 0 ^ 4 * a 0 ^ 4 - a 1 ^ 4 * a 1 ^ 4)) := by
    rw [hxDef]; linear_combination heq
  have hMaxEighthPos : (0 : Γ) < N ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have hDivBound7 : w (2 * ((a 0 ^ 4 - a 2 ^ 4) * x)) < N ^ 8 := by
    rw [map_mul, map_mul, hR, hx, ← pow_add]; exact mul_lt_of_lt_one_left hMaxEighthPos h2
  have hxSq : w (x ^ 2) = N ^ 8 := by rw [map_pow, hx, ← pow_mul]
  have hlhs : w (x ^ 2 + 2 * ((a 0 ^ 4 - a 2 ^ 4) * x)) = N ^ 8 := by
    rw [Valuation.map_add_eq_of_lt_left _ (by rw [hxSq]; exact hDivBound7), hxSq]
  have hrhs : w (2 * (a 0 ^ 4 * a 2 ^ 4 - a 1 ^ 4 * a 3 ^ 4 -
      (a 0 ^ 4 * a 0 ^ 4 - a 1 ^ 4 * a 1 ^ 4))) < N ^ 8 := by
    rw [map_mul]
    refine lt_of_le_of_lt (mul_le_mul' le_rfl (Valuation.map_sub_le _
      (Valuation.map_sub_le _ (h4 0 2) (h4 1 3)) (Valuation.map_sub_le _ (h4 0 0) (h4 1 1)))) ?_
    exact mul_lt_of_lt_one_left hMaxEighthPos h2
  rw [e] at hlhs
  exact absurd hlhs (ne_of_lt hrhs)

theorem height_mul_bound (translationBound2 : DyadicOcticApproximationBounds) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a)
    (h1 : S.projectedUnitValuation (a 0 ^ 4 - a 1 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4 ∧ S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4 ∧
      S.projectedUnitValuation (a 1 ^ 4 - a 2 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4)
    (e : F) (he : S.projectedUnitValuation e * maxCoordValuation S.projectedUnitValuation a ^ 8 = normalizedBracketSup D S.projectedUnitValuation a ∧ ∀ i j, i ≠ j → S.projectedUnitValuation (a i) = maxCoordValuation S.projectedUnitValuation a →
      S.projectedUnitValuation (a j) = maxCoordValuation S.projectedUnitValuation a → S.projectedUnitValuation (a i ^ 8 + a j ^ 8) = maxCoordValuation S.projectedUnitValuation a ^ 8 ∧
        S.projectedUnitValuation (derivativeBracket D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < normalizedBracketSup D S.projectedUnitValuation a)
    (hStepSq : ∀ k, S.projectedUnitValuation (scaledDeletedRowMinor D S.δ0 (kleinFourPermute k a) 0 ^ 2 +
      (kleinFourPermute k a 2 * derivativeBracket D (kleinFourPermute k a) 1 3) * (kleinFourPermute k a 1 * derivativeBracket D (kleinFourPermute k a) 2 3)) <
        normalizedBracketSup D S.projectedUnitValuation a ^ 2 * maxCoordValuation S.projectedUnitValuation a ^ 6 ∧
    S.projectedUnitValuation (scaledDeletedRowMinor D S.δ0 (kleinFourPermute k a) 0 * (kleinFourPermute k a 0 ^ 4 - kleinFourPermute k a 2 ^ 4) -
      (kleinFourPermute k a 0 ^ 4 - kleinFourPermute k a 1 ^ 4) * (kleinFourPermute k a 2 * derivativeBracket D (kleinFourPermute k a) 1 3)) <
        normalizedBracketSup D S.projectedUnitValuation a * maxCoordValuation S.projectedUnitValuation a ^ 7)
    (d : S.Dir) (s : Bool)
    (hr : IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (1, s)))
    (hc : ¬ firstPairMaxRatio (S.w d) (selectedColumn a (algebraMap K F z) (1, s)) < 1)
    (hDataZ : primaryBoundSquared D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (1, s)) ≤ X ^ 2)
    (hon : S.w d (a 0 ^ 4 - a 1 ^ 4) < maxCoordValuation (S.w d) a ^ 4 ∧
      S.w d (a 0 ^ 4 - a 2 ^ 4) < maxCoordValuation (S.w d) a ^ 4 ∧ S.w d (a 1 ^ 4 - a 2 ^ 4) < maxCoordValuation (S.w d) a ^ 4)
    (hPR : S.w d (a 0 ^ 4 - a 2 ^ 4) < S.w d (a 0 ^ 4 - a 1 ^ 4)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hN : maxCoordValuation S.projectedUnitValuation a ≠ 0 := by
    intro h0
    have h := Finset.le_sup (f := fun k => S.projectedUnitValuation (a k)) (Finset.mem_univ 0)
    change S.projectedUnitValuation (a 0) ≤ maxCoordValuation S.projectedUnitValuation a at h
    rw [h0] at h
    exact hs.ne 0 ((Valuation.zero_iff _).mp (le_antisymm h zero_le))
  have htd := val_eq_max_coord_valuation_of_three_quartic_sub_lt (S.w d) a hs.eq hon
  have hBound158 := projected_eq_max_coord_valuation_of_forall_dir_val_eq2 S a d htd
  have hNormEq42 : maxCoordValuation (S.w d) a ≠ 0 := by rw [← htd 0]; simpa using hs.ne 0
  have hTwoLt2 : S.projectedUnitValuation 2 < 1 := by have := S.small; exact_mod_cast this
  have hle : ∀ i, S.projectedUnitValuation (a i) ≤ maxCoordValuation S.projectedUnitValuation a := fun i => le_of_eq (hBound158 i)
  have aeval_le_pow_bound : ∀ i j, S.projectedUnitValuation (derivativeBracket D a i j) ≤ normalizedBracketSup D S.projectedUnitValuation a * maxCoordValuation S.projectedUnitValuation a ^ 2 := fun i j => by
    unfold normalizedBracketSup
    rw [div_mul_cancel₀ _ (pow_ne_zero _ hN)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.projectedUnitValuation (derivativeBracket D a q.1 q.2))
      (Finset.mem_univ (i, j))
  have hep : normalizedBracketSup D S.projectedUnitValuation a ≠ 0 := by
    intro h0
    have := aeval_le_pow_bound 0 1
    rw [h0, zero_mul] at this
    exact hs.exists_nondegenerate_index 0 1 (by decide) ((Valuation.zero_iff _).mp (le_antisymm this zero_le))
  have he0 : e ≠ 0 := by
    intro h0; rw [h0, map_zero, zero_mul] at he; exact hep he.1.symm
  have hN2 : S.projectedUnitValuation (a 0) * S.projectedUnitValuation (a 0) = maxCoordValuation S.projectedUnitValuation a ^ 2 := by rw [hBound158 0, sq]
  have pdiv : ∀ i j k l, S.projectedUnitValuation (derivativeBracket D a i j / (a k * a l)) ≤ normalizedBracketSup D S.projectedUnitValuation a := fun i j k l => by
    rw [map_div₀, map_mul, hBound158 k, hBound158 l, ← sq, div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hN))]
    exact aeval_le_pow_bound i j
  have dl : ∀ i j, S.projectedUnitValuation (D (a i) / a i - D (a j) / a j) ≤ normalizedBracketSup D S.projectedUnitValuation a := fun i j => by
    have e1 : D (a i) / a i - D (a j) / a j = derivativeBracket D a j i / (a j * a i) := by
      unfold derivativeBracket; field_simp [hs.ne i, hs.ne j]
    rw [e1]; exact pdiv j i j i
  have hValAMul := val_a_mul_le S.projectedUnitValuation a (maxCoordValuation S.projectedUnitValuation a) hN hTwoLt2 hle hs.eq h1.2.1
  have hDiff13Eq02 : S.w d (a 1 ^ 4 - a 3 ^ 4) = S.w d (a 0 ^ 4 - a 2 ^ 4) :=
    dir_val_eq_of_projected_sub_lt S (by rw [h1.2.1]; exact hValAMul) d
  have hDiff13Max : S.projectedUnitValuation (a 1 ^ 4 - a 3 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4 := by
    rw [← h1.2.1]; exact Valuation.map_eq_of_sub_lt _ (by rw [h1.2.1]; exact hValAMul)
  have hDiff12Eq01 : S.w d (a 1 ^ 4 - a 2 ^ 4) = S.w d (a 0 ^ 4 - a 1 ^ 4) := by
    have e' : a 1 ^ 4 - a 2 ^ 4 = (a 0 ^ 4 - a 2 ^ 4) - (a 0 ^ 4 - a 1 ^ 4) := by ring
    rw [e', Valuation.map_sub_eq_of_lt_right _ hPR]
  have hLamLe10 : S.w d (derivativeBracket D a 2 3 / (a 2 * a 3)) =
      S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 := by
    rw [← ext_pow_val_le S a e he 2 3 (by decide) (hBound158 2) (hBound158 3) d, map_mul,
      dir_val_octic_add_eq_sq_first_pair S a hs.eq hN h1.1 2 3 (Or.inr ⟨rfl, rfl⟩) d]
  have hP0 : S.w d (a 0 ^ 4 - a 1 ^ 4) ≠ 0 := by
    have : a 0 ^ 4 - a 1 ^ 4 ≠ 0 := by
      intro h; apply hs.off.1; linear_combination (a 0 ^ 4 + a 1 ^ 4) * h
    simpa using this
  have hDiffNeZero2 : S.w d (a 0 ^ 4 - a 2 ^ 4) ≠ 0 := by
    have : a 0 ^ 4 - a 2 ^ 4 ≠ 0 := by
      intro h; apply hs.off.2.1; linear_combination (a 0 ^ 4 + a 2 ^ 4) * h
    simpa using this
  have hed : S.w d e ≠ 0 := by simpa using he0
  have hDiff10 : S.projectedUnitValuation (a 1 ^ 4 - a 0 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4 := by rw [Valuation.map_sub_swap, h1.1]
  have hSumMaxCase : ∀ u v : F, S.projectedUnitValuation u = maxCoordValuation S.projectedUnitValuation a ^ 4 → S.projectedUnitValuation v = maxCoordValuation S.projectedUnitValuation a ^ 4 →
      S.projectedUnitValuation (u * e * v) = normalizedBracketSup D S.projectedUnitValuation a := fun u v hu hWitness => by
    rw [map_mul, map_mul, hu, hWitness, ← he.1, mul_comm (maxCoordValuation S.projectedUnitValuation a ^ 4), mul_assoc, ← pow_add]
  have hE := dir_val_weighted_symbol_le_of_primary_bound S a z X d s hr hc hDataZ
  have hgoal : S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) =
      S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 *
        (S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4)) := by
    simp only [map_mul, map_pow, hDiff12Eq01, sq]; ac_rfl
  rw [hgoal]
  cases s with
  | false =>
    have hch : selectedColumn a (algebraMap K F z) (1, false) = ![a 0, a 2, a 1, a 3] := by
      ext i; fin_cases i <;> rfl
    rw [hch] at hE
    have hRel1 : S.projectedUnitValuation (scaledDeletedRowMinor D S.δ0 (kleinFourPermute 1 a) 0 * (a 1 ^ 4 - a 3 ^ 4) -
        (a 1 ^ 4 - a 0 ^ 4) * (a 3 * derivativeBracket D a 0 2)) < normalizedBracketSup D S.projectedUnitValuation a * maxCoordValuation S.projectedUnitValuation a ^ 7 := (hStepSq 1).2
    rw [scaled_deleted_row_minor_klein_four_permute_one] at hRel1
    have hn := val_N_mul_le S.projectedUnitValuation (maxCoordValuation S.projectedUnitValuation a) (normalizedBracketSup D S.projectedUnitValuation a) _ (a 1 ^ 4 - a 3 ^ 4)
      (a 1 ^ 4 - a 0 ^ 4) e (derivativeBracket D a 0 2) (a 0 ^ 8 + a 2 ^ 8)
      (a 2 ^ 4 * a 2 ^ 4 - a 3 ^ 4 * a 3 ^ 4 + a 1 ^ 4 * a 3 ^ 4) (a 0) (a 2) (a 3) hN hTwoLt2 hDiff13Max
      hDiff10 he.1 hep (hBound158 0) (hBound158 2) (hBound158 3) (hs.ne 0) (hs.ne 2) hRel1
      (he.2 0 2 (by decide) (hBound158 0) (hBound158 2)).2 (by linear_combination hs.eq)
      (Valuation.map_add_le _ (Valuation.map_sub_le _ (projected_quartic_mul_le_max_coord_valuation_pow S a 2 2)
        (projected_quartic_mul_le_max_coord_valuation_pow S a 3 3)) (projected_quartic_mul_le_max_coord_valuation_pow S a 1 3))
    have hLamPerm : lam D ![a 0, a 2, a 1, a 3] = -(derivativeBracket D a 2 3 / (a 2 * a 3)) := by
      unfold lam derivativeBracket; simp; ring
    have hFourthVal2 : S.w d ((a 0 / a 2) ^ 4 - 1) = S.w d (a 0 ^ 4 - a 2 ^ 4) / maxCoordValuation (S.w d) a ^ 4 := by
      have e1 : (a 0 / a 2) ^ 4 - 1 = (a 0 ^ 4 - a 2 ^ 4) / a 2 ^ 4 := by
        field_simp [hs.ne 2]
      rw [e1, map_div₀, map_pow, htd 2]
    have hHeightSwap := height_eps_bound translationBound2 D S a z hz ![a 0, a 2, a 1, a 3] (hs.ne 0) (hs.ne 2)
      (hs.ne 3) ((a 1 ^ 4 - a 0 ^ 4) * e * (a 1 ^ 4 - a 3 ^ 4)) (hSumMaxCase _ _ hDiff10 hDiff13Max) hep hn
      (dl 0 2) (dl 2 3) (by rw [hLamPerm, Valuation.map_neg]; exact pdiv 2 3 2 3) d
      (show S.w d (a 2) = S.w d (a 3) by rw [htd 2, htd 3])
      (show S.w d ((a 0 / a 2) ^ 4 - 1) < 1 by
        rw [hFourthVal2, div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero _ hNormEq42))]; exact hon.2.1)
      (show (a 0 / a 2) ^ 8 - 1 ≠ 0 by
        have e1 : (a 0 / a 2) ^ 8 - 1 = (a 0 ^ 8 - a 2 ^ 8) / a 2 ^ 8 := by field_simp [hs.ne 2]
        rw [e1]; exact div_ne_zero (sub_ne_zero.mpr hs.off.2.1) (pow_ne_zero _ (hs.ne 2)))
      (show S.w d ((a 0 / a 2) ^ 4 - 1) * S.w d (lam D ![a 0, a 2, a 1, a 3]) <
          S.w d ((a 1 ^ 4 - a 0 ^ 4) * e * (a 1 ^ 4 - a 3 ^ 4)) by
        rw [hFourthVal2, hLamPerm, Valuation.map_neg, hLamLe10, map_mul, map_mul,
          Valuation.map_sub_swap _ (a 1 ^ 4) (a 0 ^ 4), hDiff13Eq02]
        exact gamma_rpeN_bound _ _ _ _ hDiffNeZero2 hed hP0 hNormEq42 hon.1)
    rw [hHeightSwap, hLamPerm, Valuation.map_neg, hLamLe10, map_mul, map_mul,
      Valuation.map_sub_swap _ (a 1 ^ 4) (a 0 ^ 4), hDiff13Eq02] at hE
    exact hE
  | true =>
    have hch : selectedColumn a (algebraMap K F z) (1, true) = ![a 1, a 3, a 0, a 2] := by
      ext i; fin_cases i <;> rfl
    rw [hch] at hE
    have hRel0 : S.projectedUnitValuation (scaledDeletedRowMinor D S.δ0 (kleinFourPermute 0 a) 0 * (a 0 ^ 4 - a 2 ^ 4) -
        (a 0 ^ 4 - a 1 ^ 4) * (a 2 * derivativeBracket D a 1 3)) < normalizedBracketSup D S.projectedUnitValuation a * maxCoordValuation S.projectedUnitValuation a ^ 7 := (hStepSq 0).2
    rw [scaled_deleted_row_minor_klein_four_permute_zero] at hRel0
    have hn := val_N_mul_le S.projectedUnitValuation (maxCoordValuation S.projectedUnitValuation a) (normalizedBracketSup D S.projectedUnitValuation a) _ (a 0 ^ 4 - a 2 ^ 4)
      (a 0 ^ 4 - a 1 ^ 4) e (derivativeBracket D a 1 3) (a 1 ^ 8 + a 3 ^ 8)
      (a 1 ^ 4 * a 1 ^ 4 - a 0 ^ 4 * a 0 ^ 4 + a 0 ^ 4 * a 2 ^ 4) (a 1) (a 3) (a 2) hN hTwoLt2 h1.2.1
      h1.1 he.1 hep (hBound158 1) (hBound158 3) (hBound158 2) (hs.ne 1) (hs.ne 3) hRel0
      (he.2 1 3 (by decide) (hBound158 1) (hBound158 3)).2 (by linear_combination hs.eq)
      (Valuation.map_add_le _ (Valuation.map_sub_le _ (projected_quartic_mul_le_max_coord_valuation_pow S a 1 1)
        (projected_quartic_mul_le_max_coord_valuation_pow S a 0 0)) (projected_quartic_mul_le_max_coord_valuation_pow S a 0 2))
    have hLamPerm : lam D ![a 1, a 3, a 0, a 2] = derivativeBracket D a 2 3 / (a 2 * a 3) := by
      unfold lam derivativeBracket; simp; ring
    have hFourthVal2 : S.w d ((a 1 / a 3) ^ 4 - 1) = S.w d (a 0 ^ 4 - a 2 ^ 4) / maxCoordValuation (S.w d) a ^ 4 := by
      have e1 : (a 1 / a 3) ^ 4 - 1 = (a 1 ^ 4 - a 3 ^ 4) / a 3 ^ 4 := by
        field_simp [hs.ne 3]
      rw [e1, map_div₀, map_pow, htd 3, hDiff13Eq02]
    have hHeightSwap := height_eps_bound translationBound2 D S a z hz ![a 1, a 3, a 0, a 2] (hs.ne 1) (hs.ne 3)
      (hs.ne 2) ((a 0 ^ 4 - a 1 ^ 4) * e * (a 0 ^ 4 - a 2 ^ 4)) (hSumMaxCase _ _ h1.1 h1.2.1) hep hn
      (dl 1 3) (dl 3 2) (by rw [hLamPerm]; exact pdiv 2 3 2 3) d
      (show S.w d (a 3) = S.w d (a 2) by rw [htd 3, htd 2])
      (show S.w d ((a 1 / a 3) ^ 4 - 1) < 1 by
        rw [hFourthVal2, div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero _ hNormEq42))]; exact hon.2.1)
      (show (a 1 / a 3) ^ 8 - 1 ≠ 0 by
        have e1 : (a 1 / a 3) ^ 8 - 1 = (a 0 ^ 8 - a 2 ^ 8) / a 3 ^ 8 := by
          rw [div_pow, div_sub_one (pow_ne_zero _ (hs.ne 3))]
          congr 1; linear_combination (-1 : F) * hs.eq
        rw [e1]; exact div_ne_zero (sub_ne_zero.mpr hs.off.2.1) (pow_ne_zero _ (hs.ne 3)))
      (show S.w d ((a 1 / a 3) ^ 4 - 1) * S.w d (lam D ![a 1, a 3, a 0, a 2]) <
          S.w d ((a 0 ^ 4 - a 1 ^ 4) * e * (a 0 ^ 4 - a 2 ^ 4)) by
        rw [hFourthVal2, hLamPerm, hLamLe10, map_mul, map_mul]
        exact gamma_rpeN_bound _ _ _ _ hDiffNeZero2 hed hP0 hNormEq42 hon.1)
    rw [hHeightSwap, hLamPerm, hLamLe10, map_mul, map_mul] at hE
    exact hE


theorem step_height_mul (translationBound2 : DyadicOcticApproximationBounds) (choiceAxiom : Choice) (nondegeneracy4 : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X)
    (ho : IsSelectionBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) (hB : X ^ 2 = normalizedBracketSup D S.projectedUnitValuation a ^ 4)
    (hO : ¬ ∀ i j, S.projectedUnitValuation (a i - a j) < maxCoordValuation S.projectedUnitValuation a)
    (hPairMax : ∀ i j, i ≠ j → max (S.projectedUnitValuation (a i)) (S.projectedUnitValuation (a j)) = maxCoordValuation S.projectedUnitValuation a)
    (hX : X = normalizedBracketSup D S.projectedUnitValuation a ^ 2) (hjm : normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a ≤ normalizedBracketSup D S.projectedUnitValuation a)
    (hCVarLe2 : ∀ k, chartBound5 D S.projectedUnitValuation S.δ0 (kleinFourPermute k a) ≤ S.projectedUnitValuation 2 * normalizedBracketSup D S.projectedUnitValuation a ^ 2)
    (h1 : S.projectedUnitValuation (a 0 ^ 4 - a 1 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4 ∧ S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4 ∧
      S.projectedUnitValuation (a 1 ^ 4 - a 2 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4)
    (e : F) (he : S.projectedUnitValuation e * maxCoordValuation S.projectedUnitValuation a ^ 8 = normalizedBracketSup D S.projectedUnitValuation a ∧ ∀ i j, i ≠ j → S.projectedUnitValuation (a i) = maxCoordValuation S.projectedUnitValuation a →
      S.projectedUnitValuation (a j) = maxCoordValuation S.projectedUnitValuation a → S.projectedUnitValuation (a i ^ 8 + a j ^ 8) = maxCoordValuation S.projectedUnitValuation a ^ 8 ∧
        S.projectedUnitValuation (derivativeBracket D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < normalizedBracketSup D S.projectedUnitValuation a)
    (d : S.Dir)
    (s : Bool)
    (hr : IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (1, s)))
    (hc : ¬ firstPairMaxRatio (S.w d) (selectedColumn a (algebraMap K F z) (1, s)) < 1)
    (hDataZ : primaryBoundSquared D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (1, s)) ≤ X ^ 2)
    (hSecondaryBound : secondaryBound D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (1, s)) ≤ S.w d 2 * X)
    (hon : S.w d (a 0 ^ 4 - a 1 ^ 4) < maxCoordValuation (S.w d) a ^ 4 ∧ S.w d (a 0 ^ 4 - a 2 ^ 4) < maxCoordValuation (S.w d) a ^ 4 ∧
      S.w d (a 1 ^ 4 - a 2 ^ 4) < maxCoordValuation (S.w d) a ^ 4) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hN : maxCoordValuation S.projectedUnitValuation a ≠ 0 := by
    intro h0
    have h := Finset.le_sup (f := fun k => S.projectedUnitValuation (a k)) (Finset.mem_univ 0)
    change S.projectedUnitValuation (a 0) ≤ maxCoordValuation S.projectedUnitValuation a at h
    rw [h0] at h
    exact hs.ne 0 ((Valuation.zero_iff _).mp (le_antisymm h zero_le))
  exact ext_add_val_ne S a z X hz hs.eq hN hPairMax h1 e he d s hDataZ hon
    (fun hPR => height_mul_bound translationBound2 D S a z X hz hs h1 e he
      (step_sq_bound translationBound2 choiceAxiom nondegeneracy4 D S a z X hz hs ht ho hA hB hO hPairMax hX hjm hCVarLe2
        (projected_eq_max_coord_valuation_of_forall_dir_val_eq2 S a d (val_eq_max_coord_valuation_of_three_quartic_sub_lt (S.w d) a hs.eq hon)))
      d s hr hc hDataZ hon hPR)

theorem val_eq_max_coord_valuation_of_three_quartic_sub_lt2 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hon : w (a 0 ^ 4 - a 1 ^ 4) < maxCoordValuation w a ^ 4 ∧ w (a 0 ^ 4 - a 2 ^ 4) < maxCoordValuation w a ^ 4 ∧
      w (a 1 ^ 4 - a 2 ^ 4) < maxCoordValuation w a ^ 4) :
    ∀ i, w (a i) = maxCoordValuation w a := by
  have hle : ∀ i, w (a i) ≤ maxCoordValuation w a := fun i =>
    Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ i)
  have hlt : ∀ i (n : ℕ), n ≠ 0 → w (a i) ≠ maxCoordValuation w a → w (a i ^ n) < maxCoordValuation w a ^ n :=
    fun i n hn h => by
      rw [map_pow]
      refine not_le.mp fun hc => h (le_antisymm (hle i) ?_)
      exact (pow_le_pow_iff_left₀ zero_le zero_le hn).mp hc
  have hd : ∀ i j, w (a i) = maxCoordValuation w a → w (a j) ≠ maxCoordValuation w a →
      w (a i ^ 4 - a j ^ 4) = maxCoordValuation w a ^ 4 := fun i j hi hj => by
    have hji : w (a j ^ 4) < w (a i ^ 4) := by
      rw [map_pow w (a i), hi]; exact hlt j 4 (by norm_num) hj
    rw [Valuation.map_sub_eq_of_lt_left _ hji, map_pow, hi]
  have hd' : ∀ i j, w (a i) = maxCoordValuation w a → w (a j) ≠ maxCoordValuation w a →
      w (a j ^ 4 - a i ^ 4) = maxCoordValuation w a ^ 4 := fun i j hi hj => by
    rw [Valuation.map_sub_swap]; exact hd i j hi hj
  obtain ⟨hComboFirstLe, hStepAux27, h12⟩ := hon
  have c0 : w (a 0) = maxCoordValuation w a → w (a 1) = maxCoordValuation w a ∧ w (a 2) = maxCoordValuation w a := fun h0 =>
    ⟨by_contra fun hc => by rw [hd 0 1 h0 hc] at hComboFirstLe; exact lt_irrefl _ hComboFirstLe,
      by_contra fun hc => by rw [hd 0 2 h0 hc] at hStepAux27; exact lt_irrefl _ hStepAux27⟩
  have c1 : w (a 1) = maxCoordValuation w a → w (a 0) = maxCoordValuation w a := fun h1 =>
    by_contra fun hc => by rw [hd' 1 0 h1 hc] at hComboFirstLe; exact lt_irrefl _ hComboFirstLe
  have c2 : w (a 2) = maxCoordValuation w a → w (a 0) = maxCoordValuation w a := fun h2 =>
    by_contra fun hc => by rw [hd' 2 0 h2 hc] at hStepAux27; exact lt_irrefl _ hStepAux27
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k => w (a k))
  have hk' : w (a k) = maxCoordValuation w a := hk.symm
  have hN : maxCoordValuation w a ≠ 0 := by
    intro h0
    have h4 := hComboFirstLe
    rw [h0, zero_pow (by norm_num)] at h4
    exact not_lt_zero h4
  by_cases h0 : w (a 0) = maxCoordValuation w a
  · obtain ⟨h1, h2⟩ := c0 h0
    have h3 : w (a 3) = maxCoordValuation w a := by
      by_contra hc
      have e : a 3 ^ 8 = a 2 ^ 8 - (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 + a 1 ^ 4) := by
        linear_combination heq
      have hS : w (a 0 ^ 4 + a 1 ^ 4) ≤ maxCoordValuation w a ^ 4 :=
        Valuation.map_add_le _ (by rw [map_pow, h0]) (by rw [map_pow, h1])
      have hpos : 0 < maxCoordValuation w a ^ 4 := zero_lt_iff.mpr (pow_ne_zero _ hN)
      have hDivBound7 : w ((a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 + a 1 ^ 4)) < w (a 2 ^ 8) := by
        rw [map_mul, map_pow, h2, show maxCoordValuation w a ^ 8 = maxCoordValuation w a ^ 4 * maxCoordValuation w a ^ 4 by rw [← pow_add]]
        calc w (a 0 ^ 4 - a 1 ^ 4) * w (a 0 ^ 4 + a 1 ^ 4)
            ≤ w (a 0 ^ 4 - a 1 ^ 4) * maxCoordValuation w a ^ 4 := mul_le_mul' le_rfl hS
          _ < maxCoordValuation w a ^ 4 * maxCoordValuation w a ^ 4 := mul_lt_mul_of_pos_right hComboFirstLe hpos
      have hMulLe33 := hlt 3 8 (by norm_num) hc
      rw [e, Valuation.map_sub_eq_of_lt_left _ hDivBound7, map_pow, h2] at hMulLe33
      exact lt_irrefl _ hMulLe33
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  · exfalso
    have n1 : w (a 1) ≠ maxCoordValuation w a := fun h => h0 (c1 h)
    have hA2Ne : w (a 2) ≠ maxCoordValuation w a := fun h => h0 (c2 h)
    have h3 : w (a 3) = maxCoordValuation w a := by
      fin_cases k
      · exact absurd hk' h0
      · exact absurd hk' n1
      · exact absurd hk' hA2Ne
      · exact hk'
    have hA0Lt : w (a 0 ^ 8) < w (a 3 ^ 8) := by
      rw [map_pow w (a 3), h3]; exact hlt 0 8 (by norm_num) h0
    have hl : w (a 0 ^ 8 + a 3 ^ 8) = maxCoordValuation w a ^ 8 := by
      rw [Valuation.map_add_eq_of_lt_right _ hA0Lt, map_pow, h3]
    have hr : w (a 1 ^ 8 + a 2 ^ 8) < maxCoordValuation w a ^ 8 :=
      Valuation.map_add_lt _ (hlt 1 8 (by norm_num) n1) (hlt 2 8 (by norm_num) hA2Ne)
    rw [← heq, hl] at hr
    exact lt_irrefl _ hr

theorem gamma_min_bound (u p r q N E X : Γ) (hq : min p r ≤ q) (hN : u * q ^ 2 ≤ N)
    (hP : u * p ^ 2 ≤ E) (hR : u * r ^ 2 ≤ E) (h : N * E ≤ X) :
    u ^ 2 * p ^ 2 * r * q ≤ X ∧ u ^ 2 * p * r ^ 2 * q ≤ X := by
  rcases le_total p r with hpr | hpr
  · rw [min_eq_left hpr] at hq
    have hX : u * q ^ 2 * (u * r ^ 2) ≤ X := le_trans (mul_le_mul' hN hR) h
    constructor
    · refine le_trans ?_ hX
      calc u ^ 2 * p ^ 2 * r * q = u * u * (p * p * r * q) := by simp only [pow_two]; ac_rfl
        _ ≤ u * u * (q * r * r * q) := by gcongr
        _ = u * q ^ 2 * (u * r ^ 2) := by simp only [pow_two]; ac_rfl
    · refine le_trans ?_ hX
      calc u ^ 2 * p * r ^ 2 * q = u * u * (p * r * r * q) := by simp only [pow_two]; ac_rfl
        _ ≤ u * u * (q * r * r * q) := by gcongr
        _ = u * q ^ 2 * (u * r ^ 2) := by simp only [pow_two]; ac_rfl
  · rw [min_eq_right hpr] at hq
    have hX : u * q ^ 2 * (u * p ^ 2) ≤ X := le_trans (mul_le_mul' hN hP) h
    constructor
    · refine le_trans ?_ hX
      calc u ^ 2 * p ^ 2 * r * q = u * u * (p * p * r * q) := by simp only [pow_two]; ac_rfl
        _ ≤ u * u * (p * p * q * q) := by gcongr
        _ = u * q ^ 2 * (u * p ^ 2) := by simp only [pow_two]; ac_rfl
    · refine le_trans ?_ hX
      calc u ^ 2 * p * r ^ 2 * q = u * u * (p * r * r * q) := by simp only [pow_two]; ac_rfl
        _ ≤ u * u * (p * p * q * q) := by gcongr
        _ = u * q ^ 2 * (u * p ^ 2) := by simp only [pow_two]; ac_rfl

theorem normalized_bracket_pair_max_selected_column_two {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1)
    (s : Bool) :
    normalizedBracketPairMax D w (selectedColumn a (algebraMap K F z) (2, s)) =
      max (w (derivativeBracket D a 0 3)) (w (derivativeBracket D a 1 2)) / maxCoordValuation w a ^ 2 := by
  have hu : w (algebraMap K F z) = 1 :=
    val_zeta_eq_of w (by rw [← map_pow, hz, map_neg, map_one])
  have h21 : w (derivativeBracket D a 2 1) = w (derivativeBracket D a 1 2) := by
    rw [show derivativeBracket D a 2 1 = -derivativeBracket D a 1 2 by simp only [derivativeBracket]; ring, Valuation.map_neg]
  unfold normalizedBracketPairMax
  rw [(ext_prod_val_lt D w a z hz (2, s)).1]
  cases s
  · have e1 : derivativeBracket D (selectedColumn a (algebraMap K F z) (2, false)) 0 1 =
        algebraMap K F z * derivativeBracket D a 0 3 := by
      simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, derivativeBracket, Derivation.leibniz]; ring
    have e2 : derivativeBracket D (selectedColumn a (algebraMap K F z) (2, false)) 2 3 =
        algebraMap K F z * derivativeBracket D a 2 1 := by
      simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, derivativeBracket, Derivation.leibniz]; ring
    rw [e1, e2, map_mul, map_mul, hu, one_mul, one_mul, h21]
  · have e1 : derivativeBracket D (selectedColumn a (algebraMap K F z) (2, true)) 0 1 =
        algebraMap K F z * derivativeBracket D a 2 1 := by
      simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, derivativeBracket, Derivation.leibniz]; ring
    have e2 : derivativeBracket D (selectedColumn a (algebraMap K F z) (2, true)) 2 3 =
        algebraMap K F z * derivativeBracket D a 0 3 := by
      simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, derivativeBracket, Derivation.leibniz]; ring
    rw [e1, e2, map_mul, map_mul, hu, one_mul, one_mul, h21, max_comm]

theorem choice_min_bound (choiceAxiom : Choice) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a)
    (ht : Top S a (algebraMap K F z) X)
    (hPairMax : ∀ i j, i ≠ j → max (S.projectedUnitValuation (a i)) (S.projectedUnitValuation (a j)) = maxCoordValuation S.projectedUnitValuation a)
    (h1 : S.projectedUnitValuation (a 0 ^ 4 - a 1 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4 ∧ S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4 ∧
      S.projectedUnitValuation (a 1 ^ 4 - a 2 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4)
    (e : F) (he : S.projectedUnitValuation e * maxCoordValuation S.projectedUnitValuation a ^ 8 = normalizedBracketSup D S.projectedUnitValuation a ∧ ∀ i j, i ≠ j → S.projectedUnitValuation (a i) = maxCoordValuation S.projectedUnitValuation a →
      S.projectedUnitValuation (a j) = maxCoordValuation S.projectedUnitValuation a → S.projectedUnitValuation (a i ^ 8 + a j ^ 8) = maxCoordValuation S.projectedUnitValuation a ^ 8 ∧
        S.projectedUnitValuation (derivativeBracket D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < normalizedBracketSup D S.projectedUnitValuation a)
    (d : S.Dir) (s : Bool)
    (hr : IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (2, s)))
    (hon : S.w d (a 0 ^ 4 - a 1 ^ 4) < maxCoordValuation (S.w d) a ^ 4 ∧
      S.w d (a 0 ^ 4 - a 2 ^ 4) < maxCoordValuation (S.w d) a ^ 4 ∧ S.w d (a 1 ^ 4 - a 2 ^ 4) < maxCoordValuation (S.w d) a ^ 4)
    (hq : min (S.w d (a 0 ^ 4 - a 1 ^ 4)) (S.w d (a 0 ^ 4 - a 2 ^ 4)) ≤
      S.w d (a 1 ^ 4 - a 2 ^ 4)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hN : maxCoordValuation S.projectedUnitValuation a ≠ 0 := by
    intro h0
    have h' : S.projectedUnitValuation (a 0) ≤ 0 := by
      rw [← h0]; exact Finset.le_sup (f := fun k => S.projectedUnitValuation (a k)) (Finset.mem_univ 0)
    exact hs.ne 0 ((Valuation.zero_iff _).mp (le_antisymm h' zero_le))
  have htop := val_eq_max_coord_valuation_of_three_quartic_sub_lt2 (S.w d) a hs.eq hon
  obtain ⟨⟨i, j, hij, hi, hj⟩, ⟨k, l, hPermCoord, hk, hl⟩, ⟨m, n, hmn, hm, hn⟩⟩ :=
    val_a_mul_b_le S.projectedUnitValuation a hPairMax
  have hijNe : i ≠ j := by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hklNe : k ≠ l := by rcases hPermCoord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hmnNe : m ≠ n := by rcases hmn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hL : ∀ x y, x ≠ y → S.projectedUnitValuation (a x) = maxCoordValuation S.projectedUnitValuation a → S.projectedUnitValuation (a y) = maxCoordValuation S.projectedUnitValuation a →
      S.w d (derivativeBracket D a x y) / maxCoordValuation (S.w d) a ^ 2 = S.w d e * S.w d (a x ^ 8 + a y ^ 8) := by
    intro x y hxy hx hy
    rw [← map_mul, ext_pow_val_le S a e he x y hxy hx hy d, map_div₀, map_mul, htop x,
      htop y, sq]
  have hBoundPair : S.w d e * S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 ≤
      normalizedBracketPairMax D (S.w d) (selectedColumn a (algebraMap K F z) (2, s)) := by
    rw [normalized_bracket_pair_max_selected_column_two D (S.w d) a z hz s,
      ← ext_sum_val_ne S a hs.eq hN h1.2.2 m n hmn d, ← hL m n hmnNe hm hn,
      div_eq_mul_inv, div_eq_mul_inv]
    refine mul_le_mul' ?_ le_rfl
    rcases hmn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact le_max_right _ _
    · exact le_max_left _ _
  have hPairMax2 : ∀ x y, x ≠ y → S.projectedUnitValuation (a x) = maxCoordValuation S.projectedUnitValuation a → S.projectedUnitValuation (a y) = maxCoordValuation S.projectedUnitValuation a →
      S.w d e * S.w d (a x ^ 8 + a y ^ 8) ≤ normalizedBracketSup D (S.w d) (selectedColumn a (algebraMap K F z) (2, s)) := by
    intro x y hxy hx hy
    rw [(ext_prod_val_lt D (S.w d) a z hz (2, s)).2, ← hL x y hxy hx hy]
    unfold normalizedBracketSup
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul' (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (derivativeBracket D a q.1 q.2))
      (Finset.mem_univ (x, y))) le_rfl
  have hP : S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 ≤
      normalizedBracketSup D (S.w d) (selectedColumn a (algebraMap K F z) (2, s)) := by
    rw [← dir_val_octic_add_eq_sq_first_pair S a hs.eq hN h1.1 i j hij d]; exact hPairMax2 i j hijNe hi hj
  have hR : S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 ≤
      normalizedBracketSup D (S.w d) (selectedColumn a (algebraMap K F z) (2, s)) := by
    rw [← dir_val_octic_add_eq_sq_cross_pair S a hs.eq hN h1.2.1 k l hPermCoord d]; exact hPairMax2 k l hklNe hk hl
  have hDataZ := (choice_pow_val_bound choiceAxiom D S a z X hz hs ht d (2, s) hr).1
  have hNonzero : normalizedBracketPairMax D (S.w d) (selectedColumn a (algebraMap K F z) (2, s)) *
      normalizedBracketSup D (S.w d) (selectedColumn a (algebraMap K F z) (2, s)) ≤ X := by
    refine (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp (le_trans ?_ hDataZ)
    unfold primaryBoundSquared
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  obtain ⟨g1, g2⟩ := gamma_min_bound _ _ _ _ _ _ X hq hBoundPair hP hR hNonzero
  simp only [map_mul, map_pow]
  exact ⟨g1, g2⟩

theorem val_a_min_le {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (e : F) (X : Γ)
    (hq : ¬ min (w (a 0 ^ 4 - a 1 ^ 4)) (w (a 0 ^ 4 - a 2 ^ 4)) ≤ w (a 1 ^ 4 - a 2 ^ 4))
    (hG : w (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X) :
    w (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      w (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hlt := lt_min_iff.mp (not_le.mp hq)
  have hsum : a 0 ^ 4 - a 2 ^ 4 = (a 0 ^ 4 - a 1 ^ 4) + (a 1 ^ 4 - a 2 ^ 4) := by ring
  have hpr : w (a 0 ^ 4 - a 2 ^ 4) = w (a 0 ^ 4 - a 1 ^ 4) := by
    rw [hsum, Valuation.map_add_eq_of_lt_left _ hlt.1]
  refine ⟨hG, le_of_eq_of_le ?_ hG⟩
  simp only [map_mul, map_pow, hpr]
  simp only [pow_two]
  ac_rfl

theorem choice_root_min_lt (choiceAxiom : Choice) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a)
    (ht : Top S a (algebraMap K F z) X)
    (hPairMax : ∀ i j, i ≠ j → max (S.projectedUnitValuation (a i)) (S.projectedUnitValuation (a j)) = maxCoordValuation S.projectedUnitValuation a)
    (h1 : S.projectedUnitValuation (a 0 ^ 4 - a 1 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4 ∧ S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4 ∧
      S.projectedUnitValuation (a 1 ^ 4 - a 2 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4)
    (e : F) (he : S.projectedUnitValuation e * maxCoordValuation S.projectedUnitValuation a ^ 8 = normalizedBracketSup D S.projectedUnitValuation a ∧ ∀ i j, i ≠ j → S.projectedUnitValuation (a i) = maxCoordValuation S.projectedUnitValuation a →
      S.projectedUnitValuation (a j) = maxCoordValuation S.projectedUnitValuation a → S.projectedUnitValuation (a i ^ 8 + a j ^ 8) = maxCoordValuation S.projectedUnitValuation a ^ 8 ∧
        S.projectedUnitValuation (derivativeBracket D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < normalizedBracketSup D S.projectedUnitValuation a)
    (d : S.Dir) (s : Bool)
    (hr : IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (2, s)))
    (hon : S.w d (a 0 ^ 4 - a 1 ^ 4) < maxCoordValuation (S.w d) a ^ 4 ∧
      S.w d (a 0 ^ 4 - a 2 ^ 4) < maxCoordValuation (S.w d) a ^ 4 ∧ S.w d (a 1 ^ 4 - a 2 ^ 4) < maxCoordValuation (S.w d) a ^ 4)
    (hH : ¬ min (S.w d (a 0 ^ 4 - a 1 ^ 4)) (S.w d (a 0 ^ 4 - a 2 ^ 4)) ≤
      S.w d (a 1 ^ 4 - a 2 ^ 4) →
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  by_cases hq : min (S.w d (a 0 ^ 4 - a 1 ^ 4)) (S.w d (a 0 ^ 4 - a 2 ^ 4)) ≤
      S.w d (a 1 ^ 4 - a 2 ^ 4)
  · exact choice_min_bound choiceAxiom D S a z X hz hs ht hPairMax h1 e he d s hr hon hq
  · exact val_a_min_le (S.w d) a e X hq (hH hq)

theorem choice_root_min_le (choiceAxiom : Choice) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a)
    (ht : Top S a (algebraMap K F z) X) (d : S.Dir) (s : Bool)
    (hr : IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (2, s)))
    (hc : ¬ firstPairMaxRatio (S.w d) (selectedColumn a (algebraMap K F z) (2, s)) < 1) :
    S.w d (weightedSymbol D (S.δ d) (selectedColumn a (algebraMap K F z) (2, s))) ≤ X := by
  have hDataZ := (choice_pow_val_bound choiceAxiom D S a z X hz hs ht d (2, s) hr).1
  have hR := hr
  unfold IsAdmissibleBlock at hR
  rw [if_neg hc] at hR
  have hnb : normalizedOcticDifference (S.w d) (selectedColumn a (algebraMap K F z) (2, s)) <
      firstPairMaxRatio (S.w d) (selectedColumn a (algebraMap K F z) (2, s)) ^ 8 :=
    lt_of_lt_of_le hR.2.1 (one_le_pow_of_one_le' (not_lt.mp hc) 8)
  refine (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp (le_trans ?_ hDataZ)
  unfold primaryBoundSquared
  rw [if_pos hnb]
  exact le_max_right _ _

theorem ext_min_root_le {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) : IsApproximateDerivation2 2 S.projectedUnitValuation (S.δ d) := by
  obtain ⟨φ, hφ⟩ := S.compat d
  have A := S.generatorPencil2
  have c2 : ((2 : ℕ) : F) = 2 := by norm_num
  have hδ : ∀ g, S.δ d g = S.δ0 g + φ * D g + (S.δ d g - S.δ0 g - φ * D g) := fun g => by ring
  have hr : ∀ g, S.projectedUnitValuation (S.δ d g - S.δ0 g - φ * D g) ≤ S.projectedUnitValuation 2 * S.projectedUnitValuation g := hφ
  refine ⟨fun g h => ?_, fun g h => ?_, ?_⟩
  · rw [c2]
    have A1 := A.add g h
    rw [c2] at A1
    have e : S.δ d (g + h) - S.δ d g - S.δ d h = (S.δ0 (g + h) - S.δ0 g - S.δ0 h) +
        ((S.δ d (g + h) - S.δ0 (g + h) - φ * D (g + h)) -
          (S.δ d g - S.δ0 g - φ * D g) - (S.δ d h - S.δ0 h - φ * D h)) := by
      rw [map_add]; ring
    rw [e]
    refine Valuation.map_add_le _ A1
      (Valuation.map_sub_le _ (Valuation.map_sub_le _ ?_ ?_) ?_)
    · exact le_trans (hr (g + h)) (mul_le_mul' le_rfl (Valuation.map_add _ _ _))
    · exact le_trans (hr g) (mul_le_mul' le_rfl (le_max_left _ _))
    · exact le_trans (hr h) (mul_le_mul' le_rfl (le_max_right _ _))
  · rw [c2]
    have A1 := A.mul g h
    rw [c2] at A1
    have e : S.δ d (g * h) - g * S.δ d h - h * S.δ d g =
        (S.δ0 (g * h) - g * S.δ0 h - h * S.δ0 g) +
        ((S.δ d (g * h) - S.δ0 (g * h) - φ * D (g * h)) -
          g * (S.δ d h - S.δ0 h - φ * D h) - h * (S.δ d g - S.δ0 g - φ * D g)) := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
    rw [e]
    refine Valuation.map_add_le _ A1
      (Valuation.map_sub_le _ (Valuation.map_sub_le _ ?_ ?_) ?_)
    · exact le_trans (hr (g * h)) (le_of_eq (by rw [map_mul]))
    · rw [map_mul]
      calc S.projectedUnitValuation g * S.projectedUnitValuation (S.δ d h - S.δ0 h - φ * D h) ≤ S.projectedUnitValuation g * (S.projectedUnitValuation 2 * S.projectedUnitValuation h) :=
            mul_le_mul' le_rfl (hr h)
        _ = S.projectedUnitValuation 2 * (S.projectedUnitValuation g * S.projectedUnitValuation h) := by rw [mul_left_comm]
    · rw [map_mul]
      calc S.projectedUnitValuation h * S.projectedUnitValuation (S.δ d g - S.δ0 g - φ * D g) ≤ S.projectedUnitValuation h * (S.projectedUnitValuation 2 * S.projectedUnitValuation g) :=
            mul_le_mul' le_rfl (hr g)
        _ = S.projectedUnitValuation 2 * (S.projectedUnitValuation g * S.projectedUnitValuation h) := by rw [mul_left_comm, mul_comm (S.projectedUnitValuation h)]
  · rw [c2]
    have A1 := A.prime
    rw [c2] at A1
    have hD : D (2 : F) = 0 := by
      rw [show (2 : F) = algebraMap K F 2 from (map_ofNat (algebraMap K F) 2).symm]
      exact D.map_algebraMap 2
    have e : S.δ d 2 - 2 = (S.δ0 2 - 2) + (S.δ d 2 - S.δ0 2 - φ * D 2) := by
      rw [hD]; ring
    rw [e]
    exact Valuation.map_add_le _ A1 (hr 2)


theorem ext_min_root_lt {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (φ g h : F) :
    symbol D (fun x => δ x + φ * D x) g h = symbol D δ g h := by
  unfold symbol
  congr 1
  ring

theorem val_t_lt_one {F : Type} [Field F] (w : Valuation F Γ) (t : F)
    (h2 : w 2 < 1) (ht : w t ≤ 1) (hs : w (t ^ 2 - 1) < 1) : w (t - 1) < 1 := by
  have h1 : w (t - 1) ≤ 1 := Valuation.map_sub_le _ ht (le_of_eq (map_one w))
  have e : (t - 1) ^ 2 = (t ^ 2 - 1) - 2 * (t - 1) := by ring
  have hb : w ((t - 1) ^ 2) < 1 := by
    rw [e]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hs ?_)
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' h1) h2
  by_contra hc
  rw [map_pow] at hb
  exact absurd hb (not_lt.mpr (one_le_pow_of_one_le' (not_lt.mp hc) 2))

theorem val_zeta_sub_one {F : Type} [Field F] (w : Valuation F Γ) (ζ x : F)
    (h2 : w 2 < 1) (hζ : ζ ^ 8 = -1) (hx : w (x ^ 4 - 1) < 1) : w (ζ * x - 1) < 1 := by
  have h4 : w (x ^ 4) = 1 := by
    have e : x ^ 4 = 1 + (x ^ 4 - 1) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [map_one]; exact hx), map_one]
  have hx1 : w x = 1 := by
    rw [map_pow] at h4
    rcases lt_trichotomy (w x) 1 with h | h | h
    · exact absurd h4 (ne_of_lt (pow_lt_one₀ zero_le h (by norm_num)))
    · exact h
    · exact absurd h4 (ne_of_gt (one_lt_pow₀ h (by norm_num)))
  have hValMul8 : w ζ = 1 := by
    have hMulLe33 : w ζ ^ 8 = 1 := by rw [← map_pow, hζ, Valuation.map_neg, map_one]
    rcases lt_trichotomy (w ζ) 1 with h | h | h
    · exact absurd hMulLe33 (ne_of_lt (pow_lt_one₀ zero_le h (by norm_num)))
    · exact h
    · exact absurd hMulLe33 (ne_of_gt (one_lt_pow₀ h (by norm_num)))
  have hx2 : w (x ^ 2 - 1) < 1 :=
    val_t_lt_one w (x ^ 2) h2 (by rw [map_pow, hx1, one_pow])
      (by rw [← pow_mul]; exact hx)
  have hxx : w (x - 1) < 1 := val_t_lt_one w x h2 (le_of_eq hx1) hx2
  have hZetaEighth : w (ζ ^ 8 - 1) < 1 := by
    rw [hζ, show (-1 : F) - 1 = -2 by ring, Valuation.map_neg]; exact h2
  have hZetaFourth : w (ζ ^ 4 - 1) < 1 :=
    val_t_lt_one w (ζ ^ 4) h2 (by rw [map_pow, hValMul8, one_pow])
      (by rw [← pow_mul]; exact hZetaEighth)
  have hz2 : w (ζ ^ 2 - 1) < 1 :=
    val_t_lt_one w (ζ ^ 2) h2 (by rw [map_pow, hValMul8, one_pow])
      (by rw [← pow_mul]; exact hZetaFourth)
  have hZetaNear : w (ζ - 1) < 1 := val_t_lt_one w ζ h2 (le_of_eq hValMul8) hz2
  have e : ζ * x - 1 = ζ * (x - 1) + (ζ - 1) := by ring
  rw [e]
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ hZetaNear)
  rw [map_mul, hValMul8, one_mul]
  exact hxx

theorem symbol_mul_log_derivative_eq {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (B h L g : F) (h2 : (2 : F) ≠ 0) (hh : h ≠ 0) (hg0 : g ≠ 0)
    (hDerivPow6 : D g = 8 * B ^ 7 * D B) (hL : D h = L * h) :
    g * L * symbol D δ g h / 2 = L * (L * (B ^ 4 - 1) +
      L * (δ g / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) + 4 * B ^ 8 * symbol D δ B h) := by
  unfold symbol
  rw [hDerivPow6, hL]
  field_simp
  ring

theorem weighted_symbol_selected_column_two_eq {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1)
    (hDerivZeta : D ζ = 0) (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hNonzero : ∀ i, a i ≠ 0)
    (hbe : a 0 ^ 8 + a 3 ^ 8 ≠ 0) (htwo : (2 : F) ≠ 0) :
    weightedSymbol D δ (selectedColumn a ζ (2, false)) = (a 1 / a 3) ^ 4 * ((derivativeBracket D a 1 3 / (a 1 * a 3)) *
      ((derivativeBracket D a 1 3 / (a 1 * a 3)) * ((ζ * a 2 / a 1) ^ 4 - 1) +
        (derivativeBracket D a 1 3 / (a 1 * a 3)) * (δ ((ζ * a 2 / a 1) ^ 8 - 1) / 2 -
          4 * (ζ * a 2 / a 1) ^ 7 * δ (ζ * a 2 / a 1) - ((ζ * a 2 / a 1) ^ 4 - 1)) +
        4 * (ζ * a 2 / a 1) ^ 8 * symbol D δ (ζ * a 2 / a 1) (a 3 / a 1))) := by
  have hZetaNeZero5 : ζ ≠ 0 := by
    intro h0; rw [h0] at hζ; norm_num at hζ
  have h0 := hNonzero 0
  have h1 := hNonzero 1
  have h2 := hNonzero 2
  have h3 := hNonzero 3
  have hc : selectedColumn a ζ (2, false) = ![a 0, ζ * a 3, a 2, ζ * a 1] := by
    funext i; fin_cases i <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates]
  have hg : (a 0 ^ 8 - (ζ * a 3) ^ 8) / (ζ * a 1) ^ 8 = (ζ * a 2 / a 1) ^ 8 - 1 := by
    field_simp
    rw [hζ]
    linear_combination heq
  have hh : ζ * a 3 / (ζ * a 1) = a 3 / a 1 := by field_simp
  have hg0 : (ζ * a 2 / a 1) ^ 8 - 1 ≠ 0 := by
    rw [← hg]
    refine div_ne_zero ?_ (pow_ne_zero _ (mul_ne_zero hZetaNeZero5 h1))
    rw [mul_pow, hζ]
    intro hc0; apply hbe; linear_combination hc0
  have hB : ζ * a 2 / a 1 ≠ 0 := div_ne_zero (mul_ne_zero hZetaNeZero5 h2) h1
  have hDerivPow6 : D ((ζ * a 2 / a 1) ^ 8 - 1) =
      8 * (ζ * a 2 / a 1) ^ 7 * D (ζ * a 2 / a 1) := by
    rw [map_sub, Derivation.leibniz_pow, Derivation.map_one_eq_zero]
    simp only [nsmul_eq_mul, smul_eq_mul, sub_zero]
    push_cast
    ring
  have hL : D (a 3 / a 1) = (derivativeBracket D a 1 3 / (a 1 * a 3)) * (a 3 / a 1) := by
    rw [Derivation.leibniz_div]
    simp only [derivativeBracket, smul_eq_mul]
    field_simp
  have hs := symbol_mul_log_derivative_eq D δ (ζ * a 2 / a 1) (a 3 / a 1)
    (derivativeBracket D a 1 3 / (a 1 * a 3)) _ htwo (div_ne_zero h3 h1) hg0 hDerivPow6 hL
  rw [← hs, hc]
  simp only [weightedSymbol, octicDifference, lam, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_three, Matrix.tail_cons]
  rw [hg, hh]
  have hComboBound : derivativeBracket D ![a 0, ζ * a 3, a 2, ζ * a 1] 3 1 = ζ ^ 2 * derivativeBracket D a 1 3 := by
    simp [derivativeBracket, Derivation.leibniz, hDerivZeta]
    ring
  rw [hComboBound]
  generalize symbol D δ ((ζ * a 2 / a 1) ^ 8 - 1) (a 3 / a 1) = S
  field_simp
  rw [hζ]
  linear_combination (derivativeBracket D a 1 3 * S) * heq

theorem height_zeta_bound (translationBound2 : DyadicOcticApproximationBounds) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : IsApproximateDerivation2 2 w δ) (ζ : F) (hζ : ζ ^ 8 = -1) : w (4 * δ ζ - ζ ^ 5) ≤ w 2 := by
  have htwo : (2 : F) ≠ 0 := by
    have e : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
    rw [e]
    exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
  have hValMul8 : w ζ = 1 := by
    have hMulLe33 : w ζ ^ 8 = 1 := by rw [← map_pow, hζ, Valuation.map_neg, map_one]
    rcases lt_trichotomy (w ζ) 1 with h | h | h
    · exact absurd hMulLe33 (ne_of_lt (pow_lt_one₀ zero_le h (by norm_num)))
    · exact h
    · exact absurd hMulLe33 (ne_of_gt (one_lt_pow₀ h (by norm_num)))
  have hN : maxCoordValuation w ![1, 0, 0, ζ] = 1 := by
    unfold maxCoordValuation
    refine le_antisymm (Finset.sup_le fun i _ => ?_) ?_
    · fin_cases i <;> simp [hValMul8]
    · have := Finset.le_sup (f := fun i => w (![1, 0, 0, ζ] i)) (Finset.mem_univ 0)
      simpa using this
  obtain ⟨hA, -⟩ := translationBound2 K F w δ h2 hap
  have hT := hA ![1, 0, 0, ζ] (by simp [hζ])
  simp only [hN, one_pow, mul_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons] at hT
  have hDeltaOneLe : w (δ 1) ≤ w 2 := by
    have m := hap.mul 1 1
    simp only [mul_one, one_mul, map_one] at m
    rw [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at m
    push_cast at m
    exact m
  have hFourthPowLe2 : w 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mul_le_one' (le_of_lt h2) (le_of_lt h2)
  set T := 4 * (1 * δ 1 + ζ ^ 7 * δ ζ - 0 ^ 7 * δ 0 - 0 ^ 7 * δ 0) +
    (1 + ζ ^ 4 - 0 ^ 4 - 0 ^ 4) ^ 2 / 2 with hTDef
  have e : 4 * δ ζ - ζ ^ 5 = -ζ * T + 4 * ζ * δ 1 := by
    rw [hTDef]
    field_simp
    linear_combination (8 * δ ζ + ζ) * hζ
  rw [e]
  refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
  · rw [map_mul, Valuation.map_neg, hValMul8, one_mul]
    exact hT
  · rw [map_mul, map_mul, hValMul8, mul_one]
    calc w 4 * w (δ 1) ≤ 1 * w 2 := mul_le_mul' hFourthPowLe2 hDeltaOneLe
      _ = w 2 := one_mul _

theorem val_sub_lt_of_val_sq_sub_sq_lt {F : Type} [Field F] (w : Valuation F Γ) (u v : F)
    (h2 : w 2 < 1) (h : w (u ^ 2 - v ^ 2) < w v ^ 2) : w (u - v) < w v := by
  by_contra hc
  have hc' : w v ≤ w (u - v) := not_lt.mp hc
  have hValEqMax3 : w v ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at h
    exact not_lt_zero h
  have hpos : 0 < w (u - v) := lt_of_lt_of_le (zero_lt_iff.mpr hValEqMax3) hc'
  have e : (u - v) ^ 2 = (u ^ 2 - v ^ 2) - 2 * v * (u - v) := by ring
  have h1 : w (u ^ 2 - v ^ 2) < w (u - v) ^ 2 := lt_of_lt_of_le h (pow_le_pow_left' hc' 2)
  have h3 : w (2 * v * (u - v)) < w (u - v) ^ 2 := by
    rw [map_mul, map_mul, pow_two]
    have h4 : w 2 * w (u - v) < w (u - v) := mul_lt_of_lt_one_left hpos h2
    calc w 2 * w v * w (u - v) ≤ w 2 * w (u - v) * w (u - v) :=
          mul_le_mul' (mul_le_mul' le_rfl hc') le_rfl
      _ < w (u - v) * w (u - v) := mul_lt_mul_of_pos_right h4 hpos
  have h5 := Valuation.map_sub w (u ^ 2 - v ^ 2) (2 * v * (u - v))
  rw [← e, map_pow] at h5
  exact lt_irrefl _ (lt_of_le_of_lt h5 (max_lt h1 h3))

theorem deleted_row_minor_zero_eq {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a b : Fin 4 → F) :
    deletedRowDerivativeMinor D a b 0 = b 1 * derivativeBracket D a 2 3 - b 2 * derivativeBracket D a 1 3 + b 3 * derivativeBracket D a 1 2 := by
  unfold deletedRowDerivativeMinor derivativeBracket
  rw [Matrix.det_fin_three]
  simp [Fin.succAbove]
  ring

theorem symbol_add_deleted_row_minor_div_eq {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (h1 : a 1 ≠ 0) (h2 : a 2 ≠ 0)
    (h3 : a 3 ≠ 0) :
    symbol D δ (a 2 / a 1) (a 3 / a 1) + deletedRowDerivativeMinor D a (δ ∘ a) 0 / (a 1 * a 2 * a 3) =
      ((δ (a 3) - a 3 / a 1 * δ (a 1) - a 1 * δ (a 3 / a 1)) * derivativeBracket D a 1 2 -
        (δ (a 2) - a 2 / a 1 * δ (a 1) - a 1 * δ (a 2 / a 1)) * derivativeBracket D a 1 3) /
        (a 1 * a 2 * a 3) := by
  rw [deleted_row_minor_zero_eq]
  unfold symbol
  simp only [Function.comp, derivativeBracket]
  rw [Derivation.leibniz_div, Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp
  ring

theorem ext_unit_mul_val {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (a : Fin 4 → F) (N T : Γ)
    (hN : ∀ i, S.projectedUnitValuation (a i) = N) (hMaxNeZero3 : N ≠ 0) (hFactorNeZero11 : T ≠ 0)
    (hComboBound : ∀ i j, S.projectedUnitValuation (derivativeBracket D a i j) ≤ T * N ^ 2) :
    S.projectedUnitValuation (4 * symbol D (S.δ d) (a 2 / a 1) (a 3 / a 1) +
      scaledDeletedRowMinor D S.δ0 a 0 / (a 1 * a 2 * a 3)) < T := by
  have c2 : ((2 : ℕ) : F) = 2 := by norm_num
  have ha : ∀ i, a i ≠ 0 := fun i h0 => hMaxNeZero3 (by rw [← hN i, h0, map_zero])
  have h1 := ha 1
  have h2 := ha 2
  have h3 := ha 3
  obtain ⟨φ, hφ⟩ := S.compat d
  have A := ext_min_root_le S d
  have key : 4 * symbol D (S.δ d) (a 2 / a 1) (a 3 / a 1) + scaledDeletedRowMinor D S.δ0 a 0 / (a 1 * a 2 * a 3) =
      4 * (((S.δ d (a 3) - a 3 / a 1 * S.δ d (a 1) - a 1 * S.δ d (a 3 / a 1)) * derivativeBracket D a 1 2 -
        (S.δ d (a 2) - a 2 / a 1 * S.δ d (a 1) - a 1 * S.δ d (a 2 / a 1)) * derivativeBracket D a 1 3) -
        ((S.δ d (a 1) - S.δ0 (a 1) - φ * D (a 1)) * derivativeBracket D a 2 3 -
          (S.δ d (a 2) - S.δ0 (a 2) - φ * D (a 2)) * derivativeBracket D a 1 3 +
          (S.δ d (a 3) - S.δ0 (a 3) - φ * D (a 3)) * derivativeBracket D a 1 2)) / (a 1 * a 2 * a 3) := by
    have hs := symbol_add_deleted_row_minor_div_eq D (S.δ d) a h1 h2 h3
    rw [deleted_row_minor_zero_eq] at hs
    have e1 := eq_sub_of_add_eq hs
    unfold scaledDeletedRowMinor
    rw [deleted_row_minor_zero_eq, e1]
    simp only [Function.comp, derivativeBracket]
    field_simp
    ring
  have hTwoValNeZero2 : S.projectedUnitValuation 2 < 1 := by
    have := S.small
    rwa [c2] at this
  have hq : ∀ i, S.projectedUnitValuation (a i / a 1) = 1 := fun i => by rw [map_div₀, hN, hN, div_self hMaxNeZero3]
  have hex : ∀ i, S.projectedUnitValuation (S.δ d (a i) - a i / a 1 * S.δ d (a 1) - a 1 * S.δ d (a i / a 1)) ≤
      S.projectedUnitValuation 2 * N := fun i => by
    have m := A.mul (a i / a 1) (a 1)
    rw [div_mul_cancel₀ _ h1, c2, hq i, hN 1, one_mul] at m
    exact m
  have hE : ∀ k, S.projectedUnitValuation (S.δ d (a k) - S.δ0 (a k) - φ * D (a k)) ≤ S.projectedUnitValuation 2 * N := fun k => by
    have m := hφ (a k)
    rwa [c2, hN k] at m
  have hp : ∀ (u : F) i j, S.projectedUnitValuation u ≤ S.projectedUnitValuation 2 * N →
      S.projectedUnitValuation (u * derivativeBracket D a i j) ≤ S.projectedUnitValuation 2 * N * (T * N ^ 2) := fun u i j hu => by
    rw [map_mul]
    exact mul_le_mul' hu (hComboBound i j)
  have hB := Valuation.map_sub_le _
    (Valuation.map_sub_le _ (hp _ 1 2 (hex 3)) (hp _ 1 3 (hex 2)))
    (Valuation.map_add_le _ (Valuation.map_sub_le _ (hp _ 2 3 (hE 1)) (hp _ 1 3 (hE 2)))
      (hp _ 1 2 (hE 3)))
  have h4 : S.projectedUnitValuation 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mul_le_one' hTwoValNeZero2.le hTwoValNeZero2.le
  have hPowRewrite : N * N * N ≠ 0 := mul_ne_zero (mul_ne_zero hMaxNeZero3 hMaxNeZero3) hMaxNeZero3
  rw [key, map_div₀, map_mul, map_mul, map_mul, hN 1, hN 2, hN 3]
  calc _ ≤ 1 * (S.projectedUnitValuation 2 * N * (T * N ^ 2)) / (N * N * N) := by
        rw [div_eq_mul_inv _ (N * N * N), div_eq_mul_inv _ (N * N * N)]
        exact mul_le_mul' (mul_le_mul' h4 hB) le_rfl
    _ = S.projectedUnitValuation 2 * T := by
        rw [one_mul, div_eq_mul_inv, show S.projectedUnitValuation 2 * N * (T * N ^ 2) = S.projectedUnitValuation 2 * T * (N * N * N) by
          simp only [pow_two]; ac_rfl, mul_inv_cancel_right₀ hPowRewrite]
    _ < T := mul_lt_of_lt_one_left (zero_lt_iff.mpr hFactorNeZero11) hTwoValNeZero2

theorem ext_unit_pow_val {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (a : Fin 4 → F) (e : F) (N T : Γ)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hN : ∀ i, S.projectedUnitValuation (a i) = N) (hMaxNeZero3 : N ≠ 0) (hT : S.projectedUnitValuation e * N ^ 8 = T) (hFactorNeZero11 : T ≠ 0)
    (hComboBound : ∀ i j, S.projectedUnitValuation (derivativeBracket D a i j) ≤ T * N ^ 2)
    (h13 : S.projectedUnitValuation (derivativeBracket D a 1 3 / (a 1 * a 3) - e * (a 1 ^ 8 + a 3 ^ 8)) < T)
    (h23 : S.projectedUnitValuation (derivativeBracket D a 2 3 / (a 2 * a 3) - e * (a 2 ^ 8 + a 3 ^ 8)) < T)
    (hm : S.projectedUnitValuation (scaledDeletedRowMinor D S.δ0 a 0) ≤ T * N ^ 3)
    (hCVarLe2 : S.projectedUnitValuation (scaledDeletedRowMinor D S.δ0 a 0 ^ 2 + a 1 * a 2 * derivativeBracket D a 1 3 * derivativeBracket D a 2 3) ≤
      S.projectedUnitValuation 2 * T ^ 2 * N ^ 6) :
    S.projectedUnitValuation ((derivativeBracket D a 1 3 / (a 1 * a 3) + 4 * symbol D (S.δ d) (a 2 / a 1) (a 3 / a 1)) ^ 2 -
      (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ^ 2) < T ^ 2 := by
  have h2 : S.projectedUnitValuation 2 < 1 := by
    have := S.small
    exact_mod_cast this
  have hpos : 0 < T := zero_lt_iff.mpr hFactorNeZero11
  have hMaxPowPos3 : 0 < N := zero_lt_iff.mpr hMaxNeZero3
  have hNonzero : ∀ i, a i ≠ 0 := fun i h0 => hMaxNeZero3 (by rw [← hN i, h0, map_zero])
  have hs := ext_unit_mul_val S d a N T hN hMaxNeZero3 hFactorNeZero11 hComboBound
  have hsub : ∀ x y : F, ∀ g : Γ, S.projectedUnitValuation x < g → S.projectedUnitValuation y < g → S.projectedUnitValuation (x - y) < g :=
    fun x y g hx hy => by
      rw [sub_eq_add_neg]; exact Valuation.map_add_lt _ hx (by rwa [Valuation.map_neg])
  have hml : ∀ x y : F, S.projectedUnitValuation x ≤ T → S.projectedUnitValuation y < T → S.projectedUnitValuation (x * y) < T ^ 2 := fun x y hx hy => by
    rw [map_mul, sq]
    calc S.projectedUnitValuation x * S.projectedUnitValuation y ≤ T * S.projectedUnitValuation y := mul_le_mul' hx le_rfl
      _ < T * T := mul_lt_mul_of_pos_left hy hpos
  have hMulLt2 : ∀ x y : F, S.projectedUnitValuation x < T → S.projectedUnitValuation y ≤ T → S.projectedUnitValuation (x * y) < T ^ 2 := fun x y hx hy => by
    rw [mul_comm]; exact hml y x hy hx
  have hp : ∀ i (k : ℕ), S.projectedUnitValuation (a i ^ k) = N ^ k := fun i k => by rw [map_pow, hN]
  have hU : ∀ i j, S.projectedUnitValuation (a i ^ 8 + a j ^ 8) ≤ N ^ 8 := fun i j =>
    Valuation.map_add_le _ (le_of_eq (hp i 8)) (le_of_eq (hp j 8))
  have heU : ∀ i j, S.projectedUnitValuation (e * (a i ^ 8 + a j ^ 8)) ≤ T := fun i j => by
    rw [map_mul, ← hT]; exact mul_le_mul' le_rfl (hU i j)
  have hL : S.projectedUnitValuation (derivativeBracket D a 1 3 / (a 1 * a 3)) ≤ T := by
    have e1 : derivativeBracket D a 1 3 / (a 1 * a 3) = e * (a 1 ^ 8 + a 3 ^ 8) +
        (derivativeBracket D a 1 3 / (a 1 * a 3) - e * (a 1 ^ 8 + a 3 ^ 8)) := by ring
    rw [e1]; exact Valuation.map_add_le _ (heU 1 3) (le_of_lt h13)
  have hL23Le : S.projectedUnitValuation (derivativeBracket D a 2 3 / (a 2 * a 3)) ≤ T := by
    have e1 : derivativeBracket D a 2 3 / (a 2 * a 3) = e * (a 2 ^ 8 + a 3 ^ 8) +
        (derivativeBracket D a 2 3 / (a 2 * a 3) - e * (a 2 ^ 8 + a 3 ^ 8)) := by ring
    rw [e1]; exact Valuation.map_add_le _ (heU 2 3) (le_of_lt h23)
  have hPowRewrite : S.projectedUnitValuation (a 1 * a 2 * a 3) = N ^ 3 := by
    rw [map_mul, map_mul, hN, hN, hN, pow_succ, pow_two]
  have hCoordDiffLt : S.projectedUnitValuation (scaledDeletedRowMinor D S.δ0 a 0 / (a 1 * a 2 * a 3)) ≤ T := by
    rw [map_div₀, hPowRewrite]
    exact (div_le_iff₀ (pow_pos hMaxPowPos3 3)).mpr hm
  have hn : S.projectedUnitValuation ((scaledDeletedRowMinor D S.δ0 a 0 / (a 1 * a 2 * a 3)) ^ 2 +
      derivativeBracket D a 1 3 / (a 1 * a 3) * (derivativeBracket D a 2 3 / (a 2 * a 3))) ≤ S.projectedUnitValuation 2 * T ^ 2 := by
    have e1 : (scaledDeletedRowMinor D S.δ0 a 0 / (a 1 * a 2 * a 3)) ^ 2 +
        derivativeBracket D a 1 3 / (a 1 * a 3) * (derivativeBracket D a 2 3 / (a 2 * a 3)) =
        (scaledDeletedRowMinor D S.δ0 a 0 ^ 2 + a 1 * a 2 * derivativeBracket D a 1 3 * derivativeBracket D a 2 3) / (a 1 * a 2 * a 3) ^ 2 := by
      have := hNonzero 1; have := hNonzero 2; have := hNonzero 3
      field_simp
    rw [e1, map_div₀, map_pow, hPowRewrite, ← pow_mul]
    exact (div_le_iff₀ (pow_pos hMaxPowPos3 _)).mpr hCVarLe2
  have h4 : ∀ i j, S.projectedUnitValuation (a i ^ 4 - a j ^ 4) ≤ N ^ 4 := fun i j =>
    Valuation.map_sub_le _ (le_of_eq (hp i 4)) (le_of_eq (hp j 4))
  have hFourthPowBound5 : ∀ i j, S.projectedUnitValuation (a i ^ 4 * a j ^ 4) ≤ N ^ 8 := fun i j => by
    rw [map_mul, hp, hp, ← pow_add]
  have hc1 : S.projectedUnitValuation (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) ≤ N ^ 8 :=
    Valuation.map_add_le _ (Valuation.map_sub_le _ (le_of_eq (hp 1 8)) (le_of_eq (hp 0 8)))
      (hFourthPowBound5 0 2)
  have hSelectEq2 : S.projectedUnitValuation (a 1 ^ 4 * a 2 ^ 4 - a 2 ^ 8) ≤ N ^ 8 :=
    Valuation.map_sub_le _ (hFourthPowBound5 1 2) (le_of_eq (hp 2 8))
  have hsq : ∀ i j, S.projectedUnitValuation ((a i ^ 4 - a j ^ 4) ^ 2) ≤ N ^ 8 := fun i j => by
    rw [map_pow, show (8 : ℕ) = 4 * 2 from rfl, pow_mul]
    exact pow_le_pow_left' (h4 i j) 2
  have h21 : S.projectedUnitValuation 2 ≤ 1 := le_of_lt h2
  have hc : S.projectedUnitValuation ((a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4) ^ 2 +
      (a 1 ^ 4 * a 2 ^ 4 - a 2 ^ 8) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 +
      2 * (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) * (a 1 ^ 4 * a 2 ^ 4 - a 2 ^ 8)) ≤ N ^ 16 := by
    have hN16 : N ^ 16 = N ^ 8 * N ^ 8 := by rw [← pow_add]
    refine Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_
    · rw [map_mul, hN16]; exact mul_le_mul' hc1 (hsq 1 2)
    · rw [map_mul, hN16]; exact mul_le_mul' hSelectEq2 (hsq 0 2)
    · rw [map_mul, map_mul, hN16]
      calc S.projectedUnitValuation 2 * S.projectedUnitValuation (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) *
            S.projectedUnitValuation (a 1 ^ 4 * a 2 ^ 4 - a 2 ^ 8) ≤ 1 * N ^ 8 * N ^ 8 :=
            mul_le_mul' (mul_le_mul' h21 hc1) hSelectEq2
        _ = N ^ 8 * N ^ 8 := by rw [one_mul]
  set L := derivativeBracket D a 1 3 / (a 1 * a 3) with hLDef
  set l23 := derivativeBracket D a 2 3 / (a 2 * a 3) with hl23Def
  set M0 := scaledDeletedRowMinor D S.δ0 a 0 / (a 1 * a 2 * a 3) with hMZeroDef3
  set scaledSymbol := 4 * symbol D (S.δ d) (a 2 / a 1) (a 3 / a 1) with hsy
  set c : F := (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4) ^ 2 +
      (a 1 ^ 4 * a 2 ^ 4 - a 2 ^ 8) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 +
      2 * (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) * (a 1 ^ 4 * a 2 ^ 4 - a 2 ^ 8) with hcDef16
  have key : (L + scaledSymbol) ^ 2 - (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ^ 2 =
      e ^ 2 * (2 * c) + e * (a 1 ^ 8 + a 3 ^ 8) * ((L - e * (a 1 ^ 8 + a 3 ^ 8)) -
        (l23 - e * (a 2 ^ 8 + a 3 ^ 8))) +
      (L - e * (a 1 ^ 8 + a 3 ^ 8)) * (L - l23) + (M0 ^ 2 + L * l23) + (-(2 * L * M0)) +
      (scaledSymbol + M0) * (2 * (L - M0) + (scaledSymbol + M0)) := by
    rw [hcDef16]
    linear_combination (e ^ 2 * (a 1 ^ 8 - a 2 ^ 8)) * heq
  rw [key]
  refine Valuation.map_add_lt _ (Valuation.map_add_lt _ (Valuation.map_add_lt _
    (Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ ?_) ?_) ?_) ?_) ?_
  · rw [map_mul, map_mul, map_pow]
    calc S.projectedUnitValuation e ^ 2 * (S.projectedUnitValuation 2 * S.projectedUnitValuation c) ≤ S.projectedUnitValuation e ^ 2 * (S.projectedUnitValuation 2 * N ^ 16) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl hc)
      _ = S.projectedUnitValuation 2 * (S.projectedUnitValuation e * N ^ 8) ^ 2 := by
          rw [mul_pow, ← pow_mul, show 8 * 2 = 16 from rfl, mul_left_comm]
      _ = S.projectedUnitValuation 2 * T ^ 2 := by rw [hT]
      _ < T ^ 2 := mul_lt_of_lt_one_left (pow_pos hpos 2) h2
  · exact hml _ _ (heU 1 3) (hsub _ _ _ h13 h23)
  · exact hMulLt2 _ _ h13 (Valuation.map_sub_le _ hL hL23Le)
  · exact lt_of_le_of_lt hn (mul_lt_of_lt_one_left (pow_pos hpos 2) h2)
  · rw [Valuation.map_neg, map_mul, map_mul, sq]
    calc S.projectedUnitValuation 2 * S.projectedUnitValuation L * S.projectedUnitValuation M0 ≤ S.projectedUnitValuation 2 * T * T := mul_le_mul' (mul_le_mul' le_rfl hL) hCoordDiffLt
      _ = S.projectedUnitValuation 2 * (T * T) := mul_assoc _ _ _
      _ < T * T := mul_lt_of_lt_one_left (mul_pos hpos hpos) h2
  · refine hMulLt2 _ _ hs (Valuation.map_add_le _ ?_ (le_of_lt hs))
    rw [map_mul]
    calc S.projectedUnitValuation 2 * S.projectedUnitValuation (L - M0) ≤ 1 * T := mul_le_mul' h21 (Valuation.map_sub_le _ hL hCoordDiffLt)
      _ = T := one_mul _

theorem ext_unit_root_val {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hζ : ζ ≠ 0) (hDerivZeta : D ζ = 0)
    (h1 : a 1 ≠ 0) (h2 : a 2 ≠ 0) (h3 : a 3 ≠ 0) :
    symbol D δ (ζ * a 2 / a 1) (a 3 / a 1) - symbol D δ (a 2 / a 1) (a 3 / a 1) =
      (δ (ζ * a 2 / a 1) / (ζ * a 2 / a 1) - δ (a 2 / a 1) / (a 2 / a 1)) *
        (derivativeBracket D a 1 3 / (a 1 * a 3)) := by
  unfold symbol
  have hB : D (ζ * a 2 / a 1) = ζ * D (a 2 / a 1) := by
    rw [mul_div_assoc, Derivation.leibniz, hDerivZeta, smul_eq_mul, smul_eq_mul]
    ring
  have hh : D (a 3 / a 1) = derivativeBracket D a 1 3 / (a 1 * a 3) * (a 3 / a 1) := by
    rw [Derivation.leibniz_div]
    simp only [derivativeBracket, smul_eq_mul]
    field_simp
  rw [hB, hh]
  field_simp
  ring

theorem height_unit_bound (translationBound2 : DyadicOcticApproximationBounds) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir)
    (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1) (e : F) (N T maxVal2 : Γ)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hNonzero : ∀ i, a i ≠ 0)
    (hbe : a 0 ^ 8 + a 3 ^ 8 ≠ 0)
    (hN : ∀ i, S.projectedUnitValuation (a i) = N) (hMaxNeZero3 : N ≠ 0) (hT : S.projectedUnitValuation e * N ^ 8 = T) (hFactorNeZero11 : T ≠ 0)
    (hComboBound : ∀ i j, S.projectedUnitValuation (derivativeBracket D a i j) ≤ T * N ^ 2)
    (h13 : S.projectedUnitValuation (derivativeBracket D a 1 3 / (a 1 * a 3) - e * (a 1 ^ 8 + a 3 ^ 8)) < T)
    (hu2 : S.projectedUnitValuation ((derivativeBracket D a 1 3 / (a 1 * a 3) + 4 * symbol D (S.δ d) (a 2 / a 1) (a 3 / a 1)) ^ 2 -
      (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ^ 2) < T ^ 2)
    (hR : S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) = N ^ 4) (hQ : S.projectedUnitValuation (a 1 ^ 4 - a 2 ^ 4) = N ^ 4)
    (hd : ∀ i, S.w d (a i) = maxVal2) (hDiffValEqMax : S.w d (a 0 ^ 4 - a 2 ^ 4) < maxVal2 ^ 4)
    (hValDiffNeZero : S.w d (a 1 ^ 4 - a 2 ^ 4) < maxVal2 ^ 4) :
    S.w d (weightedSymbol D (S.δ d) (selectedColumn a (algebraMap K F z) (2, false))) =
      S.w d (e ^ 2 * (a 0 ^ 4 - a 2 ^ 4) ^ 3 * (a 1 ^ 4 - a 2 ^ 4)) := by
  have hZPow8 : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hDerivZeta : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have htwo : (2 : F) ≠ 0 := by
    have e2 : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
    rw [e2]
    exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
  rw [weighted_symbol_selected_column_two_eq D (S.δ d) a _ hZPow8 hDerivZeta heq hNonzero hbe htwo]
  generalize algebraMap K F z = ζ at hZPow8 hDerivZeta ⊢
  have hZetaNeZero5 : ζ ≠ 0 := by
    intro h0
    rw [h0] at hZPow8
    norm_num at hZPow8
  have h0 := hNonzero 0
  have h1 := hNonzero 1
  have h2 := hNonzero 2
  have h3 := hNonzero 3
  have hTwoLtOne4 : S.w d 2 < 1 := dir_val_two_lt_one S d
  have hTwoSmall2 : S.projectedUnitValuation 2 < 1 := by
    have := S.small
    exact_mod_cast this
  have hFourLeTwo : S.w d 4 ≤ S.w d 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mul_le_of_le_one_left' (le_of_lt hTwoLtOne4)
  have hExtZetaUnit : S.w d ζ = 1 := val_zeta_eq_of (S.w d) hZPow8
  have hBaseZetaUnit : S.projectedUnitValuation ζ = 1 := val_zeta_eq_of S.projectedUnitValuation hZPow8
  have hNeZero : maxVal2 ≠ 0 := by
    rw [← hd 1]
    exact (Valuation.ne_zero_iff _).mpr h1
  have hZetaFourth : S.projectedUnitValuation (ζ ^ 4 - 1) < 1 := by
    have hZetaEighth : S.projectedUnitValuation ((ζ ^ 4) ^ 2 - 1) < 1 := by
      rw [← pow_mul, hZPow8, show (-1 : F) - 1 = -2 by ring, Valuation.map_neg]
      exact hTwoSmall2
    exact val_t_lt_one S.projectedUnitValuation (ζ ^ 4) hTwoSmall2 (by rw [map_pow, hBaseZetaUnit, one_pow]) hZetaEighth
  have hTPos : (0 : Γ) < T := zero_lt_iff.mpr hFactorNeZero11
  have he0 : e ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_mul] at hT
    exact hFactorNeZero11 hT.symm
  have hDiffNeZero2 : a 0 ^ 4 - a 2 ^ 4 ≠ 0 := by
    intro h
    rw [h, map_zero] at hR
    exact pow_ne_zero 4 hMaxNeZero3 hR.symm
  have hValEq77 : a 1 ^ 4 - a 2 ^ 4 ≠ 0 := by
    intro h
    rw [h, map_zero] at hQ
    exact pow_ne_zero 4 hMaxNeZero3 hQ.symm
  have hValEqMax3 : S.projectedUnitValuation (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) = T := by
    rw [map_mul, map_mul, hR, hQ, ← hT, mul_assoc, ← pow_add]
  have hProdPos : (0 : Γ) < S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) :=
    zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (mul_ne_zero (mul_ne_zero he0 hDiffNeZero2) hValEq77))
  have hu : S.w d (derivativeBracket D a 1 3 / (a 1 * a 3) + 4 * symbol D (S.δ d) (a 2 / a 1) (a 3 / a 1)) =
      S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := by
    refine dir_val_eq_of_projected_sub_lt S ?_ d
    refine val_sub_lt_of_val_sq_sub_sq_lt S.projectedUnitValuation _ _ hTwoSmall2 ?_
    rw [hValEqMax3]
    exact hu2
  have hSumLe : S.projectedUnitValuation (a 1 ^ 8 + a 3 ^ 8) ≤ N ^ 8 :=
    Valuation.map_add_le _ (le_of_eq (by rw [map_pow, hN])) (le_of_eq (by rw [map_pow, hN]))
  have hLamLe9 : S.projectedUnitValuation (derivativeBracket D a 1 3 / (a 1 * a 3)) ≤ T := by
    have e1 : derivativeBracket D a 1 3 / (a 1 * a 3) = (derivativeBracket D a 1 3 / (a 1 * a 3) - e * (a 1 ^ 8 + a 3 ^ 8)) +
        e * (a 1 ^ 8 + a 3 ^ 8) := by ring
    rw [e1]
    refine Valuation.map_add_le _ (le_of_lt h13) ?_
    rw [map_mul, ← hT]
    exact mul_le_mul' le_rfl hSumLe
  have hDigitEq2 : S.w d (derivativeBracket D a 1 3 / (a 1 * a 3)) = S.w d (e * (a 0 ^ 4 - a 2 ^ 4) ^ 2) := by
    refine dir_val_eq_of_projected_sub_lt S ?_ d
    have hValT : S.projectedUnitValuation (e * (a 0 ^ 4 - a 2 ^ 4) ^ 2) = T := by
      rw [map_mul, map_pow, hR, ← pow_mul, ← hT]
    rw [hValT]
    have e1 : derivativeBracket D a 1 3 / (a 1 * a 3) - e * (a 0 ^ 4 - a 2 ^ 4) ^ 2 =
        (derivativeBracket D a 1 3 / (a 1 * a 3) - e * (a 1 ^ 8 + a 3 ^ 8)) +
          e * (2 * (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4)) := by
      linear_combination e * heq
    rw [e1]
    refine Valuation.map_add_lt _ h13 ?_
    have hc : S.projectedUnitValuation (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) ≤ N ^ 8 :=
      Valuation.map_add_le _ (Valuation.map_sub_le _ (le_of_eq (by rw [map_pow, hN]))
        (le_of_eq (by rw [map_pow, hN])))
        (le_of_eq (by rw [map_mul, map_pow, map_pow, hN, hN, ← pow_add]))
    rw [map_mul, map_mul]
    calc S.projectedUnitValuation e * (S.projectedUnitValuation 2 * S.projectedUnitValuation (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4))
        = S.projectedUnitValuation 2 * (S.projectedUnitValuation e * S.projectedUnitValuation (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4)) := mul_left_comm _ _ _
      _ ≤ S.projectedUnitValuation 2 * (S.projectedUnitValuation e * N ^ 8) := mul_le_mul' le_rfl (mul_le_mul' le_rfl hc)
      _ < T := by rw [hT]; exact mul_lt_of_lt_one_left hTPos hTwoSmall2
  have hTwoDigitLt : S.w d (2 * (derivativeBracket D a 1 3 / (a 1 * a 3))) <
      S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := by
    refine charP_pow_val_lt S ?_ d
    rw [hValEqMax3, map_mul]
    calc S.projectedUnitValuation 2 * S.projectedUnitValuation (derivativeBracket D a 1 3 / (a 1 * a 3)) ≤ S.projectedUnitValuation 2 * T := mul_le_mul' le_rfl hLamLe9
      _ < T := mul_lt_of_lt_one_left hTPos hTwoSmall2
  have hZetaProdLt : S.w d ((ζ ^ 4 - 1) * (derivativeBracket D a 1 3 / (a 1 * a 3))) <
      S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := by
    refine charP_pow_val_lt S ?_ d
    rw [hValEqMax3, map_mul]
    calc S.projectedUnitValuation (ζ ^ 4 - 1) * S.projectedUnitValuation (derivativeBracket D a 1 3 / (a 1 * a 3)) ≤ S.projectedUnitValuation (ζ ^ 4 - 1) * T :=
          mul_le_mul' le_rfl hLamLe9
      _ < T := mul_lt_of_lt_one_left hTPos hZetaFourth
  have hDivPowLe : ∀ g : F, S.w d g < maxVal2 ^ 4 → S.w d (g / a 1 ^ 4) < 1 := fun g hg => by
    rw [map_div₀, map_pow, hd 1]
    exact (div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero 4 hNeZero))).mpr hg
  have hRs := hDivPowLe _ hDiffValEqMax
  have hQs := hDivPowLe _ hValDiffNeZero
  have hRatioValOne3 : S.w d (ζ * a 2 / a 1) = 1 := by
    rw [map_div₀, map_mul, hExtZetaUnit, hd, hd, one_mul, div_self hNeZero]
  have hScaleLt : ∀ t : F, S.w d t < 1 → S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4) * t) <
      S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := fun t ht => by
    rw [map_mul]
    exact mul_lt_of_lt_one_right hProdPos ht
  have hq4 : S.w d ((ζ * a 2 / a 1) ^ 4 - 1) =
      S.w d (-(ζ ^ 4) * ((a 1 ^ 4 - a 2 ^ 4) / a 1 ^ 4)) := by
    refine dir_val_eq_of_projected_sub_lt S ?_ d
    have e1 : (ζ * a 2 / a 1) ^ 4 - 1 - -(ζ ^ 4) * ((a 1 ^ 4 - a 2 ^ 4) / a 1 ^ 4) = ζ ^ 4 - 1 := by
      field_simp
      ring
    rw [e1, map_mul, Valuation.map_neg, map_pow, hBaseZetaUnit, one_pow, one_mul, map_div₀, hQ, map_pow,
      hN, div_self (pow_ne_zero 4 hMaxNeZero3)]
    exact hZetaFourth
  have hProdLt10 : S.w d ((derivativeBracket D a 1 3 / (a 1 * a 3)) * ((ζ * a 2 / a 1) ^ 4 - 1)) <
      S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := by
    rw [map_mul, hDigitEq2, hq4, ← map_mul]
    have e1 : e * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (-(ζ ^ 4) * ((a 1 ^ 4 - a 2 ^ 4) / a 1 ^ 4)) =
        e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4) *
          (-(ζ ^ 4) * ((a 0 ^ 4 - a 2 ^ 4) / a 1 ^ 4)) := by
      ring
    rw [e1]
    refine hScaleLt _ ?_
    rw [map_mul, Valuation.map_neg, map_pow, hExtZetaUnit, one_pow, one_mul]
    exact hRs
  have hFourthVal : S.w d ((a 2 / a 1) ^ 4 - 1) < 1 := by
    have e1 : (a 2 / a 1) ^ 4 - 1 = -((a 1 ^ 4 - a 2 ^ 4) / a 1 ^ 4) := by
      field_simp
      ring
    rw [e1, Valuation.map_neg]
    exact hQs
  have hZetaRatio : S.w d (ζ * a 2 / a 1 - 1) < 1 := by
    rw [mul_div_assoc]
    exact val_zeta_sub_one (S.w d) ζ (a 2 / a 1) hTwoLtOne4 hZPow8 hFourthVal
  have hE := (translationBound2 K F (S.w d) (S.δ d) hTwoLtOne4 (S.ap d)).2 (ζ * a 2 / a 1) hZetaRatio
  have hPow8Eq : S.w d ((ζ * a 2 / a 1) ^ 8 - 1) = S.w d (((a 1 ^ 4 - a 2 ^ 4) / a 1 ^ 4) ^ 2) := by
    refine dir_val_eq_of_projected_sub_lt S ?_ d
    have e1 : (ζ * a 2 / a 1) ^ 8 - 1 - ((a 1 ^ 4 - a 2 ^ 4) / a 1 ^ 4) ^ 2 =
        2 * (-(a 1 ^ 8 + a 2 ^ 8 - a 1 ^ 4 * a 2 ^ 4) / a 1 ^ 8) := by
      rw [div_pow, mul_pow, hZPow8]
      field_simp
      ring
    have hg : S.projectedUnitValuation (((a 1 ^ 4 - a 2 ^ 4) / a 1 ^ 4) ^ 2) = 1 := by
      rw [map_pow, map_div₀, hQ, map_pow, hN, div_self (pow_ne_zero 4 hMaxNeZero3), one_pow]
    rw [e1, hg, map_mul]
    refine lt_of_le_of_lt (mul_le_of_le_one_right' ?_) hTwoSmall2
    rw [map_div₀, Valuation.map_neg, map_pow, hN]
    refine (div_le_one₀ (zero_lt_iff.mpr (pow_ne_zero 8 hMaxNeZero3))).mpr ?_
    exact Valuation.map_sub_le _ (Valuation.map_add_le _ (le_of_eq (by rw [map_pow, hN]))
      (le_of_eq (by rw [map_pow, hN])))
      (le_of_eq (by rw [map_mul, map_pow, map_pow, hN, hN, ← pow_add]))
  have hM1 : S.w d (2 * ((ζ * a 2 / a 1) ^ 2 - 1)) ≤ S.w d 2 := by
    rw [map_mul]
    refine mul_le_of_le_one_right' (Valuation.map_sub_le _ ?_ (le_of_eq (map_one _)))
    rw [map_pow, hRatioValOne3, one_pow]
  have hL2 : S.w d (derivativeBracket D a 1 3 / (a 1 * a 3)) * S.w d 2 <
      S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := by
    rw [mul_comm, ← map_mul]
    exact hTwoDigitLt
  have hM3 : S.w d (derivativeBracket D a 1 3 / (a 1 * a 3)) * S.w d ((ζ * a 2 / a 1) ^ 8 - 1) <
      S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := by
    rw [hDigitEq2, hPow8Eq, ← map_mul]
    have e1 : e * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * ((a 1 ^ 4 - a 2 ^ 4) / a 1 ^ 4) ^ 2 =
        e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4) *
          ((a 0 ^ 4 - a 2 ^ 4) / a 1 ^ 4 * ((a 1 ^ 4 - a 2 ^ 4) / a 1 ^ 4)) := by
      ring
    rw [e1]
    refine hScaleLt _ ?_
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (le_of_lt hQs)) hRs
  have hSqPos3 : S.w d ((derivativeBracket D a 1 3 / (a 1 * a 3)) *
      (S.δ d ((ζ * a 2 / a 1) ^ 8 - 1) / 2 - 4 * (ζ * a 2 / a 1) ^ 7 * S.δ d (ζ * a 2 / a 1) -
        ((ζ * a 2 / a 1) ^ 4 - 1))) < S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := by
    rw [map_mul]
    refine lt_of_le_of_lt (mul_le_mul' le_rfl hE) ?_
    rcases max_cases (S.w d (2 * ((ζ * a 2 / a 1) ^ 2 - 1)))
        (max (S.w d 4) (S.w d ((ζ * a 2 / a 1) ^ 8 - 1))) with ⟨hm, -⟩ | ⟨hm, -⟩ <;> rw [hm]
    · exact lt_of_le_of_lt (mul_le_mul' le_rfl hM1) hL2
    · rcases max_cases (S.w d 4) (S.w d ((ζ * a 2 / a 1) ^ 8 - 1)) with ⟨hm', -⟩ | ⟨hm', -⟩ <;>
        rw [hm']
      · exact lt_of_le_of_lt (mul_le_mul' le_rfl hFourLeTwo) hL2
      · exact hM3
  have hc : S.w d (4 * (S.δ d (ζ * a 2 / a 1) / (ζ * a 2 / a 1) - S.δ d (a 2 / a 1) / (a 2 / a 1)) -
      ζ ^ 4) ≤ S.w d 2 := by
    rw [mul_div_assoc ζ (a 2)]
    have A := (S.ap d).mul ζ (a 2 / a 1)
    have c2 : ((2 : ℕ) : F) = 2 := by norm_num
    rw [c2] at A
    have K1 := height_zeta_bound translationBound2 (K := K) (S.w d) (S.δ d) hTwoLtOne4 (S.ap d) ζ hZPow8
    have hx0 : a 2 / a 1 ≠ 0 := div_ne_zero h2 h1
    have hxd : S.w d (a 2 / a 1) = 1 := by rw [map_div₀, hd, hd, div_self hNeZero]
    have e1 : 4 * (S.δ d (ζ * (a 2 / a 1)) / (ζ * (a 2 / a 1)) - S.δ d (a 2 / a 1) / (a 2 / a 1)) -
        ζ ^ 4 = (4 * (S.δ d (ζ * (a 2 / a 1)) - ζ * S.δ d (a 2 / a 1) - a 2 / a 1 * S.δ d ζ) +
          a 2 / a 1 * (4 * S.δ d ζ - ζ ^ 5)) / (ζ * (a 2 / a 1)) := by
      field_simp
      ring
    rw [e1, map_div₀, map_mul, hExtZetaUnit, hxd, one_mul, div_one]
    refine Valuation.map_add_le _ ?_ ?_
    · rw [map_mul]
      calc S.w d 4 * S.w d (S.δ d (ζ * (a 2 / a 1)) - ζ * S.δ d (a 2 / a 1) - a 2 / a 1 * S.δ d ζ)
          ≤ 1 * (S.w d 2 * (S.w d ζ * S.w d (a 2 / a 1))) :=
            mul_le_mul' (le_trans hFourLeTwo (le_of_lt hTwoLtOne4)) A
        _ = S.w d 2 := by rw [hExtZetaUnit, hxd, one_mul, one_mul, mul_one]
    · rw [map_mul, hxd, one_mul]
      exact K1
  have hBigLt : S.w d ((ζ * a 2 / a 1) ^ 8 *
      (4 * (S.δ d (ζ * a 2 / a 1) / (ζ * a 2 / a 1) - S.δ d (a 2 / a 1) / (a 2 / a 1)) - ζ ^ 4) *
        (derivativeBracket D a 1 3 / (a 1 * a 3))) < S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := by
    rw [map_mul, map_mul, map_pow, hRatioValOne3, one_pow, one_mul, mul_comm]
    exact lt_of_le_of_lt (mul_le_mul' le_rfl hc) hL2
  have hPowFour3 : S.w d ((ζ * a 2 / a 1) ^ 8 * (ζ ^ 4 - 1) * (derivativeBracket D a 1 3 / (a 1 * a 3))) <
      S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := by
    rw [mul_assoc, map_mul, map_pow, hRatioValOne3, one_pow, one_mul]
    exact hZetaProdLt
  have hdiff := ext_unit_root_val D (S.δ d) a ζ hZetaNeZero5 hDerivZeta h1 h2 h3
  have hIdentity : (derivativeBracket D a 1 3 / (a 1 * a 3)) * ((ζ * a 2 / a 1) ^ 4 - 1) +
      (derivativeBracket D a 1 3 / (a 1 * a 3)) * (S.δ d ((ζ * a 2 / a 1) ^ 8 - 1) / 2 -
        4 * (ζ * a 2 / a 1) ^ 7 * S.δ d (ζ * a 2 / a 1) - ((ζ * a 2 / a 1) ^ 4 - 1)) +
      4 * (ζ * a 2 / a 1) ^ 8 * symbol D (S.δ d) (ζ * a 2 / a 1) (a 3 / a 1) =
      (ζ * a 2 / a 1) ^ 8 *
        (derivativeBracket D a 1 3 / (a 1 * a 3) + 4 * symbol D (S.δ d) (a 2 / a 1) (a 3 / a 1)) +
      ((derivativeBracket D a 1 3 / (a 1 * a 3)) * ((ζ * a 2 / a 1) ^ 4 - 1) +
        (derivativeBracket D a 1 3 / (a 1 * a 3)) * (S.δ d ((ζ * a 2 / a 1) ^ 8 - 1) / 2 -
          4 * (ζ * a 2 / a 1) ^ 7 * S.δ d (ζ * a 2 / a 1) - ((ζ * a 2 / a 1) ^ 4 - 1)) +
        (ζ * a 2 / a 1) ^ 8 *
          (4 * (S.δ d (ζ * a 2 / a 1) / (ζ * a 2 / a 1) - S.δ d (a 2 / a 1) / (a 2 / a 1)) -
            ζ ^ 4) * (derivativeBracket D a 1 3 / (a 1 * a 3)) +
        (ζ * a 2 / a 1) ^ 8 * (ζ ^ 4 - 1) * (derivativeBracket D a 1 3 / (a 1 * a 3))) := by
    linear_combination (4 * (ζ * a 2 / a 1) ^ 8) * hdiff
  have hExprBound2 : S.w d ((derivativeBracket D a 1 3 / (a 1 * a 3)) * ((ζ * a 2 / a 1) ^ 4 - 1) +
        (derivativeBracket D a 1 3 / (a 1 * a 3)) * (S.δ d ((ζ * a 2 / a 1) ^ 8 - 1) / 2 -
          4 * (ζ * a 2 / a 1) ^ 7 * S.δ d (ζ * a 2 / a 1) - ((ζ * a 2 / a 1) ^ 4 - 1)) +
        (ζ * a 2 / a 1) ^ 8 *
          (4 * (S.δ d (ζ * a 2 / a 1) / (ζ * a 2 / a 1) - S.δ d (a 2 / a 1) / (a 2 / a 1)) -
            ζ ^ 4) * (derivativeBracket D a 1 3 / (a 1 * a 3)) +
        (ζ * a 2 / a 1) ^ 8 * (ζ ^ 4 - 1) * (derivativeBracket D a 1 3 / (a 1 * a 3))) <
      S.w d ((ζ * a 2 / a 1) ^ 8 *
        (derivativeBracket D a 1 3 / (a 1 * a 3) + 4 * symbol D (S.δ d) (a 2 / a 1) (a 3 / a 1))) := by
    rw [map_mul, map_pow, hRatioValOne3, one_pow, one_mul, hu]
    exact Valuation.map_add_lt _ (Valuation.map_add_lt _ (Valuation.map_add_lt _ hProdLt10 hSqPos3) hBigLt) hPowFour3
  have hEighthValOne : S.w d ((ζ * a 2 / a 1) ^ 8) = 1 := by rw [map_pow, hRatioValOne3, one_pow]
  have ha : S.w d ((a 1 / a 3) ^ 4) = 1 := by
    rw [map_pow, map_div₀, hd, hd, div_self hNeZero, one_pow]
  rw [hIdentity, map_mul, map_mul, Valuation.map_add_eq_of_lt_left _ hExprBound2, map_mul, hu, hDigitEq2, hEighthValOne, ha,
    one_mul, one_mul, ← map_mul]
  congr 1
  ring

theorem max_coord_valuation_eq_of_val_eq3 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (N : Γ)
    (hb : ∀ i, w (b i) = N) : maxCoordValuation w b = N := by
  unfold maxCoordValuation
  refine le_antisymm (Finset.sup_le fun i _ => le_of_eq (hb i)) ?_
  rw [← hb 0]
  exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0)

theorem eq_of_sq_eq_antisymm {x y : Γ} (h : x ^ 2 = y ^ 2) : x = y :=
  le_antisymm ((pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h.le)
    ((pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h.ge)

theorem projected_eq_max_coord_valuation_of_forall_dir_val_eq3 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (hNonzero : ∀ i, a i ≠ 0) (d : S.Dir)
    (hd : ∀ i, S.w d (a i) = maxCoordValuation (S.w d) a) : ∀ i, S.projectedUnitValuation (a i) = maxCoordValuation S.projectedUnitValuation a := by
  have hValZero10 : S.w d (a 0) ≠ 0 := by simpa using hNonzero 0
  have hRatioValOne2 : ∀ i, S.projectedUnitValuation (a i / a 0) = 1 := fun i => by
    have hDeltaOneLe : S.w d (a i / a 0) = 1 := by
      rw [map_div₀, hd i, ← hd 0]
      exact div_self hValZero10
    have h0 : S.projectedUnitValuation (a i / a 0) ≠ 0 := by simpa using div_ne_zero (hNonzero i) (hNonzero 0)
    refine eq_of_dim_eq_of_valuation_order_eq8 h0 one_ne_zero ?_ ?_
    · rw [← S.size d, hDeltaOneLe]
    · rw [S.real2, ← map_one S.projectedUnitValuation, S.real2]
  have hi : ∀ i, S.projectedUnitValuation (a i) = S.projectedUnitValuation (a 0) := fun i => by
    have h := hRatioValOne2 i
    rw [map_div₀, div_eq_one_iff_eq (by simpa using hNonzero 0)] at h
    exact h
  intro i
  rw [max_coord_valuation_eq_of_val_eq3 S.projectedUnitValuation a (S.projectedUnitValuation (a 0)) hi, hi i]

theorem ext_sq_val_lt {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (N c : Γ)
    (hb : ∀ i, w (b i) = N) (hMaxNeZero3 : N ≠ 0) (h : chartBound5 D w δ b ≤ c) :
    w (scaledDeletedRowMinor D δ b 0 ^ 2 + b 1 * b 2 * derivativeBracket D b 1 3 * derivativeBracket D b 2 3) ≤ c * N ^ 6 := by
  have hnA := max_coord_valuation_eq_of_val_eq3 w b N hb
  unfold chartBound5 at h
  rw [if_pos (by rw [hb 0, hnA]), hnA] at h
  unfold firstChartExpression at h
  rw [map_div₀, map_pow, hb 0] at h
  have e : N * (w (scaledDeletedRowMinor D δ b 0 ^ 2 + b 1 * b 2 * derivativeBracket D b 1 3 * derivativeBracket D b 2 3) / N ^ 7) * N ^ 6 =
      w (scaledDeletedRowMinor D δ b 0 ^ 2 + b 1 * b 2 * derivativeBracket D b 1 3 * derivativeBracket D b 2 3) := by
    rw [mul_comm N, mul_assoc, ← pow_succ']
    exact div_mul_cancel₀ _ (pow_ne_zero _ hMaxNeZero3)
  rw [← e]
  exact mul_le_mul' h le_rfl

theorem ext_sq_val_eq {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) :
    scaledDeletedRowMinor D δ (swapPairs3 a) 0 = scaledDeletedRowMinor D δ a 2 := by
  unfold scaledDeletedRowMinor deletedRowDerivativeMinor
  congr 1
  simp [Matrix.det_fin_three, swapPairs3, Fin.succAbove]
  try ring

theorem height_choice_root (translationBound2 : DyadicOcticApproximationBounds) (choiceAxiom : Choice) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a)
    (ht : Top S a (algebraMap K F z) X)
    (h1 : S.projectedUnitValuation (a 0 ^ 4 - a 1 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4 ∧ S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4 ∧
      S.projectedUnitValuation (a 1 ^ 4 - a 2 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4)
    (e : F) (he : S.projectedUnitValuation e * maxCoordValuation S.projectedUnitValuation a ^ 8 = normalizedBracketSup D S.projectedUnitValuation a ∧ ∀ i j, i ≠ j → S.projectedUnitValuation (a i) = maxCoordValuation S.projectedUnitValuation a →
      S.projectedUnitValuation (a j) = maxCoordValuation S.projectedUnitValuation a → S.projectedUnitValuation (a i ^ 8 + a j ^ 8) = maxCoordValuation S.projectedUnitValuation a ^ 8 ∧
        S.projectedUnitValuation (derivativeBracket D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < normalizedBracketSup D S.projectedUnitValuation a)
    (hjm : normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a ≤ normalizedBracketSup D S.projectedUnitValuation a)
    (hCVarLe2 : ∀ k, chartBound5 D S.projectedUnitValuation S.δ0 (kleinFourPermute k a) ≤ S.projectedUnitValuation 2 * normalizedBracketSup D S.projectedUnitValuation a ^ 2)
    (d : S.Dir) (s : Bool)
    (hr : IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (2, s)))
    (hc : ¬ firstPairMaxRatio (S.w d) (selectedColumn a (algebraMap K F z) (2, s)) < 1)
    (hon : S.w d (a 0 ^ 4 - a 1 ^ 4) < maxCoordValuation (S.w d) a ^ 4 ∧
      S.w d (a 0 ^ 4 - a 2 ^ 4) < maxCoordValuation (S.w d) a ^ 4 ∧ S.w d (a 1 ^ 4 - a 2 ^ 4) < maxCoordValuation (S.w d) a ^ 4)
    (hq : ¬ min (S.w d (a 0 ^ 4 - a 1 ^ 4)) (S.w d (a 0 ^ 4 - a 2 ^ 4)) ≤
      S.w d (a 1 ^ 4 - a 2 ^ 4)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hd := val_eq_max_coord_valuation_of_three_quartic_sub_lt2 (S.w d) a hs.eq hon
  have hw0 := projected_eq_max_coord_valuation_of_forall_dir_val_eq3 S a hs.ne d hd
  have hMaxNeZero3 : maxCoordValuation S.projectedUnitValuation a ≠ 0 := by rw [← hw0 0]; simpa using hs.ne 0
  have hN2 : maxCoordValuation S.projectedUnitValuation a ^ 2 ≠ 0 := pow_ne_zero _ hMaxNeZero3
  have hsup : ∀ i j, S.projectedUnitValuation (derivativeBracket D a i j) ≤
      Finset.univ.sup fun q : Fin 4 × Fin 4 => S.projectedUnitValuation (derivativeBracket D a q.1 q.2) := fun i j =>
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.projectedUnitValuation (derivativeBracket D a q.1 q.2)) (Finset.mem_univ (i, j))
  have hProdEq : normalizedBracketSup D S.projectedUnitValuation a * maxCoordValuation S.projectedUnitValuation a ^ 2 =
      Finset.univ.sup fun q : Fin 4 × Fin 4 => S.projectedUnitValuation (derivativeBracket D a q.1 q.2) := by
    unfold normalizedBracketSup
    exact div_mul_cancel₀ _ hN2
  have hComboBound : ∀ i j, S.projectedUnitValuation (derivativeBracket D a i j) ≤ normalizedBracketSup D S.projectedUnitValuation a * maxCoordValuation S.projectedUnitValuation a ^ 2 := fun i j => by
    rw [hProdEq]; exact hsup i j
  have hFactorNeZero11 : normalizedBracketSup D S.projectedUnitValuation a ≠ 0 := by
    intro h0
    have h := hComboBound 0 1
    rw [h0, zero_mul] at h
    exact hs.exists_nondegenerate_index 0 1 (by decide) ((Valuation.zero_iff _).mp (le_antisymm h zero_le))
  have hIndexBound19 : ∀ k, S.projectedUnitValuation (scaledDeletedRowMinor D S.δ0 a k) ≤ normalizedBracketSup D S.projectedUnitValuation a * maxCoordValuation S.projectedUnitValuation a ^ 3 := fun k => by
    have h := le_trans (Finset.le_sup (f := normalizedCubicMinor D S.projectedUnitValuation S.δ0 a) (Finset.mem_univ k)) hjm
    unfold normalizedCubicMinor at h
    have e : S.projectedUnitValuation (scaledDeletedRowMinor D S.δ0 a k) / maxCoordValuation S.projectedUnitValuation a ^ 3 * maxCoordValuation S.projectedUnitValuation a ^ 3 = S.projectedUnitValuation (scaledDeletedRowMinor D S.δ0 a k) :=
      div_mul_cancel₀ _ (pow_ne_zero _ hMaxNeZero3)
    rw [← e]
    exact mul_le_mul' h le_rfl
  have hRatioNeZero4 := ext_sq_val_lt D S.projectedUnitValuation S.δ0 a _ _ hw0 hMaxNeZero3 (hCVarLe2 0)
  have hu2 := ext_unit_pow_val S d a e _ _ hs.eq hw0 hMaxNeZero3 he.1 hFactorNeZero11 hComboBound
    (he.2 1 3 (by decide) (hw0 1) (hw0 3)).2 (he.2 2 3 (by decide) (hw0 2) (hw0 3)).2
    (hIndexBound19 0) hRatioNeZero4
  have cF := height_unit_bound translationBound2 S d a z hz e _ _ _ hs.eq hs.ne hs.off.2.2 hw0 hMaxNeZero3
    he.1 hFactorNeZero11 hComboBound (he.2 1 3 (by decide) (hw0 1) (hw0 3)).2 hu2 h1.2.1 h1.2.2 hd hon.2.1 hon.2.2
  have hBaseLe14 : swapPairs3 a 0 = a 2 := rfl
  have hb1 : swapPairs3 a 1 = a 3 := rfl
  have hb2 : swapPairs3 a 2 = a 0 := rfl
  have hThirdNeZero2 : swapPairs3 a 3 = a 1 := rfl
  have hσ : ∀ i, ∃ k, swapPairs3 a i = a k := by
    intro i
    fin_cases i
    exacts [⟨2, rfl⟩, ⟨3, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩]
  have hOcticEq : swapPairs3 a 0 ^ 8 + swapPairs3 a 3 ^ 8 = swapPairs3 a 1 ^ 8 + swapPairs3 a 2 ^ 8 := by
    rw [hBaseLe14, hb1, hb2, hThirdNeZero2]; linear_combination (-1 : F) * hs.eq
  have hneb : ∀ i, swapPairs3 a i ≠ 0 := fun i => by
    obtain ⟨k, hk⟩ := hσ i; rw [hk]; exact hs.ne k
  have hSwapSum03NeZero : swapPairs3 a 0 ^ 8 + swapPairs3 a 3 ^ 8 ≠ 0 := by
    rw [hBaseLe14, hThirdNeZero2]
    intro h
    exact hs.off.2.2 (by linear_combination hs.eq + h)
  have hValEqMax : ∀ i, S.projectedUnitValuation (swapPairs3 a i) = maxCoordValuation S.projectedUnitValuation a := fun i => by
    obtain ⟨k, hk⟩ := hσ i; rw [hk]; exact hw0 k
  have hdb : ∀ i, S.w d (swapPairs3 a i) = maxCoordValuation (S.w d) a := fun i => by
    obtain ⟨k, hk⟩ := hσ i; rw [hk]; exact hd k
  have hComboLe : ∀ i j, S.projectedUnitValuation (derivativeBracket D (swapPairs3 a) i j) ≤ normalizedBracketSup D S.projectedUnitValuation a * maxCoordValuation S.projectedUnitValuation a ^ 2 := fun i j => by
    obtain ⟨k, hk⟩ := hσ i
    obtain ⟨l, hl⟩ := hσ j
    unfold derivativeBracket
    rw [hk, hl]
    exact hComboBound k l
  have hmb : S.projectedUnitValuation (scaledDeletedRowMinor D S.δ0 (swapPairs3 a) 0) ≤ normalizedBracketSup D S.projectedUnitValuation a * maxCoordValuation S.projectedUnitValuation a ^ 3 := by
    rw [ext_sq_val_eq]; exact hIndexBound19 2
  have hSwapBaseEstimate := ext_sq_val_lt D S.projectedUnitValuation S.δ0 (swapPairs3 a) _ _ hValEqMax hMaxNeZero3 (hCVarLe2 2)
  have hSwapExtEstimate := ext_unit_pow_val S d (swapPairs3 a) e _ _ hOcticEq hValEqMax hMaxNeZero3 he.1 hFactorNeZero11 hComboLe
    (he.2 3 1 (by decide) (hw0 3) (hw0 1)).2 (he.2 0 1 (by decide) (hw0 0) (hw0 1)).2 hmb hSwapBaseEstimate
  have hdiff : (a 3 ^ 4 - a 0 ^ 4) ^ 2 - (a 1 ^ 4 - a 2 ^ 4) ^ 2 =
      2 * (a 1 ^ 4 * a 2 ^ 4 - a 3 ^ 4 * a 0 ^ 4) := by linear_combination hs.eq
  have hSqVal : S.projectedUnitValuation ((a 1 ^ 4 - a 2 ^ 4) ^ 2) = maxCoordValuation S.projectedUnitValuation a ^ 8 := by
    rw [map_pow, h1.2.2, ← pow_mul]
  have hDivPowLe : S.projectedUnitValuation ((a 3 ^ 4 - a 0 ^ 4) ^ 2 - (a 1 ^ 4 - a 2 ^ 4) ^ 2) <
      S.projectedUnitValuation ((a 1 ^ 4 - a 2 ^ 4) ^ 2) := by
    have h2 : S.projectedUnitValuation 2 < 1 := by have := S.small; exact_mod_cast this
    have hpos : 0 < maxCoordValuation S.projectedUnitValuation a ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ hMaxNeZero3)
    rw [hdiff, hSqVal, map_mul]
    calc S.projectedUnitValuation 2 * S.projectedUnitValuation (a 1 ^ 4 * a 2 ^ 4 - a 3 ^ 4 * a 0 ^ 4) ≤ S.projectedUnitValuation 2 * maxCoordValuation S.projectedUnitValuation a ^ 8 :=
          mul_le_mul' le_rfl (Valuation.map_sub_le _ (projected_quartic_mul_le_max_coord_valuation_pow S a 1 2)
            (projected_quartic_mul_le_max_coord_valuation_pow S a 3 0))
      _ < maxCoordValuation S.projectedUnitValuation a ^ 8 := mul_lt_of_lt_one_left hpos h2
  have hQb : S.projectedUnitValuation (swapPairs3 a 1 ^ 4 - swapPairs3 a 2 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4 := by
    rw [hb1, hb2]
    refine eq_of_sq_eq_antisymm ?_
    rw [← map_pow, Valuation.map_eq_of_sub_lt _ hDivPowLe, hSqVal, ← pow_mul]
  have hValDiffNeZero : S.w d (a 3 ^ 4 - a 0 ^ 4) = S.w d (a 1 ^ 4 - a 2 ^ 4) := by
    refine eq_of_sq_eq_antisymm ?_
    rw [← map_pow, ← map_pow]
    exact dir_val_eq_of_projected_sub_lt S hDivPowLe d
  have hRb : S.projectedUnitValuation (swapPairs3 a 0 ^ 4 - swapPairs3 a 2 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4 := by
    rw [hBaseLe14, hb2, Valuation.map_sub_swap]; exact h1.2.1
  have hDiffLt3 : S.w d (swapPairs3 a 0 ^ 4 - swapPairs3 a 2 ^ 4) < maxCoordValuation (S.w d) a ^ 4 := by
    rw [hBaseLe14, hb2, Valuation.map_sub_swap]; exact hon.2.1
  have hSwapDiff12Lt : S.w d (swapPairs3 a 1 ^ 4 - swapPairs3 a 2 ^ 4) < maxCoordValuation (S.w d) a ^ 4 := by
    rw [hb1, hb2, hValDiffNeZero]; exact hon.2.2
  have hExt := height_unit_bound translationBound2 S d (swapPairs3 a) z hz e _ _ _ hOcticEq hneb hSwapSum03NeZero hValEqMax hMaxNeZero3
    he.1 hFactorNeZero11 hComboLe (he.2 3 1 (by decide) (hw0 3) (hw0 1)).2 hSwapExtEstimate hRb hQb hdb hDiffLt3 hSwapDiff12Lt
  have hch : selectedColumn a (algebraMap K F z) (2, true) = selectedColumn (swapPairs3 a) (algebraMap K F z) (2, false) := by
    funext i; fin_cases i <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]
  have hV : S.w d (weightedSymbol D (S.δ d) (selectedColumn a (algebraMap K F z) (2, s))) =
      S.w d (e ^ 2 * (a 0 ^ 4 - a 2 ^ 4) ^ 3 * (a 1 ^ 4 - a 2 ^ 4)) := by
    cases s
    · exact cF
    · rw [hch, hExt, hBaseLe14, hb1, hb2]
      simp only [map_mul, map_pow]
      rw [Valuation.map_sub_swap (S.w d) (a 2 ^ 4), hValDiffNeZero]
  have hE := choice_root_min_le choiceAxiom D S a z X hz hs ht d s hr hc
  have hlt := lt_min_iff.mp (not_le.mp hq)
  have hsum : a 0 ^ 4 - a 2 ^ 4 = (a 0 ^ 4 - a 1 ^ 4) + (a 1 ^ 4 - a 2 ^ 4) := by ring
  have hpr : S.w d (a 0 ^ 4 - a 2 ^ 4) = S.w d (a 0 ^ 4 - a 1 ^ 4) := by
    rw [hsum, Valuation.map_add_eq_of_lt_left _ hlt.1]
  calc S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4))
      = S.w d (e ^ 2 * (a 0 ^ 4 - a 2 ^ 4) ^ 3 * (a 1 ^ 4 - a 2 ^ 4)) := by
        simp only [map_mul, map_pow, hpr]
        simp only [pow_succ, pow_zero, one_mul]
        ac_rfl
    _ = S.w d (weightedSymbol D (S.δ d) (selectedColumn a (algebraMap K F z) (2, s))) := hV.symm
    _ ≤ X := hE

theorem step_sq_root_bound (translationBound2 : DyadicOcticApproximationBounds) (choiceAxiom : Choice) (nondegeneracy4 : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X)
    (ho : IsSelectionBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) (hB : X ^ 2 = normalizedBracketSup D S.projectedUnitValuation a ^ 4)
    (hO : ¬ ∀ i j, S.projectedUnitValuation (a i - a j) < maxCoordValuation S.projectedUnitValuation a)
    (hPairMax : ∀ i j, i ≠ j → max (S.projectedUnitValuation (a i)) (S.projectedUnitValuation (a j)) = maxCoordValuation S.projectedUnitValuation a)
    (hX : X = normalizedBracketSup D S.projectedUnitValuation a ^ 2) (hjm : normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a ≤ normalizedBracketSup D S.projectedUnitValuation a)
    (hCVarLe2 : ∀ k, chartBound5 D S.projectedUnitValuation S.δ0 (kleinFourPermute k a) ≤ S.projectedUnitValuation 2 * normalizedBracketSup D S.projectedUnitValuation a ^ 2)
    (h1 : S.projectedUnitValuation (a 0 ^ 4 - a 1 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4 ∧ S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4 ∧
      S.projectedUnitValuation (a 1 ^ 4 - a 2 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4)
    (e : F) (he : S.projectedUnitValuation e * maxCoordValuation S.projectedUnitValuation a ^ 8 = normalizedBracketSup D S.projectedUnitValuation a ∧ ∀ i j, i ≠ j → S.projectedUnitValuation (a i) = maxCoordValuation S.projectedUnitValuation a →
      S.projectedUnitValuation (a j) = maxCoordValuation S.projectedUnitValuation a → S.projectedUnitValuation (a i ^ 8 + a j ^ 8) = maxCoordValuation S.projectedUnitValuation a ^ 8 ∧
        S.projectedUnitValuation (derivativeBracket D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < normalizedBracketSup D S.projectedUnitValuation a)
    (d : S.Dir)
    (s : Bool)
    (hr : IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (2, s)))
    (hc : ¬ firstPairMaxRatio (S.w d) (selectedColumn a (algebraMap K F z) (2, s)) < 1)
    (hDataZ : primaryBoundSquared D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (2, s)) ≤ X ^ 2)
    (hSecondaryBound : secondaryBound D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (2, s)) ≤ S.w d 2 * X)
    (hon : S.w d (a 0 ^ 4 - a 1 ^ 4) < maxCoordValuation (S.w d) a ^ 4 ∧ S.w d (a 0 ^ 4 - a 2 ^ 4) < maxCoordValuation (S.w d) a ^ 4 ∧
      S.w d (a 1 ^ 4 - a 2 ^ 4) < maxCoordValuation (S.w d) a ^ 4) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  exact choice_root_min_lt choiceAxiom D S a z X hz hs ht hPairMax h1 e he d s hr hon
    (fun hq => height_choice_root translationBound2 choiceAxiom D S a z X hz hs ht h1 e he hjm hCVarLe2 d s hr hc
      hon hq)

end Estimates22

theorem step_sq_eval_bound (translationBound2 : DyadicOcticApproximationBounds) (choiceAxiom : Choice) (nondegeneracy4 : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X)
    (ho : IsSelectionBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) (hB : X ^ 2 = normalizedBracketSup D S.projectedUnitValuation a ^ 4)
    (hO : ¬ ∀ i j, S.projectedUnitValuation (a i - a j) < maxCoordValuation S.projectedUnitValuation a)
    (hPairMax : ∀ i j, i ≠ j → max (S.projectedUnitValuation (a i)) (S.projectedUnitValuation (a j)) = maxCoordValuation S.projectedUnitValuation a)
    (hX : X = normalizedBracketSup D S.projectedUnitValuation a ^ 2) (hjm : normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a ≤ normalizedBracketSup D S.projectedUnitValuation a)
    (hCVarLe2 : ∀ k, chartBound5 D S.projectedUnitValuation S.δ0 (kleinFourPermute k a) ≤ S.projectedUnitValuation 2 * normalizedBracketSup D S.projectedUnitValuation a ^ 2)
    (h1 : S.projectedUnitValuation (a 0 ^ 4 - a 1 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4 ∧ S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4 ∧
      S.projectedUnitValuation (a 1 ^ 4 - a 2 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4)
    (e : F) (he : S.projectedUnitValuation e * maxCoordValuation S.projectedUnitValuation a ^ 8 = normalizedBracketSup D S.projectedUnitValuation a ∧ ∀ i j, i ≠ j → S.projectedUnitValuation (a i) = maxCoordValuation S.projectedUnitValuation a →
      S.projectedUnitValuation (a j) = maxCoordValuation S.projectedUnitValuation a → S.projectedUnitValuation (a i ^ 8 + a j ^ 8) = maxCoordValuation S.projectedUnitValuation a ^ 8 ∧
        S.projectedUnitValuation (derivativeBracket D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < normalizedBracketSup D S.projectedUnitValuation a)
    (d : S.Dir) (hd : ∃ q, IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) q)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  obtain ⟨⟨f, s⟩, hq⟩ := hd
  obtain ⟨hDataZ, hSecondaryBound⟩ := choice_pow_val_bound choiceAxiom D S a z X hz hs ht d (f, s) hq
  by_cases hc : firstPairMaxRatio (S.w d) (selectedColumn a (algebraMap K F z) (f, s)) < 1
  · fin_cases f
    · exact Estimates22.step_mul_bound translationBound2 choiceAxiom nondegeneracy4 D S a z X hz hs ht ho hA hB hO hPairMax hX hjm hCVarLe2 h1 e he d s hq hc hDataZ hSecondaryBound
    · exact Estimates22.step_quot_bound translationBound2 choiceAxiom nondegeneracy4 D S a z X hz hs ht ho hA hB hO hPairMax hX hjm hCVarLe2 h1 e he d s hq hc hDataZ hSecondaryBound
    · exact Estimates22.step_ne_zero translationBound2 choiceAxiom nondegeneracy4 D S a z X hz hs ht ho hA hB hO hPairMax hX hjm hCVarLe2 h1 e he d s hq hc hDataZ hSecondaryBound
  · by_cases hon : S.w d (a 0 ^ 4 - a 1 ^ 4) < maxCoordValuation (S.w d) a ^ 4 ∧ S.w d (a 0 ^ 4 - a 2 ^ 4) < maxCoordValuation (S.w d) a ^ 4 ∧
        S.w d (a 1 ^ 4 - a 2 ^ 4) < maxCoordValuation (S.w d) a ^ 4
    · fin_cases f
      · exact Estimates22.step_height_root translationBound2 choiceAxiom nondegeneracy4 D S a z X hz hs ht ho hA hB hO hPairMax hX hjm hCVarLe2 h1 e he d s hq hc hDataZ hSecondaryBound hon
      · exact Estimates22.step_height_mul translationBound2 choiceAxiom nondegeneracy4 D S a z X hz hs ht ho hA hB hO hPairMax hX hjm hCVarLe2 h1 e he d s hq hc hDataZ hSecondaryBound hon
      · exact Estimates22.step_sq_root_bound translationBound2 choiceAxiom nondegeneracy4 D S a z X hz hs ht ho hA hB hO hPairMax hX hjm hCVarLe2 h1 e he d s hq hc hDataZ hSecondaryBound hon
    · fin_cases f
      · exact Estimates22.step_unit_bound translationBound2 choiceAxiom nondegeneracy4 D S a z X hz hs ht ho hA hB hO hPairMax hX hjm hCVarLe2 h1 e he d s hq hc hDataZ hSecondaryBound hon
      · exact Estimates22.step_lift_bound translationBound2 choiceAxiom nondegeneracy4 D S a z X hz hs ht ho hA hB hO hPairMax hX hjm hCVarLe2 h1 e he d s hq hc hDataZ hSecondaryBound hon
      · exact Estimates22.step_gamma_bound translationBound2 choiceAxiom nondegeneracy4 D S a z X hz hs ht ho hA hB hO hPairMax hX hjm hCVarLe2 h1 e he d s hq hc hDataZ hSecondaryBound hon

theorem lt_of_dim_lt_mul {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : size2 γ < size2 γ') :
    γ < γ' := by
  have e : γ < γ' ↔ toLex (size2 γ, -secondaryOrder γ) < toLex (size2 γ', -secondaryOrder γ') := by
    conv_lhs => rw [eq_coe_of_add_dim_neg_valuation_order2 h, eq_coe_of_add_dim_neg_valuation_order2 h']
    rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt]
  rw [e, Prod.Lex.toLex_lt_toLex]
  exact Or.inl hl

theorem charP_sq_val_le {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem p K F D) {g h : F} (hgh : S.projectedUnitValuation g < S.projectedUnitValuation h) (d : S.Dir) :
    S.w d g < S.w d h := by
  have hh : h ≠ 0 := by
    rintro rfl
    rw [map_zero] at hgh
    exact absurd hgh (not_lt.mpr zero_le)
  have hRatioVal : S.w d h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  by_cases hg : g = 0
  · rw [hg, map_zero]
    exact zero_lt_iff.mpr hRatioVal
  have hgNe2 : S.projectedUnitValuation g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have hhNe2 : S.projectedUnitValuation h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  have hl : size2 (S.projectedUnitValuation g) < size2 (S.projectedUnitValuation h) := by
    by_contra hc
    replace hc := not_lt.mp hc
    rcases lt_or_eq_of_le hc with hc | hc
    · exact absurd hgh (not_lt.mpr (le_of_lt (lt_of_dim_lt_mul hhNe2 hgNe2 hc)))
    · have := eq_of_dim_eq_of_valuation_order_eq8 hgNe2 hhNe2 hc.symm (by rw [S.real2, S.real2])
      rw [this] at hgh
      exact lt_irrefl _ hgh
  apply lt_of_dim_lt_mul ((Valuation.ne_zero_iff _).mpr hg) hRatioVal
  rw [S.size, S.size]
  exact hl

theorem projected_eq_of_le_of_dir_val_le {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem p K F D) {g h : F} (d : S.Dir) (hg : S.projectedUnitValuation g ≤ S.projectedUnitValuation h)
    (hd : S.w d h ≤ S.w d g) : S.projectedUnitValuation g = S.projectedUnitValuation h :=
  le_antisymm hg (not_lt.mp fun hlt => absurd (charP_sq_val_le S hlt d) (not_lt.mpr hd))

theorem val_algebra_map_eq_one_of_pow_eight_eq_neg_one2 {K F : Type} [Field K] [Field F] [Algebra K F] (V : Valuation F Γ)
    (z : K) (hz : z ^ 8 = -1) : V (algebraMap K F z) = 1 := by
  have hMulLe33 : V (algebraMap K F z) ^ 8 = 1 := by
    rw [← map_pow, ← map_pow (algebraMap K F), hz, map_neg, map_one, Valuation.map_neg,
      Valuation.map_one]
  apply le_antisymm
  · exact le_of_pow_le_pow_left₀ (n := 8) (by norm_num) zero_le (by rw [hMulLe33, one_pow])
  · exact le_of_pow_le_pow_left₀ (n := 8) (by norm_num) zero_le (by rw [hMulLe33, one_pow])

theorem ext_cube_val_lt {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (V : Valuation F Γ) (a c u : Fin 4 → F) (σ τ : Fin 4 → Fin 4)
    (hστ : ∀ i, σ (τ i) = i) (hc : ∀ i, c i = u i * a (σ i)) (hu : ∀ i, V (u i) = 1)
    (hD : ∀ i, D (u i) = 0) :
    (∀ i, V (c i) = V (a (σ i))) ∧ maxCoordValuation V c = maxCoordValuation V a ∧ normalizedBracketSup D V c = normalizedBracketSup D V a := by
  have h1 : ∀ i, V (c i) = V (a (σ i)) := fun i => by rw [hc, map_mul, hu, one_mul]
  have h2 : ∀ i j, V (derivativeBracket D c i j) = V (derivativeBracket D a (σ i) (σ j)) := fun i j => by
    have e : derivativeBracket D c i j = u i * u j * derivativeBracket D a (σ i) (σ j) := by
      simp only [derivativeBracket, hc, Derivation.leibniz, hD, smul_eq_mul, mul_zero, add_zero]
      ring
    rw [e, map_mul, map_mul, hu, hu, one_mul, one_mul]
  have hn : maxCoordValuation V c = maxCoordValuation V a := by
    unfold maxCoordValuation
    apply le_antisymm
    · exact Finset.sup_le fun i _ => (h1 i).le.trans
        (Finset.le_sup (f := fun i => V (a i)) (Finset.mem_univ (σ i)))
    · refine Finset.sup_le fun i _ => ?_
      have := h1 (τ i)
      rw [hστ] at this
      exact this.symm.le.trans (Finset.le_sup (f := fun i => V (c i)) (Finset.mem_univ (τ i)))
  refine ⟨h1, hn, ?_⟩
  unfold normalizedBracketSup
  rw [hn]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun q _ => (h2 q.1 q.2).le.trans
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => V (derivativeBracket D a q.1 q.2))
        (Finset.mem_univ (σ q.1, σ q.2)))
  · refine Finset.sup_le fun q _ => ?_
    have := h2 (τ q.1) (τ q.2)
    rw [hστ, hστ] at this
    exact this.symm.le.trans
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => V (derivativeBracket D c q.1 q.2))
        (Finset.mem_univ (τ q.1, τ q.2)))

theorem quartic_eval_zeta_sum {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool) :
    ∃ σ τ : Fin 4 → Fin 4, ∃ u : Fin 4 → F, (∀ i, σ (τ i) = i) ∧
      (∀ i, selectedColumn a ζ q i = u i * a (σ i)) ∧ (∀ i, u i = 1 ∨ u i = ζ) := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s
  · refine ⟨id, id, fun _ => 1, fun i => rfl, fun i => ?_, fun i => Or.inl rfl⟩
    simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates]
  · refine ⟨![2, 3, 0, 1], ![2, 3, 0, 1], fun _ => 1, ?_, ?_, fun i => Or.inl rfl⟩ <;>
      intro i <;> fin_cases i <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]
  · refine ⟨![0, 2, 1, 3], ![0, 2, 1, 3], fun _ => 1, ?_, ?_, fun i => Or.inl rfl⟩ <;>
      intro i <;> fin_cases i <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates]
  · refine ⟨![1, 3, 0, 2], ![2, 0, 3, 1], fun _ => 1, ?_, ?_, fun i => Or.inl rfl⟩ <;>
      intro i <;> fin_cases i <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]
  · refine ⟨![0, 3, 2, 1], ![0, 3, 2, 1], ![1, ζ, 1, ζ], ?_, ?_, ?_⟩ <;>
      intro i <;> fin_cases i <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates]
  · refine ⟨![2, 1, 0, 3], ![2, 1, 0, 3], ![1, ζ, 1, ζ], ?_, ?_, ?_⟩ <;>
      intro i <;> fin_cases i <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]

theorem gamma_EQ_bound (E Q N t bracketScale P : Γ) (hN : 0 < N) (ht : 0 < t)
    (hP : P = E * N ^ 8 * (N * (t * N))) (hPl : P ≤ bracketScale * N ^ 2) (hQ : Q ≤ (t * N) ^ 4 * N ^ 12) :
    E ^ 2 * Q ≤ (t * bracketScale) ^ 2 := by
  have hpos : 0 < (t * N ^ 10) ^ 2 := pow_pos (mul_pos ht (pow_pos hN 10)) 2
  rw [← mul_le_mul_iff_left₀ hpos]
  calc E ^ 2 * Q * (t * N ^ 10) ^ 2 = P ^ 2 * Q := by
        rw [hP]
        simp only [pow_succ, pow_zero, one_mul]
        ac_rfl
    _ ≤ (bracketScale * N ^ 2) ^ 2 * ((t * N) ^ 4 * N ^ 12) :=
        mul_le_mul' (pow_le_pow_left₀ zero_le hPl 2) hQ
    _ = (t * bracketScale) ^ 2 * (t * N ^ 10) ^ 2 := by
        simp only [pow_succ, pow_zero, one_mul]
        ac_rfl

theorem gamma_N_pow_four_bound (p r s m N : Γ) (hp : p ≤ N ^ 4) (hr : r ≤ N ^ 4) (hs : s ≤ N ^ 4)
    (h : p ≤ m ^ 4 ∨ r ≤ m ^ 4 ∨ s ≤ m ^ 4) :
    p ^ 2 * r * s ≤ m ^ 4 * N ^ 12 ∧ p * r ^ 2 * s ≤ m ^ 4 * N ^ 12 := by
  rcases h with h | h | h
  · constructor
    · calc p ^ 2 * r * s ≤ m ^ 4 * N ^ 4 * N ^ 4 * N ^ 4 :=
            mul_le_mul' (mul_le_mul' (by rw [pow_two]; exact mul_le_mul' h hp) hr) hs
        _ = m ^ 4 * N ^ 12 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · calc p * r ^ 2 * s ≤ m ^ 4 * (N ^ 4 * N ^ 4) * N ^ 4 :=
            mul_le_mul' (mul_le_mul' h (by rw [pow_two]; exact mul_le_mul' hr hr)) hs
        _ = m ^ 4 * N ^ 12 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  · constructor
    · calc p ^ 2 * r * s ≤ N ^ 4 * N ^ 4 * m ^ 4 * N ^ 4 :=
            mul_le_mul' (mul_le_mul' (by rw [pow_two]; exact mul_le_mul' hp hp) h) hs
        _ = m ^ 4 * N ^ 12 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · calc p * r ^ 2 * s ≤ N ^ 4 * (m ^ 4 * N ^ 4) * N ^ 4 :=
            mul_le_mul' (mul_le_mul' hp (by rw [pow_two]; exact mul_le_mul' h hr)) hs
        _ = m ^ 4 * N ^ 12 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  · constructor
    · calc p ^ 2 * r * s ≤ N ^ 4 * N ^ 4 * N ^ 4 * m ^ 4 :=
            mul_le_mul' (mul_le_mul' (by rw [pow_two]; exact mul_le_mul' hp hp) hr) h
        _ = m ^ 4 * N ^ 12 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · calc p * r ^ 2 * s ≤ N ^ 4 * (N ^ 4 * N ^ 4) * m ^ 4 :=
            mul_le_mul' (mul_le_mul' hp (by rw [pow_two]; exact mul_le_mul' hr hr)) h
        _ = m ^ 4 * N ^ 12 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem val_x_le_V {F : Type} [Field F] (V : Valuation F Γ) (x y : F) (m : Γ)
    (hx : V x ≤ m) (hy : V y ≤ m) : V (x ^ 4 - y ^ 4) ≤ m ^ 4 :=
  Valuation.map_sub_le _ (by rw [map_pow]; exact pow_le_pow_left₀ zero_le hx 4)
    (by rw [map_pow]; exact pow_le_pow_left₀ zero_le hy 4)

theorem charP_cube_val_le {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem p K F D) (d : S.Dir) (x y s t : F) (m : Γ)
    (he : x ^ 8 - y ^ 8 = s ^ 8 - t ^ 8) (hs : S.w d s ≤ m) (ht : S.w d t ≤ m)
    (h2 : S.projectedUnitValuation (2 * y ^ 4) < S.projectedUnitValuation (x ^ 4 - y ^ 4)) : S.w d (x ^ 4 - y ^ 4) ≤ m ^ 4 := by
  have hf : x ^ 8 - y ^ 8 = (x ^ 4 - y ^ 4) * (x ^ 4 - y ^ 4 + 2 * y ^ 4) := by ring
  have hAddDefect3 : S.w d (x ^ 4 - y ^ 4 + 2 * y ^ 4) = S.w d (x ^ 4 - y ^ 4) :=
    Valuation.map_add_eq_of_lt_left _ (charP_sq_val_le S h2 d)
  have hb : S.w d (s ^ 8 - t ^ 8) ≤ m ^ 8 :=
    Valuation.map_sub_le _ (by rw [map_pow]; exact pow_le_pow_left₀ zero_le hs 8)
      (by rw [map_pow]; exact pow_le_pow_left₀ zero_le ht 8)
  rw [← he, hf, map_mul, hAddDefect3, ← pow_two] at hb
  exact le_of_pow_le_pow_left₀ (n := 2) (by norm_num) zero_le (by rw [← pow_mul]; exact hb)

theorem charP_cube_val_lt {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem p K F D) (d : S.Dir) (x y s t : F) (m : Γ)
    (he : x ^ 8 + y ^ 8 = s ^ 8 + t ^ 8) (hs : S.w d s ≤ m) (ht : S.w d t ≤ m)
    (h2 : S.projectedUnitValuation (2 * x ^ 4 * y ^ 4) < S.projectedUnitValuation ((x ^ 4 - y ^ 4) ^ 2)) :
    S.w d (x ^ 4 - y ^ 4) ≤ m ^ 4 := by
  have hf : s ^ 8 + t ^ 8 = (x ^ 4 - y ^ 4) ^ 2 + 2 * x ^ 4 * y ^ 4 := by rw [← he]; ring
  have hAddDefect3 : S.w d ((x ^ 4 - y ^ 4) ^ 2 + 2 * x ^ 4 * y ^ 4) = S.w d ((x ^ 4 - y ^ 4) ^ 2) :=
    Valuation.map_add_eq_of_lt_left _ (charP_sq_val_le S h2 d)
  have hb : S.w d (s ^ 8 + t ^ 8) ≤ m ^ 8 :=
    Valuation.map_add_le _ (by rw [map_pow]; exact pow_le_pow_left₀ zero_le hs 8)
      (by rw [map_pow]; exact pow_le_pow_left₀ zero_le ht 8)
  rw [hf, hAddDefect3, map_pow] at hb
  exact le_of_pow_le_pow_left₀ (n := 2) (by norm_num) zero_le (by rw [← pow_mul]; exact hb)

theorem ext_cube_val_eq {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (hs : NondegenerateSolution D a)
    (h1 : S.projectedUnitValuation (a 0 ^ 4 - a 1 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4 ∧ S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4 ∧
      S.projectedUnitValuation (a 1 ^ 4 - a 2 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4) (d : S.Dir) (i j : Fin 4) (hij : i ≠ j) (m : Γ)
    (hi : S.w d (a i) ≤ m) (hj : S.w d (a j) ≤ m) :
    S.w d ((a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤
        m ^ 4 * maxCoordValuation (S.w d) a ^ 12 ∧
      S.w d ((a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤
        m ^ 4 * maxCoordValuation (S.w d) a ^ 12 := by
  have hle : ∀ k, S.w d (a k) ≤ maxCoordValuation (S.w d) a := fun k =>
    Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ k)
  have hValLeMax : ∀ k, S.projectedUnitValuation (a k) ≤ maxCoordValuation S.projectedUnitValuation a := fun k =>
    Finset.le_sup (f := fun k => S.projectedUnitValuation (a k)) (Finset.mem_univ k)
  have hMaxNeZero3 : 0 < maxCoordValuation S.projectedUnitValuation a :=
    lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hs.ne 0))) (hValLeMax 0)
  have h2 : S.projectedUnitValuation (2 : F) < 1 := by simpa using S.small
  have hDivBound6 : ∀ y x : F, S.projectedUnitValuation y ≤ maxCoordValuation S.projectedUnitValuation a → S.projectedUnitValuation x = maxCoordValuation S.projectedUnitValuation a ^ 4 →
      S.projectedUnitValuation (2 * y ^ 4) < S.projectedUnitValuation x := by
    intro y x hy hx
    rw [hx, map_mul, map_pow]
    exact lt_of_le_of_lt (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hy 4))
      (mul_lt_of_lt_one_left (pow_pos hMaxNeZero3 4) h2)
  have hDivBound8 : ∀ x y : F, S.projectedUnitValuation x ≤ maxCoordValuation S.projectedUnitValuation a → S.projectedUnitValuation y ≤ maxCoordValuation S.projectedUnitValuation a →
      S.projectedUnitValuation (x ^ 4 - y ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4 →
      S.projectedUnitValuation (2 * x ^ 4 * y ^ 4) < S.projectedUnitValuation ((x ^ 4 - y ^ 4) ^ 2) := by
    intro x y hx hy hΔ
    rw [map_pow, hΔ, map_mul, map_mul, map_pow, map_pow, mul_assoc, pow_two]
    exact lt_of_le_of_lt (mul_le_mul' le_rfl (mul_le_mul' (pow_le_pow_left₀ zero_le hx 4)
      (pow_le_pow_left₀ zero_le hy 4)))
      (mul_lt_of_lt_one_left (mul_pos (pow_pos hMaxNeZero3 4) (pow_pos hMaxNeZero3 4)) h2)
  have hEighthDiffEq2 : a 0 ^ 8 - a 1 ^ 8 = a 2 ^ 8 - a 3 ^ 8 := by linear_combination hs.eq
  have hEighthDiffEq : a 0 ^ 8 - a 2 ^ 8 = a 1 ^ 8 - a 3 ^ 8 := by linear_combination hs.eq
  have hSuccAboveTwo : a 1 ^ 8 + a 2 ^ 8 = a 0 ^ 8 + a 3 ^ 8 := hs.eq.symm
  have key : S.w d (a 0 ^ 4 - a 1 ^ 4) ≤ m ^ 4 ∨ S.w d (a 0 ^ 4 - a 2 ^ 4) ≤ m ^ 4 ∨
      S.w d (a 1 ^ 4 - a 2 ^ 4) ≤ m ^ 4 := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact Or.inl (val_x_le_V _ _ _ m hi hj)
    · exact Or.inr (Or.inl (val_x_le_V _ _ _ m hi hj))
    · exact Or.inr (Or.inr (charP_cube_val_lt S d _ _ _ _ m hSuccAboveTwo hi hj
        (hDivBound8 _ _ (hValLeMax 1) (hValLeMax 2) h1.2.2)))
    · exact Or.inl (val_x_le_V _ _ _ m hj hi)
    · exact absurd rfl hij
    · exact Or.inr (Or.inr (val_x_le_V _ _ _ m hi hj))
    · exact Or.inr (Or.inl (charP_cube_val_le S d _ _ _ _ m hEighthDiffEq hi hj
        (hDivBound6 _ _ (hValLeMax 2) h1.2.1)))
    · exact Or.inr (Or.inl (val_x_le_V _ _ _ m hj hi))
    · exact Or.inr (Or.inr (val_x_le_V _ _ _ m hj hi))
    · exact absurd rfl hij
    · exact Or.inl (charP_cube_val_le S d _ _ _ _ m hEighthDiffEq2 hi hj (hDivBound6 _ _ (hValLeMax 1) h1.1))
    · exact Or.inr (Or.inr (charP_cube_val_lt S d _ _ _ _ m hSuccAboveTwo hj hi
        (hDivBound8 _ _ (hValLeMax 1) (hValLeMax 2) h1.2.2)))
    · exact Or.inr (Or.inl (charP_cube_val_le S d _ _ _ _ m hEighthDiffEq hj hi
        (hDivBound6 _ _ (hValLeMax 2) h1.2.1)))
    · exact Or.inl (charP_cube_val_le S d _ _ _ _ m hEighthDiffEq2 hj hi (hDivBound6 _ _ (hValLeMax 1) h1.1))
    · exact absurd rfl hij
  have := gamma_N_pow_four_bound _ _ _ m _ (val_x_le_V _ _ _ _ (hle 0) (hle 1))
    (val_x_le_V _ _ _ _ (hle 0) (hle 2)) (val_x_le_V _ _ _ _ (hle 1) (hle 2))
    key
  simp only [map_mul, map_pow]
  exact this

theorem ext_cube_ne_zero {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a c : Fin 4 → F) (X : Γ) (hs : NondegenerateSolution D a)
    (hPairMax : ∀ i j, i ≠ j → max (S.projectedUnitValuation (a i)) (S.projectedUnitValuation (a j)) = maxCoordValuation S.projectedUnitValuation a)
    (e : F) (he : S.projectedUnitValuation e * maxCoordValuation S.projectedUnitValuation a ^ 8 = normalizedBracketSup D S.projectedUnitValuation a ∧ ∀ i j, i ≠ j → S.projectedUnitValuation (a i) = maxCoordValuation S.projectedUnitValuation a →
      S.projectedUnitValuation (a j) = maxCoordValuation S.projectedUnitValuation a → S.projectedUnitValuation (a i ^ 8 + a j ^ 8) = maxCoordValuation S.projectedUnitValuation a ^ 8 ∧
        S.projectedUnitValuation (derivativeBracket D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < normalizedBracketSup D S.projectedUnitValuation a)
    (d : S.Dir) (i j : Fin 4) (hij : i ≠ j)
    (hc0 : S.w d (c 0) = S.w d (a i)) (hc1 : S.w d (c 1) = S.w d (a j))
    (hnA : maxCoordValuation (S.w d) c = maxCoordValuation (S.w d) a) (hep : normalizedBracketSup D (S.w d) c = normalizedBracketSup D (S.w d) a)
    (hem : firstPairMaxRatio (S.w d) c < 1) (hR : ¬ IsAdmissibleBlock D (S.w d) (S.δ d) c)
    (hxi : max (normalizedFirstMinor D (S.w d) c * normalizedBracketSup D (S.w d) a) (normalizedCubicMinor D (S.w d) (S.δ d) c 2 ^ 2) ^ 2 ≤ X ^ 2)
    (hdiag : ∀ m, S.w d (a i) ≤ m → S.w d (a j) ≤ m →
      S.w d ((a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤
          m ^ 4 * maxCoordValuation (S.w d) a ^ 12 ∧
        S.w d ((a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤
          m ^ 4 * maxCoordValuation (S.w d) a ^ 12) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hle : ∀ k, S.w d (a k) ≤ maxCoordValuation (S.w d) a := fun k =>
    Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ k)
  have hValLeMax : ∀ k, S.projectedUnitValuation (a k) ≤ maxCoordValuation S.projectedUnitValuation a := fun k =>
    Finset.le_sup (f := fun k => S.projectedUnitValuation (a k)) (Finset.mem_univ k)
  have hpos : ∀ k, 0 < S.w d (a k) := fun k =>
    zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hs.ne k))
  have hMaxNeZero3 : 0 < maxCoordValuation (S.w d) a := lt_of_lt_of_le (hpos 0) (hle 0)
  have hcRatio : firstPairMaxRatio (S.w d) c = max (S.w d (a i)) (S.w d (a j)) / maxCoordValuation (S.w d) a := by
    rw [firstPairMaxRatio, hc0, hc1, hnA]
  have hmN : max (S.w d (a i)) (S.w d (a j)) < maxCoordValuation (S.w d) a := by
    rw [hcRatio] at hem
    exact (div_lt_one₀ hMaxNeZero3).mp hem
  have hX1 : max (normalizedFirstMinor D (S.w d) c * normalizedBracketSup D (S.w d) a) (normalizedCubicMinor D (S.w d) (S.δ d) c 2 ^ 2) ≤ X :=
    le_of_pow_le_pow_left₀ (n := 2) (by norm_num) zero_le hxi
  have hXe : (firstPairMaxRatio (S.w d) c * normalizedBracketSup D (S.w d) a) ^ 2 ≤ X := by
    rw [IsAdmissibleBlock, if_pos hem, hep] at hR
    by_cases hp : normalizedFirstMinor D (S.w d) c < firstPairMaxRatio (S.w d) c * normalizedBracketSup D (S.w d) a
    · have hq : firstPairMaxRatio (S.w d) c * normalizedBracketSup D (S.w d) a ≤ normalizedCubicMinor D (S.w d) (S.δ d) c 2 :=
        not_lt.mp fun h => hR ⟨hp, h⟩
      exact (pow_le_pow_left₀ zero_le hq 2).trans ((le_max_right _ _).trans hX1)
    · refine le_trans ?_ ((le_max_left _ _).trans hX1)
      rw [pow_two]
      exact mul_le_mul' (not_lt.mp hp) (mul_le_of_le_one_left zero_le hem.le)
  obtain ⟨i', hMaxIndexEq, hMaxIndexChoice⟩ : ∃ i', S.w d (a i') = max (S.w d (a i)) (S.w d (a j)) ∧
      (i' = i ∨ i' = j) := by
    rcases le_total (S.w d (a i)) (S.w d (a j)) with h | h
    · exact ⟨j, (max_eq_right h).symm, Or.inr rfl⟩
    · exact ⟨i, (max_eq_left h).symm, Or.inl rfl⟩
  have hi'0 : S.projectedUnitValuation (a i') = maxCoordValuation S.projectedUnitValuation a := by
    obtain ⟨l', hlChoice, hl'⟩ : ∃ l', (l' = i ∨ l' = j) ∧ S.projectedUnitValuation (a l') = maxCoordValuation S.projectedUnitValuation a := by
      rcases le_total (S.projectedUnitValuation (a i)) (S.projectedUnitValuation (a j)) with h | h
      · exact ⟨j, Or.inr rfl, (max_eq_right h).symm.trans (hPairMax i j hij)⟩
      · exact ⟨i, Or.inl rfl, (max_eq_left h).symm.trans (hPairMax i j hij)⟩
    have hd' : S.w d (a l') ≤ S.w d (a i') := by
      rw [hMaxIndexEq]
      rcases hlChoice with h | h <;> rw [h]
      · exact le_max_left _ _
      · exact le_max_right _ _
    exact (projected_eq_of_le_of_dir_val_le S d ((hValLeMax i').trans hl'.symm.le) hd').trans hl'
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    fun k => S.w d (a k)
  have hPermVal2 : S.w d (a k) = maxCoordValuation (S.w d) a := hk.symm
  have hAkMax : S.projectedUnitValuation (a k) = maxCoordValuation S.projectedUnitValuation a := by
    obtain ⟨l, -, hl⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      fun k => S.projectedUnitValuation (a k)
    exact (projected_eq_of_le_of_dir_val_le S d ((hValLeMax k).trans hl.le)
      ((hle l).trans hPermVal2.symm.le)).trans hl.symm
  have hki : k ≠ i' := by
    intro h
    rw [h, hMaxIndexEq] at hPermVal2
    rw [hPermVal2] at hmN
    exact lt_irrefl _ hmN
  obtain ⟨hSumVal2, hdiff⟩ := he.2 k i' hki hAkMax hi'0
  have hSumVal3 : S.projectedUnitValuation (e * (a k ^ 8 + a i' ^ 8)) = normalizedBracketSup D S.projectedUnitValuation a := by
    rw [map_mul, hSumVal2, he.1]
  have h0 : S.projectedUnitValuation (derivativeBracket D a k i' / (a k * a i') - e * (a k ^ 8 + a i' ^ 8)) <
      S.projectedUnitValuation (e * (a k ^ 8 + a i' ^ 8)) := by
    rw [hSumVal3]
    exact hdiff
  have hMapEq := Valuation.map_eq_of_sub_lt _ (charP_sq_val_le S h0 d)
  have hsum : S.w d (a k ^ 8 + a i' ^ 8) = maxCoordValuation (S.w d) a ^ 8 := by
    rw [Valuation.map_add_eq_of_lt_left, map_pow, hPermVal2]
    rw [map_pow, map_pow, hPermVal2, hMaxIndexEq]
    exact pow_lt_pow_left₀ hmN zero_le (by norm_num)
  have hcMulMax : firstPairMaxRatio (S.w d) c * maxCoordValuation (S.w d) a = S.w d (a i') := by
    rw [hcRatio, div_mul_cancel₀ _ hMaxNeZero3.ne', hMaxIndexEq]
  have hNeZero99 : 0 < firstPairMaxRatio (S.w d) c := by
    refine zero_lt_iff.mpr fun h0 => ?_
    rw [h0, zero_mul] at hcMulMax
    exact (hpos i').ne' hcMulMax.symm
  have hP : S.w d (derivativeBracket D a k i') = S.w d e * maxCoordValuation (S.w d) a ^ 8 *
      (maxCoordValuation (S.w d) a * (firstPairMaxRatio (S.w d) c * maxCoordValuation (S.w d) a)) := by
    rw [Valuation.map_div, map_mul, map_mul, hsum, hPermVal2, ← hcMulMax] at hMapEq
    exact (div_eq_iff (mul_pos hMaxNeZero3 (mul_pos hNeZero99 hMaxNeZero3)).ne').mp hMapEq
  have hComboBound : S.w d (derivativeBracket D a k i') ≤ normalizedBracketSup D (S.w d) a * maxCoordValuation (S.w d) a ^ 2 := by
    unfold normalizedBracketSup
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hMaxNeZero3.ne')]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (derivativeBracket D a q.1 q.2))
      (Finset.mem_univ (k, i'))
  have hQ := hdiag (S.w d (a i')) (by rw [hMaxIndexEq]; exact le_max_left _ _)
    (by rw [hMaxIndexEq]; exact le_max_right _ _)
  rw [← hcMulMax] at hQ
  have e1 : e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4) =
      e ^ 2 * ((a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := by ring
  have e2 : e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4) =
      e ^ 2 * ((a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) := by ring
  rw [e1, e2]
  constructor
  · rw [map_mul, map_pow]
    exact (gamma_EQ_bound _ _ _ _ _ _ hMaxNeZero3 hNeZero99 hP hComboBound hQ.1).trans hXe
  · rw [map_mul, map_pow]
    exact (gamma_EQ_bound _ _ _ _ _ _ hMaxNeZero3 hNeZero99 hP hComboBound hQ.2).trans hXe

theorem step_cube_bound (translationBound2 : DyadicOcticApproximationBounds) (choiceAxiom : Choice) (nondegeneracy4 : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X)
    (ho : IsSelectionBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) (hB : X ^ 2 = normalizedBracketSup D S.projectedUnitValuation a ^ 4)
    (hO : ¬ ∀ i j, S.projectedUnitValuation (a i - a j) < maxCoordValuation S.projectedUnitValuation a)
    (hPairMax : ∀ i j, i ≠ j → max (S.projectedUnitValuation (a i)) (S.projectedUnitValuation (a j)) = maxCoordValuation S.projectedUnitValuation a)
    (hX : X = normalizedBracketSup D S.projectedUnitValuation a ^ 2) (hjm : normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a ≤ normalizedBracketSup D S.projectedUnitValuation a)
    (hCVarLe2 : ∀ k, chartBound5 D S.projectedUnitValuation S.δ0 (kleinFourPermute k a) ≤ S.projectedUnitValuation 2 * normalizedBracketSup D S.projectedUnitValuation a ^ 2)
    (h1 : S.projectedUnitValuation (a 0 ^ 4 - a 1 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4 ∧ S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4 ∧
      S.projectedUnitValuation (a 1 ^ 4 - a 2 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4)
    (e : F) (he : S.projectedUnitValuation e * maxCoordValuation S.projectedUnitValuation a ^ 8 = normalizedBracketSup D S.projectedUnitValuation a ∧ ∀ i j, i ≠ j → S.projectedUnitValuation (a i) = maxCoordValuation S.projectedUnitValuation a →
      S.projectedUnitValuation (a j) = maxCoordValuation S.projectedUnitValuation a → S.projectedUnitValuation (a i ^ 8 + a j ^ 8) = maxCoordValuation S.projectedUnitValuation a ^ 8 ∧
        S.projectedUnitValuation (derivativeBracket D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < normalizedBracketSup D S.projectedUnitValuation a)
    (d : S.Dir) (hd : ¬ ∃ q, IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) q))
    (hd' : ∃ q, firstPairMaxRatio (S.w d) (selectedColumn a (algebraMap K F z) q) < 1) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hxi : selectedPrimaryBoundSquared D (S.w d) (S.δ d) a (algebraMap K F z) ≤ X ^ 2 := ht.1.2.2.2 d
  unfold selectedPrimaryBoundSquared at hxi
  rw [dif_neg hd, dif_pos hd'] at hxi
  obtain ⟨σ, τ, u, hστ, hc, hu⟩ := quartic_eval_zeta_sum a (algebraMap K F z) hd'.choose
  have hu1 : ∀ i, S.w d (u i) = 1 := fun i => by
    rcases hu i with h | h <;> rw [h]
    · exact map_one _
    · exact val_algebra_map_eq_one_of_pow_eight_eq_neg_one2 _ z hz
  have hD : ∀ i, D (u i) = 0 := fun i => by
    rcases hu i with h | h <;> rw [h]
    · exact D.map_one_eq_zero
    · exact D.map_algebraMap z
  obtain ⟨hSelectVal, hnA, hep⟩ := ext_cube_val_lt D (S.w d) a _ u σ τ hστ hc hu1 hD
  have hinj : Function.Injective σ :=
    Finite.injective_iff_surjective.mpr fun i => ⟨τ i, hστ i⟩
  have hComboFirstLe : σ 0 ≠ σ 1 := hinj.ne (by decide)
  exact ext_cube_ne_zero D S a _ X hs hPairMax e he d (σ 0) (σ 1) hComboFirstLe (hSelectVal 0) (hSelectVal 1) hnA hep
    hd'.choose_spec (fun h => hd ⟨_, h⟩) hxi
    (fun m hi hj => ext_cube_val_eq S a hs h1 d (σ 0) (σ 1) hComboFirstLe m hi hj)

theorem dir_val_lt_of_projected_lt {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem p K F D) (g h : F) (hgh : S.projectedUnitValuation g < S.projectedUnitValuation h) (d : S.Dir) :
    S.w d g < S.w d h := by
  have hh : h ≠ 0 := by
    rintro rfl
    simp at hgh
  have hhNe : S.w d h ≠ 0 := by simpa using hh
  by_cases hg : g = 0
  · rw [hg, map_zero]
    exact zero_lt_iff.mpr hhNe
  have hg0 : S.projectedUnitValuation g ≠ 0 := by simpa using hg
  have hValNeZero19 : S.projectedUnitValuation h ≠ 0 := by simpa using hh
  have hgd : S.w d g ≠ 0 := by simpa using hg
  have hLtIff : ∀ {γ γ' : Γ}, γ ≠ 0 → γ' ≠ 0 →
      (γ < γ' ↔ size2 γ < size2 γ' ∨ size2 γ = size2 γ' ∧ secondaryOrder γ' < secondaryOrder γ) := by
    intro γ γ' h1 h2
    have e : γ < γ' ↔ toLex (size2 γ, -secondaryOrder γ) < toLex (size2 γ', -secondaryOrder γ') := by
      conv_lhs => rw [eq_coe_of_add_dim_neg_valuation_order2 h1, eq_coe_of_add_dim_neg_valuation_order2 h2]
      rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt]
    rw [e, Prod.Lex.toLex_lt_toLex]
    simp only [neg_lt_neg_iff]
  have hl : size2 (S.projectedUnitValuation g) < size2 (S.projectedUnitValuation h) := by
    rcases (hLtIff hg0 hValNeZero19).mp hgh with h1 | ⟨-, h2⟩
    · exact h1
    · rw [S.real2, S.real2] at h2
      exact absurd h2 (lt_irrefl _)
  exact (hLtIff hgd hhNe).mpr (Or.inl (by rw [S.size, S.size]; exact hl))

theorem val_c_add_le {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (h : ¬ firstPairMaxRatio w c < 1) (k : Fin 4) : w (c k) ≤ max (w (c 0)) (w (c 1)) := by
  have hk : w (c k) ≤ maxCoordValuation w c := Finset.le_sup (f := fun k => w (c k)) (Finset.mem_univ k)
  refine le_trans hk ?_
  by_cases hN : maxCoordValuation w c = 0
  · rw [hN]
    exact zero_le'
  simp only [firstPairMaxRatio, not_lt] at h
  rwa [le_div_iff₀ (zero_lt_iff.mpr hN), one_mul] at h

theorem val_a_sq_le {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (i j : Fin 4) (h0 : w (a 0) ≤ max (w (a i)) (w (a j)))
    (h1 : w (a 1) ≤ max (w (a i)) (w (a j))) (h2 : w (a 2) ≤ max (w (a i)) (w (a j)))
    (h3 : w (a 3) ≤ max (w (a i)) (w (a j))) :
    w (a i) = maxCoordValuation w a ∨ w (a j) = maxCoordValuation w a := by
  have hm : max (w (a i)) (w (a j)) = maxCoordValuation w a := by
    apply le_antisymm
    · exact max_le (Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ i))
        (Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ j))
    · refine Finset.sup_le fun k _ => ?_
      fin_cases k
      · exact h0
      · exact h1
      · exact h2
      · exact h3
  rcases max_choice (w (a i)) (w (a j)) with h | h <;> rw [h] at hm
  · exact Or.inl hm
  · exact Or.inr hm

theorem ext_sq_ne_zero {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (e : F) (i j : Fin 4) (B y : F)
    (hN : maxCoordValuation S.projectedUnitValuation a ≠ 0) (hB : S.projectedUnitValuation B = maxCoordValuation S.projectedUnitValuation a ^ 4) (hy : S.projectedUnitValuation y ≤ maxCoordValuation S.projectedUnitValuation a ^ 8)
    (hby : a i ^ 8 + a j ^ 8 - B ^ 2 = 2 * y) (he0 : S.projectedUnitValuation e * maxCoordValuation S.projectedUnitValuation a ^ 8 = normalizedBracketSup D S.projectedUnitValuation a)
    (hl : S.projectedUnitValuation (derivativeBracket D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < normalizedBracketSup D S.projectedUnitValuation a)
    (d : S.Dir) (hai : a i ≠ 0) (hi : S.w d (a i) = maxCoordValuation (S.w d) a)
    (hj : S.w d (a j) = maxCoordValuation (S.w d) a) :
    S.w d e * S.w d B ^ 2 ≤ normalizedBracketSup D (S.w d) a := by
  have h2 : S.projectedUnitValuation 2 < 1 := by simpa using S.small
  have hMaxEighthPos : 0 < maxCoordValuation S.projectedUnitValuation a ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have hSqBound15 : S.projectedUnitValuation (B ^ 2) = maxCoordValuation S.projectedUnitValuation a ^ 8 := by
    rw [Valuation.map_pow, hB, ← pow_mul]
  have hTwoYLt : S.projectedUnitValuation (2 * y) < S.projectedUnitValuation (B ^ 2) := by
    rw [hSqBound15, Valuation.map_mul]
    exact lt_of_le_of_lt (mul_le_mul' le_rfl hy) (mul_lt_of_lt_one_left hMaxEighthPos h2)
  have hs : a i ^ 8 + a j ^ 8 = B ^ 2 + 2 * y := by rw [← hby]; ring
  have hs0 : S.projectedUnitValuation (a i ^ 8 + a j ^ 8) = maxCoordValuation S.projectedUnitValuation a ^ 8 := by
    rw [hs, Valuation.map_add_eq_of_lt_left _ hTwoYLt, hSqBound15]
  have hSumEq : S.w d (a i ^ 8 + a j ^ 8) = S.w d B ^ 2 := by
    rw [hs, Valuation.map_add_eq_of_lt_left _ (dir_val_lt_of_projected_lt S _ _ hTwoYLt d), Valuation.map_pow]
  have hSumVal : S.projectedUnitValuation (e * (a i ^ 8 + a j ^ 8)) = normalizedBracketSup D S.projectedUnitValuation a := by
    rw [Valuation.map_mul, hs0, he0]
  have hl' : S.projectedUnitValuation (derivativeBracket D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) <
      S.projectedUnitValuation (e * (a i ^ 8 + a j ^ 8)) := by
    rw [hSumVal]
    exact hl
  have hDigitEq : S.w d (derivativeBracket D a i j / (a i * a j)) = S.w d e * S.w d B ^ 2 := by
    have eq : derivativeBracket D a i j / (a i * a j) = e * (a i ^ 8 + a j ^ 8) +
        (derivativeBracket D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) := by ring
    rw [eq, Valuation.map_add_eq_of_lt_left _ (dir_val_lt_of_projected_lt S _ _ hl' d),
      Valuation.map_mul, hSumEq]
  rw [← hDigitEq]
  have hNormEq42 : maxCoordValuation (S.w d) a ≠ 0 := by
    rw [← hi]
    simpa using hai
  have hp : S.w d (derivativeBracket D a i j) ≤ normalizedBracketSup D (S.w d) a * maxCoordValuation (S.w d) a ^ 2 := by
    unfold normalizedBracketSup
    rw [div_mul_cancel₀ _ (pow_ne_zero _ hNormEq42)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (derivativeBracket D a q.1 q.2))
      (Finset.mem_univ (i, j))
  rw [map_div₀, Valuation.map_mul, hi, hj, ← sq]
  calc S.w d (derivativeBracket D a i j) / maxCoordValuation (S.w d) a ^ 2
      ≤ normalizedBracketSup D (S.w d) a * maxCoordValuation (S.w d) a ^ 2 / maxCoordValuation (S.w d) a ^ 2 := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul' hp le_rfl
    _ = normalizedBracketSup D (S.w d) a := mul_div_cancel_right₀ _ (pow_ne_zero _ hNormEq42)

theorem val_e_le_one {F : Type} [Field F] (w : Valuation F Γ) (e P R Q : F) (T X : Γ)
    (hP : w e * w P ^ 2 ≤ T) (hR : w e * w R ^ 2 ≤ T) (hQ : w e * w Q ^ 2 ≤ T)
    (hT : T ^ 4 ≤ X ^ 2) :
    w (e ^ 2 * P ^ 2 * R * Q) ≤ X ∧ w (e ^ 2 * P * R ^ 2 * Q) ≤ X := by
  have hPowFour3 : T ^ 2 * T * T = T ^ 4 := by rw [← pow_succ, ← pow_succ]
  constructor
  · apply le_of_pow_le_pow_left₀ two_ne_zero zero_le'
    have e1 : w (e ^ 2 * P ^ 2 * R * Q) ^ 2 =
        (w e * w P ^ 2) ^ 2 * (w e * w R ^ 2) * (w e * w Q ^ 2) := by
      simp only [map_mul, sq]
      ac_rfl
    rw [e1]
    exact le_trans (hPowFour3 ▸ mul_le_mul' (mul_le_mul' (pow_le_pow_left' hP 2) hR) hQ) hT
  · apply le_of_pow_le_pow_left₀ two_ne_zero zero_le'
    have e1 : w (e ^ 2 * P * R ^ 2 * Q) ^ 2 =
        (w e * w R ^ 2) ^ 2 * (w e * w P ^ 2) * (w e * w Q ^ 2) := by
      simp only [map_mul, sq]
      ac_rfl
    rw [e1]
    exact le_trans (hPowFour3 ▸ mul_le_mul' (mul_le_mul' (pow_le_pow_left' hR 2) hP) hQ) hT

theorem step_e_bound (translationBound2 : DyadicOcticApproximationBounds) (choiceAxiom : Choice) (nondegeneracy4 : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X)
    (ho : IsSelectionBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) (hB : X ^ 2 = normalizedBracketSup D S.projectedUnitValuation a ^ 4)
    (hO : ¬ ∀ i j, S.projectedUnitValuation (a i - a j) < maxCoordValuation S.projectedUnitValuation a)
    (hPairMax : ∀ i j, i ≠ j → max (S.projectedUnitValuation (a i)) (S.projectedUnitValuation (a j)) = maxCoordValuation S.projectedUnitValuation a)
    (hX : X = normalizedBracketSup D S.projectedUnitValuation a ^ 2) (hjm : normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a ≤ normalizedBracketSup D S.projectedUnitValuation a)
    (hCVarLe2 : ∀ k, chartBound5 D S.projectedUnitValuation S.δ0 (kleinFourPermute k a) ≤ S.projectedUnitValuation 2 * normalizedBracketSup D S.projectedUnitValuation a ^ 2)
    (h1 : S.projectedUnitValuation (a 0 ^ 4 - a 1 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4 ∧ S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4 ∧
      S.projectedUnitValuation (a 1 ^ 4 - a 2 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4)
    (e : F) (he : S.projectedUnitValuation e * maxCoordValuation S.projectedUnitValuation a ^ 8 = normalizedBracketSup D S.projectedUnitValuation a ∧ ∀ i j, i ≠ j → S.projectedUnitValuation (a i) = maxCoordValuation S.projectedUnitValuation a →
      S.projectedUnitValuation (a j) = maxCoordValuation S.projectedUnitValuation a → S.projectedUnitValuation (a i ^ 8 + a j ^ 8) = maxCoordValuation S.projectedUnitValuation a ^ 8 ∧
        S.projectedUnitValuation (derivativeBracket D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < normalizedBracketSup D S.projectedUnitValuation a)
    (d : S.Dir) (hd : ¬ ∃ q, IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) q))
    (hd' : ¬ ∃ q, firstPairMaxRatio (S.w d) (selectedColumn a (algebraMap K F z) q) < 1) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hN : maxCoordValuation S.projectedUnitValuation a ≠ 0 := by
    have h0 : S.projectedUnitValuation (a 0) ≤ maxCoordValuation S.projectedUnitValuation a :=
      Finset.le_sup (f := fun i => S.projectedUnitValuation (a i)) (Finset.mem_univ 0)
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (by simpa using hs.ne 0)) h0)
  have hT : normalizedBracketSup D (S.w d) a ^ 4 ≤ X ^ 2 := by
    have h := ht.1.2.2.2 d
    unfold selectedPrimaryBoundSquared at h
    rw [dif_neg hd, dif_neg hd'] at h
    exact le_trans (pow_le_pow_left' (le_max_left _ _) 4) h
  have hValMul8 : S.w d (algebraMap K F z) = 1 := by
    have hMulLe33 : S.w d (algebraMap K F z) ^ 8 = 1 := by
      rw [← Valuation.map_pow, ← map_pow, hz, map_neg, map_one, Valuation.map_neg,
        Valuation.map_one]
    rcases lt_trichotomy (S.w d (algebraMap K F z)) 1 with h | h | h
    · exact absurd hMulLe33 (ne_of_lt ((pow_lt_one_iff (by norm_num)).mpr h))
    · exact h
    · exact absurd hMulLe33 (ne_of_gt ((one_lt_pow_iff (by norm_num)).mpr h))
  have hc : ∀ q k, S.w d (selectedColumn a (algebraMap K F z) q k) ≤
      max (S.w d (selectedColumn a (algebraMap K F z) q 0)) (S.w d (selectedColumn a (algebraMap K F z) q 1)) :=
    fun q k => val_c_add_le (S.w d) _ (fun h => hd' ⟨q, h⟩) k
  have hComboFirstLt := val_a_sq_le (S.w d) a 0 1
    (le_max_left _ _)
    (le_max_right _ _)
    (by simpa [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, hValMul8] using hc (0, false) 2)
    (by simpa [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, hValMul8] using hc (0, false) 3)
  have comboLast := val_a_sq_le (S.w d) a 2 3
    (by simpa [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, hValMul8] using hc (0, true) 2)
    (by simpa [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, hValMul8] using hc (0, true) 3)
    (le_max_left _ _)
    (le_max_right _ _)
  have comboSecond := val_a_sq_le (S.w d) a 0 2
    (le_max_left _ _)
    (by simpa [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, hValMul8] using hc (1, false) 2)
    (le_max_right _ _)
    (by simpa [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, hValMul8] using hc (1, false) 3)
  have pairSecond := val_a_sq_le (S.w d) a 1 3
    (by simpa [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, hValMul8] using hc (1, true) 2)
    (le_max_left _ _)
    (by simpa [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, hValMul8] using hc (1, true) 3)
    (le_max_right _ _)
  have pairFirst := val_a_sq_le (S.w d) a 0 3
    (le_max_left _ _)
    (by simpa [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, hValMul8] using hc (2, false) 3)
    (by simpa [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, hValMul8] using hc (2, false) 2)
    (le_max_right _ _)
  have hc21 := val_a_sq_le (S.w d) a 2 1
    (by simpa [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, hValMul8] using hc (2, true) 2)
    (le_max_right _ _)
    (le_max_left _ _)
    (by simpa [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, hValMul8] using hc (2, true) 3)
  have hcd : ∀ i, S.w d (a i) = maxCoordValuation (S.w d) a → S.projectedUnitValuation (a i) = maxCoordValuation S.projectedUnitValuation a := by
    intro i hi
    by_contra h0
    obtain ⟨maxIndex6, -, hj0⟩ :=
      Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun k => S.projectedUnitValuation (a k))
    have e0 : maxCoordValuation S.projectedUnitValuation a = S.projectedUnitValuation (a maxIndex6) := hj0
    have hlt : S.projectedUnitValuation (a i) < S.projectedUnitValuation (a maxIndex6) := by
      rw [← e0]
      exact lt_of_le_of_ne (Finset.le_sup (f := fun k => S.projectedUnitValuation (a k)) (Finset.mem_univ i)) h0
    have h3 := dir_val_lt_of_projected_lt S _ _ hlt d
    have h4 : S.w d (a maxIndex6) ≤ maxCoordValuation (S.w d) a :=
      Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ maxIndex6)
    rw [hi] at h3
    exact lt_irrefl _ (lt_of_lt_of_le h3 h4)
  have key : ∀ i j, i ≠ j → ∀ B y : F, S.projectedUnitValuation B = maxCoordValuation S.projectedUnitValuation a ^ 4 → S.projectedUnitValuation y ≤ maxCoordValuation S.projectedUnitValuation a ^ 8 →
      a i ^ 8 + a j ^ 8 - B ^ 2 = 2 * y → S.w d (a i) = maxCoordValuation (S.w d) a →
      S.w d (a j) = maxCoordValuation (S.w d) a → S.w d e * S.w d B ^ 2 ≤ normalizedBracketSup D (S.w d) a :=
    fun i j hij B y hB hy hby hi hj => ext_sq_ne_zero S a e i j B y hN hB hy hby he.1
      (he.2 i j hij (hcd i hi) (hcd j hj)).2 d (hs.ne i) hi hj
  have hle : ∀ i, S.projectedUnitValuation (a i) ≤ maxCoordValuation S.projectedUnitValuation a := fun i =>
    Finset.le_sup (f := fun k => S.projectedUnitValuation (a k)) (Finset.mem_univ i)
  have hFourthProdLe : ∀ i j, S.projectedUnitValuation (a i ^ 4 * a j ^ 4) ≤ maxCoordValuation S.projectedUnitValuation a ^ 8 := fun i j => by
    rw [Valuation.map_mul, Valuation.map_pow, Valuation.map_pow,
      show (8 : ℕ) = 4 + 4 from rfl, pow_add]
    exact mul_le_mul' (pow_le_pow_left' (hle i) 4) (pow_le_pow_left' (hle j) 4)
  have hPow8Le : ∀ i, S.projectedUnitValuation (a i ^ 8) ≤ maxCoordValuation S.projectedUnitValuation a ^ 8 := fun i => by
    rw [Valuation.map_pow]
    exact pow_le_pow_left' (hle i) 8
  have hMixedTermOneLe : S.projectedUnitValuation (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) ≤ maxCoordValuation S.projectedUnitValuation a ^ 8 :=
    Valuation.map_add_le _ (Valuation.map_sub_le _ (hPow8Le 1) (hPow8Le 0)) (hFourthProdLe 0 2)
  have hMixedTermTwoLe : S.projectedUnitValuation (a 2 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 1 ^ 4) ≤ maxCoordValuation S.projectedUnitValuation a ^ 8 :=
    Valuation.map_add_le _ (Valuation.map_sub_le _ (hPow8Le 2) (hPow8Le 0)) (hFourthProdLe 0 1)
  have h01 := key 0 1 (by decide) _ _ h1.1 (hFourthProdLe 0 1) (by ring)
  have h02 := key 0 2 (by decide) _ _ h1.2.1 (hFourthProdLe 0 2) (by ring)
  have h12_2 := key 1 2 (by decide) _ _ h1.2.2 (hFourthProdLe 1 2) (by ring)
  have h03 := key 0 3 (by decide) _ _ h1.2.2 (hFourthProdLe 1 2) (by linear_combination hs.eq)
  have h13_2 := key 1 3 (by decide) _ _ h1.2.1 hMixedTermOneLe (by linear_combination hs.eq)
  have h23_2 := key 2 3 (by decide) _ _ h1.1 hMixedTermTwoLe (by linear_combination hs.eq)
  have fin := val_e_le_one (S.w d) e (a 0 ^ 4 - a 1 ^ 4) (a 0 ^ 4 - a 2 ^ 4)
    (a 1 ^ 4 - a 2 ^ 4) (normalizedBracketSup D (S.w d) a) X
  by_cases t0 : S.w d (a 0) = maxCoordValuation (S.w d) a
  · by_cases t1 : S.w d (a 1) = maxCoordValuation (S.w d) a
    · by_cases t2 : S.w d (a 2) = maxCoordValuation (S.w d) a
      · exact fin (h01 t0 t1) (h02 t0 t2) (h12_2 t1 t2) hT
      · have hTermLe20 := comboLast.resolve_left t2
        exact fin (h01 t0 t1) (h13_2 t1 hTermLe20) (h03 t0 hTermLe20) hT
    · have t2 := hc21.resolve_right t1
      have hTermLe20 := pairSecond.resolve_left t1
      exact fin (h23_2 t2 hTermLe20) (h02 t0 t2) (h03 t0 hTermLe20) hT
  · have t1 := hComboFirstLt.resolve_left t0
    have t2 := comboSecond.resolve_left t0
    have hTermLe20 := pairFirst.resolve_left t0
    exact fin (h23_2 t2 hTermLe20) (h13_2 t1 hTermLe20) (h12_2 t1 t2) hT

theorem charP_e_val_le {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem p K F D) {x y : F} (h : S.projectedUnitValuation x < S.projectedUnitValuation y) (d : S.Dir) :
    S.w d x < S.w d y := by
  have hy : y ≠ 0 := by rintro rfl; simp at h
  have hy0 : S.w d y ≠ 0 := by simpa using hy
  by_cases hx : x = 0
  · rw [hx, map_zero]; exact zero_lt_iff.mpr hy0
  have hx0 : S.projectedUnitValuation x ≠ 0 := by simpa using hx
  have hyNe : S.projectedUnitValuation y ≠ 0 := by simpa using hy
  have hxd : S.w d x ≠ 0 := by simpa using hx
  have hl : size2 (S.projectedUnitValuation x) < size2 (S.projectedUnitValuation y) := by
    have e := h
    rw [eq_coe_of_add_dim_neg_valuation_order2 hx0, eq_coe_of_add_dim_neg_valuation_order2 hyNe, WithZero.coe_lt_coe, Multiplicative.ofAdd_lt,
      Prod.Lex.toLex_lt_toLex] at e
    rcases e with e | ⟨-, e⟩
    · simpa using e
    · simp [S.real2] at e
  rw [eq_coe_of_add_dim_neg_valuation_order2 hxd, eq_coe_of_add_dim_neg_valuation_order2 hy0, WithZero.coe_lt_coe, Multiplicative.ofAdd_lt,
    Prod.Lex.toLex_lt_toLex]
  left
  simpa [S.size] using hl

theorem dir_val_eq_of_projected_sub_lt2 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem p K F D) {x y : F} (h : S.projectedUnitValuation (x - y) < S.projectedUnitValuation y)
    (d : S.Dir) : S.w d x = S.w d y := by
  have e : x = (x - y) + y := by ring
  rw [e, Valuation.map_add_eq_of_lt_right _ (charP_e_val_le S h d)]

theorem charP_e_val_eq {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem p K F D) (c : K) (h : S.projectedUnitValuation (algebraMap K F c) = 1)
    (d : S.Dir) : S.w d (algebraMap K F c) = 1 := by
  have hc : algebraMap K F c ≠ 0 := by
    intro h0; rw [h0, map_zero] at h; exact zero_ne_one h
  refine eq_of_dim_eq_of_valuation_order_eq8 (by simpa using hc) one_ne_zero ?_ ?_
  · rw [S.size, h]
  · rw [S.const d c, ← h, S.real2]

theorem step_e_lt_bound (translationBound2 : DyadicOcticApproximationBounds) (choiceAxiom : Choice) (nondegeneracy4 : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X)
    (ho : IsSelectionBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) (hB : X ^ 2 = normalizedBracketSup D S.projectedUnitValuation a ^ 4)
    (hO : ¬ ∀ i j, S.projectedUnitValuation (a i - a j) < maxCoordValuation S.projectedUnitValuation a)
    (hPairMax : ∀ i j, i ≠ j → max (S.projectedUnitValuation (a i)) (S.projectedUnitValuation (a j)) = maxCoordValuation S.projectedUnitValuation a)
    (hX : X = normalizedBracketSup D S.projectedUnitValuation a ^ 2) (hjm : normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a ≤ normalizedBracketSup D S.projectedUnitValuation a)
    (hCVarLe2 : ∀ k, chartBound5 D S.projectedUnitValuation S.δ0 (kleinFourPermute k a) ≤ S.projectedUnitValuation 2 * normalizedBracketSup D S.projectedUnitValuation a ^ 2)
    (h1 : S.projectedUnitValuation (a 0 ^ 4 - a 1 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4 ∧ S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4 ∧
      S.projectedUnitValuation (a 1 ^ 4 - a 2 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4)
    (e : F) (he : S.projectedUnitValuation e * maxCoordValuation S.projectedUnitValuation a ^ 8 = normalizedBracketSup D S.projectedUnitValuation a ∧ ∀ i j, i ≠ j → S.projectedUnitValuation (a i) = maxCoordValuation S.projectedUnitValuation a →
      S.projectedUnitValuation (a j) = maxCoordValuation S.projectedUnitValuation a → S.projectedUnitValuation (a i ^ 8 + a j ^ 8) = maxCoordValuation S.projectedUnitValuation a ^ 8 ∧
        S.projectedUnitValuation (derivativeBracket D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < normalizedBracketSup D S.projectedUnitValuation a)
    (hK : ∃ c : K, S.projectedUnitValuation (algebraMap K F c) = 1 ∧ S.projectedUnitValuation (algebraMap K F c - 1) = 1 ∧
      S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4 ∧
      S.projectedUnitValuation ((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) < maxCoordValuation S.projectedUnitValuation a ^ 4)
    (hG : ∀ d, S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) = X) :
    ∀ i j, i ≠ j → S.projectedUnitValuation (a i) = maxCoordValuation S.projectedUnitValuation a → S.projectedUnitValuation (a j) = maxCoordValuation S.projectedUnitValuation a →
      ∀ d, S.w d (derivativeBracket D a i j / (a i * a j)) ≤ normalizedBracketSup D S.projectedUnitValuation a := by
  intro i j hij hi hj d
  obtain ⟨c, hc1, hSelectEq2, hR, hPc⟩ := hK
  have hai : ∀ k, S.projectedUnitValuation (a k) ≤ maxCoordValuation S.projectedUnitValuation a := fun k =>
    Finset.le_sup (f := fun i => S.projectedUnitValuation (a i)) (Finset.mem_univ k)
  have hN : maxCoordValuation S.projectedUnitValuation a ≠ 0 := by
    intro h0
    have ha0_2 := hai 0
    rw [h0] at ha0_2
    exact hs.ne 0 ((Valuation.zero_iff _).mp (le_antisymm ha0_2 zero_le))
  have h2 : S.projectedUnitValuation (2 : F) < 1 := by simpa using S.small
  have hMaxFourthNeZero : 0 < maxCoordValuation S.projectedUnitValuation a ^ 4 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have hMaxEighthPos : 0 < maxCoordValuation S.projectedUnitValuation a ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have h4 : ∀ k, S.projectedUnitValuation (a k ^ 4) ≤ maxCoordValuation S.projectedUnitValuation a ^ 4 := fun k => by
    rw [map_pow]; exact pow_le_pow_left₀ zero_le (hai k) 4
  have hMulLe33 : ∀ k l, S.projectedUnitValuation (a k ^ 4 * a l ^ 4) ≤ maxCoordValuation S.projectedUnitValuation a ^ 8 := fun k l =>
    calc S.projectedUnitValuation (a k ^ 4 * a l ^ 4) = S.projectedUnitValuation (a k ^ 4) * S.projectedUnitValuation (a l ^ 4) := map_mul _ _ _
      _ ≤ maxCoordValuation S.projectedUnitValuation a ^ 4 * maxCoordValuation S.projectedUnitValuation a ^ 4 := mul_le_mul' (h4 k) (h4 l)
      _ = maxCoordValuation S.projectedUnitValuation a ^ 8 := by rw [← pow_add]
  have hSumLt : S.projectedUnitValuation (a 0 ^ 4 + a 1 ^ 4 + a 2 ^ 4 + a 3 ^ 4) < maxCoordValuation S.projectedUnitValuation a ^ 4 := by
    have e : (a 0 ^ 4 + a 1 ^ 4 + a 2 ^ 4 + a 3 ^ 4) ^ 2 = 2 * (a 1 ^ 4 * a 1 ^ 4 +
        a 2 ^ 4 * a 2 ^ 4 + a 0 ^ 4 * a 1 ^ 4 + a 0 ^ 4 * a 2 ^ 4 + a 0 ^ 4 * a 3 ^ 4 +
        a 1 ^ 4 * a 2 ^ 4 + a 1 ^ 4 * a 3 ^ 4 + a 2 ^ 4 * a 3 ^ 4) := by
      linear_combination hs.eq
    have hu : S.projectedUnitValuation (a 1 ^ 4 * a 1 ^ 4 + a 2 ^ 4 * a 2 ^ 4 + a 0 ^ 4 * a 1 ^ 4 +
        a 0 ^ 4 * a 2 ^ 4 + a 0 ^ 4 * a 3 ^ 4 + a 1 ^ 4 * a 2 ^ 4 + a 1 ^ 4 * a 3 ^ 4 +
        a 2 ^ 4 * a 3 ^ 4) ≤ maxCoordValuation S.projectedUnitValuation a ^ 8 := by
      repeat' apply Valuation.map_add_le
      all_goals exact hMulLe33 _ _
    have hsq : S.projectedUnitValuation (a 0 ^ 4 + a 1 ^ 4 + a 2 ^ 4 + a 3 ^ 4) ^ 2 < (maxCoordValuation S.projectedUnitValuation a ^ 4) ^ 2 := by
      rw [← map_pow, e, map_mul, ← pow_mul]
      calc _ ≤ S.projectedUnitValuation 2 * maxCoordValuation S.projectedUnitValuation a ^ 8 := mul_le_mul' le_rfl hu
        _ < maxCoordValuation S.projectedUnitValuation a ^ 8 := mul_lt_of_lt_one_left hMaxEighthPos h2
    exact (pow_lt_pow_iff_left₀ zero_le zero_le two_ne_zero).mp hsq
  have hDivPowLe : ∀ t, S.projectedUnitValuation t ≤ maxCoordValuation S.projectedUnitValuation a ^ 4 →
      S.projectedUnitValuation (a 0 ^ 4 + a 1 ^ 4 + a 2 ^ 4 + a 3 ^ 4 - 2 * t) < maxCoordValuation S.projectedUnitValuation a ^ 4 := fun t ht =>
    lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hSumLt (by
      rw [map_mul]
      calc _ ≤ S.projectedUnitValuation 2 * maxCoordValuation S.projectedUnitValuation a ^ 4 := mul_le_mul' le_rfl ht
        _ < maxCoordValuation S.projectedUnitValuation a ^ 4 := mul_lt_of_lt_one_left hMaxFourthNeZero h2))
  have hwc := charP_e_val_eq S c hc1
  have hc' : S.projectedUnitValuation (algebraMap K F (1 - c)) = 1 := by
    rw [map_sub, map_one, Valuation.map_sub_swap, hSelectEq2]
  have hDiffValEq2 : ∀ d, S.w d (a 0 ^ 4 - a 1 ^ 4) = S.w d (a 0 ^ 4 - a 2 ^ 4) := by
    have h : S.projectedUnitValuation ((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) <
        S.projectedUnitValuation (algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) := by
      rw [map_mul, hc1, one_mul, hR]; exact hPc
    intro d
    rw [dir_val_eq_of_projected_sub_lt2 S h d, map_mul, hwc, one_mul]
  have hValDiffNeZero : ∀ d, S.w d (a 1 ^ 4 - a 2 ^ 4) = S.w d (a 0 ^ 4 - a 2 ^ 4) := by
    have h : S.projectedUnitValuation ((a 1 ^ 4 - a 2 ^ 4) - algebraMap K F (1 - c) * (a 0 ^ 4 - a 2 ^ 4)) <
        S.projectedUnitValuation (algebraMap K F (1 - c) * (a 0 ^ 4 - a 2 ^ 4)) := by
      rw [map_mul, hc', one_mul, hR]
      have e : (a 1 ^ 4 - a 2 ^ 4) - algebraMap K F (1 - c) * (a 0 ^ 4 - a 2 ^ 4) =
          -((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) := by
        rw [map_sub, map_one]; ring
      rw [e, Valuation.map_neg]; exact hPc
    intro d
    rw [dir_val_eq_of_projected_sub_lt2 S h d, map_mul, charP_e_val_eq S _ hc', one_mul]
  have hPairBound22 : ∀ d, S.w d (a 0 ^ 4 - a 3 ^ 4) = S.w d (a 0 ^ 4 - a 2 ^ 4) := by
    have h : S.projectedUnitValuation ((a 0 ^ 4 - a 3 ^ 4) - (a 1 ^ 4 - a 2 ^ 4)) < S.projectedUnitValuation (a 1 ^ 4 - a 2 ^ 4) := by
      have e : (a 0 ^ 4 - a 3 ^ 4) - (a 1 ^ 4 - a 2 ^ 4) =
          a 0 ^ 4 + a 1 ^ 4 + a 2 ^ 4 + a 3 ^ 4 - 2 * (a 1 ^ 4 + a 3 ^ 4) := by ring
      rw [e, h1.2.2]; exact hDivPowLe _ (Valuation.map_add_le _ (h4 1) (h4 3))
    intro d; rw [dir_val_eq_of_projected_sub_lt2 S h d, hValDiffNeZero]
  have h13 : ∀ d, S.w d (a 1 ^ 4 - a 3 ^ 4) = S.w d (a 0 ^ 4 - a 2 ^ 4) := by
    have h : S.projectedUnitValuation ((a 1 ^ 4 - a 3 ^ 4) - (a 0 ^ 4 - a 2 ^ 4)) < S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) := by
      have e : (a 1 ^ 4 - a 3 ^ 4) - (a 0 ^ 4 - a 2 ^ 4) =
          a 0 ^ 4 + a 1 ^ 4 + a 2 ^ 4 + a 3 ^ 4 - 2 * (a 0 ^ 4 + a 3 ^ 4) := by ring
      rw [e, hR]; exact hDivPowLe _ (Valuation.map_add_le _ (h4 0) (h4 3))
    intro d; rw [dir_val_eq_of_projected_sub_lt2 S h d]
  have h23 : ∀ d, S.w d (a 2 ^ 4 - a 3 ^ 4) = S.w d (a 0 ^ 4 - a 2 ^ 4) := by
    have h : S.projectedUnitValuation ((a 2 ^ 4 - a 3 ^ 4) - (a 0 ^ 4 - a 1 ^ 4)) < S.projectedUnitValuation (a 0 ^ 4 - a 1 ^ 4) := by
      have e : (a 2 ^ 4 - a 3 ^ 4) - (a 0 ^ 4 - a 1 ^ 4) =
          a 0 ^ 4 + a 1 ^ 4 + a 2 ^ 4 + a 3 ^ 4 - 2 * (a 0 ^ 4 + a 3 ^ 4) := by ring
      rw [e, h1.1]; exact hDivPowLe _ (Valuation.map_add_le _ (h4 0) (h4 3))
    intro d; rw [dir_val_eq_of_projected_sub_lt2 S h d, hDiffValEq2]
  have hsym : ∀ k l d, S.w d (a k ^ 4 - a l ^ 4) = S.w d (a l ^ 4 - a k ^ 4) := by
    intro k l d; rw [← Valuation.map_neg, neg_sub]
  have hT : S.w d (a i ^ 4 - a j ^ 4) = S.w d (a 0 ^ 4 - a 2 ^ 4) := by
    fin_cases i <;> fin_cases j
    all_goals first
      | exact absurd rfl hij
      | exact hDiffValEq2 d | exact rfl | exact hValDiffNeZero d | exact hPairBound22 d | exact h13 d | exact h23 d
      | exact (hsym _ _ d).trans (hDiffValEq2 d) | exact hsym _ _ d | exact (hsym _ _ d).trans (hValDiffNeZero d)
      | exact (hsym _ _ d).trans (hPairBound22 d) | exact (hsym _ _ d).trans (h13 d)
      | exact (hsym _ _ d).trans (h23 d)
  obtain ⟨hy, happ⟩ := he.2 i j hij hi hj
  have hsq : S.w d ((a i ^ 4 - a j ^ 4) ^ 2) = S.w d (a i ^ 8 + a j ^ 8) := by
    have h : S.projectedUnitValuation ((a i ^ 4 - a j ^ 4) ^ 2 - (a i ^ 8 + a j ^ 8)) < S.projectedUnitValuation (a i ^ 8 + a j ^ 8) := by
      have e : (a i ^ 4 - a j ^ 4) ^ 2 - (a i ^ 8 + a j ^ 8) = -(2 * (a i ^ 4 * a j ^ 4)) := by
        ring
      rw [e, Valuation.map_neg, map_mul, hy]
      calc _ ≤ S.projectedUnitValuation 2 * maxCoordValuation S.projectedUnitValuation a ^ 8 := mul_le_mul' le_rfl (hMulLe33 i j)
        _ < maxCoordValuation S.projectedUnitValuation a ^ 8 := mul_lt_of_lt_one_left hMaxEighthPos h2
    exact dir_val_eq_of_projected_sub_lt2 S h d
  have hE : S.projectedUnitValuation (e * (a i ^ 8 + a j ^ 8)) = normalizedBracketSup D S.projectedUnitValuation a := by rw [map_mul, hy, he.1]
  have hla : S.w d (derivativeBracket D a i j / (a i * a j)) = S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 := by
    rw [dir_val_eq_of_projected_sub_lt2 S (by rw [hE]; exact happ) d, map_mul, ← hsq, map_pow, hT]
  have hG' := hG d
  simp only [map_mul, map_pow, hDiffValEq2 d, hValDiffNeZero d] at hG'
  have key : (S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2) ^ 2 = normalizedBracketSup D S.projectedUnitValuation a ^ 2 := by
    rw [← hX, ← hG']
    simp only [mul_pow, pow_succ, pow_zero, one_mul]
    ac_rfl
  rw [hla]
  exact (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp (le_of_eq key)

end Construction13

theorem step_e_le_bound (translationBound2 : DyadicOcticApproximationBounds) (choiceAxiom : Choice) (nondegeneracy4 : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X) (ho : IsSelectionBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) (hB : X ^ 2 = normalizedBracketSup D S.projectedUnitValuation a ^ 4)
    (hO : ¬ ∀ i j, S.projectedUnitValuation (a i - a j) < maxCoordValuation S.projectedUnitValuation a) :
    (∃ c : K, S.projectedUnitValuation (algebraMap K F c) = 1 ∧ S.projectedUnitValuation (algebraMap K F c - 1) = 1 ∧
      S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4 ∧
      S.projectedUnitValuation ((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) < maxCoordValuation S.projectedUnitValuation a ^ 4) ∧
    (∀ i j, i ≠ j → S.projectedUnitValuation (a i) = maxCoordValuation S.projectedUnitValuation a → S.projectedUnitValuation (a j) = maxCoordValuation S.projectedUnitValuation a → ∃ κ : K,
      S.projectedUnitValuation (algebraMap K F κ) = normalizedBracketSup D S.projectedUnitValuation a ∧
      S.projectedUnitValuation (derivativeBracket D a i j / (a i * a j) - algebraMap K F κ) < normalizedBracketSup D S.projectedUnitValuation a) := by
  have hN : maxCoordValuation S.projectedUnitValuation a ≠ 0 := by
    have h0 : S.projectedUnitValuation (a 0) ≤ maxCoordValuation S.projectedUnitValuation a :=
      Finset.le_sup (f := fun i => S.projectedUnitValuation (a i)) (Finset.mem_univ 0)
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (by simpa using hs.ne 0)) h0)
  obtain ⟨hPairMax, hX, hjm, hCVarLe2⟩ := Construction13.step_zeta_bound translationBound2 choiceAxiom nondegeneracy4 D S a z X hz hs ht ho hA hB hO
  have key : (S.projectedUnitValuation (a 0 ^ 4 - a 1 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4 ∧ S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4 ∧
      S.projectedUnitValuation (a 1 ^ 4 - a 2 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4) ∧ ∃ e : F, S.projectedUnitValuation e * maxCoordValuation S.projectedUnitValuation a ^ 8 = normalizedBracketSup D S.projectedUnitValuation a ∧ ∀ i j, i ≠ j → S.projectedUnitValuation (a i) = maxCoordValuation S.projectedUnitValuation a →
      S.projectedUnitValuation (a j) = maxCoordValuation S.projectedUnitValuation a → S.projectedUnitValuation (a i ^ 8 + a j ^ 8) = maxCoordValuation S.projectedUnitValuation a ^ 8 ∧
        S.projectedUnitValuation (derivativeBracket D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < normalizedBracketSup D S.projectedUnitValuation a := by
    by_cases hBound158 : ∀ i, S.projectedUnitValuation (a i) = maxCoordValuation S.projectedUnitValuation a
    · have hrAux8 := Construction13.step_sq_bound translationBound2 choiceAxiom nondegeneracy4 D S a z X hz hs ht ho hA hB hO hPairMax hX hjm hCVarLe2 hBound158
      have hStepBound31 := Construction13.step_two_adic_bound translationBound2 choiceAxiom nondegeneracy4 D S a z X hz hs ht ho hA hB hO hPairMax hX hjm hCVarLe2 hBound158
      obtain ⟨hP, hR⟩ := Construction13.step_scaled_bound translationBound2 choiceAxiom nondegeneracy4 D S a z X hz hs ht ho hA hB hO hPairMax hX hjm hCVarLe2 hBound158 hrAux8 hStepBound31
      have hQ := Construction13.step_poly_root_bound translationBound2 choiceAxiom nondegeneracy4 D S a z X hz hs ht ho hA hB hO hPairMax hX hjm hCVarLe2 hBound158 hrAux8 hStepBound31
      exact ⟨⟨hP, hR, hQ⟩, Construction13.step_two_pow_bound translationBound2 choiceAxiom nondegeneracy4 D S a z X hz hs ht ho hA hB hO hPairMax hX hjm hCVarLe2 hBound158 hrAux8 hStepBound31 ⟨hP, hR, hQ⟩⟩
    · have hk : ∃ k, S.projectedUnitValuation (a k) < maxCoordValuation S.projectedUnitValuation a := by
        push_neg at hBound158
        obtain ⟨k, hk⟩ := hBound158
        exact ⟨k, lt_of_le_of_ne (Finset.le_sup (f := fun i => S.projectedUnitValuation (a i)) (Finset.mem_univ k)) hk⟩
      have h1 := Construction13.step_scaling_bound translationBound2 choiceAxiom nondegeneracy4 D S a z X hz hs ht ho hA hB hO hPairMax hX hjm hCVarLe2 hk
      exact ⟨h1, Construction13.step_max_bound translationBound2 choiceAxiom nondegeneracy4 D S a z X hz hs ht ho hA hB hO hPairMax hX hjm hCVarLe2 hk h1⟩
  obtain ⟨h1, e, he⟩ := key
  have he0 := he.1
  have heRest := he.2
  have hT : normalizedBracketSup D S.projectedUnitValuation a ≠ 0 := fun h => ht.1.1 (by rw [hX, h]; exact zero_pow two_ne_zero)
  have hXPos18 : 0 < X := zero_lt_iff.mpr ht.1.1
  have hMaxFourthNeZero : maxCoordValuation S.projectedUnitValuation a ^ 4 ≠ 0 := pow_ne_zero _ hN
  have hP0 : a 0 ^ 4 - a 1 ^ 4 ≠ 0 := fun h => hMaxFourthNeZero (by rw [← h1.1, h, map_zero])
  have hDiffNeZero2 : a 0 ^ 4 - a 2 ^ 4 ≠ 0 := fun h => hMaxFourthNeZero (by rw [← h1.2.1, h, map_zero])
  have hValEq77 : a 1 ^ 4 - a 2 ^ 4 ≠ 0 := fun h => hMaxFourthNeZero (by rw [← h1.2.2, h, map_zero])
  have heNeZero2 : e ≠ 0 := by
    rintro rfl
    apply hT
    rw [← he0, map_zero, zero_mul]
  have hProdNe3 : e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ heNeZero2) hP0) (pow_ne_zero _ hDiffNeZero2)) hValEq77
  have hProdVal : S.projectedUnitValuation (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) = X := by
    simp only [map_mul, map_pow, h1.1, h1.2.1, h1.2.2]
    rw [hX, ← he0, mul_pow, ← pow_mul, ← pow_mul]
    simp only [mul_assoc, ← pow_add]
  have hBothLe : ∀ d, S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧ S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
    intro d
    by_cases hExistsBad : ∃ q, IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) q)
    · exact Construction13.step_sq_eval_bound translationBound2 choiceAxiom nondegeneracy4 D S a z X hz hs ht ho hA hB hO hPairMax hX hjm hCVarLe2 h1 e he d hExistsBad
    · by_cases hTwoLtOne4 : ∃ q, firstPairMaxRatio (S.w d) (selectedColumn a (algebraMap K F z) q) < 1
      · exact Construction13.step_cube_bound translationBound2 choiceAxiom nondegeneracy4 D S a z X hz hs ht ho hA hB hO hPairMax hX hjm hCVarLe2 h1 e he d hExistsBad hTwoLtOne4
      · exact Construction13.step_e_bound translationBound2 choiceAxiom nondegeneracy4 D S a z X hz hs ht ho hA hB hO hPairMax hX hjm hCVarLe2 h1 e he d hExistsBad hTwoLtOne4
  have hProdValEq : ∀ d, S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) = X := fun d =>
    charP_root_val_eq S X ht.1.1 ht.1.2.1 (fun d => S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4))) (fun d => by simpa using hProdNe3)
      (fun d => (hBothLe d).2) (fun d => by rw [S.size, hProdVal]) _ hProdNe3 (by rw [hProdVal]) (fun d => le_rfl) d
  have h2 : ∀ d, S.w d ((a 0 ^ 4 - a 1 ^ 4) / (a 0 ^ 4 - a 2 ^ 4)) ≤ 1 := by
    intro d
    have eq : (a 0 ^ 4 - a 1 ^ 4) / (a 0 ^ 4 - a 2 ^ 4) = (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) / (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) := by
      rw [div_eq_div_iff hDiffNeZero2 hProdNe3]
      ring
    rw [eq, map_div₀, hProdValEq d, div_le_one₀ hXPos18]
    exact (hBothLe d).1
  have hK := ext_poly_eval_ne S a hN h1.1 h1.2.1 h1.2.2 h2
  have h4 := Construction13.step_e_lt_bound translationBound2 choiceAxiom nondegeneracy4 D S a z X hz hs ht ho hA hB hO hPairMax hX hjm hCVarLe2 h1 e he hK hProdValEq
  refine ⟨hK, ext_poly_eval_val S a hs fun i j hij hi hj => ⟨?_, h4 i j hij hi hj⟩⟩
  obtain ⟨hu, hl⟩ := heRest i j hij hi hj
  have hWitness : S.projectedUnitValuation (e * (a i ^ 8 + a j ^ 8)) = normalizedBracketSup D S.projectedUnitValuation a := by rw [map_mul, hu, he0]
  have eq : derivativeBracket D a i j / (a i * a j) = e * (a i ^ 8 + a j ^ 8) +
      (derivativeBracket D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) := by ring
  rw [eq, Valuation.map_add_eq_of_lt_left _ (by rw [hWitness]; exact hl), hWitness]

theorem lt_iff_dim_ord {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    γ < γ' ↔ size2 γ < size2 γ' ∨ (size2 γ = size2 γ' ∧ secondaryOrder γ' < secondaryOrder γ) := by
  have e : γ < γ' ↔ toLex (size2 γ, -secondaryOrder γ) < toLex (size2 γ', -secondaryOrder γ') := by
    conv_lhs => rw [eq_coe_of_add_dim_neg_valuation_order2 h, eq_coe_of_add_dim_neg_valuation_order2 h']
    rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt]
  rw [e, Prod.Lex.toLex_lt_toLex]
  constructor
  · rintro (h1 | ⟨h1, h2⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by simp only at h2; omega⟩
  · rintro (h1 | ⟨h1, h2⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by simp only; omega⟩

theorem ext_e_val_le {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) {g h : F} (hgh : S.projectedUnitValuation g < S.projectedUnitValuation h) : S.w d g < S.w d h := by
  have hh : h ≠ 0 := by
    rintro rfl
    rw [map_zero] at hgh
    exact absurd hgh (not_lt.mpr zero_le)
  have hWhNe : S.w d h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  by_cases hg : g = 0
  · rw [hg, map_zero]
    exact zero_lt_iff.mpr hWhNe
  have hWgNe : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have hgNe3 : S.projectedUnitValuation g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have hhNe3 : S.projectedUnitValuation h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  have hl : size2 (S.projectedUnitValuation g) < size2 (S.projectedUnitValuation h) := by
    rcases (lt_iff_dim_ord hgNe3 hhNe3).mp hgh with h1 | ⟨-, h2⟩
    · exact h1
    · rw [S.real2, S.real2] at h2
      exact absurd h2 (lt_irrefl 0)
  exact (lt_iff_dim_ord hWgNe hWhNe).mpr (Or.inl (by rw [S.size, S.size]; exact hl))

theorem dir_val_algebra_map_eq_one_of_projected_eq_one {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (c : K) (hc : S.projectedUnitValuation (algebraMap K F c) = 1) :
    S.w d (algebraMap K F c) = 1 := by
  have hc0 : algebraMap K F c ≠ 0 := by
    intro h
    rw [h, map_zero] at hc
    exact zero_ne_one hc
  refine eq_of_dim_eq_of_valuation_order_eq8 ((Valuation.ne_zero_iff _).mpr hc0) one_ne_zero ?_ ?_
  · rw [S.size, hc]
  · rw [S.const]
    simp [secondaryOrder]
    rfl

theorem val_eq_one_of_pow_eight_eq_neg_one {F : Type} [Field F] (v : Valuation F Γ) {x : F} (hx : x ^ 8 = -1) :
    v x = 1 := by
  have hMulLe33 : v x ^ 8 = 1 := by rw [← map_pow, hx, Valuation.map_neg, map_one]
  rcases lt_trichotomy (v x) 1 with h | h | h
  · exact absurd hMulLe33 (ne_of_lt (pow_lt_one₀ zero_le h (by norm_num)))
  · exact h
  · exact absurd hMulLe33 (ne_of_gt (one_lt_pow₀ h (by norm_num)))

theorem val_p_lt_of {F : Type} [Field F] (v : Valuation F Γ) {p q r : F}
    (h : v (p - q) = v (q - r)) (hq : v q < v p) (hr : v r < v p) : False := by
  have e1 : v (p - q) = v p := Valuation.map_sub_eq_of_lt_left v hq
  have hValFactor : v (q - r) < v p := Valuation.map_sub_lt v hq hr
  rw [← h, e1] at hValFactor
  exact lt_irrefl _ hValFactor

theorem val_two_eq_of {F : Type} [Field F] (v : Valuation F Γ) (h2 : v 2 < 1) {p q : F}
    {T : Γ} (hT : T ≠ 0) (hp : v p = T) (hq : v q = T) (hd : v (p - q) = T) :
    v (p ^ 2 - q ^ 2) = T ^ 2 ∧ v (p ^ 2 + q ^ 2) = T ^ 2 := by
  have hSqPos3 : 0 < T * T := zero_lt_iff.mpr (mul_ne_zero hT hT)
  have hsq : v ((p - q) ^ 2) = T ^ 2 := by rw [map_pow, hd]
  have hs1 : v (2 * q * (p - q)) < v ((p - q) ^ 2) := by
    rw [hsq, map_mul, map_mul, hq, hd, mul_assoc, sq]
    exact mul_lt_of_lt_one_left hSqPos3 h2
  have hDivBound6 : v (2 * p * q) < v ((p - q) ^ 2) := by
    rw [hsq, map_mul, map_mul, hp, hq, mul_assoc, sq]
    exact mul_lt_of_lt_one_left hSqPos3 h2
  constructor
  · have e : p ^ 2 - q ^ 2 = (p - q) ^ 2 + 2 * q * (p - q) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left v hs1, hsq]
  · have e : p ^ 2 + q ^ 2 = (p - q) ^ 2 + 2 * p * q := by ring
    rw [e, Valuation.map_add_eq_of_lt_left v hDivBound6, hsq]

theorem fin4_prod_le_pow (x : Fin 4 → Γ) (B : Γ) (hle : ∀ k, x k ≤ B) (hex : ∃ k, x k = B)
    (hNotBothLt2 : ¬ (x 1 < x 0 ∧ x 2 < x 0)) (T1 : ¬ (x 0 < x 1 ∧ x 2 < x 1))
    (hNotBothLt : ¬ (x 0 < x 2 ∧ x 1 < x 2)) (U : ¬ (x 0 < x 3 ∧ x 1 < x 3 ∧ x 2 < x 3))
    (hPair01Bound : ¬ (x 0 = B ∧ x 1 = B ∧ x 2 < B ∧ x 3 < B))
    (hNotMax02 : ¬ (x 0 = B ∧ x 2 = B ∧ x 1 < B ∧ x 3 < B))
    (hNotPattern : ¬ (x 1 = B ∧ x 2 = B ∧ x 0 < B ∧ x 3 < B))
    (i j : Fin 4) (hij : i ≠ j) (hi : x i < B) (hj : x j < B) : False := by
  have hN : ¬ (x 0 < B ∧ x 1 < B ∧ x 2 < B ∧ x 3 < B) := by
    rintro ⟨a0, a1, a2, a3⟩
    obtain ⟨m, hm⟩ := hex
    fin_cases m <;> simp_all
  clear hex
  have hFirstLt2 := hle 0
  have l1 := hle 1
  have hTwoLe32 := hle 2
  have hThreeLt2 := hle 3
  clear hle
  rcases hFirstLt2.lt_or_eq with h0 | h0 <;> rcases l1.lt_or_eq with h1 | h1 <;>
    rcases hTwoLe32.lt_or_eq with h2 | h2 <;> rcases hThreeLt2.lt_or_eq with h3 | h3 <;>
    fin_cases i <;> fin_cases j <;> simp_all

theorem val_b_le_of {F : Type} [Field F] (v : Valuation F Γ) (b : Fin 4 → F) (B : Γ)
    (hB : B ≠ 0) (h2 : v 2 < 1) (hle : ∀ k, v (b k) ≤ B) (hex : ∃ k, v (b k) = B)
    (heq : b 0 ^ 2 + b 3 ^ 2 = b 1 ^ 2 + b 2 ^ 2)
    (h1 : v (b 0 - b 1) = v (b 0 - b 2)) (h3 : v (b 2 - b 1) = v (b 0 - b 2))
    (i j : Fin 4) (hij : i ≠ j) (hi : v (b i) < B) (hj : v (b j) < B) : False := by
  have hSuccAboveZero : v (b 1 - b 0) = v (b 0 - b 2) := by rw [Valuation.map_sub_swap, h1]
  have hSuccAboveTwo : v (b 1 - b 2) = v (b 0 - b 2) := by rw [Valuation.map_sub_swap, h3]
  have hSwap2 : v (b 2 - b 0) = v (b 0 - b 2) := Valuation.map_sub_swap _ _ _
  have hNotBothLt2 : ¬ (v (b 1) < v (b 0) ∧ v (b 2) < v (b 0)) := fun ⟨hq, hr⟩ =>
    val_p_lt_of v (p := b 0) (q := b 1) (r := b 2) (by rw [h1, hSuccAboveTwo]) hq hr
  have T1 : ¬ (v (b 0) < v (b 1) ∧ v (b 2) < v (b 1)) := fun ⟨hq, hr⟩ =>
    val_p_lt_of v (p := b 1) (q := b 0) (r := b 2) (by rw [hSuccAboveZero]) hq hr
  have hNotBothLt : ¬ (v (b 0) < v (b 2) ∧ v (b 1) < v (b 2)) := fun ⟨hq, hr⟩ =>
    val_p_lt_of v (p := b 2) (q := b 0) (r := b 1) (by rw [hSwap2, h1]) hq hr
  have hSquareStrictMono : ∀ k l, v (b k) < v (b l) → v (b k ^ 2) < v (b l ^ 2) := fun k l h => by
    rw [map_pow, map_pow]
    exact pow_lt_pow_left₀ h zero_le (by norm_num)
  have U : ¬ (v (b 0) < v (b 3) ∧ v (b 1) < v (b 3) ∧ v (b 2) < v (b 3)) := by
    rintro ⟨hValNeZero18, g1, g2⟩
    have e : b 3 ^ 2 = b 1 ^ 2 + b 2 ^ 2 - b 0 ^ 2 := by linear_combination heq
    have := Valuation.map_sub_lt v (Valuation.map_add_lt v (hSquareStrictMono 1 3 g1) (hSquareStrictMono 2 3 g2))
      (hSquareStrictMono 0 3 hValNeZero18)
    rw [← e] at this
    exact lt_irrefl _ this
  have small : ∀ k l, v (b k) < B → v (b l) < B →
      v (b k ^ 2 - b l ^ 2) < B ^ 2 ∧ v (b k ^ 2 + b l ^ 2) < B ^ 2 := fun k l hk hl => by
    have hk' : v (b k ^ 2) < B ^ 2 := by
      rw [map_pow]; exact pow_lt_pow_left₀ hk zero_le (by norm_num)
    have hl' : v (b l ^ 2) < B ^ 2 := by
      rw [map_pow]; exact pow_lt_pow_left₀ hl zero_le (by norm_num)
    exact ⟨Valuation.map_sub_lt v hk' hl', Valuation.map_add_lt v hk' hl'⟩
  have hPair01Bound : ¬ (v (b 0) = B ∧ v (b 1) = B ∧ v (b 2) < B ∧ v (b 3) < B) := by
    rintro ⟨hValNeZero18, g1, g2, reduce_last_normalized_ratio_eq_one⟩
    have hV : v (b 0 - b 2) = B := by
      rw [Valuation.map_sub_eq_of_lt_left v (by rw [hValNeZero18]; exact g2), hValNeZero18]
    have := (val_two_eq_of v h2 hB hValNeZero18 g1 (h1.trans hV)).1
    have e : b 0 ^ 2 - b 1 ^ 2 = b 2 ^ 2 - b 3 ^ 2 := by linear_combination heq
    rw [e] at this
    exact absurd this (ne_of_lt (small 2 3 g2 reduce_last_normalized_ratio_eq_one).1)
  have hNotMax02 : ¬ (v (b 0) = B ∧ v (b 2) = B ∧ v (b 1) < B ∧ v (b 3) < B) := by
    rintro ⟨hValNeZero18, g2, g1, reduce_last_normalized_ratio_eq_one⟩
    have hV : v (b 0 - b 1) = B := by
      rw [Valuation.map_sub_eq_of_lt_left v (by rw [hValNeZero18]; exact g1), hValNeZero18]
    have := (val_two_eq_of v h2 hB hValNeZero18 g2 (h1.symm.trans hV)).1
    have e : b 0 ^ 2 - b 2 ^ 2 = b 1 ^ 2 - b 3 ^ 2 := by linear_combination heq
    rw [e] at this
    exact absurd this (ne_of_lt (small 1 3 g1 reduce_last_normalized_ratio_eq_one).1)
  have hNotPattern : ¬ (v (b 1) = B ∧ v (b 2) = B ∧ v (b 0) < B ∧ v (b 3) < B) := by
    rintro ⟨g1, g2, hValNeZero18, reduce_last_normalized_ratio_eq_one⟩
    have hV : v (b 1 - b 0) = B := by
      rw [Valuation.map_sub_eq_of_lt_left v (by rw [g1]; exact hValNeZero18), g1]
    have := (val_two_eq_of v h2 hB g2 g1 (h3.trans (hSuccAboveZero.symm.trans hV))).2
    have e : b 2 ^ 2 + b 1 ^ 2 = b 0 ^ 2 + b 3 ^ 2 := by linear_combination -heq
    rw [e] at this
    exact absurd this (ne_of_lt (small 0 3 hValNeZero18 reduce_last_normalized_ratio_eq_one).2)
  exact fin4_prod_le_pow (fun k => v (b k)) B hle hex hNotBothLt2 T1 hNotBothLt U hPair01Bound hNotMax02 hNotPattern i j hij hi hj

theorem max_coord_valuation_eq_of_same_values {F : Type} [Field F] (v : Valuation F Γ) (a b : Fin 4 → F)
    (h1 : ∀ k, ∃ l, v (b k) = v (a l)) (h2 : ∀ l, ∃ k, v (a l) = v (b k)) :
    maxCoordValuation v b = maxCoordValuation v a := by
  unfold maxCoordValuation
  apply le_antisymm
  · refine Finset.sup_le fun k _ => ?_
    obtain ⟨l, hl⟩ := h1 k
    rw [hl]
    exact Finset.le_sup (f := fun i => v (a i)) (Finset.mem_univ l)
  · refine Finset.sup_le fun l _ => ?_
    obtain ⟨k, hk⟩ := h2 l
    rw [hk]
    exact Finset.le_sup (f := fun i => v (b i)) (Finset.mem_univ k)

theorem val_a_lt_of {F : Type} [Field F] (v : Valuation F Γ) (a b : Fin 4 → F)
    (i j : Fin 4) (hij : i ≠ j) (hi : v (b 0) = v (a i)) (hj : v (b 1) = v (a j))
    (hn : maxCoordValuation v b = maxCoordValuation v a) (ha : maxCoordValuation v a ≠ 0)
    (hno : ∀ i j, i ≠ j → v (a i) < maxCoordValuation v a → v (a j) < maxCoordValuation v a → False) : ¬ firstPairMaxRatio v b < 1 := by
  intro h
  unfold firstPairMaxRatio at h
  rw [hn, div_lt_one₀ (zero_lt_iff.mpr ha), max_lt_iff, hi, hj] at h
  exact hno i j hij h.1 h.2

theorem step_coeff_lt_bound (translationBound2 : DyadicOcticApproximationBounds) (choiceAxiom : Choice) (nondegeneracy4 : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X) (ho : IsSelectionBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) (hO : ¬ ∀ i j, S.projectedUnitValuation (a i - a j) < maxCoordValuation S.projectedUnitValuation a)
    (hK : (∃ c : K, S.projectedUnitValuation (algebraMap K F c) = 1 ∧ S.projectedUnitValuation (algebraMap K F c - 1) = 1 ∧
      S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4 ∧
      S.projectedUnitValuation ((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) < maxCoordValuation S.projectedUnitValuation a ^ 4)) :
    ∀ d q, ¬ firstPairMaxRatio (S.w d) (selectedColumn a (algebraMap K F z) q) < 1 := by
  intro d
  obtain ⟨c, hc1, hSelectEq2, hB0, hlt⟩ := hK
  have h2 : S.w d 2 < 1 := by
    have := ext_e_val_le S d (g := 2) (h := 1) (by rw [map_one]; simpa using S.small)
    rwa [map_one] at this
  have hZetaEighth : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hζ : S.w d (algebraMap K F z) = 1 := val_eq_one_of_pow_eight_eq_neg_one _ hZetaEighth
  have hSelectVal : S.w d (algebraMap K F c) = 1 := dir_val_algebra_map_eq_one_of_projected_eq_one S d c hc1
  have hcSubOne : S.w d (algebraMap K F c - 1) = 1 := by
    rw [← map_one (algebraMap K F), ← map_sub]
    exact dir_val_algebra_map_eq_one_of_projected_eq_one S d _ (by rw [map_sub, map_one]; exact hSelectEq2)
  have hlt' : S.w d ((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) <
      S.w d (a 0 ^ 4 - a 2 ^ 4) := ext_e_val_le S d (by rw [hB0]; exact hlt)
  have e1 : S.w d (a 0 ^ 4 - a 1 ^ 4) = S.w d (a 0 ^ 4 - a 2 ^ 4) := by
    have e : a 0 ^ 4 - a 1 ^ 4 = algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4) +
        ((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) := by ring
    have h' : S.w d (algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) = S.w d (a 0 ^ 4 - a 2 ^ 4) := by
      rw [map_mul, hSelectVal, one_mul]
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [h']; exact hlt'), h']
  have hValFactor : S.w d (a 2 ^ 4 - a 1 ^ 4) = S.w d (a 0 ^ 4 - a 2 ^ 4) := by
    have e : a 2 ^ 4 - a 1 ^ 4 = (algebraMap K F c - 1) * (a 0 ^ 4 - a 2 ^ 4) +
        ((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) := by ring
    have h' : S.w d ((algebraMap K F c - 1) * (a 0 ^ 4 - a 2 ^ 4)) =
        S.w d (a 0 ^ 4 - a 2 ^ 4) := by
      rw [map_mul, hcSubOne, one_mul]
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [h']; exact hlt'), h']
  have hle : ∀ k, S.w d (a k) ≤ maxCoordValuation (S.w d) a := fun k =>
    Finset.le_sup (f := fun i => S.w d (a i)) (Finset.mem_univ k)
  have hnA : maxCoordValuation (S.w d) a ≠ 0 := by
    intro h
    have := hle 0
    rw [h] at this
    exact hs.ne 0 ((Valuation.zero_iff _).mp (le_antisymm this zero_le))
  have hno : ∀ i j, i ≠ j → S.w d (a i) < maxCoordValuation (S.w d) a → S.w d (a j) < maxCoordValuation (S.w d) a →
      False := by
    intro i j hij hi hj
    obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.w d (a i))
    refine val_b_le_of (S.w d) (fun k => a k ^ 4) (maxCoordValuation (S.w d) a ^ 4) (pow_ne_zero _ hnA)
      h2 (fun k => ?_) ⟨m, ?_⟩ ?_ e1 hValFactor i j hij ?_ ?_
    · simp only [map_pow]
      exact pow_le_pow_left₀ zero_le (hle k) 4
    · simp only [map_pow]
      have hm' : maxCoordValuation (S.w d) a = S.w d (a m) := hm
      rw [hm']
    · have := hs.eq
      linear_combination this
    · simp only [map_pow]
      exact pow_lt_pow_left₀ hi zero_le (by norm_num)
    · simp only [map_pow]
      exact pow_lt_pow_left₀ hj zero_le (by norm_num)
  rintro ⟨i, s⟩
  fin_cases i <;> cases s
  · exact val_a_lt_of _ a _ 0 1 (by decide) (by simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates])
      (by simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates]) (by simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates]) hnA hno
  · exact val_a_lt_of _ a _ 2 3 (by decide) (by simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3])
      (by simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3])
      (max_coord_valuation_eq_of_same_values _ a _
        (fun k => by fin_cases k <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, Fin.exists_fin_succ])
        (fun l => by fin_cases l <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, Fin.exists_fin_succ]))
      hnA hno
  · exact val_a_lt_of _ a _ 0 2 (by decide) (by simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates])
      (by simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates])
      (max_coord_valuation_eq_of_same_values _ a _
        (fun k => by fin_cases k <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, Fin.exists_fin_succ])
        (fun l => by fin_cases l <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, Fin.exists_fin_succ]))
      hnA hno
  · exact val_a_lt_of _ a _ 1 3 (by decide) (by simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3])
      (by simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3])
      (max_coord_valuation_eq_of_same_values _ a _
        (fun k => by fin_cases k <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, Fin.exists_fin_succ])
        (fun l => by fin_cases l <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, Fin.exists_fin_succ]))
      hnA hno
  · exact val_a_lt_of _ a _ 0 3 (by decide) (by simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates])
      (by simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, hζ])
      (max_coord_valuation_eq_of_same_values _ a _
        (fun k => by fin_cases k <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, hζ, Fin.exists_fin_succ])
        (fun l => by fin_cases l <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, hζ, Fin.exists_fin_succ]))
      hnA hno
  · exact val_a_lt_of _ a _ 2 1 (by decide) (by simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3])
      (by simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, hζ])
      (max_coord_valuation_eq_of_same_values _ a _
        (fun k => by fin_cases k <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, hζ, Fin.exists_fin_succ])
        (fun l => by fin_cases l <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, hζ, Fin.exists_fin_succ]))
      hnA hno

theorem le_of_dim_lt_of_ne {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : size2 γ < size2 γ') :
    γ < γ' := by
  rw [eq_coe_of_add_dim_neg_valuation_order2 h, eq_coe_of_add_dim_neg_valuation_order2 h', WithZero.coe_lt_coe, Multiplicative.ofAdd_lt,
    Prod.Lex.toLex_lt_toLex]
  exact Or.inl hl

theorem lt_of_dim_eq_ord {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (ho : secondaryOrder γ = 0)
    (ho' : secondaryOrder γ' = 0) (hlt : γ < γ') : size2 γ < size2 γ' := by
  rw [eq_coe_of_add_dim_neg_valuation_order2 h, eq_coe_of_add_dim_neg_valuation_order2 h', WithZero.coe_lt_coe, Multiplicative.ofAdd_lt,
    Prod.Lex.toLex_lt_toLex] at hlt
  rcases hlt with hlt | ⟨-, hlt⟩
  · exact hlt
  · simp only at hlt
    omega

theorem dir_val_algebra_map_eq_projected {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (c : K) :
    S.w d (algebraMap K F c) = S.projectedUnitValuation (algebraMap K F c) := by
  by_cases hc : algebraMap K F c = 0
  · rw [hc, map_zero, map_zero]
  · exact eq_of_dim_eq_of_valuation_order_eq8 (by simpa using hc) (by simpa using hc) (S.size d _)
      (by rw [S.const d c, S.real2])

theorem ext_coeff_le_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) {x y : F}
    (h : S.projectedUnitValuation x < S.projectedUnitValuation y) : S.w d x < S.w d y := by
  have hy : y ≠ 0 := by
    rintro rfl
    simp at h
  by_cases hx : x = 0
  · subst hx
    rw [map_zero]
    exact zero_lt_iff.mpr (by simpa using hy)
  · apply le_of_dim_lt_of_ne (by simpa using hx) (by simpa using hy)
    rw [S.size, S.size]
    exact lt_of_dim_eq_ord (by simpa using hx) (by simpa using hy) (S.real2 x) (S.real2 y) h

theorem val_eq_one_of_pow_eight_eq_neg_one2 {F : Type} [Field F] (w : Valuation F Γ) {ζ : F}
    (h : ζ ^ 8 = -1) : w ζ = 1 := by
  have hMulLe33 : w ζ ^ 8 = 1 := by rw [← map_pow, h, Valuation.map_neg, map_one]
  rcases lt_trichotomy (w ζ) 1 with hl | he | hg
  · exact absurd hMulLe33 (ne_of_lt (pow_lt_one₀ zero_le hl (by norm_num)))
  · exact he
  · exact absurd hMulLe33 (ne_of_gt (one_lt_pow₀ hg (by norm_num)))

theorem quartic_eval_zeta_ne {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool) :
    ∃ σ : Fin 4 → Fin 4, Function.Bijective σ ∧ ∃ u : Fin 4 → F, (∀ k, u k = 1 ∨ u k = ζ) ∧
      ∀ k, selectedColumn a ζ q k = u k * a (σ k) := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s
  · exact ⟨![0, 1, 2, 3], by decide, fun _ => 1, fun _ => Or.inl rfl,
      fun k => by fin_cases k <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates]⟩
  · exact ⟨![2, 3, 0, 1], by decide, fun _ => 1, fun _ => Or.inl rfl,
      fun k => by fin_cases k <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]⟩
  · exact ⟨![0, 2, 1, 3], by decide, fun _ => 1, fun _ => Or.inl rfl,
      fun k => by fin_cases k <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates]⟩
  · exact ⟨![1, 3, 0, 2], by decide, fun _ => 1, fun _ => Or.inl rfl,
      fun k => by fin_cases k <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]⟩
  · exact ⟨![0, 3, 2, 1], by decide, ![1, ζ, 1, ζ], fun k => by fin_cases k <;> simp,
      fun k => by fin_cases k <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates]⟩
  · exact ⟨![2, 1, 0, 3], by decide, ![1, ζ, 1, ζ], fun k => by fin_cases k <;> simp,
      fun k => by fin_cases k <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]⟩

theorem ext_eval_zeta_val {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1)
    (q : Fin 3 × Bool) :
    ∃ σ : Fin 4 → Fin 4, Function.Bijective σ ∧
      (∀ k, w (selectedColumn a (algebraMap K F z) q k) = w (a (σ k))) ∧
      ∀ k l, w (derivativeBracket D (selectedColumn a (algebraMap K F z) q) k l) = w (derivativeBracket D a (σ k) (σ l)) := by
  obtain ⟨σ, hσ, u, hu, hb⟩ := quartic_eval_zeta_ne a (algebraMap K F z) q
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hw : ∀ k, w (u k) = 1 := fun k => by
    rcases hu k with h | h
    · rw [h, map_one]
    · rw [h]
      exact val_eq_one_of_pow_eight_eq_neg_one2 w hζ
  have hD : ∀ k, D (u k) = 0 := fun k => by
    rcases hu k with h | h
    · rw [h, Derivation.map_one_eq_zero]
    · rw [h, Derivation.map_algebraMap]
  refine ⟨σ, hσ, fun k => by rw [hb, map_mul, hw, one_mul], fun k l => ?_⟩
  have e : derivativeBracket D (selectedColumn a (algebraMap K F z) q) k l = u k * u l * derivativeBracket D a (σ k) (σ l) := by
    simp only [derivativeBracket, hb, Derivation.leibniz, hD, smul_eq_mul]
    ring
  rw [e, map_mul, map_mul, hw, hw, one_mul, one_mul]

theorem max_coord_valuation_eq_of_bijective {F : Type} [Field F] (w : Valuation F Γ) (a b : Fin 4 → F)
    (σ : Fin 4 → Fin 4) (hσ : Function.Bijective σ) (hb : ∀ k, w (b k) = w (a (σ k))) :
    maxCoordValuation w b = maxCoordValuation w a := by
  unfold maxCoordValuation
  apply le_antisymm
  · exact Finset.sup_le fun k _ => by
      rw [hb]
      exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ (σ k))
  · exact Finset.sup_le fun k _ => by
      obtain ⟨j, rfl⟩ := hσ.2 k
      rw [← hb]
      exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ j)

theorem val_b_le_one {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (N : Γ) (hN : N ≠ 0) (hnA : maxCoordValuation w b = N) (h0 : w (b 0) ≤ N) (h1 : w (b 1) ≤ N)
    (h : ¬ firstPairMaxRatio w b < 1) : w (b 0) = N ∨ w (b 1) = N := by
  unfold firstPairMaxRatio at h
  rw [hnA, div_lt_one₀ (zero_lt_iff.mpr hN), not_lt] at h
  rcases max_choice (w (b 0)) (w (b 1)) with e | e
  · rw [e] at h
    exact Or.inl (le_antisymm h0 h)
  · rw [e] at h
    exact Or.inr (le_antisymm h1 h)

theorem fin4_exists_of_pairs {P : Fin 4 → Prop} (e1 : P 0 ∨ P 1) (e2 : P 0 ∨ P 2)
    (hValFactor : P 0 ∨ P 3) (hSqSq2 : P 2 ∨ P 3) (hPairOneThree2 : P 1 ∨ P 3) (hPairTwoOne : P 2 ∨ P 1) :
    ∀ k l, k ≠ l → P k ∨ P l := by
  intro k l hPermCoord
  fin_cases k <;> fin_cases l <;> simp at hPermCoord ⊢ <;> tauto

theorem dir_val_bracket_eq_normalized_bracket_sup_mul {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (a : Fin 4 → F) (hNonzero : ∀ i, a i ≠ 0)
    (i j : Fin 4) (κ : K) (hκ : S.projectedUnitValuation (algebraMap K F κ) = normalizedBracketSup D S.projectedUnitValuation a)
    (hl : S.projectedUnitValuation (derivativeBracket D a i j / (a i * a j) - algebraMap K F κ) < normalizedBracketSup D S.projectedUnitValuation a) :
    S.w d (derivativeBracket D a i j) = normalizedBracketSup D S.projectedUnitValuation a * (S.w d (a i) * S.w d (a j)) := by
  rw [← hκ] at hl
  have h2 := ext_coeff_le_bound S d hl
  have h3 := (S.w d).map_add_eq_of_lt_left h2
  rw [add_sub_cancel, dir_val_algebra_map_eq_projected, hκ] at h3
  have e : derivativeBracket D a i j = derivativeBracket D a i j / (a i * a j) * (a i * a j) :=
    (div_mul_cancel₀ _ (mul_ne_zero (hNonzero i) (hNonzero j))).symm
  rw [e, map_mul, h3, map_mul]

theorem step_pair_bound (translationBound2 : DyadicOcticApproximationBounds) (choiceAxiom : Choice) (nondegeneracy4 : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X) (ho : IsSelectionBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) (hB : X ^ 2 = normalizedBracketSup D S.projectedUnitValuation a ^ 4)
    (hO : ¬ ∀ i j, S.projectedUnitValuation (a i - a j) < maxCoordValuation S.projectedUnitValuation a)
    (hK : (∃ c : K, S.projectedUnitValuation (algebraMap K F c) = 1 ∧ S.projectedUnitValuation (algebraMap K F c - 1) = 1 ∧
      S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4 ∧
      S.projectedUnitValuation ((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) < maxCoordValuation S.projectedUnitValuation a ^ 4) ∧
    (∀ i j, i ≠ j → S.projectedUnitValuation (a i) = maxCoordValuation S.projectedUnitValuation a → S.projectedUnitValuation (a j) = maxCoordValuation S.projectedUnitValuation a → ∃ κ : K,
      S.projectedUnitValuation (algebraMap K F κ) = normalizedBracketSup D S.projectedUnitValuation a ∧
      S.projectedUnitValuation (derivativeBracket D a i j / (a i * a j) - algebraMap K F κ) < normalizedBracketSup D S.projectedUnitValuation a))
    (hF : ∀ d q, ¬ firstPairMaxRatio (S.w d) (selectedColumn a (algebraMap K F z) q) < 1) :
    ∀ d q, ¬ IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) q) := by
  intro d q0 hDiffNeZero2
  have hNonzero : ∀ i, a i ≠ 0 := hs.ne
  have hX : X ≠ 0 := ht.1.1
  have hFactorNeZero10 : normalizedBracketSup D S.projectedUnitValuation a ≠ 0 := by
    intro h0
    apply hX
    have : X ^ 2 = 0 := by rw [hB, h0]; simp
    exact pow_eq_zero_iff (by norm_num) |>.mp this
  have hN : maxCoordValuation (S.w d) a ≠ 0 := by
    intro h0
    have : S.w d (a 0) ≤ maxCoordValuation (S.w d) a :=
      Finset.le_sup (f := fun i => S.w d (a i)) (Finset.mem_univ 0)
    rw [h0] at this
    exact hNonzero 0 (by simpa using le_antisymm this zero_le)
  have hsub : ∀ k, S.projectedUnitValuation (a k) ≠ maxCoordValuation S.projectedUnitValuation a → S.w d (a k) ≠ maxCoordValuation (S.w d) a := by
    intro k hk
    obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.projectedUnitValuation (a i))
    have h1 : S.projectedUnitValuation (a k) < S.projectedUnitValuation (a m) := by
      rw [← hm]
      exact lt_of_le_of_ne (Finset.le_sup (f := fun i => S.projectedUnitValuation (a i)) (Finset.mem_univ k)) hk
    have h2 := ext_coeff_le_bound S d h1
    exact ne_of_lt (lt_of_lt_of_le h2
      (Finset.le_sup (f := fun i => S.w d (a i)) (Finset.mem_univ m)))
  have hG : ∀ q, S.w d (selectedColumn a (algebraMap K F z) q 0) = maxCoordValuation (S.w d) a ∨
      S.w d (selectedColumn a (algebraMap K F z) q 1) = maxCoordValuation (S.w d) a := by
    intro q
    obtain ⟨σ, hσ, hwb, -⟩ := ext_eval_zeta_val D (S.w d) a z hz q
    have hnA := max_coord_valuation_eq_of_bijective (S.w d) a _ σ hσ hwb
    refine val_b_le_one (S.w d) _ _ hN hnA ?_ ?_ (hF d q)
    · rw [hwb]
      exact Finset.le_sup (f := fun i => S.w d (a i)) (Finset.mem_univ _)
    · rw [hwb]
      exact Finset.le_sup (f := fun i => S.w d (a i)) (Finset.mem_univ _)
  have hzUnit : S.w d (algebraMap K F z) = 1 :=
    val_eq_one_of_pow_eight_eq_neg_one2 _ (by rw [← map_pow, hz, map_neg, map_one])
  have hOneOfPairMax : ∀ k l, k ≠ l → S.w d (a k) = maxCoordValuation (S.w d) a ∨ S.w d (a l) = maxCoordValuation (S.w d) a := by
    have e1 := hG (0, false)
    have e2 := hG (1, false)
    have hValFactor := hG (2, false)
    have hSqSq2 := hG (0, true)
    have hPairOneThree2 := hG (1, true)
    have hPairTwoOne := hG (2, true)
    simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, hzUnit] at e1 e2 hValFactor hSqSq2 hPairOneThree2 hPairTwoOne
    exact fin4_exists_of_pairs (P := fun i => S.w d (a i) = maxCoordValuation (S.w d) a) e1 e2 hValFactor hSqSq2 hPairOneThree2 hPairTwoOne
  have hPairMaxCase : ∀ i j, i ≠ j → S.w d (a i) = maxCoordValuation (S.w d) a → S.w d (a j) = maxCoordValuation (S.w d) a →
      normalizedBracketSup D S.projectedUnitValuation a * maxCoordValuation (S.w d) a ^ 2 ≤ S.w d (derivativeBracket D a i j) := by
    intro i j hij hi hj
    have hiMax : S.projectedUnitValuation (a i) = maxCoordValuation S.projectedUnitValuation a := by
      by_contra h
      exact hsub i h hi
    have hj0 : S.projectedUnitValuation (a j) = maxCoordValuation S.projectedUnitValuation a := by
      by_contra h
      exact hsub j h hj
    obtain ⟨κ, hκ, hl⟩ := hK.2 i j hij hiMax hj0
    rw [dir_val_bracket_eq_normalized_bracket_sup_mul S d a hNonzero i j κ hκ hl, hi, hj, sq]
  have hLowerBound : ∀ q, normalizedBracketSup D S.projectedUnitValuation a ≤ normalizedBracketPairMax D (S.w d) (selectedColumn a (algebraMap K F z) q) := by
    intro q
    obtain ⟨σ, hσ, hwb, hComboBound⟩ := ext_eval_zeta_val D (S.w d) a z hz q
    have hnA := max_coord_valuation_eq_of_bijective (S.w d) a _ σ hσ hwb
    have hnn : normalizedBracketPairMax D (S.w d) (selectedColumn a (algebraMap K F z) q) =
        max (S.w d (derivativeBracket D a (σ 0) (σ 1))) (S.w d (derivativeBracket D a (σ 2) (σ 3))) / maxCoordValuation (S.w d) a ^ 2 := by
      unfold normalizedBracketPairMax
      rw [hnA, hComboBound, hComboBound]
    rw [hnn, le_div_iff₀ (zero_lt_iff.mpr (pow_ne_zero 2 hN))]
    by_cases hComboFirstLe : S.w d (a (σ 0)) = maxCoordValuation (S.w d) a ∧ S.w d (a (σ 1)) = maxCoordValuation (S.w d) a
    · exact le_trans (hPairMaxCase _ _ (hσ.1.ne (by decide)) hComboFirstLe.1 hComboFirstLe.2) (le_max_left _ _)
    · have hx : ∃ x, ¬ S.w d (a x) = maxCoordValuation (S.w d) a ∧ x ≠ σ 2 ∧ x ≠ σ 3 := by
        by_cases h0 : S.w d (a (σ 0)) = maxCoordValuation (S.w d) a
        · exact ⟨σ 1, fun h => hComboFirstLe ⟨h0, h⟩, hσ.1.ne (by decide), hσ.1.ne (by decide)⟩
        · exact ⟨σ 0, h0, hσ.1.ne (by decide), hσ.1.ne (by decide)⟩
      obtain ⟨x, hx, hx2, hx3⟩ := hx
      have h2 := (hOneOfPairMax x (σ 2) hx2).resolve_left hx
      have h3 := (hOneOfPairMax x (σ 3) hx3).resolve_left hx
      exact le_trans (hPairMaxCase _ _ (hσ.1.ne (by decide)) h2 h3) (le_max_right _ _)
  have h : ∃ q, IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) q) := ⟨q0, hDiffNeZero2⟩
  have hq := h.choose_spec
  set b := selectedColumn a (algebraMap K F z) h.choose with hbDef
  have hxi : selectedPrimaryBoundSquared D (S.w d) (S.δ d) a (algebraMap K F z) = primaryBoundSquared D (S.w d) (S.δ d) b := by
    unfold selectedPrimaryBoundSquared
    rw [dif_pos h]
  unfold IsAdmissibleBlock at hq
  rw [if_neg (hF d h.choose)] at hq
  have hlt : normalizedBracketPairMax D (S.w d) b < normalizedBracketSup D (S.w d) b := hq.2.2.1
  have hz2 : (normalizedBracketPairMax D (S.w d) b * normalizedBracketSup D (S.w d) b) ^ 2 ≤ primaryBoundSquared D (S.w d) (S.δ d) b := by
    unfold primaryBoundSquared
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hRadiusLe : primaryBoundSquared D (S.w d) (S.δ d) b ≤ normalizedBracketSup D S.projectedUnitValuation a ^ 4 := by
    rw [← hxi, ← hB]
    exact ht.1.2.2.2 d
  have hk := hLowerBound h.choose
  have hpos : 0 < normalizedBracketSup D S.projectedUnitValuation a := zero_lt_iff.mpr hFactorNeZero10
  have hm : normalizedBracketSup D S.projectedUnitValuation a * normalizedBracketSup D S.projectedUnitValuation a < normalizedBracketPairMax D (S.w d) b * normalizedBracketSup D (S.w d) b :=
    calc normalizedBracketSup D S.projectedUnitValuation a * normalizedBracketSup D S.projectedUnitValuation a ≤ normalizedBracketPairMax D (S.w d) b * normalizedBracketSup D S.projectedUnitValuation a :=
          mul_le_mul_of_nonneg_right hk zero_le
      _ < normalizedBracketPairMax D (S.w d) b * normalizedBracketSup D (S.w d) b :=
        mul_lt_mul_of_pos_left (lt_of_le_of_lt hk hlt) (lt_of_lt_of_le hpos hk)
  have hScaledEq7 := pow_lt_pow_left₀ hm zero_le (n := 2) (by norm_num)
  rw [← sq, ← pow_mul] at hScaledEq7
  exact absurd (lt_of_lt_of_le hScaledEq7 (le_trans hz2 hRadiusLe)) (lt_irrefl _)

theorem le_of_dim_le {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hle : γ ≤ γ') :
    size2 γ ≤ size2 γ' := by
  have e : γ ≤ γ' ↔ toLex (size2 γ, -secondaryOrder γ) ≤ toLex (size2 γ', -secondaryOrder γ') := by
    conv_lhs => rw [eq_coe_of_add_dim_neg_valuation_order2 h, eq_coe_of_add_dim_neg_valuation_order2 h']
    rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  rcases Prod.Lex.toLex_le_toLex.mp (e.mp hle) with h1 | ⟨h2, -⟩
  · exact h1.le
  · exact h2.le

theorem lt_of_dim_lt_both {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : size2 γ < size2 γ') :
    γ < γ' :=
  lt_of_not_ge fun hle => absurd (le_of_dim_le h' h hle) (not_le.mpr hl)

theorem ext_final_val_le {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0)
    (hle : S.w d g ≤ S.w d h) : S.projectedUnitValuation g ≤ S.projectedUnitValuation h := by
  have hg0 : S.projectedUnitValuation g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have hValNeZero19 : S.projectedUnitValuation h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  have hl : size2 (S.projectedUnitValuation g) ≤ size2 (S.projectedUnitValuation h) := by
    rw [← S.size d g, ← S.size d h]
    exact le_of_dim_le ((Valuation.ne_zero_iff _).mpr hg)
      ((Valuation.ne_zero_iff _).mpr hh) hle
  rcases hl.lt_or_eq with hl | hl
  · exact (lt_of_dim_lt_both hg0 hValNeZero19 hl).le
  · exact (eq_of_dim_eq_of_valuation_order_eq8 hg0 hValNeZero19 hl (by rw [S.real2, S.real2])).le

theorem ext_final_val_lt {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0)
    (hlt : S.projectedUnitValuation g < S.projectedUnitValuation h) : S.w d g < S.w d h := by
  have hg0 : S.projectedUnitValuation g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have hValNeZero19 : S.projectedUnitValuation h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  have hl : size2 (S.projectedUnitValuation g) < size2 (S.projectedUnitValuation h) := by
    rcases (le_of_dim_le hg0 hValNeZero19 hlt.le).lt_or_eq with hl | hl
    · exact hl
    · exact absurd (eq_of_dim_eq_of_valuation_order_eq8 hg0 hValNeZero19 hl (by rw [S.real2, S.real2])) hlt.ne
  apply lt_of_dim_lt_both ((Valuation.ne_zero_iff _).mpr hg)
    ((Valuation.ne_zero_iff _).mpr hh)
  rw [S.size d g, S.size d h]
  exact hl

theorem ext_final_root_unique {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (i : Fin 4) (hi : S.w d (a i) = maxCoordValuation (S.w d) a) : S.projectedUnitValuation (a i) = maxCoordValuation S.projectedUnitValuation a := by
  apply le_antisymm (Finset.le_sup (f := fun k => S.projectedUnitValuation (a k)) (Finset.mem_univ i))
  apply Finset.sup_le
  intro k _
  apply ext_final_val_le S d (ha k) (ha i)
  rw [hi]
  exact Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ k)

theorem val_a_final_le {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (i j : Fin 4) (h : maxCoordValuation w a ≤ max (w (a i)) (w (a j))) :
    w (a i) = maxCoordValuation w a ∨ w (a j) = maxCoordValuation w a := by
  have hi : w (a i) ≤ maxCoordValuation w a := Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ i)
  have hj : w (a j) ≤ maxCoordValuation w a := Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ j)
  rcases max_choice (w (a i)) (w (a j)) with e | e
  · rw [e] at h
    exact Or.inl (le_antisymm hi h)
  · rw [e] at h
    exact Or.inr (le_antisymm hj h)

theorem val_a_final_lt {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (ha : a 0 ≠ 0) (h : ¬ firstPairMaxRatio w a < 1) : maxCoordValuation w a ≤ max (w (a 0)) (w (a 1)) := by
  have hpos : 0 < maxCoordValuation w a :=
    lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr ha))
      (Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ 0))
  unfold firstPairMaxRatio at h
  rw [div_lt_one₀ hpos] at h
  exact not_lt.mp h

theorem max_coord_valuation_le_swap_pairs {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) :
    maxCoordValuation w a ≤ maxCoordValuation w (swapPairs3 a) := by
  apply Finset.sup_le
  intro k _
  have e : a k = swapPairs3 a (k + 2) := by fin_cases k <;> rfl
  rw [e]
  exact Finset.le_sup (f := fun k => w (swapPairs3 a k)) (Finset.mem_univ _)

theorem ext_final_root_exists {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (X : Γ) (ha : ∀ i, a i ≠ 0)
    (hB : X ^ 2 = normalizedBracketSup D S.projectedUnitValuation a ^ 4)
    (hK : ∀ i j, i ≠ j → S.projectedUnitValuation (a i) = maxCoordValuation S.projectedUnitValuation a → S.projectedUnitValuation (a j) = maxCoordValuation S.projectedUnitValuation a → ∃ κ : K,
      S.projectedUnitValuation (algebraMap K F κ) = normalizedBracketSup D S.projectedUnitValuation a ∧
      S.projectedUnitValuation (derivativeBracket D a i j / (a i * a j) - algebraMap K F κ) < normalizedBracketSup D S.projectedUnitValuation a)
    (d : S.Dir) (i j : Fin 4) (hij : i ≠ j) (hi : S.w d (a i) = maxCoordValuation (S.w d) a)
    (hj : S.w d (a j) = maxCoordValuation (S.w d) a) : X ^ 2 ≤ normalizedBracketSup D (S.w d) a ^ 4 := by
  rw [hB]
  apply pow_le_pow_left'
  obtain ⟨κ, hκ, hr⟩ :=
    hK i j hij (ext_final_root_unique S d a ha i hi) (ext_final_root_unique S d a ha j hj)
  by_cases hKappaVal4 : algebraMap K F κ = 0
  · rw [← hκ, hKappaVal4, map_zero]
    exact zero_le
  have hKappaEq : S.w d (algebraMap K F κ) = S.projectedUnitValuation (algebraMap K F κ) :=
    eq_of_dim_eq_of_valuation_order_eq8 ((Valuation.ne_zero_iff _).mpr hKappaVal4) ((Valuation.ne_zero_iff _).mpr hKappaVal4)
      (S.size d _) (by rw [S.const, S.real2])
  have hwr : S.w d (derivativeBracket D a i j / (a i * a j)) = S.w d (algebraMap K F κ) := by
    apply Valuation.map_eq_of_sub_lt
    by_cases hz : derivativeBracket D a i j / (a i * a j) - algebraMap K F κ = 0
    · rw [hz, map_zero]
      exact zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hKappaVal4)
    · exact ext_final_val_lt S d hz hKappaVal4 (by rw [hκ]; exact hr)
  have hComboBound : derivativeBracket D a i j = derivativeBracket D a i j / (a i * a j) * (a i * a j) :=
    (div_mul_cancel₀ _ (mul_ne_zero (ha i) (ha j))).symm
  have hN : maxCoordValuation (S.w d) a ≠ 0 := hi ▸ (Valuation.ne_zero_iff _).mpr (ha i)
  rw [← hκ, ← hKappaEq, ← hwr]
  unfold normalizedBracketSup
  rw [le_div_iff₀ (zero_lt_iff.mpr (pow_ne_zero 2 hN))]
  calc S.w d (derivativeBracket D a i j / (a i * a j)) * maxCoordValuation (S.w d) a ^ 2 = S.w d (derivativeBracket D a i j) := by
        rw [hComboBound, map_mul, map_mul, hi, hj, sq, div_mul_cancel₀ _ (mul_ne_zero (ha i) (ha j))]
    _ ≤ _ := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (derivativeBracket D a q.1 q.2))
        (Finset.mem_univ (i, j))

theorem step_final_bound (translationBound2 : DyadicOcticApproximationBounds) (choiceAxiom : Choice) (nondegeneracy4 : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X) (ho : IsSelectionBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) (hB : X ^ 2 = normalizedBracketSup D S.projectedUnitValuation a ^ 4)
    (hO : ¬ ∀ i j, S.projectedUnitValuation (a i - a j) < maxCoordValuation S.projectedUnitValuation a)
    (hK : (∃ c : K, S.projectedUnitValuation (algebraMap K F c) = 1 ∧ S.projectedUnitValuation (algebraMap K F c - 1) = 1 ∧
      S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) = maxCoordValuation S.projectedUnitValuation a ^ 4 ∧
      S.projectedUnitValuation ((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) < maxCoordValuation S.projectedUnitValuation a ^ 4) ∧
    (∀ i j, i ≠ j → S.projectedUnitValuation (a i) = maxCoordValuation S.projectedUnitValuation a → S.projectedUnitValuation (a j) = maxCoordValuation S.projectedUnitValuation a → ∃ κ : K,
      S.projectedUnitValuation (algebraMap K F κ) = normalizedBracketSup D S.projectedUnitValuation a ∧
      S.projectedUnitValuation (derivativeBracket D a i j / (a i * a j) - algebraMap K F κ) < normalizedBracketSup D S.projectedUnitValuation a))
    (hF : ∀ d q, ¬ firstPairMaxRatio (S.w d) (selectedColumn a (algebraMap K F z) q) < 1)
    (hG : ∀ d q, ¬ IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) q)) :
    ∀ d, X ^ 2 ≤ normalizedBracketSup D (S.w d) a ^ 4 := by
  intro d
  have ha := hs.ne
  have e0 : selectedColumn a (algebraMap K F z) (0, false) = a := by simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates]
  have e1 : selectedColumn a (algebraMap K F z) (0, true) = swapPairs3 a := by simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates]
  have hComboFirstLe := hF d (0, false)
  have h23 := hF d (0, true)
  rw [e0] at hComboFirstLe
  rw [e1] at h23
  have hPairZeroOne3 := val_a_final_le (S.w d) a 0 1 (val_a_final_lt (S.w d) a (ha 0) hComboFirstLe)
  have hPairTwoThree : S.w d (a 2) = maxCoordValuation (S.w d) a ∨ S.w d (a 3) = maxCoordValuation (S.w d) a := by
    apply val_a_final_le (S.w d) a 2 3
    exact le_trans (max_coord_valuation_le_swap_pairs (S.w d) a)
      (val_a_final_lt (S.w d) (swapPairs3 a) (ha 2) h23)
  have st := ext_final_root_exists S a X ha hB hK.2 d
  rcases hPairZeroOne3 with h0 | h0 <;> rcases hPairTwoThree with h2 | h2
  · exact st 0 2 (by decide) h0 h2
  · exact st 0 3 (by decide) h0 h2
  · exact st 1 2 (by decide) h0 h2
  · exact st 1 3 (by decide) h0 h2

end main_frame_reduction

theorem main_frame_reduction : Hypotheses2 SegmentOutputsTransfer := by
  intro translationBound2 choiceAxiom nondegeneracy4 K F _ _ _ _ _ D S a z X hz hs ht ho
  have hA := main_frame_reduction.step_height_bound translationBound2 choiceAxiom nondegeneracy4 D S a z X hz hs ht ho
  have hB := main_frame_reduction.step_coeff_bound translationBound2 choiceAxiom nondegeneracy4 D S a z X hz hs ht ho hA
  have key : (∀ d q, ¬ firstPairMaxRatio (S.w d) (selectedColumn a (algebraMap K F z) q) < 1) ∧
      (∀ d, ¬ ∃ q, IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) q)) ∧
      ∀ d, X ^ 2 ≤ normalizedBracketSup D (S.w d) a ^ 4 := by
    by_cases hO : ∀ i j, S.projectedUnitValuation (a i - a j) < maxCoordValuation S.projectedUnitValuation a
    · have hC := main_frame_reduction.step_disc_bound translationBound2 choiceAxiom nondegeneracy4 D S a z X hz hs ht ho hA hB hO
      have hD := main_frame_reduction.step_char_bound translationBound2 choiceAxiom nondegeneracy4 D S a z X hz hs ht ho hA hB hO hC
      exact ⟨hC, fun d ⟨q, hq⟩ => (hD d).1 q hq, fun d => (hD d).2⟩
    · have hK := main_frame_reduction.step_e_le_bound translationBound2 choiceAxiom nondegeneracy4 D S a z X hz hs ht ho hA hB hO
      have hF := main_frame_reduction.step_coeff_lt_bound translationBound2 choiceAxiom nondegeneracy4 D S a z X hz hs ht ho hA hO hK.1
      have hG := main_frame_reduction.step_pair_bound translationBound2 choiceAxiom nondegeneracy4 D S a z X hz hs ht ho hA hB hO hK hF
      have hH := main_frame_reduction.step_final_bound translationBound2 choiceAxiom nondegeneracy4 D S a z X hz hs ht ho hA hB hO hK hF hG
      exact ⟨hF, fun d ⟨q, hq⟩ => hG d q hq, hH⟩
  intro d
  refine main_frame_reduction.segment_outputs_of_top_no_admissible_block S a _ X ht key.2.1 (fun d => ?_) d
  have h2 : ¬ ∃ q, firstPairMaxRatio (S.w d) (selectedColumn a (algebraMap K F z) q) < 1 := fun ⟨q, hq⟩ => key.1 d q hq
  unfold selectedPrimaryBoundSquared
  rw [dif_neg (key.2.1 d), dif_neg h2]
  exact le_trans (key.2.2 d) (pow_le_pow_left' (le_max_left _ _) 4)

end ArithmeticCore.OcticBounds
