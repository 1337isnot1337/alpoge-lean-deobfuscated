/- Reading edition
Develops valuation estimates over field extensions, with lexicographic value-group
comparisons, characteristic-p and characteristic-zero cases, and quartic coefficient
identities, then combines them to construct an octic with a unique singular root.
-/

import P.Arithmetic.O.OcticFourTermFinitenessAssembly

noncomputable section

namespace ArithmeticCore.ExistsOcticWithUniqueSingularRoot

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
    {D : Derivation K F F} (S : DirectionalValuationSystem p K F D) (Y : Γ) (hY : Y ≠ 0) (reduction_main2 : secondaryOrder Y = 0)
    (f : S.Dir → Γ) (hfNeZero2 : ∀ d, f d ≠ 0) (hf : ∀ d, f d ≤ Y) (hlg : ∀ d, size2 (f d) = size2 Y)
    (g : F) (hg0 : g ≠ 0) (hgl : size2 (S.projectedUnitValuation g) = size2 Y) (hg : ∀ d, S.w d g ≤ f d) (d : S.Dir) :
    f d = Y := by
  have hw0 : ∀ d, S.w d g ≠ 0 := fun d => by simpa using hg0
  have hwl : ∀ d, size2 (S.w d g) = size2 (f d) := fun d => by rw [S.size, hgl, hlg]
  have h1 : ∀ d, 0 ≤ secondaryOrder (f d) := fun d => by
    have := (le_iff_valuation_order_ge_of_dim_eq2 (hfNeZero2 d) hY (hlg d)).mp (hf d); omega
  have h2 : ∀ d, secondaryOrder (f d) ≤ secondaryOrder (S.w d g) := fun d => (le_iff_valuation_order_ge_of_dim_eq2 (hw0 d) (hfNeZero2 d) (hwl d)).mp (hg d)
  have h3 := valuation_order_eq_zero_of_forall_nonneg S g (fun d => le_trans (h1 d) (h2 d)) d
  exact eq_of_dim_eq_of_valuation_order_eq8 (hfNeZero2 d) hY (hlg d) (by have := h1 d; have := h2 d; omega)

theorem segment_outputs_of_top_no_admissible_block {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (ζ : F) (X : Γ) (ht : Top S a ζ X)
    (hR : ∀ d, ¬ ∃ q, IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a ζ q))
    (hx : ∀ d, X ^ 2 ≤ selectedPrimaryBoundSquared D (S.w d) (S.δ d) a ζ) (d : S.Dir) :
    IsSelectionBound D (S.w d) (S.δ d) a ζ X :=
  ⟨hR d, le_antisymm (ht.1.2.2.2 d) (hx d), ht.2.2.2 d⟩


theorem val_const_mul_le {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    n746359 w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  unfold n746359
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

theorem val_coeff_le_max {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F)
    (hζ : w ζ = 1) (q : Fin 3 × Bool) : n746359 w (selectedColumn a ζ q) = n746359 w a := by
  obtain ⟨σ, τ, c, hστ, hc, hb⟩ := quartic_eval_zeta_expand a ζ q
  have hw : ∀ i, w (selectedColumn a ζ q i) = w (a (σ i)) := fun i => by
    rw [hb, map_mul]
    rcases hc i with h | h <;> simp [h, hζ]
  unfold n746359
  apply le_antisymm
  · exact Finset.sup_le fun i _ =>
      (hw i).trans_le (Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ _))
  · refine Finset.sup_le fun i _ => ?_
    rw [← hστ i, ← hw]
    exact Finset.le_sup (f := fun i => w (selectedColumn a ζ q i)) (Finset.mem_univ _)

theorem alg_coeff_val_le_one {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (z : K) (hζ : w (algebraMap K F z) = 1)
    (q : Fin 3 × Bool) : f670928 D w (selectedColumn a (algebraMap K F z) q) = f670928 D w a := by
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
  unfold f670928
  rw [val_coeff_le_max w a _ hζ q]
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

theorem alg_root_val_lt_one {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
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
    (h2 : w (b 2) = n) (h3 : w (b 3) = n) (hHalfBound : w (derivativeBracket D b 0 2) ≤ m) (hCubeLe : w (derivativeBracket D b 1 3) ≤ m)
    (i j : Fin 4) : w (derivativeBracket D b i j) ≤ m := by
  have hn : 0 < n := lt_of_le_of_lt zero_le hμ
  have hSeventhNonzero : 0 < n ^ 7 := pow_pos hn 7
  have hMuPowLe : μ ^ 7 ≤ n ^ 7 := pow_le_pow_left' hμ.le 7
  have hS : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) - b 1 ^ 7 * D (b 1) - b 2 ^ 7 * D (b 2) = 0 := by
    have hd := congrArg D heq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, Nat.reduceSub] at hd
    have hDerivAux11 : (8 : F) * (b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) - b 1 ^ 7 * D (b 1) -
        b 2 ^ 7 * D (b 2)) = 0 := by
      push_cast at hd
      linear_combination hd
    exact (mul_eq_zero.mp hDerivAux11).resolve_left hMulLe33
  have hrZeroCond : b 3 ^ 7 * derivativeBracket D b 0 3 = b 1 ^ 7 * derivativeBracket D b 0 1 + b 2 ^ 7 * derivativeBracket D b 0 2 := by
    unfold derivativeBracket; linear_combination b 0 * hS - D (b 0) * heq
  have r1 : b 2 ^ 7 * derivativeBracket D b 1 2 = b 0 ^ 7 * derivativeBracket D b 1 0 + b 3 ^ 7 * derivativeBracket D b 1 3 := by
    unfold derivativeBracket; linear_combination -(b 1) * hS + D (b 1) * heq
  have r2 : b 3 ^ 7 * derivativeBracket D b 2 3 = b 1 ^ 7 * derivativeBracket D b 2 1 - b 0 ^ 7 * derivativeBracket D b 2 0 := by
    unfold derivativeBracket; linear_combination b 2 * hS - D (b 2) * heq
  have selectByKeyOrder : b 2 * derivativeBracket D b 0 1 = b 0 * derivativeBracket D b 2 1 - b 1 * derivativeBracket D b 2 0 := by
    unfold derivativeBracket; ring
  have hp : ∀ i j, w (derivativeBracket D b j i) = w (derivativeBracket D b i j) := fun i j => by
    rw [alg_root_val_lt_one, Valuation.map_neg]
  have hs : ∀ i j, w (derivativeBracket D b i j) ≤ m → w (derivativeBracket D b j i) ≤ m := fun i j h => by rw [hp]; exact h
  have e1 : n ^ 7 * w (derivativeBracket D b 1 2) ≤ max (μ ^ 7 * w (derivativeBracket D b 0 1)) (n ^ 7 * m) := by
    have h := congrArg w r1
    rw [map_mul, map_pow, h2] at h
    rw [h]
    refine (Valuation.map_add _ _ _).trans (max_le_max ?_ ?_)
    · rw [map_mul, map_pow, hp 0 1]; exact mul_le_mul_left (pow_le_pow_left' h0 7) _
    · rw [map_mul, map_pow, h3]; exact mul_le_mul_right hCubeLe _
  have e2 : n * w (derivativeBracket D b 0 1) ≤ μ * max (w (derivativeBracket D b 1 2)) m := by
    have h := congrArg w selectByKeyOrder
    rw [map_mul, h2] at h
    rw [h]
    refine (Valuation.map_sub _ _ _).trans ?_
    rw [map_mul, map_mul, hp 1 2, hp 0 2, mul_max]
    exact max_le_max (mul_le_mul' h0 le_rfl) (mul_le_mul' h1 hHalfBound)
  have hPair2 : w (derivativeBracket D b 0 1) ≤ m := by
    by_contra hc
    push Not at hc
    have h12 : w (derivativeBracket D b 1 2) ≤ w (derivativeBracket D b 0 1) := by
      have h : n ^ 7 * w (derivativeBracket D b 1 2) ≤ n ^ 7 * w (derivativeBracket D b 0 1) :=
        e1.trans (max_le (mul_le_mul_left hMuPowLe _) (mul_le_mul_right hc.le _))
      exact le_of_mul_le_mul_left h hSeventhNonzero
    have hp0 : 0 < w (derivativeBracket D b 0 1) := lt_of_le_of_lt zero_le hc
    have h : n * w (derivativeBracket D b 0 1) ≤ μ * w (derivativeBracket D b 0 1) :=
      e2.trans (mul_le_mul_right (max_le h12 hc.le) _)
    exact absurd h (not_le.mpr (mul_lt_mul_of_pos_right hμ hp0))
  have h12 : w (derivativeBracket D b 1 2) ≤ m := by
    have h : n ^ 7 * w (derivativeBracket D b 1 2) ≤ n ^ 7 * m :=
      e1.trans (max_le (mul_le_mul' hMuPowLe hPair2) le_rfl)
    exact le_of_mul_le_mul_left h hSeventhNonzero
  have hLt03 : w (derivativeBracket D b 0 3) ≤ m := by
    have h := congrArg w hrZeroCond
    rw [map_mul, map_pow, h3] at h
    have h' : n ^ 7 * w (derivativeBracket D b 0 3) ≤ n ^ 7 * m := by
      rw [h]
      refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
      · rw [map_mul, map_pow]; exact mul_le_mul' ((pow_le_pow_left' h1 7).trans hMuPowLe) hPair2
      · rw [map_mul, map_pow, h2]; exact mul_le_mul_right hHalfBound _
    exact le_of_mul_le_mul_left h' hSeventhNonzero
  have h23 : w (derivativeBracket D b 2 3) ≤ m := by
    have h := congrArg w r2
    rw [map_mul, map_pow, h3] at h
    have h' : n ^ 7 * w (derivativeBracket D b 2 3) ≤ n ^ 7 * m := by
      rw [h]
      refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
      · rw [map_mul, map_pow, hp 1 2]; exact mul_le_mul' ((pow_le_pow_left' h1 7).trans hMuPowLe) h12
      · rw [map_mul, map_pow, hp 0 2]; exact mul_le_mul' ((pow_le_pow_left' h0 7).trans hMuPowLe) hHalfBound
    exact le_of_mul_le_mul_left h' hSeventhNonzero
  have hd : ∀ i, w (derivativeBracket D b i i) ≤ m := fun i => by simp [derivativeBracket]
  fin_cases i <;> fin_cases j <;>
    first
    | exact hd _ | exact hPair2 | exact h12 | exact hLt03 | exact h23 | exact hHalfBound | exact hCubeLe
    | exact hs _ _ hPair2 | exact hs _ _ h12 | exact hs _ _ hLt03 | exact hs _ _ h23
    | exact hs _ _ hHalfBound | exact hs _ _ hCubeLe

theorem gamma_chain_mul_lt (t X M T p rho_inv_mul_rho hBound2_2 A B : Γ) (ht : t < 1) (hM : M < 1) (hX : X ≠ 0)
    (hx : max (p * T) (rho_inv_mul_rho ^ 2) = X) (hR : ¬ (p < M * T ∧ rho_inv_mul_rho < M * T))
    (h1 : rho_inv_mul_rho ^ 2 ≤ max (t * X) (M * T * p)) (h2 : hBound2_2 ^ 2 ≤ max (t * X) (M * T * p))
    (hA : A * p ≤ max (t * X) (max (M ^ 7 * hBound2_2 ^ 2) (M ^ 9 * T ^ 2)))
    (hB : B * p ≤ max (t * X) (max (M ^ 7 * rho_inv_mul_rho ^ 2) (M ^ 9 * T ^ 2)))
    (hT : T ≤ max A B) : False := by
  have hXZero : 0 < X := zero_lt_iff.mpr hX
  have htX : t * X < X := mul_lt_of_lt_one_left hXZero ht
  have hlt : ∀ (k : ℕ) (y : Γ), k ≠ 0 → y ≤ X → M ^ k * y < X := fun k y hk hy =>
    lt_of_le_of_lt (mul_le_mul_right hy _) (mul_lt_of_lt_one_left hXZero (pow_lt_one' hM hk))
  have hpT : p * T ≤ X := hx ▸ le_max_left _ _
  have hMTPBound : M * T * p < X := by
    have h := hlt 1 (p * T) one_ne_zero hpT
    rwa [pow_one, mul_comm p T, ← mul_assoc] at h
  have hHalfBound : rho_inv_mul_rho ^ 2 < X := lt_of_le_of_lt h1 (max_lt htX hMTPBound)
  have hCubeLe : hBound2_2 ^ 2 < X := lt_of_le_of_lt h2 (max_lt htX hMTPBound)
  have hXe : p * T = X := by
    rcases max_choice (p * T) (rho_inv_mul_rho ^ 2) with h | h
    · rw [h] at hx; exact hx
    · rw [h] at hx; exact absurd hx (ne_of_lt hHalfBound)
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
        (hlt 7 _ (by norm_num) hHalfBound.le)
  have hpAux2 : p * A < X := by
    rw [mul_comm]
    exact lt_of_le_of_lt hA (max_lt htX (max_lt (hlt 7 _ (by norm_num) hCubeLe.le) hc))
  have hMonic : p * B < X := by
    rw [mul_comm]
    exact lt_of_le_of_lt hB (max_lt htX (max_lt (hlt 7 _ (by norm_num) hHalfBound.le) hc))
  have h : p * T < X := by
    refine lt_of_le_of_lt (mul_le_mul_right hT p) ?_
    rw [mul_max]
    exact max_lt hpAux2 hMonic
  exact absurd hXe (ne_of_lt h)

theorem discriminant_val_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) : m768693 D δ ![b 2, b 3, b 0, b 1] 0 = m768693 D δ b 2 := by
  simp only [m768693]
  congr 1
  simp only [deletedRowDerivativeMinor, Matrix.det_fin_three]
  simp [Fin.succAbove]
  ring

theorem derivative_val_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) : m768693 D δ ![b 3, b 2, b 1, b 0] 0 = - m768693 D δ b 3 := by
  simp only [m768693, deletedRowDerivativeMinor, Matrix.det_fin_three]
  simp [Fin.succAbove]
  ring

theorem singular_root_val_eq {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) : m768693 D δ ![b 1, b 0, b 3, b 2] 2 = - m768693 D δ b 3 := by
  simp only [m768693, deletedRowDerivativeMinor, Matrix.det_fin_three]
  simp [Fin.succAbove]
  ring

theorem singular_root_unique {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (X : Γ)
    (hs : NondegenerateSolution D b) (hMulLe33 : (8 : F) ≠ 0) (ht : w 2 < 1) (hX : X ≠ 0) (hM : e721402 w b < 1)
    (hR : ¬ IsAdmissibleBlock D w δ b) (hx : max (normalizedFirstMinor D w b * f670928 D w b) (normalizedCubicMinor D w δ b 2 ^ 2) = X)
    (hn : chartBoundSup D w δ b ≤ w 2 * X) : False := by
  obtain ⟨heq, hNonzero, -, -⟩ := hs
  have hb : ∀ i, w (b i) ≠ 0 := fun i => (Valuation.ne_zero_iff w).mpr (hNonzero i)
  obtain ⟨n, hnA⟩ : ∃ n, n746359 w b = n := ⟨_, rfl⟩
  obtain ⟨μ, hLogEq9⟩ : ∃ μ, max (w (b 0)) (w (b 1)) = μ := ⟨_, rfl⟩
  have h0 : w (b 0) ≤ μ := hLogEq9 ▸ le_max_left _ _
  have h1 : w (b 1) ≤ μ := hLogEq9 ▸ le_max_right _ _
  have hnLarge2 := val_const_mul_le w b
  rw [hnA, hLogEq9] at hnLarge2
  have hNonneg6 : w (b 0) ≤ n := hnLarge2 ▸ le_max_of_le_left h0
  have hnNonneg : 0 < n := lt_of_lt_of_le (zero_lt_iff.mpr (hb 0)) hNonneg6
  have hem : e721402 w b = μ / n := by unfold e721402; rw [hnA, hLogEq9]
  have hμ : μ < n := by
    have h := hM
    rw [hem, div_lt_iff₀ hnNonneg, one_mul] at h
    exact h
  have h23 : max (w (b 2)) (w (b 3)) = n := by
    rcases max_choice μ (max (w (b 2)) (w (b 3))) with h | h
    · rw [h] at hnLarge2; exact absurd hnLarge2 (ne_of_gt hμ)
    · rw [h] at hnLarge2; exact hnLarge2.symm
  have hEighthDiffLt : ∀ i, w (b i) < n → w (b i ^ 8) < n ^ 8 := fun i h => by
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
    exact absurd h (ne_of_gt (val_sq_lt_one_of w _ _ _ _ (hEighthDiffLt 1 (lt_of_le_of_lt h1 hμ))
      (hEighthDiffLt 2 hl) (hEighthDiffLt 0 (lt_of_le_of_lt h0 hμ))))
  have hTriple5 : w (b 3) = n := by
    by_contra hc
    have hl : w (b 3) < n := lt_of_le_of_ne (h23 ▸ le_max_right _ _) hc
    have e : b 2 ^ 8 = b 0 ^ 8 + b 3 ^ 8 - b 1 ^ 8 := by linear_combination -heq
    have h := congrArg w e
    rw [map_pow, h2n] at h
    exact absurd h (ne_of_gt (val_sq_lt_one_of w _ _ _ _ (hEighthDiffLt 0 (lt_of_le_of_lt h0 hμ))
      (hEighthDiffLt 3 hl) (hEighthDiffLt 1 (lt_of_le_of_lt h1 hμ))))
  have hVSpec3 : ∀ (x : F) (k : ℕ), w (x / b 2 ^ k) = w x / n ^ k := fun x k => by
    rw [Valuation.map_div, map_pow, h2n]
  have hVal : ∀ (x : F) (k : ℕ), w (x / b 3 ^ k) = w x / n ^ k := fun x k => by
    rw [Valuation.map_div, map_pow, hTriple5]
  have hOff2 : ∀ (x : Γ) (k : ℕ), x ≤ μ ^ k → x / n ^ k ≤ (μ / n) ^ k := fun x k h => by
    rw [div_pow, div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_left h _
  have hSqrtLe4 : ∀ i, w (b i) ≤ μ → w (b i / b 2) ≤ μ / n := fun i h => by
    rw [Valuation.map_div, h2n, div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_left h _
  have hAuxBound2 : ∀ i, w (b i) ≤ μ → w (b i / b 3) ≤ μ / n := fun i h => by
    rw [Valuation.map_div, hTriple5, div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_left h _
  have hRatioThreeTwoUnit : w (b 3 / b 2) = 1 := by rw [Valuation.map_div, h2n, hTriple5, div_self hnNonneg.ne']
  have hRatioTwoThreeUnit : w (b 2 / b 3) = 1 := by rw [Valuation.map_div, h2n, hTriple5, div_self hnNonneg.ne']
  have hT : ∀ i j, w (derivativeBracket D b i j) / n ^ 2 ≤ f670928 D w b := fun i j => by
    unfold f670928
    rw [hnA, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_left (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D b q.1 q.2))
      (Finset.mem_univ (i, j))) _
  have hp : w (derivativeBracket D b 0 1) / n ^ 2 = normalizedFirstMinor D w b := by unfold normalizedFirstMinor; rw [hnA]
  have hp' : w (derivativeBracket D b 1 0) / n ^ 2 = normalizedFirstMinor D w b := by
    rw [alg_root_val_lt_one, Valuation.map_neg, hp]
  have hHalfBound : w (m768693 D δ b 2) / n ^ 3 = normalizedCubicMinor D w δ b 2 := by unfold normalizedCubicMinor; rw [hnA]
  have hCubeLe : w (m768693 D δ b 3) / n ^ 3 = normalizedCubicMinor D w δ b 3 := by unfold normalizedCubicMinor; rw [hnA]
  have hbe : ∀ x y : F, w x ≤ μ → w y ≤ μ → w (x ^ 8 - y ^ 8) / n ^ 8 ≤ (μ / n) ^ 8 :=
    fun x y hx hy => hOff2 _ 8 ((Valuation.map_sub w _ _).trans
      (by rw [map_pow, map_pow]; exact max_le (pow_le_pow_left' hx 8) (pow_le_pow_left' hy 8)))
  unfold chartBoundSup at hn
  have hk : ∀ k, chartBound5 D w δ (kleinFourPermute k b) ≤ w 2 * X := fun k =>
    le_trans (Finset.le_sup (f := fun k => chartBound5 D w δ (kleinFourPermute k b)) (Finset.mem_univ k)) hn
  have hEvalBNe2 : ¬ w (b 0) = n := ne_of_lt (lt_of_le_of_lt h0 hμ)
  have hNormLe2 : ¬ w (b 1) = n := ne_of_lt (lt_of_le_of_lt h1 hμ)
  have hMuLeN : μ ≤ n := hμ.le
  have hAtZero3 : w (b 2 * secondChartExpression D δ b) ≤ w 2 * X := by
    have h := hk 0
    rw [show kleinFourPermute 0 b = b from rfl] at h
    unfold chartBound5 at h
    rw [hnA, ite_cond_eq_false _ _ (eq_false hEvalBNe2), ite_cond_eq_true _ _ (eq_true h2n)]
      at h
    rwa [map_mul, h2n]
  have f1 : w (b 3 * secondChartExpression D δ ![b 1, b 0, b 3, b 2]) ≤ w 2 * X := by
    have h := hk 1
    rw [show kleinFourPermute 1 b = ![b 1, b 0, b 3, b 2] from rfl] at h
    have hA : n746359 w ![b 1, b 0, b 3, b 2] = n := by
      rw [val_const_mul_le]
      show max (max (w (b 1)) (w (b 0))) (max (w (b 3)) (w (b 2))) = n
      rw [h2n, hTriple5, max_self, max_eq_right (max_le (h1.trans hMuLeN) (h0.trans hMuLeN))]
    unfold chartBound5 at h
    rw [hA,
      ite_cond_eq_false _ _ (eq_false (show ¬ w (![b 1, b 0, b 3, b 2] 0) = n from hNormLe2)),
      ite_cond_eq_true _ _ (eq_true (show w (![b 1, b 0, b 3, b 2] 2) = n from hTriple5))] at h
    rwa [map_mul, hTriple5]
  have f2 : w (b 2 * firstChartExpression D δ ![b 2, b 3, b 0, b 1]) ≤ w 2 * X := by
    have h := hk 2
    rw [show kleinFourPermute 2 b = ![b 2, b 3, b 0, b 1] from rfl] at h
    have hA : n746359 w ![b 2, b 3, b 0, b 1] = n := by
      rw [val_const_mul_le]
      show max (max (w (b 2)) (w (b 3))) (max (w (b 0)) (w (b 1))) = n
      rw [h2n, hTriple5, max_self, max_eq_left (max_le (h0.trans hMuLeN) (h1.trans hMuLeN))]
    unfold chartBound5 at h
    rw [hA, ite_cond_eq_true _ _ (eq_true (show w (![b 2, b 3, b 0, b 1] 0) = n from h2n))]
      at h
    rwa [map_mul, h2n]
  have hCombined3 : w (b 3 * firstChartExpression D δ ![b 3, b 2, b 1, b 0]) ≤ w 2 * X := by
    have h := hk 3
    rw [show kleinFourPermute 3 b = ![b 3, b 2, b 1, b 0] from rfl] at h
    have hA : n746359 w ![b 3, b 2, b 1, b 0] = n := by
      rw [val_const_mul_le]
      show max (max (w (b 3)) (w (b 2))) (max (w (b 1)) (w (b 0))) = n
      rw [h2n, hTriple5, max_self, max_eq_left (max_le (h1.trans hMuLeN) (h0.trans hMuLeN))]
    unfold chartBound5 at h
    rw [hA, ite_cond_eq_true _ _ (eq_true (show w (![b 3, b 2, b 1, b 0] 0) = n from hTriple5))]
      at h
    rwa [map_mul, hTriple5]
  have hb2 := hNonzero 2
  have hBBound := hNonzero 3
  have tailIndices : b 2 * secondChartExpression D δ b = (b 0 / b 2) ^ 7 * (m768693 D δ b 2 / b 2 ^ 3) ^ 2 +
      derivativeBracket D b 1 3 / b 2 ^ 2 * (b 3 / b 2) * (derivativeBracket D b 0 1 / b 2 ^ 2) +
      octicDifference b / b 2 ^ 8 * (b 0 / b 2) * (derivativeBracket D b 1 3 / b 2 ^ 2) ^ 2 := by
    unfold secondChartExpression; field_simp; ring
  have degreeAndJoinDefectBounds : b 3 * secondChartExpression D δ ![b 1, b 0, b 3, b 2] =
      (b 1 / b 3) ^ 7 * (m768693 D δ ![b 1, b 0, b 3, b 2] 2 / b 3 ^ 3) ^ 2 +
      derivativeBracket D b 0 2 / b 3 ^ 2 * (b 2 / b 3) * (derivativeBracket D b 1 0 / b 3 ^ 2) +
      octicDifference ![b 1, b 0, b 3, b 2] / b 3 ^ 8 * (b 1 / b 3) * (derivativeBracket D b 0 2 / b 3 ^ 2) ^ 2 := by
    rw [show secondChartExpression D δ ![b 1, b 0, b 3, b 2] = (b 1 ^ 7 * m768693 D δ ![b 1, b 0, b 3, b 2] 2 ^ 2 +
      derivativeBracket D b 0 2 * (b 3 ^ 8 * b 2 * derivativeBracket D b 1 0 + octicDifference ![b 1, b 0, b 3, b 2] * b 1 * derivativeBracket D b 0 2)) /
        b 3 ^ 14 from rfl]
    field_simp; ring
  have two_mul_I_ne_zero : b 2 * firstChartExpression D δ ![b 2, b 3, b 0, b 1] = (m768693 D δ ![b 2, b 3, b 0, b 1] 0 / b 2 ^ 3) ^ 2 +
      b 3 / b 2 * (b 0 / b 2) * (derivativeBracket D b 3 1 / b 2 ^ 2) * (derivativeBracket D b 0 1 / b 2 ^ 2) := by
    rw [show firstChartExpression D δ ![b 2, b 3, b 0, b 1] = (m768693 D δ ![b 2, b 3, b 0, b 1] 0 ^ 2 +
      b 3 * b 0 * derivativeBracket D b 3 1 * derivativeBracket D b 0 1) / b 2 ^ 7 from rfl]
    field_simp
  have lowWeightIndices : b 3 * firstChartExpression D δ ![b 3, b 2, b 1, b 0] = (m768693 D δ ![b 3, b 2, b 1, b 0] 0 / b 3 ^ 3) ^ 2 +
      b 2 / b 3 * (b 1 / b 3) * (derivativeBracket D b 2 0 / b 3 ^ 2) * (derivativeBracket D b 1 0 / b 3 ^ 2) := by
    rw [show firstChartExpression D δ ![b 3, b 2, b 1, b 0] = (m768693 D δ ![b 3, b 2, b 1, b 0] 0 ^ 2 +
      b 2 * b 1 * derivativeBracket D b 2 0 * derivativeBracket D b 1 0) / b 3 ^ 7 from rfl]
    field_simp
  have e2 : normalizedCubicMinor D w δ b 2 ^ 2 ≤ max (w 2 * X) (μ / n * f670928 D w b * normalizedFirstMinor D w b) := by
    have g := val_poly_eval_le w _ _ _ _ f2 two_mul_I_ne_zero
    rw [map_pow, hVSpec3, discriminant_val_bound, hHalfBound] at g
    refine g.trans (max_le_max le_rfl ?_)
    rw [map_mul, map_mul, map_mul, hRatioThreeTwoUnit, one_mul, hVSpec3, hVSpec3, hp]
    exact mul_le_mul_left (mul_le_mul' (hSqrtLe4 0 h0) (hT 3 1)) _
  have e3 : normalizedCubicMinor D w δ b 3 ^ 2 ≤ max (w 2 * X) (μ / n * f670928 D w b * normalizedFirstMinor D w b) := by
    have g := val_poly_eval_le w _ _ _ _ hCombined3 lowWeightIndices
    rw [map_pow, hVal, derivative_val_bound, Valuation.map_neg, hCubeLe] at g
    refine g.trans (max_le_max le_rfl ?_)
    rw [map_mul, map_mul, map_mul, hRatioTwoThreeUnit, one_mul, hVal, hVal, hp']
    exact mul_le_mul_left (mul_le_mul' (hAuxBound2 1 h1) (hT 2 0)) _
  have hDerivEq7 : ∀ x y z : Γ, x ≤ (μ / n) ^ 8 → y ≤ μ / n → z ≤ f670928 D w b →
      x * y * z ^ 2 ≤ (μ / n) ^ 9 * f670928 D w b ^ 2 := fun x y z hx hy hz => by
    rw [pow_succ (μ / n) 8]
    exact mul_le_mul' (mul_le_mul' hx hy) (pow_le_pow_left' hz 2)
  have eB : w (derivativeBracket D b 1 3) / n ^ 2 * normalizedFirstMinor D w b ≤ max (w 2 * X)
      (max ((μ / n) ^ 7 * normalizedCubicMinor D w δ b 2 ^ 2) ((μ / n) ^ 9 * f670928 D w b ^ 2)) := by
    have g := val_poly_eval_lt w _ _ _ _ _ hAtZero3 tailIndices
    rw [map_mul, map_mul, hRatioThreeTwoUnit, mul_one, hVSpec3, hVSpec3, hp] at g
    refine g.trans (max_le_max le_rfl (max_le_max ?_ ?_))
    · rw [map_mul, map_pow, map_pow, hVSpec3, hHalfBound]
      exact mul_le_mul_left (pow_le_pow_left' (hSqrtLe4 0 h0) 7) _
    · rw [map_mul, map_mul, map_pow, hVSpec3]
      exact hDerivEq7 _ _ _ (hbe _ _ h0 h1) (hSqrtLe4 0 h0) (by rw [hVSpec3]; exact hT 1 3)
  have eA : w (derivativeBracket D b 0 2) / n ^ 2 * normalizedFirstMinor D w b ≤ max (w 2 * X)
      (max ((μ / n) ^ 7 * normalizedCubicMinor D w δ b 3 ^ 2) ((μ / n) ^ 9 * f670928 D w b ^ 2)) := by
    have g := val_poly_eval_lt w _ _ _ _ _ f1 degreeAndJoinDefectBounds
    rw [map_mul, map_mul, hRatioTwoThreeUnit, mul_one, hVal, hVal, hp'] at g
    refine g.trans (max_le_max le_rfl (max_le_max ?_ ?_))
    · rw [map_mul, map_pow, map_pow, hVal, singular_root_val_eq, Valuation.map_neg, hCubeLe]
      exact mul_le_mul_left (pow_le_pow_left' (hAuxBound2 1 h1) 7) _
    · rw [map_mul, map_mul, map_pow, hVal]
      exact hDerivEq7 _ _ _ (hbe _ _ h1 h0) (hAuxBound2 1 h1) (by rw [hVal]; exact hT 0 2)
  have hTm : f670928 D w b ≤ max (w (derivativeBracket D b 0 2) / n ^ 2) (w (derivativeBracket D b 1 3) / n ^ 2) := by
    unfold f670928
    rw [hnA, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, max_mul_mul_right]
    refine mul_le_mul_left (Finset.sup_le fun q _ => ?_) _
    exact root_unique_of_val D w b heq hMulLe33 μ n _ h0 h1 hμ h2n hTriple5 (le_max_left _ _)
      (le_max_right _ _) q.1 q.2
  unfold IsAdmissibleBlock at hR
  rw [ite_cond_eq_true _ _ (eq_true hM), hem] at hR
  rw [hem] at hM
  exact gamma_chain_mul_lt _ X (μ / n) (f670928 D w b) (normalizedFirstMinor D w b) (normalizedCubicMinor D w δ b 2) (normalizedCubicMinor D w δ b 3) _ _ ht
    hM hX hx hR e2 e3 eA eB hTm

theorem step_height_bound (hHeightEstimates : DyadicOcticApproximationBounds) (hCBound : Choice) (hCAux7 : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X) (ho : IsSelectionBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) X) :
    ∀ q, ¬ e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1 := by
  intro q hq
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hζ : S.projectedUnitValuation (algebraMap K F z) = 1 := val_zeta_eq_one _ _ hz'
  have h2 : S.projectedUnitValuation 2 < 1 := by simpa using S.small
  have hMulLe33 : (8 : F) ≠ 0 := by
    have h : algebraMap K F 8 ≠ 0 := (map_ne_zero _).mpr (by norm_num)
    rwa [map_ofNat] at h
  have hex : ∃ q, e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1 := ⟨q, hq⟩
  obtain ⟨hnR, hxi, hElim2⟩ := ho
  unfold selectedPrimaryBoundSquared at hxi
  unfold selectedSecondaryBound at hElim2
  rw [dif_neg hnR, dif_pos hex] at hxi hElim2
  rw [← alg_coeff_val_le_one D S.projectedUnitValuation a z hζ hex.choose] at hxi
  have hSolution := (hCBound K F D S.projectedUnitValuation S.δ0 a (algebraMap K F z) h2 S.alpha_grade_zero_projection hz' hs hex.choose).1
  exact singular_root_unique D S.projectedUnitValuation S.δ0 _ X hSolution hMulLe33 h2 ht.1.1 hex.choose_spec
    (fun h => hnR ⟨_, h⟩) (pow_left_injective (n := 2) (by norm_num) hxi) hElim2

theorem coeff_shift_val_le {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a b E : Fin 4 → F) (hEtale : E 0 * a 0 + E 1 * a 1 + E 2 * a 2 + E 3 * a 3 = 0)
    (hDiff2 : E 0 * D (a 0) + E 1 * D (a 1) + E 2 * D (a 2) + E 3 * D (a 3) = 0) (i j : Fin 4) :
    ∃ (s t : F) (k l : Fin 4), (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧
      E i * deletedRowDerivativeMinor D a b j = s * (E j * deletedRowDerivativeMinor D a b i) +
        t * ((E 0 * b 0 + E 1 * b 1 + E 2 * b 2 + E 3 * b 3) * derivativeBracket D a k l) := by
  fin_cases i <;> fin_cases j
  · exact ⟨1, 1, 0, 0, Or.inl rfl, Or.inl rfl, by simp [derivativeBracket]⟩
  · refine ⟨-1, 1, 2, 3, Or.inr rfl, Or.inl rfl, ?_⟩
    simp [deletedRowDerivativeMinor, derivativeBracket, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (-b 2*D (a 3) + b 3*D (a 2)) * hEtale + (-a 2*b 3 + a 3*b 2) * hDiff2
  · refine ⟨1, 1, 1, 3, Or.inl rfl, Or.inl rfl, ?_⟩
    simp [deletedRowDerivativeMinor, derivativeBracket, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (-b 1*D (a 3) + b 3*D (a 1)) * hEtale + (-a 1*b 3 + a 3*b 1) * hDiff2
  · refine ⟨-1, 1, 1, 2, Or.inr rfl, Or.inl rfl, ?_⟩
    simp [deletedRowDerivativeMinor, derivativeBracket, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (-b 1*D (a 2) + b 2*D (a 1)) * hEtale + (-a 1*b 2 + a 2*b 1) * hDiff2
  · refine ⟨-1, 1, 2, 3, Or.inr rfl, Or.inl rfl, ?_⟩
    simp [deletedRowDerivativeMinor, derivativeBracket, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (-b 2*D (a 3) + b 3*D (a 2)) * hEtale + (-a 2*b 3 + a 3*b 2) * hDiff2
  · exact ⟨1, 1, 0, 0, Or.inl rfl, Or.inl rfl, by simp [derivativeBracket]⟩
  · refine ⟨-1, -1, 0, 3, Or.inr rfl, Or.inr rfl, ?_⟩
    simp [deletedRowDerivativeMinor, derivativeBracket, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (b 0*D (a 3) - b 3*D (a 0)) * hEtale + (a 0*b 3 - a 3*b 0) * hDiff2
  · refine ⟨1, -1, 0, 2, Or.inl rfl, Or.inr rfl, ?_⟩
    simp [deletedRowDerivativeMinor, derivativeBracket, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (b 0*D (a 2) - b 2*D (a 0)) * hEtale + (a 0*b 2 - a 2*b 0) * hDiff2
  · refine ⟨1, -1, 1, 3, Or.inl rfl, Or.inr rfl, ?_⟩
    simp [deletedRowDerivativeMinor, derivativeBracket, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (b 1*D (a 3) - b 3*D (a 1)) * hEtale + (a 1*b 3 - a 3*b 1) * hDiff2
  · refine ⟨-1, -1, 0, 3, Or.inr rfl, Or.inr rfl, ?_⟩
    simp [deletedRowDerivativeMinor, derivativeBracket, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (b 0*D (a 3) - b 3*D (a 0)) * hEtale + (a 0*b 3 - a 3*b 0) * hDiff2
  · exact ⟨1, 1, 0, 0, Or.inl rfl, Or.inl rfl, by simp [derivativeBracket]⟩
  · refine ⟨-1, 1, 0, 1, Or.inr rfl, Or.inl rfl, ?_⟩
    simp [deletedRowDerivativeMinor, derivativeBracket, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (-b 0*D (a 1) + b 1*D (a 0)) * hEtale + (-a 0*b 1 + a 1*b 0) * hDiff2
  · refine ⟨-1, 1, 1, 2, Or.inr rfl, Or.inl rfl, ?_⟩
    simp [deletedRowDerivativeMinor, derivativeBracket, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (-b 1*D (a 2) + b 2*D (a 1)) * hEtale + (-a 1*b 2 + a 2*b 1) * hDiff2
  · refine ⟨1, 1, 0, 2, Or.inl rfl, Or.inl rfl, ?_⟩
    simp [deletedRowDerivativeMinor, derivativeBracket, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (-b 0*D (a 2) + b 2*D (a 0)) * hEtale + (-a 0*b 2 + a 2*b 0) * hDiff2
  · refine ⟨-1, 1, 0, 1, Or.inr rfl, Or.inl rfl, ?_⟩
    simp [deletedRowDerivativeMinor, derivativeBracket, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (-b 0*D (a 1) + b 1*D (a 0)) * hEtale + (-a 0*b 1 + a 1*b 0) * hDiff2
  · exact ⟨1, 1, 0, 0, Or.inl rfl, Or.inl rfl, by simp [derivativeBracket]⟩

theorem coeff_shift_val_lt {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (k : Fin 4) :
    ∃ σ : Fin 4 → Fin 4, σ 0 = k ∧ (∀ i, σ (σ i) = i) ∧ kleinFourPermute k a = a ∘ σ ∧
      (m768693 D δ (kleinFourPermute k a) 0 = m768693 D δ a k ∨ m768693 D δ (kleinFourPermute k a) 0 = -m768693 D δ a k) := by
  fin_cases k
  · exact ⟨![0, 1, 2, 3], rfl, by decide, by funext i; fin_cases i <;> rfl,
      Or.inl (by simp [kleinFourPermute])⟩
  · refine ⟨![1, 0, 3, 2], rfl, by decide, by funext i; fin_cases i <;> rfl, Or.inr ?_⟩
    simp only [m768693, deletedRowDerivativeMinor, kleinFourPermute, Matrix.det_fin_three, Matrix.of_apply]
    simp [Fin.succAbove]
    ring
  · refine ⟨![2, 3, 0, 1], rfl, by decide, by funext i; fin_cases i <;> rfl, Or.inl ?_⟩
    simp only [m768693, deletedRowDerivativeMinor, kleinFourPermute, Matrix.det_fin_three, Matrix.of_apply]
    simp [Fin.succAbove, swapPairs3]
    left
    ring
  · refine ⟨![3, 2, 1, 0], rfl, by decide, by funext i; fin_cases i <;> rfl, Or.inr ?_⟩
    simp only [m768693, deletedRowDerivativeMinor, kleinFourPermute, Matrix.det_fin_three, Matrix.of_apply]
    simp [Fin.succAbove]
    ring

theorem val_sum_coeff_le {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (σ : Fin 4 → Fin 4) (hσ : ∀ i, σ (σ i) = i) : n746359 w (a ∘ σ) = n746359 w a := by
  unfold n746359
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun i => w ((a ∘ σ) i)) (Finset.mem_univ (σ i))
    simpa [hσ] using h

theorem pow_eight_mul_rearrange (N x : Γ) : N ^ 8 * (x * N ^ 2) = N ^ 7 * (x * N ^ 3) := by
  simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem height_root_val_bound (hHeightEstimates : DyadicOcticApproximationBounds) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (a : Fin 4 → F) (h2 : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ) (hs : NondegenerateSolution D a)
    (hlt : f670928 D w a < normalizedCubicMinorSup D w δ a) : normalizedCubicMinorSup D w δ a ^ 2 ≤ chartBoundSup D w δ a := by
  have hCF : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hle : ∀ i, w (a i) ≤ n746359 w a := fun i =>
    Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i)
  have hNBound : n746359 w a ≠ 0 := by
    intro h0
    have h := hle 0
    rw [h0] at h
    exact hs.ne 0 ((map_eq_zero w).mp (le_antisymm h zero_le'))
  have hpBound : ∀ n : ℕ, 0 < n746359 w a ^ n := fun n => zero_lt_iff.mpr (pow_ne_zero n hNBound)
  obtain ⟨i0, -, hiBound3⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (a i))
  have hPivotNeZero : w (a i0) = n746359 w a := hiBound3.symm
  obtain ⟨hInvJNonneg, -, hj0⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (normalizedCubicMinor D w δ a)
  have hApply5 : w (m768693 D δ a hInvJNonneg) = normalizedCubicMinorSup D w δ a * n746359 w a ^ 3 := by
    have h : normalizedCubicMinorSup D w δ a = normalizedCubicMinor D w δ a hInvJNonneg := hj0
    rw [h, normalizedCubicMinor, div_mul_cancel₀ _ (pow_ne_zero 3 hNBound)]
  have hLabelBound : ∀ k l, w (derivativeBracket D a k l) ≤ f670928 D w a * n746359 w a ^ 2 := by
    intro k l
    rw [f670928, div_mul_cancel₀ _ (pow_ne_zero 2 hNBound)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D a q.1 q.2)) (Finset.mem_univ (k, l))
  obtain ⟨E, hE⟩ : ∃ E : Fin 4 → F, E = ![a 0 ^ 7, -a 1 ^ 7, -a 2 ^ 7, a 3 ^ 7] := ⟨_, rfl⟩
  have e0 : E 0 = a 0 ^ 7 := by rw [hE]; rfl
  have e1 : E 1 = -a 1 ^ 7 := by rw [hE]; rfl
  have e2 : E 2 = -a 2 ^ 7 := by rw [hE]; rfl
  have e3 : E 3 = a 3 ^ 7 := by rw [hE]; rfl
  have hValE2 : ∀ i, w (E i) = w (a i) ^ 7 := by
    intro i; fin_cases i <;> simp [e0, e1, e2, e3]
  have hEtale : E 0 * a 0 + E 1 * a 1 + E 2 * a 2 + E 3 * a 3 = 0 := by
    rw [e0, e1, e2, e3]; linear_combination hs.eq
  have hDiff2 : E 0 * D (a 0) + E 1 * D (a 1) + E 2 * D (a 2) + E 3 * D (a 3) = 0 := by
    have h := congrArg D hs.eq
    simp only [map_add, Derivation.leibniz_pow, Nat.reduceSub, nsmul_eq_mul, smul_eq_mul,
      Nat.cast_ofNat] at h
    rw [e0, e1, e2, e3]
    have hMulLe33 : (8 : F) * (a 0 ^ 7 * D (a 0) + -a 1 ^ 7 * D (a 1) + -a 2 ^ 7 * D (a 2) +
        a 3 ^ 7 * D (a 3)) = 0 := by linear_combination h
    rcases mul_eq_zero.mp hMulLe33 with h | h
    · norm_num at h
    · exact h
  obtain ⟨Y, hY⟩ : ∃ Y : F, Y = 4 * (a 0 ^ 7 * δ (a 0) + a 3 ^ 7 * δ (a 3) - a 1 ^ 7 * δ (a 1) -
      a 2 ^ 7 * δ (a 2)) := ⟨_, rfl⟩
  have hFourth4 : ∀ i, w (a i ^ 4) ≤ n746359 w a ^ 4 := fun i => by
    rw [map_pow]; exact pow_le_pow_left' (hle i) 4
  have hQ : w ((a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) ^ 2 / 2) ≤ n746359 w a ^ 8 := by
    have auxiliaryBlockCompatibility : (a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) ^ 2 / 2 = (a 0 ^ 4 - a 1 ^ 4) *
        (a 0 ^ 4 - a 2 ^ 4) + (a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) * a 3 ^ 4 := by
      rw [div_eq_iff two_ne_zero]; linear_combination (-1 : F) * hs.eq
    rw [auxiliaryBlockCompatibility]
    have hP := w.map_sub_le (hFourth4 0) (hFourth4 1)
    have hR := w.map_sub_le (hFourth4 0) (hFourth4 2)
    have hQFourth := w.map_sub_le (w.map_sub_le (w.map_add_le (hFourth4 0) (hFourth4 3)) (hFourth4 1)) (hFourth4 2)
    have hFourLe2 : n746359 w a ^ 4 * n746359 w a ^ 4 = n746359 w a ^ 8 := by rw [← pow_add]
    refine w.map_add_le ?_ ?_
    · rw [map_mul, ← hFourLe2]; exact mul_le_mul' hP hR
    · rw [map_mul, ← hFourLe2]; exact mul_le_mul' hQFourth (hFourth4 3)
  have hYBound11 : w Y ≤ n746359 w a ^ 8 := by
    have hBallMem := (hHeightEstimates K F w δ h2 hap).1 a hs.eq
    have hsplit : Y = (Y + (a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) ^ 2 / 2) -
        (a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) ^ 2 / 2 := by ring
    rw [hsplit]
    refine w.map_sub_le ?_ hQ
    rw [hY]
    exact le_trans hBallMem (mul_le_of_le_one_left' h2.le)
  obtain ⟨s, t, k, l, hs1, htLower, auxiliaryBlockCompatibility⟩ := coeff_shift_val_le D a (δ ∘ a) E hEtale hDiff2 i0 hInvJNonneg
  have hMinorIdentity : E i0 * m768693 D δ a hInvJNonneg = s * (E hInvJNonneg * m768693 D δ a i0) + t * (Y * derivativeBracket D a k l) := by
    simp only [m768693]
    rw [e0, e1, e2, e3] at auxiliaryBlockCompatibility
    simp only [Function.comp_apply] at auxiliaryBlockCompatibility
    rw [hY]
    linear_combination 4 * auxiliaryBlockCompatibility
  have hSqrtPos : w s = 1 := by rcases hs1 with rfl | rfl <;> simp
  have htv : w t = 1 := by rcases htLower with rfl | rfl <;> simp
  have hlhs : w (E i0 * m768693 D δ a hInvJNonneg) = n746359 w a ^ 7 * (normalizedCubicMinorSup D w δ a * n746359 w a ^ 3) := by
    rw [map_mul, hValE2, hPivotNeZero, hApply5]
  have hMinorTermBound : w (t * (Y * derivativeBracket D a k l)) ≤ n746359 w a ^ 8 * (f670928 D w a * n746359 w a ^ 2) := by
    rw [map_mul, htv, one_mul, map_mul]; exact mul_le_mul' hYBound11 (hLabelBound k l)
  have hstrict : n746359 w a ^ 8 * (f670928 D w a * n746359 w a ^ 2) <
      n746359 w a ^ 7 * (normalizedCubicMinorSup D w δ a * n746359 w a ^ 3) := by
    rw [pow_eight_mul_rearrange]
    exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hlt (hpBound 3)) (hpBound 7)
  have hAux : normalizedCubicMinorSup D w δ a * n746359 w a ^ 3 ≤ w (m768693 D δ a i0) := by
    by_contra hcon
    rw [not_le] at hcon
    have h1 : w (s * (E hInvJNonneg * m768693 D δ a i0)) < n746359 w a ^ 7 * (normalizedCubicMinorSup D w δ a * n746359 w a ^ 3) := by
      rw [map_mul, hSqrtPos, one_mul, map_mul, hValE2]
      calc w (a hInvJNonneg) ^ 7 * w (m768693 D δ a i0) ≤ n746359 w a ^ 7 * w (m768693 D δ a i0) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left' (hle hInvJNonneg) 7) zero_le'
        _ < n746359 w a ^ 7 * (normalizedCubicMinorSup D w δ a * n746359 w a ^ 3) := mul_lt_mul_of_pos_left hcon (hpBound 7)
    have h2' := w.map_add (s * (E hInvJNonneg * m768693 D δ a i0)) (t * (Y * derivativeBracket D a k l))
    rw [← hMinorIdentity, hlhs] at h2'
    exact absurd h2' (not_le.mpr (max_lt h1 (lt_of_le_of_lt hMinorTermBound hstrict)))
  obtain ⟨σ, hSigma, hInvol4, hCeil, hmi⟩ := coeff_shift_val_lt D δ a i0
  have hb : n746359 w (kleinFourPermute i0 a) = n746359 w a := by rw [hCeil]; exact val_sum_coeff_le w a σ hInvol4
  have hNonneg6 : w (kleinFourPermute i0 a 0) = n746359 w (kleinFourPermute i0 a) := by
    rw [hb, hCeil, Function.comp_apply, hSigma, hPivotNeZero]
  have hCVarLower : normalizedCubicMinorSup D w δ a * n746359 w a ^ 3 ≤ w (m768693 D δ (kleinFourPermute i0 a) 0) := by
    rcases hmi with h | h <;> rw [h]
    · exact hAux
    · rw [Valuation.map_neg]; exact hAux
  have hbx : ∀ i, w (kleinFourPermute i0 a i) ≤ n746359 w a := fun i => by rw [hCeil]; exact hle (σ i)
  have hPermutedMinorBound : ∀ x y, w (derivativeBracket D (kleinFourPermute i0 a) x y) ≤ f670928 D w a * n746359 w a ^ 2 := fun x y => by
    rw [hCeil]; exact hLabelBound (σ x) (σ y)
  have hUpper : w (kleinFourPermute i0 a 1 * kleinFourPermute i0 a 2 * derivativeBracket D (kleinFourPermute i0 a) 1 3 * derivativeBracket D (kleinFourPermute i0 a) 2 3) <
      w (m768693 D δ (kleinFourPermute i0 a) 0 ^ 2) := by
    rw [map_pow]
    calc w (kleinFourPermute i0 a 1 * kleinFourPermute i0 a 2 * derivativeBracket D (kleinFourPermute i0 a) 1 3 * derivativeBracket D (kleinFourPermute i0 a) 2 3)
        ≤ n746359 w a * n746359 w a * (f670928 D w a * n746359 w a ^ 2) * (f670928 D w a * n746359 w a ^ 2) := by
          simp only [map_mul]
          exact mul_le_mul' (mul_le_mul' (mul_le_mul' (hbx 1) (hbx 2)) (hPermutedMinorBound 1 3)) (hPermutedMinorBound 2 3)
      _ = (f670928 D w a * n746359 w a ^ 3) ^ 2 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ < (normalizedCubicMinorSup D w δ a * n746359 w a ^ 3) ^ 2 :=
          pow_lt_pow_left₀ (mul_lt_mul_of_pos_right hlt (hpBound 3)) zero_le' two_ne_zero
      _ ≤ w (m768693 D δ (kleinFourPermute i0 a) 0) ^ 2 := pow_le_pow_left' hCVarLower 2
  have hUnit : normalizedCubicMinorSup D w δ a ^ 2 ≤ chartBound5 D w δ (kleinFourPermute i0 a) := by
    rw [chartBound5, if_pos hNonneg6, hb, firstChartExpression, map_div₀, w.map_add_eq_of_lt_left hUpper,
      map_pow (w) (kleinFourPermute i0 a 0),
      hNonneg6, hb, ← mul_div_assoc, le_div_iff₀ (hpBound 7)]
    calc normalizedCubicMinorSup D w δ a ^ 2 * n746359 w a ^ 7 = n746359 w a * (normalizedCubicMinorSup D w δ a * n746359 w a ^ 3) ^ 2 := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ n746359 w a * w (m768693 D δ (kleinFourPermute i0 a) 0 ^ 2) := by
          rw [map_pow]; exact mul_le_mul' le_rfl (pow_le_pow_left' hCVarLower 2)
  exact le_trans hUnit (Finset.le_sup (f := fun k => chartBound5 D w δ (kleinFourPermute k a)) (Finset.mem_univ i0))

theorem step_coeff_bound (hHeightEstimates : DyadicOcticApproximationBounds) (hCBound : Choice) (hCAux7 : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X) (ho : IsSelectionBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) :
    X ^ 2 = f670928 D S.projectedUnitValuation a ^ 4 := by
  have h2 : S.projectedUnitValuation 2 < 1 := by simpa using S.small
  have hR := ho.1
  have hE : ¬ ∃ q, e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1 := fun ⟨q, hq⟩ => hA q hq
  have hxi : selectedPrimaryBoundSquared D S.projectedUnitValuation S.δ0 a (algebraMap K F z) =
      max (f670928 D S.projectedUnitValuation a) (normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a) ^ 4 := by
    unfold selectedPrimaryBoundSquared; rw [dif_neg hR, dif_neg hE]
  have hElim2 : selectedSecondaryBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) = chartBoundSup D S.projectedUnitValuation S.δ0 a := by
    unfold selectedSecondaryBound; rw [dif_neg hR, dif_neg hE]
  have hX := ho.2.1
  rw [hxi] at hX
  rcases le_or_gt (normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a) (f670928 D S.projectedUnitValuation a) with hle | hlt
  · rw [max_eq_left hle] at hX; exact hX.symm
  · exfalso
    rw [max_eq_right hlt.le] at hX
    have hn := height_root_val_bound hHeightEstimates D S.projectedUnitValuation S.δ0 a h2 S.alpha_grade_zero_projection hs hlt
    have hN := ho.2.2
    rw [hElim2] at hN
    have hj0 : normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le' hlt)
    have hXZero : X ≠ 0 := by
      intro h0
      rw [h0, zero_pow two_ne_zero] at hX
      exact hj0 ((pow_eq_zero_iff (by norm_num : (4 : ℕ) ≠ 0)).mp hX)
    have hStrict : normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a ^ 2 < X :=
      lt_of_le_of_lt (hn.trans hN) (mul_lt_of_lt_one_left (zero_lt_iff.mpr hXZero) h2)
    have h4 := pow_lt_pow_left₀ hStrict zero_le' two_ne_zero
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
    (hO : ∀ i j, S.projectedUnitValuation (a i - a j) < n746359 S.projectedUnitValuation a) (d : S.Dir) :
    ∃ N : Γ, N ≠ 0 ∧ ∀ i, S.w d (a i) = N := by
  obtain ⟨j, -, hj⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => S.projectedUnitValuation (a i))
  have hj' : n746359 S.projectedUnitValuation a = S.projectedUnitValuation (a j) := hj
  refine ⟨S.w d (a j), (Valuation.ne_zero_iff _).mpr (hs j), fun i => ?_⟩
  by_cases hij : a i - a j = 0
  · rw [sub_eq_zero.mp hij]
  have h0 : S.projectedUnitValuation (a i - a j) ≠ 0 := (Valuation.ne_zero_iff _).mpr hij
  have hAtZero : S.projectedUnitValuation (a j) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hs j)
  have h1 : S.projectedUnitValuation (a i - a j) < S.projectedUnitValuation (a j) := hj' ▸ hO i j
  have h2 : size2 (S.projectedUnitValuation (a i - a j)) < size2 (S.projectedUnitValuation (a j)) :=
    lt_of_dim_eq_of_ord_lt h0 hAtZero (by rw [S.real2, S.real2]) h1
  have h3 : S.w d (a i - a j) < S.w d (a j) :=
    lt_of_dim_lt4 ((Valuation.ne_zero_iff _).mpr hij)
      ((Valuation.ne_zero_iff _).mpr (hs j)) (by rw [S.size, S.size]; exact h2)
  calc S.w d (a i) = S.w d ((a i - a j) + a j) := by rw [sub_add_cancel]
    _ = S.w d (a j) := Valuation.map_add_eq_of_lt_right _ h3

theorem val_sub_le_of_b {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (N : Γ)
    (hN : N ≠ 0) (hb : ∀ k, w (b k) = N) : e721402 w b = 1 := by
  have hA : n746359 w b = N := by
    unfold n746359
    simp only [hb]
    exact Finset.sup_const Finset.univ_nonempty N
  unfold e721402
  rw [hA, hb 0, hb 1, max_self]
  exact div_self hN

theorem val_add_lt_of_a {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F)
    (hζ : w ζ = 1) (N : Γ) (ha : ∀ k, w (a k) = N) (q : Fin 3 × Bool) (k : Fin 4) :
    w (selectedColumn a ζ q k) = N := by
  obtain ⟨i, s⟩ := q
  have hf : ∀ k, w (reorderCoordinates ζ i a k) = N := by
    intro k
    fin_cases i <;> fin_cases k <;> simp [reorderCoordinates, ha, hζ]
  cases s <;> fin_cases k <;> simp [selectedColumn, homogeneous_vanish_of_generic, swapPairs3, hf]

theorem step_disc_bound (hHeightEstimates : DyadicOcticApproximationBounds) (hCBound : Choice) (hCAux7 : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X) (ho : IsSelectionBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.projectedUnitValuation a ^ 4)
    (hO : ∀ i j, S.projectedUnitValuation (a i - a j) < n746359 S.projectedUnitValuation a) :
    ∀ d q, ¬ e721402 (S.w d) (selectedColumn a (algebraMap K F z) q) < 1 := by
  intro d q
  obtain ⟨N, hN, hw⟩ := charP_deriv_val_le S a hs.ne hO d
  rw [val_sub_le_of_b (S.w d) _ N hN
    (val_add_lt_of_a (S.w d) a _ (alg_eval_val_eq (S.w d) z hz) N hw q)]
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

theorem root_val_ge_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (hO : ∀ i j, S.projectedUnitValuation (a i - a j) < n746359 S.projectedUnitValuation a) (d : S.Dir)
    (i : Fin 4) : S.w d (a i) = n746359 (S.w d) a := by
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => S.projectedUnitValuation (a i))
  have hk' : n746359 S.projectedUnitValuation a = S.projectedUnitValuation (a k) := hk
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
  have hs : n746359 (S.w d) a = S.w d (a k) := by
    unfold n746359
    simp only [hj]
    exact Finset.sup_const Finset.univ_nonempty _
  rw [hj i, hs]

theorem root_val_le_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (ζ : F) (X : Γ) (ht : Top S a ζ X)
    (hB : X ^ 2 = f670928 D S.projectedUnitValuation a ^ 4) (hO : ∀ i j, S.projectedUnitValuation (a i - a j) < n746359 S.projectedUnitValuation a)
    (hC : ∀ d q, ¬ e721402 (S.w d) (selectedColumn a ζ q) < 1)
    (hR : ∀ d q, ¬ IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a ζ q)) (d : S.Dir) :
    X ^ 2 ≤ f670928 D (S.w d) a ^ 4 := by
  have hProdNonneg2 : ∀ i, S.projectedUnitValuation (a i) = n746359 S.projectedUnitValuation a := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.projectedUnitValuation (a i))
    have hk' : n746359 S.projectedUnitValuation a = S.projectedUnitValuation (a k) := hk
    intro i
    rw [hk']
    apply Valuation.map_eq_of_sub_lt
    rw [← hk']; exact hO i k
  have hle : ∀ d, f670928 D (S.w d) a ≤ f670928 D S.projectedUnitValuation a := by
    intro d
    have h1 := ht.1.2.2.2 d
    unfold selectedPrimaryBoundSquared at h1
    rw [dif_neg (fun ⟨q, hq⟩ => hR d q hq), dif_neg (fun ⟨q, hq⟩ => hC d q hq), hB] at h1
    have h2 := le_trans (pow_le_pow_left' (le_max_left _ (normalizedCubicMinorSup D (S.w d) (S.δ d) a)) 4) h1
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp h2
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => S.projectedUnitValuation (derivativeBracket D a q.1 q.2))
  set g := derivativeBracket D a q.1 q.2 / (a q.1 * a q.2) with hg
  have hVal2 : ∀ v : Valuation F Γ, (∀ i, v (a i) = n746359 v a) → v g ≤ f670928 D v a := by
    intro v hWitness
    rw [hg, map_div₀, map_mul, hWitness, hWitness, ← pow_two, f670928, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_left (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (derivativeBracket D a q.1 q.2))
      (Finset.mem_univ q)) _
  have hg0 : S.projectedUnitValuation g = f670928 D S.projectedUnitValuation a := by
    rw [hg, map_div₀, map_mul, hProdNonneg2, hProdNonneg2, ← pow_two, f670928]
    exact congrArg (· / n746359 S.projectedUnitValuation a ^ 2) hq.symm
  have hY : f670928 D S.projectedUnitValuation a ≠ 0 := by
    intro h0
    apply ht.1.1
    have : X ^ 2 = 0 := by rw [hB, h0]; simp
    exact pow_eq_zero_iff (two_ne_zero) |>.mp this
  have hgne : g ≠ 0 := by
    intro h0; apply hY; rw [← hg0, h0, map_zero]
  have hWidthPos : ∀ d, S.w d g ≠ 0 := fun d => by simpa using hgne
  have reduction_main2 : ∀ d, 0 ≤ secondaryOrder (S.w d g) := by
    intro d
    have h1 : S.w d g ≤ f670928 D S.projectedUnitValuation a :=
      le_trans (hVal2 (S.w d) (root_val_ge_bound S a hO d)) (hle d)
    have h2 := (le_iff_valuation_order_ge_of_dim_eq2 (hWidthPos d) hY (by rw [S.size, hg0])).mp h1
    rw [← hg0, S.real2] at h2
    exact h2
  have heq : S.w d g = f670928 D S.projectedUnitValuation a :=
    eq_of_dim_eq_of_valuation_order_eq8 (hWidthPos d) hY (by rw [S.size, hg0]) (by rw [valuation_order_eq_zero_of_forall_nonneg S g reduction_main2 d, ← hg0, S.real2])
  rw [hB]
  apply pow_le_pow_left'
  rw [← heq]
  exact hVal2 (S.w d) (root_val_ge_bound S a hO d)

theorem val_mul_const_eq {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F) (t : Γ)
    (h : ∀ i, v (c i) = t) : n746359 v c = t := by
  unfold n746359
  simp only [h]
  exact Finset.sup_const Finset.univ_nonempty _

theorem ext_coeff_val_eq {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (a : Fin 4 → F) (z : K) (t : Γ) (hz : v (algebraMap K F z) = 1)
    (ht : ∀ i, v (a i) = t) (q : Fin 3 × Bool) :
    v (![derivativeBracket D a 2 3, derivativeBracket D a 1 3, derivativeBracket D a 1 2] q.1) / t ^ 2 ≤ o153732 D v (selectedColumn a (algebraMap K F z) q) := by
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have hc : ∀ i, v (selectedColumn a (algebraMap K F z) q i) = t := by
    obtain ⟨i, s⟩ := q
    intro k
    fin_cases i <;> cases s <;> fin_cases k <;>
      simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, map_mul, hz, ht]
  unfold o153732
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

theorem choice_root_exists (hCBound : Choice) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K)
    (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X)
    (hB : X ^ 2 = f670928 D S.projectedUnitValuation a ^ 4) (d : S.Dir) (q : Fin 3 × Bool)
    (hem : ¬ e721402 (S.w d) (selectedColumn a (algebraMap K F z) q) < 1) (g : F)
    (hg : S.w d g = f670928 D S.projectedUnitValuation a) (hgn : S.w d g ≤ o153732 D (S.w d) (selectedColumn a (algebraMap K F z) q)) :
    ¬ IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) q) := by
  intro hR
  have hR' := hR
  unfold IsAdmissibleBlock at hR'
  rw [if_neg hem] at hR'
  obtain ⟨-, -, hnn, -⟩ := hR'
  have h2 : S.w d 2 < 1 := by
    by_cases hPow20 : S.w d (2 : F) = 0
    · rw [hPow20]; exact zero_lt_one
    have h0 : S.projectedUnitValuation (2 : F) < 1 := by simpa using S.small
    have hLeftNeZero : (2 : F) ≠ 0 := fun h => hPow20 (by rw [h, map_zero])
    apply lt_of_dim_lt_right one_ne_zero
    rw [S.size]
    have := le_of_dim_eq_of_ord_le (γ := S.projectedUnitValuation (2 : F)) (γ' := S.projectedUnitValuation 1) (by simpa using hLeftNeZero)
      (by simp) (by rw [S.real2, S.real2]) (by simpa using h0)
    simpa using this
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hRepresentation10 := (hCBound K F D (S.w d) (S.δ d) a (algebraMap K F z) h2 (S.ap d) hz' hs q).2 hR
  have hb := ht.1.2.2.2 d
  rw [hRepresentation10.1, hB] at hb
  have hz2 : (o153732 D (S.w d) (selectedColumn a (algebraMap K F z) q) *
      f670928 D (S.w d) (selectedColumn a (algebraMap K F z) q)) ^ 2 ≤ primaryBoundSquared D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) q) := by
    unfold primaryBoundSquared
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hYNonneg : f670928 D S.projectedUnitValuation a ≠ 0 := by
    intro h0
    apply ht.1.1
    have : X ^ 2 = 0 := by rw [hB, h0]; simp
    exact (pow_eq_zero_iff two_ne_zero).mp this
  have hY : f670928 D S.projectedUnitValuation a ≤ o153732 D (S.w d) (selectedColumn a (algebraMap K F z) q) := hg ▸ hgn
  have hpos : 0 < o153732 D (S.w d) (selectedColumn a (algebraMap K F z) q) :=
    lt_of_lt_of_le (zero_lt_iff.mpr hYNonneg) hY
  have hm : f670928 D S.projectedUnitValuation a * f670928 D S.projectedUnitValuation a <
      o153732 D (S.w d) (selectedColumn a (algebraMap K F z) q) * f670928 D (S.w d) (selectedColumn a (algebraMap K F z) q) :=
    lt_of_le_of_lt (mul_le_mul_left hY _)
      (mul_lt_mul_of_pos_left (lt_of_le_of_lt hY hnn) hpos)
  have hHalfBound := pow_lt_pow_left₀ hm zero_le two_ne_zero
  have e : (f670928 D S.projectedUnitValuation a * f670928 D S.projectedUnitValuation a) ^ 2 = f670928 D S.projectedUnitValuation a ^ 4 := by
    rw [← sq, ← pow_mul]
  rw [e] at hHalfBound
  exact absurd (lt_of_lt_of_le hHalfBound (le_trans hz2 hb)) (lt_irrefl _)

theorem ext_norm_val_le {K F : Type} [Field K] [Field F] [Algebra K F] (v : Valuation F Γ)
    (z : K) (hz : z ^ 8 = -1) : v (algebraMap K F z) = 1 := by
  have hMulLe33 : v (algebraMap K F z) ^ 8 = 1 := by
    rw [← map_pow, ← map_pow, hz, map_neg, map_one, Valuation.map_neg, map_one]
  rcases lt_trichotomy (v (algebraMap K F z)) 1 with h | h | h
  · exact absurd hMulLe33 (ne_of_lt (pow_lt_one₀ zero_le h (by norm_num)))
  · exact h
  · exact absurd hMulLe33 (ne_of_gt (one_lt_pow₀ h (by norm_num)))

theorem choice_root_val_bound (hCBound : Choice) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a)
    (ht : Top S a (algebraMap K F z) X) (hB : X ^ 2 = f670928 D S.projectedUnitValuation a ^ 4)
    (hO : ∀ i j, S.projectedUnitValuation (a i - a j) < n746359 S.projectedUnitValuation a)
    (hC : ∀ d q, ¬ e721402 (S.w d) (selectedColumn a (algebraMap K F z) q) < 1)
    (hL : ∀ d (f : Fin 3), S.w d (![derivativeBracket D a 2 3 / (a 2 * a 3), derivativeBracket D a 1 3 / (a 1 * a 3),
      derivativeBracket D a 1 2 / (a 1 * a 2)] f) = f670928 D S.projectedUnitValuation a) :
    ∀ d q, ¬ IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) q) := by
  intro d q
  have ht' := root_val_ge_bound S a hO d
  have hControl4 := ext_coeff_val_eq D (S.w d) a z (n746359 (S.w d) a) (ext_norm_val_le _ z hz) ht' q
  refine choice_root_exists hCBound D S a z X hz hs ht hB d q (hC d q) _ (hL d q.1) ?_
  refine le_trans (le_of_eq ?_) hControl4
  obtain ⟨i, s⟩ := q
  fin_cases i <;> simp [map_div₀, map_mul, ht', sq]

theorem alg_poly_val_ne_zero {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (g : F) (κ : K) (Y : Γ)
    (hκ : S.projectedUnitValuation (algebraMap K F κ) = Y) (hg : S.projectedUnitValuation (g - algebraMap K F κ) < Y) (d : S.Dir) :
    S.w d g = Y := by
  have hY : Y ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hg)
  have hc0 : algebraMap K F κ ≠ 0 := fun h => hY (by rw [← hκ, h, map_zero])
  have hConstSq : S.w d (algebraMap K F κ) ≠ 0 := by simpa using hc0
  have hcd : S.w d (algebraMap K F κ) = Y := by
    rw [← hκ]
    exact eq_of_dim_eq_of_valuation_order_eq8 hConstSq (by simpa using hc0) (S.size _ _) (by rw [S.const, S.real2])
  rw [← hcd]
  apply Valuation.map_eq_of_sub_lt
  by_cases hz : g - algebraMap K F κ = 0
  · rw [hz, map_zero]; exact zero_lt_iff.mpr hConstSq
  apply lt_of_dim_lt_right hConstSq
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
    n746359 w c = n746359 w a ∧ f670928 D w c = f670928 D w a := by
  have hWitness : ∀ i, w (c i) = w (a (e i)) := fun i => by rw [hc, map_mul, hw, one_mul]
  have hp : ∀ i j, w (derivativeBracket D c i j) = w (derivativeBracket D a (e i) (e j)) := by
    intro i j
    have h : derivativeBracket D c i j = u i * u j * derivativeBracket D a (e i) (e j) := by
      simp only [derivativeBracket, hc, Derivation.leibniz, hu, smul_zero, add_zero, smul_eq_mul]
      ring
    rw [h, map_mul, map_mul, hw, hw, one_mul, one_mul]
  have hn : n746359 w c = n746359 w a := by
    unfold n746359
    simp only [hWitness]
    exact prod_equiv_perm_eq e (fun i => w (a i))
  refine ⟨hn, ?_⟩
  unfold f670928
  rw [hn]
  congr 1
  simp only [hp]
  exact prod_equiv_perm_eq (e.prodCongr e) (fun q : Fin 4 × Fin 4 => w (derivativeBracket D a q.1 q.2))

theorem coeff_val_le_root {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (z : K) (hz : w (algebraMap K F z) = 1) (q : Fin 3 × Bool) :
    n746359 w (selectedColumn a (algebraMap K F z) q) = n746359 w a ∧ f670928 D w (selectedColumn a (algebraMap K F z) q) = f670928 D w a := by
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have hu1 : ∀ i, D ((1 : Fin 4 → F) i) = 0 := fun i => by simp
  have hw1 : ∀ i, w ((1 : Fin 4 → F) i) = 1 := fun i => by simp
  have huZ : ∀ i, D (![1, algebraMap K F z, 1, algebraMap K F z] i) = 0 := by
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
      huZ hwz (by intro k; fin_cases k <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3])
  · exact coeff_val_lt_root D w a _ _ ⟨![2, 1, 0, 3], ![2, 1, 0, 3], by decide, by decide⟩
      huZ hwz (by intro k; fin_cases k <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3])

theorem step_root_bound (hHeightEstimates : DyadicOcticApproximationBounds) (hCBound : Choice) (hCAux7 : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X) (ho : IsSelectionBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.projectedUnitValuation a ^ 4)
    (hO : ∀ i j, S.projectedUnitValuation (a i - a j) < n746359 S.projectedUnitValuation a) (hC : ∀ d q, ¬ e721402 (S.w d) (selectedColumn a (algebraMap K F z) q) < 1) :
    S.projectedUnitValuation ((m768693 D S.δ0 a 0 / a 0 ^ 3) ^ 2 + (derivativeBracket D a 1 3 / (a 1 * a 3)) * (derivativeBracket D a 2 3 / (a 2 * a 3))) < f670928 D S.projectedUnitValuation a ^ 2 := by
  have hNonzero := hs.ne
  have hProdNonneg2 : ∀ i, S.projectedUnitValuation (a i) = n746359 S.projectedUnitValuation a := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.projectedUnitValuation (a i))
    have hk' : n746359 S.projectedUnitValuation a = S.projectedUnitValuation (a k) := hk
    intro i
    rw [hk']
    apply Valuation.map_eq_of_sub_lt
    rw [← hk']; exact hO i k
  have hnA : n746359 S.projectedUnitValuation a ≠ 0 := by rw [← hProdNonneg2 0]; simpa using hNonzero 0
  have h2 : S.projectedUnitValuation 2 < 1 := by simpa using S.small
  have hSizeBound2 : X ≤ f670928 D S.projectedUnitValuation a ^ 2 := by
    have h : X ^ 2 ≤ (f670928 D S.projectedUnitValuation a ^ 2) ^ 2 := by rw [hB, ← pow_mul]
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp h
  have hY : f670928 D S.projectedUnitValuation a ≠ 0 := by
    intro h0
    apply ht.1.1
    have : X ^ 2 = 0 := by rw [hB, h0]; simp
    exact (pow_eq_zero_iff two_ne_zero).mp this
  have hYAux : 0 < f670928 D S.projectedUnitValuation a ^ 2 := zero_lt_iff.mpr (pow_ne_zero 2 hY)
  have hElim2 : selectedSecondaryBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) = chartBoundSup D S.projectedUnitValuation S.δ0 a := by
    unfold selectedSecondaryBound
    rw [dif_neg ho.1, dif_neg (fun ⟨q, hq⟩ => hA q hq)]
  have hUnit : chartBound5 D S.projectedUnitValuation S.δ0 a ≤ chartBoundSup D S.projectedUnitValuation S.δ0 a := by
    unfold chartBoundSup
    exact Finset.le_sup (f := fun k => chartBound5 D S.projectedUnitValuation S.δ0 (kleinFourPermute k a)) (Finset.mem_univ 0)
  have hChartValueEq : chartBound5 D S.projectedUnitValuation S.δ0 a = n746359 S.projectedUnitValuation a * S.projectedUnitValuation (firstChartExpression D S.δ0 a) := by
    unfold chartBound5; rw [if_pos (hProdNonneg2 0)]
  have hT1 : S.projectedUnitValuation (firstChartExpression D S.δ0 a * a 0) < f670928 D S.projectedUnitValuation a ^ 2 := by
    rw [map_mul, hProdNonneg2 0, mul_comm, ← hChartValueEq]
    calc chartBound5 D S.projectedUnitValuation S.δ0 a ≤ selectedSecondaryBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) := hElim2 ▸ hUnit
      _ ≤ S.projectedUnitValuation 2 * X := ht.2.2.1
      _ ≤ S.projectedUnitValuation 2 * f670928 D S.projectedUnitValuation a ^ 2 := mul_le_mul' le_rfl hSizeBound2
      _ < f670928 D S.projectedUnitValuation a ^ 2 := mul_lt_of_lt_one_left hYAux h2
  have hLabelBound : ∀ i j, S.projectedUnitValuation (derivativeBracket D a i j / (a i * a j)) ≤ f670928 D S.projectedUnitValuation a := by
    intro i j
    rw [map_div₀, map_mul, hProdNonneg2, hProdNonneg2, ← pow_two, f670928, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul' (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.projectedUnitValuation (derivativeBracket D a q.1 q.2))
      (Finset.mem_univ (i, j))) le_rfl
  have hu : ∀ i, S.projectedUnitValuation (a i / a 0 - 1) < 1 := by
    intro i
    have e : a i / a 0 - 1 = (a i - a 0) / a 0 := by field_simp [hNonzero 0]
    rw [e, map_div₀, hProdNonneg2 0]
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
  have hR5 : S.projectedUnitValuation (1 - (a 1 * a 2 * a 3 / a 0 ^ 3) ^ 2) < 1 := by
    rw [Valuation.map_sub_swap, sq]; exact hm _ _ hr1 hr1
  have hUpperBound : S.projectedUnitValuation (derivativeBracket D a 1 3 / (a 1 * a 3) * (derivativeBracket D a 2 3 / (a 2 * a 3)) *
      (1 - (a 1 * a 2 * a 3 / a 0 ^ 3) ^ 2)) < f670928 D S.projectedUnitValuation a ^ 2 := by
    rw [map_mul, map_mul]
    calc _ ≤ f670928 D S.projectedUnitValuation a * f670928 D S.projectedUnitValuation a * S.projectedUnitValuation (1 - (a 1 * a 2 * a 3 / a 0 ^ 3) ^ 2) :=
          mul_le_mul' (mul_le_mul' (hLabelBound 1 3) (hLabelBound 2 3)) le_rfl
      _ < f670928 D S.projectedUnitValuation a * f670928 D S.projectedUnitValuation a := mul_lt_of_lt_one_right (by rw [← sq]; exact hYAux) hR5
      _ = f670928 D S.projectedUnitValuation a ^ 2 := (sq _).symm
  have e : (m768693 D S.δ0 a 0 / a 0 ^ 3) ^ 2 + derivativeBracket D a 1 3 / (a 1 * a 3) * (derivativeBracket D a 2 3 / (a 2 * a 3)) =
      firstChartExpression D S.δ0 a * a 0 + derivativeBracket D a 1 3 / (a 1 * a 3) * (derivativeBracket D a 2 3 / (a 2 * a 3)) *
        (1 - (a 1 * a 2 * a 3 / a 0 ^ 3) ^ 2) := by
    simp only [firstChartExpression]
    field_simp [hNonzero 0, hNonzero 1, hNonzero 2, hNonzero 3]
    ring
  rw [e]
  exact Valuation.map_add_lt _ hT1 hUpperBound

theorem deriv_eval_val_lt {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) :
    m768693 D δ b 0 = 4 * (b 1 * D (b 2) * δ (b 3) - b 1 * δ (b 2) * D (b 3) - D (b 1) * b 2 * δ (b 3)
      + D (b 1) * δ (b 2) * b 3 + δ (b 1) * b 2 * D (b 3) - δ (b 1) * D (b 2) * b 3) ∧
    m768693 D δ b 1 = 4 * (b 0 * D (b 2) * δ (b 3) - b 0 * δ (b 2) * D (b 3) - D (b 0) * b 2 * δ (b 3)
      + D (b 0) * δ (b 2) * b 3 + δ (b 0) * b 2 * D (b 3) - δ (b 0) * D (b 2) * b 3) ∧
    m768693 D δ b 2 = 4 * (b 0 * D (b 1) * δ (b 3) - b 0 * δ (b 1) * D (b 3) - D (b 0) * b 1 * δ (b 3)
      + D (b 0) * δ (b 1) * b 3 + δ (b 0) * b 1 * D (b 3) - δ (b 0) * D (b 1) * b 3) ∧
    m768693 D δ b 3 = 4 * (b 0 * D (b 1) * δ (b 2) - b 0 * δ (b 1) * D (b 2) - D (b 0) * b 1 * δ (b 2)
      + D (b 0) * δ (b 1) * b 2 + δ (b 0) * b 1 * D (b 2) - δ (b 0) * D (b 1) * b 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [m768693, deletedRowDerivativeMinor, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply] <;>
    simp [Fin.succAbove] <;> ring_nf

theorem deriv_eval_val_le {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool) (hq : q.1 ≠ 2)
    (k : Fin 4) : ∃ j, m768693 D δ (selectedColumn a ζ q) k = m768693 D δ a j ∨ m768693 D δ (selectedColumn a ζ q) k = -m768693 D δ a j := by
  obtain ⟨i, s⟩ := q
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp_all
  have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
  obtain ⟨h0, h1, h2, h3⟩ := deriv_eval_val_lt D δ (selectedColumn a ζ (i, s))
  obtain ⟨hStepAux5, g1, g2, reduce_last_normalized_ratio_eq_one⟩ := deriv_eval_val_lt D δ a
  rcases hi with rfl | rfl <;> cases s <;> rcases hk with rfl | rfl | rfl | rfl <;>
    simp only [h0, h1, h2, h3] <;>
    simp only [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Bool.false_eq_true, ite_false, ite_true] <;>
    first
    | (refine ⟨0, Or.inl ?_⟩; rw [hStepAux5] <;> ring1)
    | (refine ⟨0, Or.inr ?_⟩; rw [hStepAux5] <;> ring1)
    | (refine ⟨1, Or.inl ?_⟩; rw [g1] <;> ring1)
    | (refine ⟨1, Or.inr ?_⟩; rw [g1] <;> ring1)
    | (refine ⟨2, Or.inl ?_⟩; rw [g2] <;> ring1)
    | (refine ⟨2, Or.inr ?_⟩; rw [g2] <;> ring1)
    | (refine ⟨3, Or.inl ?_⟩; rw [reduce_last_normalized_ratio_eq_one] <;> ring1)
    | (refine ⟨3, Or.inr ?_⟩; rw [reduce_last_normalized_ratio_eq_one] <;> ring1)

theorem val_inv_eq_of {F : Type} [Field F] (v : Valuation F Γ) (x y : F) (t : Γ)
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
    a 0 ^ 7 * m768693 D δ a 1 - a 1 ^ 7 * m768693 D δ a 0 =
      4 * (a 0 ^ 7 * δ (a 0) + a 3 ^ 7 * δ (a 3) - a 1 ^ 7 * δ (a 1) - a 2 ^ 7 * δ (a 2)) *
        derivativeBracket D a 2 3 ∧
    a 0 ^ 7 * m768693 D δ a 2 + a 2 ^ 7 * m768693 D δ a 0 =
      4 * (a 0 ^ 7 * δ (a 0) + a 3 ^ 7 * δ (a 3) - a 1 ^ 7 * δ (a 1) - a 2 ^ 7 * δ (a 2)) *
        derivativeBracket D a 1 3 ∧
    a 0 ^ 7 * m768693 D δ a 3 + a 3 ^ 7 * m768693 D δ a 0 =
      4 * (a 0 ^ 7 * δ (a 0) + a 3 ^ 7 * δ (a 3) - a 1 ^ 7 * δ (a 1) - a 2 ^ 7 * δ (a 2)) *
        derivativeBracket D a 1 2 := by
  obtain ⟨hStepAux5, g1, g2, reduce_last_normalized_ratio_eq_one⟩ := deriv_eval_val_lt D δ a
  refine ⟨?_, ?_, ?_⟩
  · rw [hStepAux5, g1, derivativeBracket]
    linear_combination (4 * (D (a 2) * δ (a 3) - δ (a 2) * D (a 3))) * hx -
      (4 * (a 2 * δ (a 3) - δ (a 2) * a 3)) * hd
  · rw [hStepAux5, g2, derivativeBracket]
    linear_combination (4 * (D (a 1) * δ (a 3) - δ (a 1) * D (a 3))) * hx -
      (4 * (a 1 * δ (a 3) - δ (a 1) * a 3)) * hd
  · rw [hStepAux5, reduce_last_normalized_ratio_eq_one, derivativeBracket]
    linear_combination (4 * (D (a 1) * δ (a 2) - δ (a 1) * D (a 2))) * hx -
      (4 * (a 1 * δ (a 2) - δ (a 1) * a 2)) * hd

theorem val_pow_eq_of {F : Type} [Field F] (v : Valuation F Γ) (x y M M0 η P s : F)
    (N f670928 : Γ) (hs : s = 1 ∨ s = -1) (hx : v x = N) (hy : v y = N) (hxy : v (y - x) < N)
    (hN : N ≠ 0) (hep : f670928 ≠ 0) (h2 : v 2 < 1) (hMBound : v M0 ≤ f670928 * N ^ 3) (hη : v η < N ^ 8)
    (hP : v P ≤ f670928 * N ^ 2) (auxiliaryBlockCompatibility : x ^ 7 * M + s * y ^ 7 * M0 = η * P) :
    v (M - M0) < f670928 * N ^ 3 := by
  have hE : 0 < f670928 * N ^ 3 := zero_lt_iff.mpr (mul_ne_zero hep (pow_ne_zero _ hN))
  have hTwoLeE : 0 < f670928 * N ^ 2 := zero_lt_iff.mpr (mul_ne_zero hep (pow_ne_zero _ hN))
  have hPowAux : 0 < N ^ 7 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have hvs : v s = 1 := by rcases hs with rfl | rfl <;> simp
  have e1 : N ^ 8 * (f670928 * N ^ 2) = N ^ 7 * (f670928 * N ^ 3) := by
    have a1 : N ^ 8 = N ^ 7 * N := pow_succ N 7
    have a2 : N ^ 3 = N ^ 2 * N := pow_succ N 2
    rw [a1, a2]; ac_rfl
  have hA : v (η * P) < N ^ 7 * (f670928 * N ^ 3) := by
    rw [map_mul, ← e1]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hP zero_le) (mul_lt_mul_of_pos_right hη hTwoLeE)
  have hB : v (s * (y ^ 7 - x ^ 7) * M0) < N ^ 7 * (f670928 * N ^ 3) := by
    rw [map_mul, map_mul, hvs, one_mul]
    have hd := val_inv_eq_of v y x N hy.le hx.le hxy 7 (by norm_num)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hMBound zero_le) (mul_lt_mul_of_pos_right hd hE)
  have hC : v (M + s * M0) < f670928 * N ^ 3 := by
    have e2 : x ^ 7 * (M + s * M0) = η * P - s * (y ^ 7 - x ^ 7) * M0 := by
      rw [← auxiliaryBlockCompatibility]; ring
    have h3 : v (x ^ 7 * (M + s * M0)) < N ^ 7 * (f670928 * N ^ 3) := by
      rw [e2]; exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hA hB)
    rw [map_mul, map_pow, hx] at h3
    exact (mul_lt_mul_iff_right₀ hPowAux).mp h3
  rcases hs with rfl | rfl
  · have e3 : M - M0 = (M + 1 * M0) - 2 * M0 := by ring
    rw [e3]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _)      (max_lt hC ?_)
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left      hMBound zero_le) (mul_lt_of_lt_one_left hE h2)
  · have e3 : M - M0 = M + -1 * M0 := by ring
    rw [e3]; exact hC

theorem step_val_estimate (hHeightEstimates : DyadicOcticApproximationBounds) (hCBound : Choice) (hCAux7 : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X) (ho : IsSelectionBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.projectedUnitValuation a ^ 4)
    (hO : ∀ i j, S.projectedUnitValuation (a i - a j) < n746359 S.projectedUnitValuation a) (hC : ∀ d q, ¬ e721402 (S.w d) (selectedColumn a (algebraMap K F z) q) < 1) :
    ∀ q : Fin 3 × Bool, q.1 ≠ 2 → ∀ k,
      S.projectedUnitValuation (m768693 D S.δ0 (selectedColumn a (algebraMap K F z) q) k - m768693 D S.δ0 a 0) < f670928 D S.projectedUnitValuation a * n746359 S.projectedUnitValuation a ^ 3 := by
  intro q hq k
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hWitness : ∀ i, S.projectedUnitValuation (a i) = n746359 S.projectedUnitValuation a := by
    obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.projectedUnitValuation (a i))
    have hm' : n746359 S.projectedUnitValuation a = S.projectedUnitValuation (a m) := hm
    intro i
    rw [hm']
    apply Valuation.map_eq_of_sub_lt
    rw [← hm']; exact hO i m
  have hN : n746359 S.projectedUnitValuation a ≠ 0 := by rw [← hWitness 0]; simpa using hs.ne 0
  have hep : f670928 D S.projectedUnitValuation a ≠ 0 := by
    intro h0; apply ht.1.1
    have : X ^ 2 = 0 := by rw [hB, h0]; simp
    exact (pow_eq_zero_iff two_ne_zero).mp this
  have hE : 0 < f670928 D S.projectedUnitValuation a * n746359 S.projectedUnitValuation a ^ 3 :=
    zero_lt_iff.mpr (mul_ne_zero hep (pow_ne_zero _ hN))
  have h2 : S.projectedUnitValuation (2 : F) < 1 := by simpa using S.small
  have h2p : 0 < S.projectedUnitValuation (2 : F) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr two_ne_zero)
  have hjm : ∀ j, S.projectedUnitValuation (m768693 D S.δ0 a j) ≤ f670928 D S.projectedUnitValuation a * n746359 S.projectedUnitValuation a ^ 3 := by
    have hxi := ho.2.1
    unfold selectedPrimaryBoundSquared at hxi
    rw [dif_neg ho.1, dif_neg (fun ⟨q, hq⟩ => hA q hq), hB] at hxi
    have hmax : max (f670928 D S.projectedUnitValuation a) (normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a) ≤ f670928 D S.projectedUnitValuation a :=
      (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num : (4 : ℕ) ≠ 0)).mp hxi.le
    intro j
    have hmn : normalizedCubicMinor D S.projectedUnitValuation S.δ0 a j ≤ f670928 D S.projectedUnitValuation a :=
      le_trans (Finset.le_sup (f := normalizedCubicMinor D S.projectedUnitValuation S.δ0 a) (Finset.mem_univ j))
        (le_trans (le_max_right _ _) hmax)
    unfold normalizedCubicMinor at hmn
    exact (div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero 3 hN))).mp hmn
  obtain ⟨e, he⟩ : ∃ e : F, e = a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4 := ⟨_, rfl⟩
  have hFourth4 : ∀ i j, S.projectedUnitValuation (a i ^ 4 - a j ^ 4) < n746359 S.projectedUnitValuation a ^ 4 := fun i j =>
    val_inv_eq_of S.projectedUnitValuation _ _ _ (hWitness i).le (hWitness j).le (hO i j) 4 (by norm_num)
  have hFourBound : ∀ i, S.projectedUnitValuation (a i ^ 4) ≤ n746359 S.projectedUnitValuation a ^ 4 := fun i => by rw [map_pow, hWitness]
  have hc : S.projectedUnitValuation (a 1 ^ 4 + a 2 ^ 4 - a 0 ^ 4) ≤ n746359 S.projectedUnitValuation a ^ 4 :=
    Valuation.map_sub_le _ (Valuation.map_add_le _ (hFourBound 1) (hFourBound 2)) (hFourBound 0)
  have auxiliaryBlockCompatibility : e ^ 2 = 2 * -(e * (a 1 ^ 4 + a 2 ^ 4 - a 0 ^ 4) +
      (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4)) := by
    rw [he]; linear_combination hs.eq
  have hESq : S.projectedUnitValuation e ^ 2 < S.projectedUnitValuation 2 * n746359 S.projectedUnitValuation a ^ 8 := by
    have hb : S.projectedUnitValuation e ^ 2 ≤ S.projectedUnitValuation 2 * max (S.projectedUnitValuation e * n746359 S.projectedUnitValuation a ^ 4)
        (S.projectedUnitValuation (a 0 ^ 4 - a 1 ^ 4) * S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4)) := by
      rw [← map_pow, auxiliaryBlockCompatibility, map_mul, Valuation.map_neg]
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      refine le_trans (Valuation.map_add _ _ _) (max_le_max ?_ (le_of_eq (map_mul _ _ _)))
      rw [map_mul]
      exact mul_le_mul_of_nonneg_left hc zero_le
    have hProdBound : S.projectedUnitValuation (a 0 ^ 4 - a 1 ^ 4) * S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) < n746359 S.projectedUnitValuation a ^ 8 := by
      have := mul_lt_mul'' (hFourth4 0 1) (hFourth4 0 2) zero_le zero_le
      rwa [← pow_add] at this
    have hEightLower : 0 < S.projectedUnitValuation 2 * n746359 S.projectedUnitValuation a ^ 8 :=
      mul_pos h2p (zero_lt_iff.mpr (pow_ne_zero _ hN))
    rcases le_total (S.projectedUnitValuation e * n746359 S.projectedUnitValuation a ^ 4)
        (S.projectedUnitValuation (a 0 ^ 4 - a 1 ^ 4) * S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4)) with hm | hm
    · rw [max_eq_right hm] at hb
      exact lt_of_le_of_lt hb (mul_lt_mul_of_pos_left hProdBound h2p)
    · rw [max_eq_left hm] at hb
      by_cases he0 : S.projectedUnitValuation e = 0
      · rw [he0, zero_pow two_ne_zero]; exact hEightLower
      have h1 : S.projectedUnitValuation e ≤ S.projectedUnitValuation 2 * n746359 S.projectedUnitValuation a ^ 4 := by
        have h3 : S.projectedUnitValuation e * S.projectedUnitValuation e ≤ S.projectedUnitValuation e * (S.projectedUnitValuation 2 * n746359 S.projectedUnitValuation a ^ 4) := by
          rw [← sq, mul_left_comm]; exact hb
        by_contra hlt
        exact absurd h3
          (not_le.mpr (mul_lt_mul_of_pos_left (not_le.mp hlt) (zero_lt_iff.mpr he0)))
      have hEstimate12 : (S.projectedUnitValuation 2 * n746359 S.projectedUnitValuation a ^ 4) ^ 2 = S.projectedUnitValuation 2 * (S.projectedUnitValuation 2 * n746359 S.projectedUnitValuation a ^ 8) := by
        rw [mul_pow, ← pow_mul, sq, mul_assoc]
      calc S.projectedUnitValuation e ^ 2 ≤ (S.projectedUnitValuation 2 * n746359 S.projectedUnitValuation a ^ 4) ^ 2 := pow_le_pow_left' h1 2
        _ = S.projectedUnitValuation 2 * (S.projectedUnitValuation 2 * n746359 S.projectedUnitValuation a ^ 8) := hEstimate12
        _ < S.projectedUnitValuation 2 * n746359 S.projectedUnitValuation a ^ 8 := mul_lt_of_lt_one_left hEightLower h2
  obtain ⟨η, hη⟩ : ∃ η : F, η = 4 * (a 0 ^ 7 * S.δ0 (a 0) + a 3 ^ 7 * S.δ0 (a 3) -
      a 1 ^ 7 * S.δ0 (a 1) - a 2 ^ 7 * S.δ0 (a 2)) := ⟨_, rfl⟩
  have hR1 := (hHeightEstimates K F S.projectedUnitValuation S.δ0 h2 S.alpha_grade_zero_projection).1 a hs.eq
  rw [← hη, ← he] at hR1
  have hBaseValLt : S.projectedUnitValuation η < n746359 S.projectedUnitValuation a ^ 8 := by
    have hsplit : η = (η + e ^ 2 / 2) - e ^ 2 / 2 := by ring
    rw [hsplit]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt hR1
        (mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ hN)) h2)
    · rw [map_div₀, map_pow, div_lt_iff₀ h2p, mul_comm]; exact hESq
  have hd : a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) = a 1 ^ 7 * D (a 1) + a 2 ^ 7 * D (a 2) := by
    have h := congrArg D hs.eq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h
    have hMulLe33 : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ hMulLe33
    norm_num at h
    linear_combination h
  obtain ⟨one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant⟩ := alg_eval_val_lt_one D S.δ0 a hs.eq hd
  rw [← hη] at one_le_I_two alpha_add_three_le_two_pow_I_two one_le_second_constant
  have hLabelBound : ∀ r s, S.projectedUnitValuation (derivativeBracket D a r s) ≤ f670928 D S.projectedUnitValuation a * n746359 S.projectedUnitValuation a ^ 2 := by
    intro r s
    unfold f670928
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hN)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.projectedUnitValuation (derivativeBracket D a q.1 q.2))
      (Finset.mem_univ (r, s))
  have hNondeg : ∀ j, S.projectedUnitValuation (m768693 D S.δ0 a j - m768693 D S.δ0 a 0) < f670928 D S.projectedUnitValuation a * n746359 S.projectedUnitValuation a ^ 3 := by
    intro j
    have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> simp
    rcases hj with rfl | rfl | rfl | rfl
    · rw [sub_self, map_zero]; exact hE
    · exact val_pow_eq_of S.projectedUnitValuation (a 0) (a 1) _ _ _ _ (-1) _ _ (Or.inr rfl) (hWitness 0) (hWitness 1)
        (hO 1 0) hN hep h2 (hjm 0) hBaseValLt (hLabelBound 2 3) (by rw [← one_le_I_two]; ring)
    · exact val_pow_eq_of S.projectedUnitValuation (a 0) (a 2) _ _ _ _ 1 _ _ (Or.inl rfl) (hWitness 0) (hWitness 2)
        (hO 2 0) hN hep h2 (hjm 0) hBaseValLt (hLabelBound 1 3) (by rw [← alpha_add_three_le_two_pow_I_two]; ring)
    · exact val_pow_eq_of S.projectedUnitValuation (a 0) (a 3) _ _ _ _ 1 _ _ (Or.inl rfl) (hWitness 0) (hWitness 3)
        (hO 3 0) hN hep h2 (hjm 0) hBaseValLt (hLabelBound 1 2) (by rw [← one_le_second_constant]; ring)
  have imported_bound_spec : ∀ j, S.projectedUnitValuation (m768693 D S.δ0 a j - m768693 D S.δ0 a 0) < f670928 D S.projectedUnitValuation a * n746359 S.projectedUnitValuation a ^ 3 ∧
      S.projectedUnitValuation (-m768693 D S.δ0 a j - m768693 D S.δ0 a 0) < f670928 D S.projectedUnitValuation a * n746359 S.projectedUnitValuation a ^ 3 := by
    intro j
    refine ⟨hNondeg j, ?_⟩
    have e1 : -m768693 D S.δ0 a j - m768693 D S.δ0 a 0 =
        -(m768693 D S.δ0 a j - m768693 D S.δ0 a 0) - 2 * m768693 D S.δ0 a 0 := by ring
    rw [e1]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
    · rw [Valuation.map_neg]; exact hNondeg j
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hjm 0) zero_le)
        (mul_lt_of_lt_one_left hE h2)
  obtain ⟨j, hj | hj⟩ := deriv_eval_val_le D S.δ0 a (algebraMap K F z) q hq k <;> rw [hj]
  exacts [(imported_bound_spec j).1, (imported_bound_spec j).2]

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

theorem val_eq_of_c_eq {F : Type} [Field F] (w : Valuation F Γ) {c : F}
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
    (hap : IsApproximateDerivation2 2 w δ) (h2 : w 2 < 1) (hPow20 : (2 : F) ≠ 0) : w (δ (-2) / 2 + 1) < 1 := by
  have hWeightAux4 : w (2 : F) ≠ 0 := by simpa using hPow20
  have e0 : δ 0 = 0 := by simpa using hap.mul 0 0
  have e1 : w (δ 1) ≤ w 2 := by
    have h := hap.mul 1 1
    simp only [Nat.cast_ofNat, mul_one, one_mul, map_one] at h
    have e : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
    rwa [e, Valuation.map_neg] at h
  have hNegOne4 : w (δ (-1)) ≤ w 2 := by
    have h := hap.add 1 (-1)
    rw [add_neg_cancel, e0] at h
    simp only [Nat.cast_ofNat, map_one, Valuation.map_neg, max_self, mul_one] at h
    have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
    rw [e]
    exact w.map_sub_le (by rwa [Valuation.map_neg]) e1
  have flip_conjugate_holds : w (δ 2 - 2) ≤ w 2 * w 2 := by simpa using hap.prime
  have hSecondEstimate5 : w (δ (-2) - (-1) * δ 2 - 2 * δ (-1)) ≤ w 2 * w 2 := by
    have h := hap.mul (-1) 2
    simp only [Nat.cast_ofNat, Valuation.map_neg, map_one, one_mul] at h
    rwa [show (-1 : F) * 2 = -2 by ring] at h
  have hsum : w (δ (-2) + 2) ≤ w 2 * w 2 := by
    have e : δ (-2) + 2 = (δ (-2) - (-1) * δ 2 - 2 * δ (-1)) - (δ 2 - 2) + 2 * δ (-1) := by
      ring
    rw [e]
    refine w.map_add_le (w.map_sub_le hSecondEstimate5 flip_conjugate_holds) ?_
    rw [map_mul]
    exact mul_le_mul' le_rfl hNegOne4
  have e : δ (-2) / 2 + 1 = (δ (-2) + 2) / 2 := by field_simp
  rw [e, map_div₀]
  exact lt_of_le_of_lt ((div_le_iff₀ (zero_lt_iff.mpr hWeightAux4)).mpr hsum) h2

theorem height_coeff_val_bound (hHeightEstimates : DyadicOcticApproximationBounds) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : IsApproximateDerivation2 2 w δ) (hPow20 : (2 : F) ≠ 0) (ζ : F) (hz : ζ ^ 8 = -1) (h1 : w ζ = 1)
    (hU : w (ζ - 1) < 1) : w (4 * δ ζ - 1) < 1 := by
  have hR := (hHeightEstimates K F w δ h2 hap).2 ζ hU
  rw [hz, show (-1 : F) - 1 = -2 by norm_num] at hR
  have hScaledSum4 : w (ζ ^ 2 - 1) ≤ 1 := (val_eq_of_c_eq w hU 2).le
  have hNAux3 : max (w (2 * (ζ ^ 2 - 1))) (max (w 4) (w (-2))) ≤ w 2 := by
    refine max_le ?_ (max_le ?_ ?_)
    · rw [map_mul]; exact (mul_le_mul' le_rfl hScaledSum4).trans_eq (mul_one _)
    · rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
      exact (mul_le_mul' le_rfl h2.le).trans_eq (mul_one _)
    · rw [Valuation.map_neg]
  have hA := val_delta_lt_one w δ hap h2 hPow20
  have h3 : w (4 * ζ ^ 7 * δ ζ + ζ ^ 4) < 1 := by
    have e : 4 * ζ ^ 7 * δ ζ + ζ ^ 4 =
        (δ (-2) / 2 + 1) - (δ (-2) / 2 - 4 * ζ ^ 7 * δ ζ - (ζ ^ 4 - 1)) := by ring
    rw [e]
    exact w.map_sub_lt hA (lt_of_le_of_lt (le_trans hR hNAux3) h2)
  have e : 4 * δ ζ - 1 = -ζ * (4 * ζ ^ 7 * δ ζ + ζ ^ 4) + (ζ ^ 5 - 1) := by
    linear_combination (4 * δ ζ) * hz
  rw [e]
  refine w.map_add_lt ?_ (val_eq_of_c_eq w hU 5)
  rw [map_mul, Valuation.map_neg, h1, one_mul]
  exact h3

theorem val_error_term_lt {F : Type} [Field F] (w : Valuation F Γ) {E : Γ} (hE : E ≠ 0)
    (M m m0 c1 c2 levelExponent T R : F) (he : M = c1 * m + c2 * levelExponent + R) (hc1 : w (c1 - 1) < 1)
    (hcBound3 : w (c2 - 1) < 1) (hm : w m ≤ E) (hmm : w (m - m0) < E) (hD : w levelExponent ≤ E)
    (hDT : w (levelExponent - T) < E) (hR : w R < E) : w (M - (m0 + T)) < E := by
  have e : M - (m0 + T) = (c1 * m - m) + (m - m0) + (c2 * levelExponent - levelExponent) + (levelExponent - T) + R := by
    rw [he]; ring
  rw [e]
  refine w.map_add_lt (w.map_add_lt (w.map_add_lt (w.map_add_lt ?_ hmm) ?_) hDT) hR
  · exact val_ne_of_c_ne w hc1 hm hE
  · exact val_ne_of_c_ne w hcBound3 hD hE

theorem root_approx_val_lt {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) (k : Fin 4) :
    m768693 D δ (swapPairs3 b) k = m768693 D δ b (k + 2) := by
  simp only [m768693]
  congr 1
  fin_cases k <;> simp [deletedRowDerivativeMinor, swapPairs3, Matrix.det_fin_three, Fin.succAbove] <;> ring

theorem root_approx_val_le {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hD : D ζ = 0) :
    m768693 D δ (reorderCoordinates ζ 2 a) 0 = -ζ ^ 2 * m768693 D δ a 0 + (-4 * ζ * δ ζ) * (a 2 * derivativeBracket D a 1 3) +
      4 * ζ * ((δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ) * derivativeBracket D a 3 2 +
        (δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ) * derivativeBracket D a 2 1) := by
  simp [m768693, deletedRowDerivativeMinor, reorderCoordinates, derivativeBracket, Matrix.det_fin_three, Fin.succAbove, Derivation.leibniz, hD]
  ring

theorem root_approx_unique {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hD : D ζ = 0) :
    m768693 D δ (reorderCoordinates ζ 2 a) 1 = -ζ * m768693 D δ a 3 + (4 * δ ζ) * (a 1 * derivativeBracket D a 0 2) +
      4 * ((δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ) * derivativeBracket D a 0 2) := by
  simp [m768693, deletedRowDerivativeMinor, reorderCoordinates, derivativeBracket, Matrix.det_fin_three, Fin.succAbove, Derivation.leibniz, hD]
  ring

theorem newton_step_val_lt {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hD : D ζ = 0) :
    m768693 D δ (reorderCoordinates ζ 2 a) 2 = -ζ ^ 2 * m768693 D δ a 2 + (4 * ζ * δ ζ) * (a 0 * derivativeBracket D a 1 3) +
      4 * ζ * ((δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ) * derivativeBracket D a 0 3 +
        (δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ) * derivativeBracket D a 1 0) := by
  simp [m768693, deletedRowDerivativeMinor, reorderCoordinates, derivativeBracket, Matrix.det_fin_three, Fin.succAbove, Derivation.leibniz, hD]
  ring

theorem newton_step_val_le {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hD : D ζ = 0) :
    m768693 D δ (reorderCoordinates ζ 2 a) 3 = -ζ * m768693 D δ a 1 + (-4 * δ ζ) * (a 3 * derivativeBracket D a 0 2) +
      4 * ((δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ) * derivativeBracket D a 2 0) := by
  simp [m768693, deletedRowDerivativeMinor, reorderCoordinates, derivativeBracket, Matrix.det_fin_three, Fin.succAbove, Derivation.leibniz, hD]
  ring

theorem step_newton_bound (hHeightEstimates : DyadicOcticApproximationBounds) (hCBound : Choice) (hCAux7 : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X) (ho : IsSelectionBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.projectedUnitValuation a ^ 4)
    (hO : ∀ i j, S.projectedUnitValuation (a i - a j) < n746359 S.projectedUnitValuation a) (hC : ∀ d q, ¬ e721402 (S.w d) (selectedColumn a (algebraMap K F z) q) < 1)
    (hM : ∀ q : Fin 3 × Bool, q.1 ≠ 2 → ∀ k,
      S.projectedUnitValuation (m768693 D S.δ0 (selectedColumn a (algebraMap K F z) q) k - m768693 D S.δ0 a 0) < f670928 D S.projectedUnitValuation a * n746359 S.projectedUnitValuation a ^ 3) :
    ∀ s k, S.projectedUnitValuation (m768693 D S.δ0 (selectedColumn a (algebraMap K F z) (2, s)) k - (m768693 D S.δ0 a 0 + a 0 ^ 3 * (derivativeBracket D a 1 3 / (a 1 * a 3)))) <
      f670928 D S.projectedUnitValuation a * n746359 S.projectedUnitValuation a ^ 3 := by
  have hζ1 : S.projectedUnitValuation (algebraMap K F z) = 1 := ext_norm_val_le _ z hz
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hDz : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have h2 : S.projectedUnitValuation (2 : F) < 1 := by simpa using S.small
  have hPow20 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (map_ne_zero _).mpr (by norm_num)
  have h80 : (8 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 8]
    exact (map_ne_zero _).mpr (by norm_num)
  have ha0 := hs.ne 0
  have hA7 := hs.ne 1
  have haAux6 := hs.ne 2
  have haLower2 := hs.ne 3
  have hProdNonneg2 : ∀ i, S.projectedUnitValuation (a i) = n746359 S.projectedUnitValuation a := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.projectedUnitValuation (a i))
    have hk' : n746359 S.projectedUnitValuation a = S.projectedUnitValuation (a k) := hk
    intro i
    rw [hk']
    apply Valuation.map_eq_of_sub_lt
    rw [← hk']; exact hO i k
  have hN : n746359 S.projectedUnitValuation a ≠ 0 := by rw [← hProdNonneg2 0]; simpa using ha0
  have hpBound : 0 < n746359 S.projectedUnitValuation a := zero_lt_iff.mpr hN
  have hLabelBound : ∀ i j, S.projectedUnitValuation (derivativeBracket D a i j) ≤ f670928 D S.projectedUnitValuation a * n746359 S.projectedUnitValuation a ^ 2 := by
    intro i j
    rw [f670928, div_mul_cancel₀ _ (pow_ne_zero 2 hN)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.projectedUnitValuation (derivativeBracket D a q.1 q.2))
      (Finset.mem_univ (i, j))
  have hep : f670928 D S.projectedUnitValuation a ≠ 0 := by
    intro h0
    have h := hLabelBound 0 1
    rw [h0, zero_mul] at h
    exact hs.exists_nondegenerate_index 0 1 (by decide) (by simpa using le_antisymm h zero_le)
  set E := f670928 D S.projectedUnitValuation a * n746359 S.projectedUnitValuation a ^ 3 with hEEq
  have hE : E ≠ 0 := mul_ne_zero hep (pow_ne_zero 3 hN)
  have hPair : 0 < E := zero_lt_iff.mpr hE
  have hjm : normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a ≤ f670928 D S.projectedUnitValuation a := by
    have h := ht.2.1
    unfold selectedPrimaryBoundSquared at h
    rw [dif_neg ho.1, dif_neg (fun ⟨q, hq⟩ => hA q hq), hB] at h
    have h' := le_trans (pow_le_pow_left' (le_max_right (f670928 D S.projectedUnitValuation a) (normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a)) 4) h.le
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp h'
  have hmi : ∀ k, S.projectedUnitValuation (m768693 D S.δ0 a k) ≤ E := by
    intro k
    have h1 : normalizedCubicMinor D S.projectedUnitValuation S.δ0 a k ≤ f670928 D S.projectedUnitValuation a :=
      le_trans (Finset.le_sup (f := normalizedCubicMinor D S.projectedUnitValuation S.δ0 a) (Finset.mem_univ k)) hjm
    rw [normalizedCubicMinor, div_le_iff₀ (pow_pos hpBound 3)] at h1
    exact h1
  have hMBound : ∀ k, S.projectedUnitValuation (m768693 D S.δ0 a k - m768693 D S.δ0 a 0) < E := by
    intro k
    simpa [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates] using hM (0, false) (by decide) k
  have hZNearOne : S.projectedUnitValuation (algebraMap K F z - 1) < 1 := val_two_sq_bound S.projectedUnitValuation h2 hz' hζ1
  have hFourDeltaNearOne : S.projectedUnitValuation (4 * S.δ0 (algebraMap K F z) - 1) < 1 :=
    height_coeff_val_bound hHeightEstimates (K := K) S.projectedUnitValuation S.δ0 h2 S.alpha_grade_zero_projection hPow20 _ hz' hζ1 hZNearOne
  have hr : ∀ i, S.projectedUnitValuation (a i / a 0 - 1) < 1 := fun i =>
    val_sq_le_of S.projectedUnitValuation ha0 (by rw [hProdNonneg2 0]; exact hO i 0)
  have hNN : ∀ x : Γ, x ≤ f670928 D S.projectedUnitValuation a * n746359 S.projectedUnitValuation a ^ 2 → n746359 S.projectedUnitValuation a * x ≤ E := by
    intro x hx
    calc n746359 S.projectedUnitValuation a * x ≤ n746359 S.projectedUnitValuation a * (f670928 D S.projectedUnitValuation a * n746359 S.projectedUnitValuation a ^ 2) := mul_le_mul' le_rfl hx
      _ = E := by rw [hEEq, mul_left_comm, ← pow_succ']
  have hDBound2 : ∀ i j l, S.projectedUnitValuation (a i * derivativeBracket D a j l) ≤ E := by
    intro i j l
    rw [map_mul, hProdNonneg2]
    exact hNN _ (hLabelBound j l)
  set T := a 0 ^ 3 * (derivativeBracket D a 1 3 / (a 1 * a 3)) with hT
  have hTLe3 : S.projectedUnitValuation T ≤ E := by
    rw [hT, map_mul, map_pow, map_div₀, map_mul]
    simp only [hProdNonneg2]
    have h1 : S.projectedUnitValuation (derivativeBracket D a 1 3) / (n746359 S.projectedUnitValuation a * n746359 S.projectedUnitValuation a) ≤ f670928 D S.projectedUnitValuation a := by
      rw [div_le_iff₀ (zero_lt_iff.mpr (mul_ne_zero hN hN)), ← sq]
      exact hLabelBound 1 3
    rw [hEEq, mul_comm (f670928 D S.projectedUnitValuation a)]
    exact mul_le_mul' le_rfl h1
  have hD13Aux : ∀ i, S.projectedUnitValuation (a i * derivativeBracket D a 1 3 - T) < E := by
    intro i
    have e : a i * derivativeBracket D a 1 3 = (a i / a 0 * (a 1 / a 0 * (a 3 / a 0))) * T := by
      rw [hT]; field_simp
    rw [e]
    exact val_ne_of_c_ne S.projectedUnitValuation
      (val_le_of_c_le S.projectedUnitValuation (hr i) (val_le_of_c_le S.projectedUnitValuation (hr 1) (hr 3)))
      hTLe3 hE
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
  have hMulLe33 : ∀ i, S.projectedUnitValuation (a i ^ 8 - a 0 ^ 8) < n746359 S.projectedUnitValuation a ^ 8 := by
    intro i
    have e : a i ^ 8 = (a i / a 0) ^ 8 * a 0 ^ 8 := by field_simp
    rw [e]
    exact val_ne_of_c_ne S.projectedUnitValuation (val_eq_of_c_eq S.projectedUnitValuation (hr i) 8)
      (le_of_eq (by rw [map_pow, hProdNonneg2])) (pow_ne_zero 8 hN)
  have hFrame : S.projectedUnitValuation (a 0 ^ 7 * a 1 * a 3 * derivativeBracket D a 0 2 - a 0 ^ 8 * a 2 * derivativeBracket D a 1 3) <
      n746359 S.projectedUnitValuation a ^ 8 * E := by
    rw [hW]
    refine S.projectedUnitValuation.map_sub_lt ?_ ?_
    · rw [map_mul]; exact mul_lt_mul_of_lt_of_le4 (hMulLe33 1) (hDBound2 2 1 3) hPair
    · rw [map_mul, Valuation.map_sub_swap]
      exact mul_lt_mul_of_lt_of_le4 (hMulLe33 2) (hDBound2 1 2 3) hPair
  have hMinorApprox : ∀ i, S.projectedUnitValuation (a i * derivativeBracket D a 0 2 - T) < E := by
    intro i
    have e : a i * derivativeBracket D a 0 2 - T =
        a i * (a 0 ^ 7 * a 1 * a 3 * derivativeBracket D a 0 2 - a 0 ^ 8 * a 2 * derivativeBracket D a 1 3) /
          (a 0 ^ 7 * a 1 * a 3) + ((a i / a 0 * (a 2 / a 0)) * T - T) := by
      rw [hT]; field_simp; ring
    rw [e]
    refine S.projectedUnitValuation.map_add_lt ?_ (val_ne_of_c_ne S.projectedUnitValuation
      (val_le_of_c_le S.projectedUnitValuation (hr i) (hr 2)) hTLe3 hE)
    rw [map_div₀, map_mul, map_mul, map_mul, map_pow]
    simp only [hProdNonneg2]
    rw [div_lt_iff₀ (zero_lt_iff.mpr (by simp [hN]))]
    calc n746359 S.projectedUnitValuation a * S.projectedUnitValuation (a 0 ^ 7 * a 1 * a 3 * derivativeBracket D a 0 2 - a 0 ^ 8 * a 2 * derivativeBracket D a 1 3)
        < n746359 S.projectedUnitValuation a * (n746359 S.projectedUnitValuation a ^ 8 * E) := mul_lt_mul_of_pos_left hFrame hpBound
      _ = E * (n746359 S.projectedUnitValuation a ^ 7 * n746359 S.projectedUnitValuation a * n746359 S.projectedUnitValuation a) := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have computable_bound_principle : ∀ i j l, S.projectedUnitValuation ((S.δ0 (algebraMap K F z * a i) - algebraMap K F z * S.δ0 (a i) -
      a i * S.δ0 (algebraMap K F z)) * derivativeBracket D a j l) ≤ S.projectedUnitValuation 2 * E := by
    intro i j l
    have h := S.alpha_grade_zero_projection.mul (algebraMap K F z) (a i)
    simp only [Nat.cast_ofNat] at h
    rw [hζ1, one_mul, hProdNonneg2] at h
    rw [map_mul, hEEq]
    calc _ ≤ S.projectedUnitValuation 2 * n746359 S.projectedUnitValuation a * (f670928 D S.projectedUnitValuation a * n746359 S.projectedUnitValuation a ^ 2) := mul_le_mul' h (hLabelBound j l)
      _ = S.projectedUnitValuation 2 * (f670928 D S.projectedUnitValuation a * n746359 S.projectedUnitValuation a ^ 3) := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hFourLeOne : S.projectedUnitValuation (4 : F) ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mul_le_one' h2.le h2.le
  have hRFour : ∀ x : F, S.projectedUnitValuation x ≤ S.projectedUnitValuation 2 * E →
      S.projectedUnitValuation (4 * x) < E ∧ S.projectedUnitValuation (4 * algebraMap K F z * x) < E := by
    intro x hx
    have hx' : S.projectedUnitValuation x < E :=
      lt_of_le_of_lt hx (by simpa using mul_lt_mul_of_pos_right h2 hPair)
    constructor
    · rw [map_mul]; exact lt_of_le_of_lt ((mul_le_mul' hFourLeOne le_rfl).trans_eq (one_mul _)) hx'
    · rw [map_mul, map_mul, hζ1, mul_one]
      exact lt_of_le_of_lt ((mul_le_mul' hFourLeOne le_rfl).trans_eq (one_mul _)) hx'
  have hc1 : S.projectedUnitValuation (-algebraMap K F z - 1) < 1 := val_two_case_bound S.projectedUnitValuation h2 hZNearOne
  have hcBound3 : S.projectedUnitValuation (-algebraMap K F z ^ 2 - 1) < 1 :=
    val_two_case_bound S.projectedUnitValuation h2 (val_eq_of_c_eq S.projectedUnitValuation hZNearOne 2)
  have hAux : ∀ k, S.projectedUnitValuation (m768693 D S.δ0 (reorderCoordinates (algebraMap K F z) 2 a) k -
      (m768693 D S.δ0 a 0 + T)) < E := by
    intro k
    fin_cases k
    · refine val_error_term_lt S.projectedUnitValuation hE _ _ _ _ _ _ _ _
        (root_approx_val_le D S.δ0 a _ hDz) hcBound3 ?_ (hmi 0) (hMBound 0) (hDBound2 2 1 3)
        (hD13Aux 2) (hRFour _ (S.projectedUnitValuation.map_add_le (computable_bound_principle 1 3 2) (computable_bound_principle 3 2 1))).2
      rw [show -4 * algebraMap K F z * S.δ0 (algebraMap K F z) =
        -(algebraMap K F z * (4 * S.δ0 (algebraMap K F z))) by ring]
      exact val_two_case_bound S.projectedUnitValuation h2 (val_le_of_c_le S.projectedUnitValuation hZNearOne hFourDeltaNearOne)
    · exact val_error_term_lt S.projectedUnitValuation hE _ _ _ _ _ _ _ _
        (root_approx_unique D S.δ0 a _ hDz) hc1 hFourDeltaNearOne (hmi 3) (hMBound 3) (hDBound2 1 0 2)
        (hMinorApprox 1) (hRFour _ (computable_bound_principle 1 0 2)).1
    · refine val_error_term_lt S.projectedUnitValuation hE _ _ _ _ _ _ _ _
        (newton_step_val_lt D S.δ0 a _ hDz) hcBound3 ?_ (hmi 2) (hMBound 2) (hDBound2 0 1 3)
        (hD13Aux 0) (hRFour _ (S.projectedUnitValuation.map_add_le (computable_bound_principle 1 0 3) (computable_bound_principle 3 1 0))).2
      rw [show 4 * algebraMap K F z * S.δ0 (algebraMap K F z) =
        algebraMap K F z * (4 * S.δ0 (algebraMap K F z)) by ring]
      exact val_le_of_c_le S.projectedUnitValuation hZNearOne hFourDeltaNearOne
    · refine val_error_term_lt S.projectedUnitValuation hE _ _ _ _ _ _ _ _
        (newton_step_val_le D S.δ0 a _ hDz) hc1 ?_ (hmi 1) (hMBound 1) (hDBound2 3 0 2)
        (hMinorApprox 3) (hRFour _ (computable_bound_principle 3 2 0)).1
      rw [show -4 * S.δ0 (algebraMap K F z) = -(4 * S.δ0 (algebraMap K F z)) by ring]
      exact val_two_case_bound S.projectedUnitValuation h2 hFourDeltaNearOne
  intro s k
  cases s
  · have hc : selectedColumn a (algebraMap K F z) (2, false) = reorderCoordinates (algebraMap K F z) 2 a := by
      simp [selectedColumn, homogeneous_vanish_of_generic]
    rw [hc]
    exact hAux k
  · have hc : selectedColumn a (algebraMap K F z) (2, true) = swapPairs3 (reorderCoordinates (algebraMap K F z) 2 a) := by
      simp [selectedColumn, homogeneous_vanish_of_generic]
    rw [hc, root_approx_val_lt]
    exact hAux (k + 2)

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
    m768693 D δ b 0 = 4 * (b 1 * (D (b 2) * δ (b 3) - δ (b 2) * D (b 3)) -
      D (b 1) * (b 2 * δ (b 3) - δ (b 2) * b 3) + δ (b 1) * (b 2 * D (b 3) - D (b 2) * b 3)) := by
  simp [m768693, deletedRowDerivativeMinor, Matrix.det_fin_three, Fin.succAbove]
  left
  ring


theorem height_root_val_lt (hHeightEstimates : DyadicOcticApproximationBounds) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : IsApproximateDerivation2 2 w δ) (b : Fin 4 → F) (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (hNonzero : ∀ i, b i ≠ 0) (hbe : b 0 ^ 8 ≠ b 1 ^ 8) (hWitness : ∀ i, w (b i) = n746359 w b)
    (hB : w (b 2 / b 3 - 1) < 1) (hep : f670928 D w b ≠ 0) :
    w (weightedSymbol D δ b + derivativeBracket D b 1 3 / (b 1 * b 3) * (m768693 D δ b 0 / (b 1 * b 2 * b 3)) *
      (b 2 ^ 8 / (b 1 ^ 4 * b 3 ^ 4))) < f670928 D w b ^ 2 := by
  have h1 := hNonzero 1
  have h2' := hNonzero 2
  have h3 := hNonzero 3
  have hTwoNe2 : (2 : F) ≠ 0 := fun h =>
    two_ne_zero (α := K) ((algebraMap K F).injective (by rw [map_ofNat, map_zero]; exact h))
  have hUnitBDiff : octicDifference b = b 2 ^ 8 - b 3 ^ 8 := by unfold octicDifference; linear_combination heq
  have hg : octicDifference b / b 3 ^ 8 = (b 2 / b 3) ^ 8 - 1 := by
    rw [div_pow, div_sub_one (pow_ne_zero _ h3), hUnitBDiff]
  have hgne : b 2 ^ 8 - b 3 ^ 8 ≠ 0 := by
    rw [← hUnitBDiff]; unfold octicDifference; exact sub_ne_zero.mpr hbe
  have hRatioPowSubNe : (b 2 / b 3) ^ 8 - 1 ≠ 0 := by
    rw [← hg, hUnitBDiff]; exact div_ne_zero hgne (pow_ne_zero _ h3)
  have key : weightedSymbol D δ b + derivativeBracket D b 1 3 / (b 1 * b 3) * (m768693 D δ b 0 / (b 1 * b 2 * b 3)) *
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
    rw [hg, hUnitBDiff]
    simp only [derivativeBracket, map_sub, Derivation.map_one_eq_zero, Derivation.leibniz_pow,
      Derivation.leibniz_div, smul_eq_mul, nsmul_eq_mul, sub_zero,
      show (8 : ℕ) - 1 = 7 from rfl, Nat.cast_ofNat]
    generalize δ ((b 2 / b 3) ^ 8 - 1) = dg
    generalize δ (b 2 / b 3) = hMAux
    generalize δ (b 1 / b 3) = dehomogenize11
    field_simp
    ring
  rw [key]
  have hPos12 : n746359 w b ≠ 0 := by rw [← hWitness 0]; simpa using hNonzero 0
  have hh : w (b 1 / b 3) = 1 := by rw [map_div₀, hWitness, hWitness, div_self hPos12]
  have hMatVec : w (b 2 / b 3) = 1 := by rw [map_div₀, hWitness, hWitness, div_self hPos12]
  have hLabelBound : ∀ i j : Fin 4, w (derivativeBracket D b i j / (b i * b j)) ≤ f670928 D w b := by
    intro i j
    rw [map_div₀, map_mul, hWitness, hWitness, ← pow_two, f670928, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul' (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D b q.1 q.2))
      (Finset.mem_univ (i, j))) le_rfl
  have hA := hLabelBound 1 3
  have hC := hLabelBound 2 3
  have two_mul_dist_le_of_geodesics : w (2 : F) < 1 := h2
  have hScaleLe4 : w (4 : F) < 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mul_lt_one_of_lt_of_le3 two_mul_dist_le_of_geodesics (le_of_lt two_mul_dist_le_of_geodesics)
  have hmul : ∀ g h : F, w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h) := by
    intro g h
    have := hap.mul g h
    simpa using this
  have he : ∀ i : Fin 4, w ((δ (b i) - b i / b 3 * δ (b 3) - b 3 * δ (b i / b 3)) / b i) ≤ w 2 := by
    intro i
    have hm := hmul (b i / b 3) (b 3)
    rw [div_mul_cancel₀ _ h3, map_div₀, hWitness i, hWitness 3, div_self hPos12, one_mul] at hm
    rw [map_div₀, hWitness i, div_eq_mul_inv]
    calc w (δ (b i) - b i / b 3 * δ (b 3) - b 3 * δ (b i / b 3)) * (n746359 w b)⁻¹
        ≤ w 2 * n746359 w b * (n746359 w b)⁻¹ := mul_le_mul' hm le_rfl
      _ = w 2 := mul_inv_cancel_right₀ hPos12 _
  have hEVal : f670928 D w b ^ 2 ≠ 0 := pow_ne_zero 2 hep
  have hP1 : w ((derivativeBracket D b 1 3 / (b 1 * b 3)) ^ 2 / (b 1 / b 3) ^ 4) ≤ f670928 D w b ^ 2 := by
    rw [map_div₀, map_pow, map_pow, hh, one_pow, div_one]
    exact pow_le_pow_left' hA 2
  have hP2 : w (derivativeBracket D b 1 3 / (b 1 * b 3) * (derivativeBracket D b 2 3 / (b 2 * b 3)) * (b 2 / b 3) ^ 8 /
      (b 1 / b 3) ^ 4) ≤ f670928 D w b ^ 2 := by
    rw [map_div₀, map_mul, map_mul, map_pow, map_pow, hh, hMatVec, one_pow, one_pow, div_one,
      mul_one, pow_two]
    exact mul_le_mul' hA hC
  have hR := (hHeightEstimates K F w δ h2 hap).2 (b 2 / b 3) hB
  have hR1 : w (δ ((b 2 / b 3) ^ 8 - 1) / 2 - 4 * (b 2 / b 3) ^ 7 * δ (b 2 / b 3) -
      ((b 2 / b 3) ^ 4 - 1)) < 1 := by
    refine lt_of_le_of_lt hR (max_lt ?_ (max_lt hScaleLe4 ?_))
    · rw [map_mul]
      refine mul_lt_one_of_lt_of_le3 two_mul_dist_le_of_geodesics (le_trans (Valuation.map_sub _ _ _) ?_)
      rw [map_pow, hMatVec, one_pow, map_one, max_self]
    · exact val_bound_by_B w _ hMatVec hB 8
  have hPCubeBound : w (-(4 * (b 2 / b 3) ^ 8 *
      ((δ (b 2) - b 2 / b 3 * δ (b 3) - b 3 * δ (b 2 / b 3)) / b 2))) < 1 := by
    rw [Valuation.map_neg, map_mul, map_mul, map_pow, hMatVec, one_pow, mul_one]
    exact mul_lt_one_of_lt_of_le3 hScaleLe4 (le_trans (he 2) (le_of_lt two_mul_dist_le_of_geodesics))
  have hQFourth : w (4 * ((δ (b 1) - b 1 / b 3 * δ (b 3) - b 3 * δ (b 1 / b 3)) / b 1)) < 1 := by
    rw [map_mul]
    exact mul_lt_one_of_lt_of_le3 hScaleLe4 (le_trans (he 1) (le_of_lt two_mul_dist_le_of_geodesics))
  refine Valuation.map_add_lt _ (Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ ?_) ?_) ?_
  · rw [map_mul]; exact mul_lt_of_le_of_lt_one hP1 hR1 hEVal
  · rw [map_mul]
    exact mul_lt_of_le_of_lt_one hP1 (val_bound_by_B w _ hMatVec hB 4) hEVal
  · rw [map_mul]; exact mul_lt_of_le_of_lt_one hP1 hPCubeBound hEVal
  · rw [map_mul]; exact mul_lt_of_le_of_lt_one hP2 hQFourth hEVal

theorem alg_root_dist_lt {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (b : Fin 4 → F) (hn : n746359 v b ≠ 0)
    (i j : Fin 4) : v (derivativeBracket D b i j) ≤ f670928 D v b * n746359 v b ^ 2 := by
  rw [f670928, div_mul_cancel₀ _ (pow_ne_zero 2 hn)]
  exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (derivativeBracket D b q.1 q.2)) (Finset.mem_univ (i, j))

theorem alg_root_dist_le {K F : Type} [Field K] [Field F] [Algebra K F]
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

theorem scaled_identity_expand {F : Type} [Field F] (B l b1 first_index_card_le_two_pow_T x1 scaled_C_zero_add_beta_le_C_zero_aux one_le_y y2 φ hApprox12 hHAux7 : F)
    (hB : B ≠ 0) (h1 : b1 ≠ 0) (h3 : first_index_card_le_two_pow_T ≠ 0) (h2 : (2 : F) ≠ 0) :
    B * l * ((x1 * hHAux7 - one_le_y * hApprox12) / (B / first_index_card_le_two_pow_T ^ 8 * (b1 / first_index_card_le_two_pow_T))) / (2 * b1 ^ 4 * first_index_card_le_two_pow_T ^ 4) -
      B * l * ((scaled_C_zero_add_beta_le_C_zero_aux * hHAux7 - y2 * hApprox12) / (B / first_index_card_le_two_pow_T ^ 8 * (b1 / first_index_card_le_two_pow_T))) / (2 * b1 ^ 4 * first_index_card_le_two_pow_T ^ 4) =
      l * ((x1 - scaled_C_zero_add_beta_le_C_zero_aux - φ * hApprox12) * hHAux7 - (one_le_y - y2 - φ * hHAux7) * hApprox12) * first_index_card_le_two_pow_T ^ 5 / (2 * b1 ^ 5) := by
  field_simp
  ring

theorem ext_val_mul_le {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (h3 : b 3 ≠ 0) :
    D (b 1 / b 3) = derivativeBracket D b 3 1 / b 3 ^ 2 := by
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul, derivativeBracket]
  field_simp

theorem ext_val_mul_lt {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (h3 : b 3 ≠ 0) :
    D (octicDifference b / b 3 ^ 8) = 8 * (b 0 ^ 7 * derivativeBracket D b 3 0 - b 1 ^ 7 * derivativeBracket D b 3 1) / b 3 ^ 9 := by
  rw [Derivation.leibniz_div]
  simp [octicDifference, Derivation.leibniz_pow, derivativeBracket]
  field_simp
  ring

theorem val_rho_mul_eq {F : Type} [Field F] (v : Valuation F Γ) (hGEq hMapEq13 hApprox12 hHAux7 : F)
    (t e hDoubleBound normSqSum : Γ) (ht : 0 < t) (he : 0 < e) (hG : v hGEq ≤ t * normSqSum) (hH : v hMapEq13 ≤ t)
    (hHLe : v hHAux7 ≤ e) (hDLeG : v hApprox12 ≤ hDoubleBound * e) (hgLe : normSqSum < 1) (hgBound6 : hDoubleBound < 1) :
    v (hGEq * hHAux7 - hMapEq13 * hApprox12) < t * e := by
  have hte : 0 < t * e := mul_pos ht he
  apply lt_of_le_of_lt (Valuation.map_sub _ _ _)
  rw [map_mul, map_mul]
  apply max_lt
  · calc v hGEq * v hHAux7 ≤ t * normSqSum * e := mul_le_mul' hG hHLe
      _ = normSqSum * (t * e) := by rw [mul_comm t normSqSum, mul_assoc]
      _ < t * e := mul_lt_of_lt_one_left hte hgLe
  · calc v hMapEq13 * v hApprox12 ≤ t * (hDoubleBound * e) := mul_le_mul' hH hDLeG
      _ = hDoubleBound * (t * e) := by rw [mul_left_comm]
      _ < t * e := mul_lt_of_lt_one_left hte hgBound6

theorem ext_poly_sep {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (b : Fin 4 → F) (hNonzero : ∀ i, b i ≠ 0)
    (hWitness : ∀ i, S.projectedUnitValuation (b i) = n746359 S.projectedUnitValuation b) (hep : f670928 D S.projectedUnitValuation b ≠ 0) (hnb : o097893 S.projectedUnitValuation b < 1) :
    (∀ k, S.projectedUnitValuation (m768693 D (S.δ d) b k - m768693 D S.δ0 b k) < f670928 D S.projectedUnitValuation b * n746359 S.projectedUnitValuation b ^ 3) ∧
    S.projectedUnitValuation (weightedSymbol D (S.δ d) b - weightedSymbol D S.δ0 b) < f670928 D S.projectedUnitValuation b ^ 2 := by
  obtain ⟨φ, hφ⟩ := S.compat d
  have hE : ∀ g, S.projectedUnitValuation (S.δ d g - S.δ0 g - φ * D g) ≤ S.projectedUnitValuation 2 * S.projectedUnitValuation g := fun g => by
    have := hφ g
    rwa [Nat.cast_ofNat] at this
  have h2 : S.projectedUnitValuation (2 : F) < 1 := by simpa using S.small
  have hn : n746359 S.projectedUnitValuation b ≠ 0 := by rw [← hWitness 0]; simpa using hNonzero 0
  have hnpos : 0 < n746359 S.projectedUnitValuation b := zero_lt_iff.mpr hn
  have hDefectPos : 0 < f670928 D S.projectedUnitValuation b := zero_lt_iff.mpr hep
  have hLabelBound := alg_root_dist_lt D S.projectedUnitValuation b hn
  constructor
  · intro k
    have e : m768693 D (S.δ d) b k - m768693 D S.δ0 b k =
        4 * (deletedRowDerivativeMinor D b (S.δ d ∘ b) k - deletedRowDerivativeMinor D b (S.δ0 ∘ b) k) := by
      simp only [m768693]; ring
    rw [e, alg_root_dist_le D (S.δ d) S.δ0 φ b k, map_mul]
    have hM : ∀ i j l : Fin 4, S.projectedUnitValuation ((S.δ d (b i) - S.δ0 (b i) - φ * D (b i)) * derivativeBracket D b j l) ≤
        S.projectedUnitValuation 2 * n746359 S.projectedUnitValuation b * (f670928 D S.projectedUnitValuation b * n746359 S.projectedUnitValuation b ^ 2) := by
      intro i j l
      rw [map_mul]
      exact mul_le_mul' (by rw [← hWitness i]; exact hE _) (hLabelBound j l)
    have h4 : S.projectedUnitValuation (4 : F) = S.projectedUnitValuation 2 ^ 2 := by rw [← map_pow]; norm_num
    rw [h4]
    refine lt_of_le_of_lt (mul_le_mul' le_rfl
      (Valuation.map_add_le _ (Valuation.map_sub_le _ (hM _ _ _) (hM _ _ _)) (hM _ _ _))) ?_
    have e2 : S.projectedUnitValuation 2 ^ 2 * (S.projectedUnitValuation 2 * n746359 S.projectedUnitValuation b * (f670928 D S.projectedUnitValuation b * n746359 S.projectedUnitValuation b ^ 2)) =
        S.projectedUnitValuation 2 ^ 3 * (f670928 D S.projectedUnitValuation b * n746359 S.projectedUnitValuation b ^ 3) := by
      simp only [pow_succ, pow_zero, one_mul]
      ac_rfl
    rw [e2]
    exact mul_lt_of_lt_one_left (mul_pos hDefectPos (pow_pos hnpos 3))
      (pow_lt_one₀ zero_le h2 (by norm_num))
  · by_cases hPow20 : (2 : F) = 0
    · have z : weightedSymbol D (S.δ d) b = 0 ∧ weightedSymbol D S.δ0 b = 0 := by simp [weightedSymbol, hPow20]
      rw [z.1, z.2, sub_zero, map_zero]
      exact pow_pos hDefectPos 2
    by_cases hNonneg6 : octicDifference b = 0
    · have z : weightedSymbol D (S.δ d) b = 0 ∧ weightedSymbol D S.δ0 b = 0 := by simp [weightedSymbol, hNonneg6]
      rw [z.1, z.2, sub_zero, map_zero]
      exact pow_pos hDefectPos 2
    have h1 := hNonzero 1
    have h3 := hNonzero 3
    have key : weightedSymbol D (S.δ d) b - weightedSymbol D S.δ0 b = _ :=
      scaled_identity_expand (octicDifference b) (lam D b) (b 1) (b 3) (S.δ d (octicDifference b / b 3 ^ 8))
        (S.δ0 (octicDifference b / b 3 ^ 8)) (S.δ d (b 1 / b 3)) (S.δ0 (b 1 / b 3)) φ
        (D (octicDifference b / b 3 ^ 8)) (D (b 1 / b 3)) hNonneg6 h1 h3 hPow20
    rw [key, map_div₀, map_mul, map_mul, map_mul, map_pow, map_pow, hWitness 1, hWitness 3,
      mul_div_mul_right _ _ (pow_ne_zero 5 hn)]
    have hBaseTwoPos : 0 < S.projectedUnitValuation (2 : F) := zero_lt_iff.mpr (by simpa using hPow20)
    rw [div_lt_iff₀ hBaseTwoPos]
    have hLamBound : S.projectedUnitValuation (lam D b) ≤ f670928 D S.projectedUnitValuation b := by
      rw [lam, map_div₀, map_mul, hWitness 1, hWitness 3, div_le_iff₀ (mul_pos hnpos hnpos), ← sq]
      exact hLabelBound 3 1
    have hH : S.projectedUnitValuation (b 1 / b 3) = 1 := by
      rw [map_div₀, hWitness 1, hWitness 3, div_self hn]
    have hG : S.projectedUnitValuation (octicDifference b / b 3 ^ 8) = o097893 S.projectedUnitValuation b := by
      rw [map_div₀, map_pow, hWitness 3, o097893]
    have hHLe : S.projectedUnitValuation (D (b 1 / b 3)) ≤ f670928 D S.projectedUnitValuation b := by
      rw [ext_val_mul_le D b h3, map_div₀, map_pow, hWitness 3,
        div_le_iff₀ (pow_pos hnpos 2)]
      exact hLabelBound 3 1
    have hMulLe33 : S.projectedUnitValuation (8 : F) = S.projectedUnitValuation 2 ^ 3 := by rw [← map_pow]; norm_num
    have hDLeG : S.projectedUnitValuation (D (octicDifference b / b 3 ^ 8)) ≤ S.projectedUnitValuation 2 ^ 3 * f670928 D S.projectedUnitValuation b := by
      rw [ext_val_mul_lt D b h3, map_div₀, map_mul, hMulLe33, map_pow, hWitness 3, mul_div_assoc]
      refine mul_le_mul' le_rfl ?_
      rw [div_le_iff₀ (pow_pos hnpos 9)]
      have hq : ∀ i j, S.projectedUnitValuation (b i ^ 7 * derivativeBracket D b 3 j) ≤ f670928 D S.projectedUnitValuation b * n746359 S.projectedUnitValuation b ^ 9 := by
        intro i j
        rw [map_mul, map_pow, hWitness i]
        calc n746359 S.projectedUnitValuation b ^ 7 * S.projectedUnitValuation (derivativeBracket D b 3 j) ≤ n746359 S.projectedUnitValuation b ^ 7 * (f670928 D S.projectedUnitValuation b * n746359 S.projectedUnitValuation b ^ 2) :=
              mul_le_mul' le_rfl (hLabelBound 3 j)
          _ = f670928 D S.projectedUnitValuation b * n746359 S.projectedUnitValuation b ^ 9 := by
              rw [mul_left_comm, ← pow_add]
      exact Valuation.map_sub_le _ (hq 0 0) (hq 1 1)
    have hY := val_rho_mul_eq S.projectedUnitValuation
      (S.δ d (octicDifference b / b 3 ^ 8) - S.δ0 (octicDifference b / b 3 ^ 8) - φ * D (octicDifference b / b 3 ^ 8))
      (S.δ d (b 1 / b 3) - S.δ0 (b 1 / b 3) - φ * D (b 1 / b 3))
      (D (octicDifference b / b 3 ^ 8)) (D (b 1 / b 3)) (S.projectedUnitValuation 2) (f670928 D S.projectedUnitValuation b) (S.projectedUnitValuation 2 ^ 3)
      (o097893 S.projectedUnitValuation b) hBaseTwoPos hDefectPos (by rw [← hG]; exact hE _)
      (by have := hE (b 1 / b 3); rwa [hH, mul_one] at this)
      hHLe hDLeG hnb (pow_lt_one₀ zero_le h2 (by norm_num))
    calc S.projectedUnitValuation (lam D b) * S.projectedUnitValuation _ ≤ f670928 D S.projectedUnitValuation b * S.projectedUnitValuation _ := mul_le_mul' hLamBound le_rfl
      _ < f670928 D S.projectedUnitValuation b * (S.projectedUnitValuation 2 * f670928 D S.projectedUnitValuation b) := mul_lt_mul_of_pos_left hY hDefectPos
      _ = f670928 D S.projectedUnitValuation b ^ 2 * S.projectedUnitValuation 2 := by rw [sq]; ac_rfl

theorem mul_inv_lt_of_lt_mul2 {x y c : Γ} (hc : c ≠ 0) (h : x < y * c) : x / c < y :=
  (div_lt_iff₀ (zero_lt_iff.mpr hc)).mpr h

theorem lt_of_mul_lt_mul_left_gamma {x y c : Γ} (h : c * x < c * y) : x < y := by
  refine lt_of_not_ge fun h' => absurd h (not_lt.mpr ?_)
  exact mul_le_mul' le_rfl h'

theorem ext_root_val_ne {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (n e : Γ)
    (hn : n ≠ 0) (hWitness : ∀ i, w (b i) = n) (hbe : w (octicDifference b) < n ^ 8)
    (hPair2 : w (derivativeBracket D b 0 1) < e * n ^ 2) (h23 : w (derivativeBracket D b 2 3) < e * n ^ 2)
    (hm : ∀ k, w (m768693 D δ b k) < e * n ^ 3) (hep : f670928 D w b = e) : IsAdmissibleBlock D w δ b := by
  have hA : n746359 w b = n := val_mul_const_eq w b n hWitness
  have hA' : n746359 w (swapPairs3 b) = n :=
    val_mul_const_eq w _ n (fun i => by fin_cases i <;> simp [swapPairs3, hWitness])
  have hem : e721402 w b = 1 := by
    unfold e721402; rw [hWitness, hWitness, hA, max_self, div_self hn]
  have hNorm4 : e721402 w (swapPairs3 b) = 1 := by
    unfold e721402; rw [hA']; simp [swapPairs3, hWitness, div_self hn]
  unfold IsAdmissibleBlock
  rw [if_neg (by rw [hem]; exact lt_irrefl _)]
  refine ⟨hNorm4, ?_, ?_, ?_⟩
  · unfold o097893; rw [hA]
    exact mul_inv_lt_of_lt_mul2 (pow_ne_zero _ hn) (by rwa [one_mul])
  · unfold o153732; rw [hA, hep]
    exact mul_inv_lt_of_lt_mul2 (pow_ne_zero _ hn) (max_lt hPair2 h23)
  · obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (normalizedCubicMinor D w δ b)
    rw [hep]; unfold normalizedCubicMinorSup; rw [hk]; unfold normalizedCubicMinor; rw [hA]
    exact mul_inv_lt_of_lt_mul2 (pow_ne_zero _ hn) (hm k)


theorem step_singular_bound (hHeightEstimates : DyadicOcticApproximationBounds) (hCBound : Choice) (hCAux7 : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X) (ho : IsSelectionBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.projectedUnitValuation a ^ 4)
    (hO : ∀ i j, S.projectedUnitValuation (a i - a j) < n746359 S.projectedUnitValuation a) (hC : ∀ d q, ¬ e721402 (S.w d) (selectedColumn a (algebraMap K F z) q) < 1)
    (hN : S.projectedUnitValuation ((m768693 D S.δ0 a 0 / a 0 ^ 3) ^ 2 + (derivativeBracket D a 1 3 / (a 1 * a 3)) * (derivativeBracket D a 2 3 / (a 2 * a 3))) < f670928 D S.projectedUnitValuation a ^ 2)
    (hM : ∀ q : Fin 3 × Bool, q.1 ≠ 2 → ∀ k,
      S.projectedUnitValuation (m768693 D S.δ0 (selectedColumn a (algebraMap K F z) q) k - m768693 D S.δ0 a 0) < f670928 D S.projectedUnitValuation a * n746359 S.projectedUnitValuation a ^ 3)
    (hM2 : ∀ s k, S.projectedUnitValuation (m768693 D S.δ0 (selectedColumn a (algebraMap K F z) (2, s)) k - (m768693 D S.δ0 a 0 + a 0 ^ 3 * (derivativeBracket D a 1 3 / (a 1 * a 3)))) <
      f670928 D S.projectedUnitValuation a * n746359 S.projectedUnitValuation a ^ 3) :
    S.projectedUnitValuation (derivativeBracket D a 1 3 / (a 1 * a 3)) = f670928 D S.projectedUnitValuation a ∧ S.projectedUnitValuation (derivativeBracket D a 2 3 / (a 2 * a 3)) = f670928 D S.projectedUnitValuation a ∧ S.projectedUnitValuation ((derivativeBracket D a 1 3 / (a 1 * a 3)) - (derivativeBracket D a 2 3 / (a 2 * a 3))) = f670928 D S.projectedUnitValuation a := by
  have hNonzero := hs.ne
  have hWitness : ∀ i, S.projectedUnitValuation (a i) = n746359 S.projectedUnitValuation a := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.projectedUnitValuation (a i))
    have hk' : n746359 S.projectedUnitValuation a = S.projectedUnitValuation (a k) := hk
    intro i
    rw [hk']
    apply Valuation.map_eq_of_sub_lt
    rw [← hk']; exact hO i k
  set n := n746359 S.projectedUnitValuation a with hnDef
  set e := f670928 D S.projectedUnitValuation a with heDef2
  set ζ := algebraMap K F z with hZetaDef3
  have hn : n ≠ 0 := by rw [← hWitness 0]; exact (Valuation.ne_zero_iff _).mpr (hNonzero 0)
  have hnp : ∀ k : ℕ, 0 < n ^ k := fun k => zero_lt_iff.mpr (pow_ne_zero _ hn)
  have hzu : S.projectedUnitValuation ζ = 1 := ext_norm_val_le _ z hz
  have hDerivAlg : D ζ = 0 := D.map_algebraMap z
  have hZetaPowEight : ζ ^ 8 = -1 := by rw [hZetaDef3, ← map_pow, hz, map_neg, map_one]
  have h2 : S.projectedUnitValuation (2 : F) < 1 := by simpa using S.small
  have hMulLe33 : (8 : F) ≠ 0 := by
    have : algebraMap K F 8 ≠ 0 := (map_ne_zero _).mpr (by norm_num)
    rwa [map_ofNat] at this
  set l : Fin 4 → F := fun i => D (a i) / a i with hlEq2
  have hLabelBound : ∀ i j, derivativeBracket D a i j = (l j - l i) * (a i * a j) := by
    intro i j; simp only [hlEq2, derivativeBracket]; field_simp [hNonzero i, hNonzero j]
  have hX : ∀ i j, derivativeBracket D a i j / (a i * a j) = l j - l i := by
    intro i j; rw [hLabelBound, mul_div_cancel_right₀ _ (mul_ne_zero (hNonzero i) (hNonzero j))]
  have hMinorValEq : ∀ i j, S.projectedUnitValuation (derivativeBracket D a i j) = S.projectedUnitValuation (l j - l i) * n ^ 2 := by
    intro i j; rw [hLabelBound, map_mul, map_mul, hWitness, hWitness, ← pow_two]
  have hle : ∀ i j, S.projectedUnitValuation (l j - l i) ≤ e := by
    intro i j
    have h := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.projectedUnitValuation (derivativeBracket D a q.1 q.2))
      (Finset.mem_univ (i, j))
    have h' : S.projectedUnitValuation (derivativeBracket D a i j) / n ^ 2 ≤ e := by
      rw [heDef2, f670928]; exact (div_le_div_iff_of_pos_right (hnp 2)).mpr h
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
      intro i; simp only [hlEq2]; field_simp [hNonzero i]
    rw [hl', hl', hl', hl']
    apply mul_left_cancel₀ hMulLe33
    linear_combination h
  have hSizeBound8 : a 0 ^ 8 * (l 1 - l 0) =
      a 2 ^ 8 * (l 3 - l 2) - (a 0 ^ 8 - a 1 ^ 8) * (l 3 - l 1) := by
    linear_combination (-1 : F) * hd + l 3 * hs.eq
  have hVolumeBound : a 0 ^ 8 * (l 2 - l 0) =
      a 1 ^ 8 * (l 3 - l 1) - (a 0 ^ 8 - a 2 ^ 8) * (l 3 - l 2) := by
    linear_combination (-1 : F) * hd + l 3 * hs.eq
  have hTotalLe : a 0 ^ 8 * (l 3 - l 0) =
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
  have hSmallNormalizedMinor : S.projectedUnitValuation (m768693 D S.δ0 a 0 / a 0 ^ 3) < e →
      ∀ q : Fin 3 × Bool, q.1 ≠ 2 → ∀ k, S.projectedUnitValuation (m768693 D S.δ0 (selectedColumn a ζ q) k) < e * n ^ 3 := by
    intro hNPos3 q hq k
    rw [show m768693 D S.δ0 (selectedColumn a ζ q) k =
      (m768693 D S.δ0 (selectedColumn a ζ q) k - m768693 D S.δ0 a 0) + m768693 D S.δ0 a 0 by ring]
    exact Valuation.map_add_lt _ (hM q hq k) (hmi _ hNPos3)
  have hSmallDiffProduct : S.projectedUnitValuation ((l 3 - l 1) * (l 3 - l 2)) < e ^ 2 →
      S.projectedUnitValuation (m768693 D S.δ0 a 0 / a 0 ^ 3) < e := by
    intro hAC
    have h1 : S.projectedUnitValuation ((m768693 D S.δ0 a 0 / a 0 ^ 3) ^ 2) < e ^ 2 := by
      rw [show (m768693 D S.δ0 a 0 / a 0 ^ 3) ^ 2 = ((m768693 D S.δ0 a 0 / a 0 ^ 3) ^ 2 +
        (l 3 - l 1) * (l 3 - l 2)) - (l 3 - l 1) * (l 3 - l 2) by ring]
      exact Valuation.map_sub_lt _ hN hAC
    rw [map_pow] at h1
    exact lt_of_not_ge fun h => absurd h1 (not_lt.mpr (pow_le_pow_left' h 2))
  have hc0 : selectedColumn a ζ (0, false) = a := by simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates]
  have hc1 : selectedColumn a ζ (1, false) = ![a 0, a 2, a 1, a 3] := by simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates]
  have hcBound3 : selectedColumn a ζ (2, false) = ![a 0, ζ * a 3, a 2, ζ * a 1] := by simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates]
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
      apply hcan; rw [hVolumeBound]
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
      apply hcan; rw [hSizeBound8]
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
      apply hcan; rw [hTotalLe]
      refine Valuation.map_add_lt _ ?_ ?_
      · rw [map_mul, hu]; exact mul_lt_mul_of_pos_left h21 (hnp 8)
      · rw [map_mul]
        calc _ ≤ S.projectedUnitValuation (a 1 ^ 8 + a 2 ^ 8) * e := mul_le_mul' le_rfl (hle 1 3)
          _ < n ^ 8 * e := mul_lt_mul_of_pos_right (hsum 1 2) heAux16
    set N := m768693 D S.δ0 a 0 / a 0 ^ 3 with hNDef5
    set A := l 3 - l 1 with hADef2
    set C := l 3 - l 2 with hCDef
    have hProdBound : S.projectedUnitValuation ((N + A) * (N - A)) < e ^ 2 := by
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
    have hControl : S.projectedUnitValuation (N + A) < e := by
      refine lt_of_not_ge fun hControl4 => ?_
      have hHalf3 : S.projectedUnitValuation (N - A - (N + A)) < S.projectedUnitValuation (N + A) := by
        rw [show N - A - (N + A) = -(2 * A) by ring, Valuation.map_neg, map_mul]
        calc _ ≤ S.projectedUnitValuation 2 * e := mul_le_mul' le_rfl (hle 1 3)
          _ < 1 * e := mul_lt_mul_of_pos_right h2 heAux16
          _ = e := one_mul _
          _ ≤ _ := hControl4
      rw [map_mul, Valuation.map_eq_of_sub_lt _ hHalf3, ← pow_two] at hProdBound
      exact absurd hProdBound (not_lt.mpr (pow_le_pow_left' hControl4 2))
    have hm0 : S.projectedUnitValuation (m768693 D S.δ0 a 0 + a 0 ^ 3 * A) < e * n ^ 3 := by
      apply hmi
      rw [show (m768693 D S.δ0 a 0 + a 0 ^ 3 * A) / a 0 ^ 3 = N + A by
        rw [hNDef5]; field_simp [hNonzero 0]]
      exact hControl
    refine ho.1 ⟨(2, false), ext_root_val_ne D S.projectedUnitValuation S.δ0 _ n e hn ?_ ?_ ?_ ?_
      ?_ (coeff_val_le_root D S.projectedUnitValuation a z hzu (2, false)).2⟩
    · rw [hcBound3]; intro i; fin_cases i <;> simp [hWitness, hzu]
    · rw [hcBound3]; simpa [octicDifference, mul_pow, hZetaPowEight] using hsum 0 3
    · rw [hcBound3, show derivativeBracket D ![a 0, ζ * a 3, a 2, ζ * a 1] 0 1 = ζ * derivativeBracket D a 0 3 by
        simp [derivativeBracket, hDerivAlg]; ring, map_mul, hzu, one_mul, hMinorValEq]
      exact mul_lt_mul_of_pos_right hDiffThreeZero (hnp 2)
    · rw [hcBound3, show derivativeBracket D ![a 0, ζ * a 3, a 2, ζ * a 1] 2 3 = ζ * derivativeBracket D a 2 1 by
        simp [derivativeBracket, hDerivAlg]; ring, map_mul, hzu, one_mul, hMinorValEq]
      exact mul_lt_mul_of_pos_right h21 (hnp 2)
    · intro k
      rw [show m768693 D S.δ0 (selectedColumn a ζ (2, false)) k = (m768693 D S.δ0 (selectedColumn a ζ (2, false)) k -
        (m768693 D S.δ0 a 0 + a 0 ^ 3 * A)) + (m768693 D S.δ0 a 0 + a 0 ^ 3 * A) by ring]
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

theorem step_coeff_estimate (hHeightEstimates : DyadicOcticApproximationBounds) (hCBound : Choice) (hCAux7 : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X) (ho : IsSelectionBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.projectedUnitValuation a ^ 4)
    (hO : ∀ i j, S.projectedUnitValuation (a i - a j) < n746359 S.projectedUnitValuation a) (hC : ∀ d q, ¬ e721402 (S.w d) (selectedColumn a (algebraMap K F z) q) < 1)
    (hF : S.projectedUnitValuation (derivativeBracket D a 1 3 / (a 1 * a 3)) = f670928 D S.projectedUnitValuation a ∧ S.projectedUnitValuation (derivativeBracket D a 2 3 / (a 2 * a 3)) = f670928 D S.projectedUnitValuation a ∧ S.projectedUnitValuation ((derivativeBracket D a 1 3 / (a 1 * a 3)) - (derivativeBracket D a 2 3 / (a 2 * a 3))) = f670928 D S.projectedUnitValuation a) :
    ∀ d, f670928 D (S.w d) a = max (S.w d (derivativeBracket D a 1 3 / (a 1 * a 3))) (S.w d (derivativeBracket D a 2 3 / (a 2 * a 3))) := by
  intro d
  have hN : ∀ i, S.w d (a i) = n746359 (S.w d) a := root_val_ge_bound S a hO d
  have hNBound : n746359 (S.w d) a ≠ 0 := by rw [← hN 0]; simpa using hs.ne 0
  have hEightLower : 0 < n746359 (S.w d) a ^ 8 := zero_lt_iff.mpr (pow_ne_zero 8 hNBound)
  have hL : ∀ i, S.w d (derivativeBracket D a i 3 / (a i * a 3)) ≤
      max (S.w d (derivativeBracket D a 1 3 / (a 1 * a 3))) (S.w d (derivativeBracket D a 2 3 / (a 2 * a 3))) := by
    intro i
    fin_cases i
    · show S.w d (derivativeBracket D a 0 3 / (a 0 * a 3)) ≤ _
      have hr := congrArg (S.w d) (charZero_deriv_ne_zero D a hs)
      rw [map_mul, map_pow, hN] at hr
      apply le_of_mul_le_mul_left _ hEightLower
      rw [hr, ← max_mul_mul_left]
      refine le_trans (Valuation.map_add _ _ _) (max_le_max ?_ ?_) <;>
        rw [map_mul, map_pow, hN]
    · exact le_max_left _ _
    · exact le_max_right _ _
    · have : derivativeBracket D a 3 3 = 0 := by unfold derivativeBracket; ring
      simp [this]
  have hLabelBound : ∀ i j, S.w d (derivativeBracket D a i j) =
      S.w d (derivativeBracket D a i 3 / (a i * a 3) - derivativeBracket D a j 3 / (a j * a 3)) * n746359 (S.w d) a ^ 2 := by
    intro i j
    have h3 := hs.ne 3
    have hi := hs.ne i
    have hj := hs.ne j
    have : derivativeBracket D a i j = (derivativeBracket D a i 3 / (a i * a 3) - derivativeBracket D a j 3 / (a j * a 3)) * (a i * a j) := by
      unfold derivativeBracket
      field_simp
      ring
    rw [this, map_mul, map_mul, hN, hN, sq]
  have hPowUpper4 : derivativeBracket D a 3 3 / (a 3 * a 3) = 0 := by unfold derivativeBracket; simp
  unfold f670928
  have hsup : (Finset.univ.sup fun q : Fin 4 × Fin 4 => S.w d (derivativeBracket D a q.1 q.2)) =
      max (S.w d (derivativeBracket D a 1 3 / (a 1 * a 3))) (S.w d (derivativeBracket D a 2 3 / (a 2 * a 3))) *
        n746359 (S.w d) a ^ 2 := by
    apply le_antisymm
    · apply Finset.sup_le
      intro q _
      rw [hLabelBound]
      exact mul_le_mul_left (le_trans (Valuation.map_sub _ _ _) (max_le (hL _) (hL _))) _
    · rw [← max_mul_mul_right]
      apply max_le
      · have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (derivativeBracket D a q.1 q.2))
          (Finset.mem_univ ((1, 3) : Fin 4 × Fin 4))
        rwa [hLabelBound, hPowUpper4, sub_zero] at this
      · have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (derivativeBracket D a q.1 q.2))
          (Finset.mem_univ ((2, 3) : Fin 4 × Fin 4))
        rwa [hLabelBound, hPowUpper4, sub_zero] at this
  rw [hsup, mul_div_cancel_right₀ _ (pow_ne_zero 2 hNBound)]

theorem val_quartic_coeff_le {F : Type} [Field F] (v : Valuation F Γ) (a : Fin 4 → F)
    (hWitness : ∀ i, v (a i) = n746359 v a) (hPair2 : v (a 0 - a 1) < n746359 v a) : o097893 v a < 1 := by
  have hpos : 0 < n746359 v a := lt_of_le_of_lt zero_le hPair2
  have e : octicDifference a = (a 0 - a 1) * ((a 0 + a 1) * (a 0 ^ 2 + a 1 ^ 2) * (a 0 ^ 4 + a 1 ^ 4)) := by
    unfold octicDifference; ring
  have h1 : v (a 0 + a 1) ≤ n746359 v a := v.map_add_le (le_of_eq (hWitness 0)) (le_of_eq (hWitness 1))
  have h2 : v (a 0 ^ 2 + a 1 ^ 2) ≤ n746359 v a ^ 2 :=
    v.map_add_le (by rw [map_pow, hWitness]) (by rw [map_pow, hWitness])
  have h4 : v (a 0 ^ 4 + a 1 ^ 4) ≤ n746359 v a ^ 4 :=
    v.map_add_le (by rw [map_pow, hWitness]) (by rw [map_pow, hWitness])
  have hr : v ((a 0 + a 1) * (a 0 ^ 2 + a 1 ^ 2) * (a 0 ^ 4 + a 1 ^ 4)) ≤ n746359 v a ^ 7 := by
    rw [map_mul, map_mul]
    calc _ ≤ n746359 v a * n746359 v a ^ 2 * n746359 v a ^ 4 := mul_le_mul' (mul_le_mul' h1 h2) h4
      _ = n746359 v a ^ 7 := by rw [← pow_succ', ← pow_add]
  have hb : v (octicDifference a) < n746359 v a ^ 8 := by
    rw [e, map_mul]
    calc _ ≤ v (a 0 - a 1) * n746359 v a ^ 7 := mul_le_mul' le_rfl hr
      _ < n746359 v a * n746359 v a ^ 7 := mul_lt_mul_of_pos_right hPair2 (pow_pos hpos 7)
      _ = n746359 v a ^ 8 := (pow_succ' _ 7).symm
  unfold o097893
  exact (div_lt_one₀ (pow_pos hpos 8)).mpr hb

theorem ext_root_norm_eq {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (a : Fin 4 → F) (hWitness : ∀ i, v (a i) = n746359 v a)
    (i j : Fin 4) : v (derivativeBracket D a i j / (a i * a j)) ≤ f670928 D v a := by
  rw [map_div₀, map_mul, hWitness, hWitness, ← pow_two, f670928, div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_left (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (derivativeBracket D a q.1 q.2))
    (Finset.mem_univ (i, j))) _


theorem step_error_bound (hHeightEstimates : DyadicOcticApproximationBounds) (hCBound : Choice) (hCAux7 : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X) (ho : IsSelectionBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.projectedUnitValuation a ^ 4)
    (hO : ∀ i j, S.projectedUnitValuation (a i - a j) < n746359 S.projectedUnitValuation a) (hC : ∀ d q, ¬ e721402 (S.w d) (selectedColumn a (algebraMap K F z) q) < 1) :
    ∀ d, (∀ q, ¬ IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) q)) → S.w d ((m768693 D S.δ0 a 0 / a 0 ^ 3) * ((m768693 D S.δ0 a 0 / a 0 ^ 3) - (derivativeBracket D a 1 3 / (a 1 * a 3)))) ≤ f670928 D S.projectedUnitValuation a ^ 2 ∧ S.w d ((m768693 D S.δ0 a 0 / a 0 ^ 3) * ((m768693 D S.δ0 a 0 / a 0 ^ 3) - (derivativeBracket D a 2 3 / (a 2 * a 3)))) ≤ f670928 D S.projectedUnitValuation a ^ 2 := by
  intro d hR
  have hProdNonneg2 : ∀ i, S.projectedUnitValuation (a i) = n746359 S.projectedUnitValuation a := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.projectedUnitValuation (a i))
    have hk' : n746359 S.projectedUnitValuation a = S.projectedUnitValuation (a k) := hk
    intro i
    rw [hk']
    apply Valuation.map_eq_of_sub_lt
    rw [← hk']; exact hO i k
  have htop := root_val_ge_bound S a hO d
  have hle : f670928 D (S.w d) a ≤ f670928 D S.projectedUnitValuation a ∧ normalizedCubicMinorSup D (S.w d) (S.δ d) a ≤ f670928 D S.projectedUnitValuation a := by
    have h1 := ht.1.2.2.2 d
    unfold selectedPrimaryBoundSquared at h1
    rw [dif_neg (fun ⟨q, hq⟩ => hR q hq), dif_neg (fun ⟨q, hq⟩ => hC d q hq), hB] at h1
    have h2 := (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp h1
    exact ⟨le_trans (le_max_left _ _) h2, le_trans (le_max_right _ _) h2⟩
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => S.projectedUnitValuation (derivativeBracket D a q.1 q.2))
  have hg0 : S.projectedUnitValuation (derivativeBracket D a q.1 q.2 / (a q.1 * a q.2)) = f670928 D S.projectedUnitValuation a := by
    rw [map_div₀, map_mul, hProdNonneg2, hProdNonneg2, ← pow_two, f670928]
    exact congrArg (· / n746359 S.projectedUnitValuation a ^ 2) hq.symm
  have hY : f670928 D S.projectedUnitValuation a ≠ 0 := by
    intro h0
    apply ht.1.1
    have : X ^ 2 = 0 := by rw [hB, h0]; simp
    exact pow_eq_zero_iff (two_ne_zero) |>.mp this
  have hnA : 0 < n746359 S.projectedUnitValuation a := lt_of_le_of_lt zero_le (hO 0 0)
  have hnb := val_quartic_coeff_le S.projectedUnitValuation a hProdNonneg2 (hO 0 1)
  have hF := (ext_poly_sep S d a hs.ne hProdNonneg2 hY hnb).1 0
  have hENonneg : S.projectedUnitValuation ((m768693 D (S.δ d) a 0 - m768693 D S.δ0 a 0) / a 0 ^ 3) < f670928 D S.projectedUnitValuation a := by
    rw [map_div₀, map_pow, hProdNonneg2]
    exact (div_lt_iff₀ (pow_pos hnA 3)).mpr hF
  have hE : S.w d ((m768693 D (S.δ d) a 0 - m768693 D S.δ0 a 0) / a 0 ^ 3) ≤ f670928 D S.projectedUnitValuation a := by
    by_cases hz : (m768693 D (S.δ d) a 0 - m768693 D S.δ0 a 0) / a 0 ^ 3 = 0
    · rw [hz, map_zero]; exact zero_le
    apply le_of_lt
    apply lt_of_dim_lt_right hY
    rw [S.size]
    apply le_of_dim_eq_of_ord_le (by simpa using hz) hY
      (by rw [← hg0, S.real2, S.real2]) hENonneg
  have hm1 : S.w d (m768693 D (S.δ d) a 0 / a 0 ^ 3) ≤ f670928 D S.projectedUnitValuation a := by
    refine le_trans ?_ hle.2
    rw [map_div₀, map_pow, htop]
    exact Finset.le_sup (f := normalizedCubicMinor D (S.w d) (S.δ d) a) (Finset.mem_univ 0)
  have hn : S.w d (m768693 D S.δ0 a 0 / a 0 ^ 3) ≤ f670928 D S.projectedUnitValuation a := by
    have e : m768693 D S.δ0 a 0 / a 0 ^ 3 = m768693 D (S.δ d) a 0 / a 0 ^ 3 -
        (m768693 D (S.δ d) a 0 - m768693 D S.δ0 a 0) / a 0 ^ 3 := by ring
    rw [e]
    exact le_trans (Valuation.map_sub _ _ _) (max_le hm1 hE)
  have hfin : ∀ y : F, S.w d y ≤ f670928 D S.projectedUnitValuation a →
      S.w d ((m768693 D S.δ0 a 0 / a 0 ^ 3) * ((m768693 D S.δ0 a 0 / a 0 ^ 3) - y)) ≤
        f670928 D S.projectedUnitValuation a ^ 2 := by
    intro y hy
    rw [map_mul, pow_two]
    exact mul_le_mul' hn (le_trans (Valuation.map_sub _ _ _) (max_le hn hy))
  exact ⟨hfin _ (le_trans (ext_root_norm_eq D (S.w d) a htop 1 3) hle.1),
    hfin _ (le_trans (ext_root_norm_eq D (S.w d) a htop 2 3) hle.1)⟩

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
    (v (derivativeBracket D a 2 3 / (a 2 * a 3)) ≤ o153732 D v (selectedColumn a (algebraMap K F z) q) ∧
      (derivativeBracket D (selectedColumn a (algebraMap K F z) q) 1 3 /
               (selectedColumn a (algebraMap K F z) q 1 * selectedColumn a (algebraMap K F z) q 3) =
               derivativeBracket D a 1 3 / (a 1 * a 3) ∨
        derivativeBracket D (selectedColumn a (algebraMap K F z) q) 1 3 /
          (selectedColumn a (algebraMap K F z) q 1 * selectedColumn a (algebraMap K F z) q 3) =
          -(derivativeBracket D a 1 3 / (a 1 * a 3)))) ∨
    (v (derivativeBracket D a 1 3 / (a 1 * a 3)) ≤ o153732 D v (selectedColumn a (algebraMap K F z) q) ∧
      (derivativeBracket D (selectedColumn a (algebraMap K F z) q) 1 3 /
               (selectedColumn a (algebraMap K F z) q 1 * selectedColumn a (algebraMap K F z) q 3) =
               derivativeBracket D a 2 3 / (a 2 * a 3) ∨
        derivativeBracket D (selectedColumn a (algebraMap K F z) q) 1 3 /
          (selectedColumn a (algebraMap K F z) q 1 * selectedColumn a (algebraMap K F z) q 3) =
          -(derivativeBracket D a 2 3 / (a 2 * a 3)))) := by
  have hControl4 := ext_coeff_val_eq D v a z t hz ht q
  have e : ∀ i j, v (derivativeBracket D a i j / (a i * a j)) = v (derivativeBracket D a i j) / t ^ 2 := by
    intro i j; rw [map_div₀, map_mul, ht, ht, sq]
  obtain ⟨i, s⟩ := q
  fin_cases i
  · left
    refine ⟨by rw [e]; simpa using hControl4, ?_⟩
    cases s
    · left; simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, derivativeBracket]
    · right; simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, derivativeBracket]; ring
  · right
    refine ⟨by rw [e]; simpa using hControl4, ?_⟩
    cases s
    · left; simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, derivativeBracket]
    · right; simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, derivativeBracket]; ring
  · exact absurd rfl hq

theorem lambda_coeff_identity {F : Type} [Field F] (la m m0 a0 c1 c2 finiteness_branch_of_auxiliary_results : F) (ha0 : a0 ≠ 0)
    (h1 : c1 ≠ 0) (h2 : c2 ≠ 0) (h3 : finiteness_branch_of_auxiliary_results ≠ 0) :
    la * (m / (c1 * c2 * finiteness_branch_of_auxiliary_results)) * (c2 ^ 8 / (c1 ^ 4 * finiteness_branch_of_auxiliary_results ^ 4)) =
      la * ((c2 / c1) ^ 4 * (c2 / finiteness_branch_of_auxiliary_results) ^ 4 * (a0 / c1) * (a0 / c2) * (a0 / finiteness_branch_of_auxiliary_results)) * (m0 / a0 ^ 3) +
        la * ((c2 / c1) ^ 4 * (c2 / finiteness_branch_of_auxiliary_results) ^ 4 * (a0 / c1) * (a0 / c2) * (a0 / finiteness_branch_of_auxiliary_results)) *
          ((m - m0) / a0 ^ 3) := by
  field_simp
  ring

theorem step_unique_root (hHeightEstimates : DyadicOcticApproximationBounds) (hCBound : Choice) (hCAux7 : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X) (ho : IsSelectionBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.projectedUnitValuation a ^ 4)
    (hO : ∀ i j, S.projectedUnitValuation (a i - a j) < n746359 S.projectedUnitValuation a) (hC : ∀ d q, ¬ e721402 (S.w d) (selectedColumn a (algebraMap K F z) q) < 1)
    (hN : S.projectedUnitValuation ((m768693 D S.δ0 a 0 / a 0 ^ 3) ^ 2 + (derivativeBracket D a 1 3 / (a 1 * a 3)) * (derivativeBracket D a 2 3 / (a 2 * a 3))) < f670928 D S.projectedUnitValuation a ^ 2)
    (hM : ∀ q : Fin 3 × Bool, q.1 ≠ 2 → ∀ k,
      S.projectedUnitValuation (m768693 D S.δ0 (selectedColumn a (algebraMap K F z) q) k - m768693 D S.δ0 a 0) < f670928 D S.projectedUnitValuation a * n746359 S.projectedUnitValuation a ^ 3)
    (hF : S.projectedUnitValuation (derivativeBracket D a 1 3 / (a 1 * a 3)) = f670928 D S.projectedUnitValuation a ∧ S.projectedUnitValuation (derivativeBracket D a 2 3 / (a 2 * a 3)) = f670928 D S.projectedUnitValuation a ∧ S.projectedUnitValuation ((derivativeBracket D a 1 3 / (a 1 * a 3)) - (derivativeBracket D a 2 3 / (a 2 * a 3))) = f670928 D S.projectedUnitValuation a)
    (hE : ∀ d, f670928 D (S.w d) a = max (S.w d (derivativeBracket D a 1 3 / (a 1 * a 3))) (S.w d (derivativeBracket D a 2 3 / (a 2 * a 3)))) :
    ∀ d (q : Fin 3 × Bool), q.1 ≠ 2 → IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) q) → S.w d ((m768693 D S.δ0 a 0 / a 0 ^ 3) * ((m768693 D S.δ0 a 0 / a 0 ^ 3) - (derivativeBracket D a 1 3 / (a 1 * a 3)))) ≤ f670928 D S.projectedUnitValuation a ^ 2 ∧ S.w d ((m768693 D S.δ0 a 0 / a 0 ^ 3) * ((m768693 D S.δ0 a 0 / a 0 ^ 3) - (derivativeBracket D a 2 3 / (a 2 * a 3)))) ≤ f670928 D S.projectedUnitValuation a ^ 2 := by
  intro d q hq hR
  have hProdNonneg2 : ∀ i, S.projectedUnitValuation (a i) = n746359 S.projectedUnitValuation a := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.projectedUnitValuation (a i))
    have hk' : n746359 S.projectedUnitValuation a = S.projectedUnitValuation (a k) := hk
    intro i
    rw [hk']
    apply Valuation.map_eq_of_sub_lt
    rw [← hk']; exact hO i k
  have htd := root_val_ge_bound S a hO d
  have hu0 := ext_norm_val_le S.projectedUnitValuation z hz
  have hud := ext_norm_val_le (S.w d) z hz
  have h2 : S.w d 2 < 1 := by
    by_cases hPow20 : S.w d (2 : F) = 0
    · rw [hPow20]; exact zero_lt_one
    have h0 : S.projectedUnitValuation (2 : F) < 1 := by simpa using S.small
    have hLeftNeZero : (2 : F) ≠ 0 := fun h => hPow20 (by rw [h, map_zero])
    apply lt_of_dim_lt_right one_ne_zero
    rw [S.size]
    have := le_of_dim_eq_of_ord_le (γ := S.projectedUnitValuation (2 : F)) (γ' := S.projectedUnitValuation 1) (by simpa using hLeftNeZero)
      (by simp) (by rw [S.real2, S.real2]) (by simpa using h0)
    simpa using this
  have hPow20 : S.projectedUnitValuation (2 : F) < 1 := by simpa using S.small
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hRepresentation10 := hCBound K F D (S.w d) (S.δ d) a (algebraMap K F z) h2 (S.ap d) hz' hs q
  have hFrameCond := ext_root_val_unique D (S.w d) a z (n746359 (S.w d) a) hud htd q hq
  have hEntryBound := quartic_eval_zeta_eq a (algebraMap K F z) q hq
  have hc0 := ext_poly_eval_zero S.projectedUnitValuation a z (n746359 S.projectedUnitValuation a) hu0 hProdNonneg2 q
  have hcd := ext_poly_eval_zero (S.w d) a z (n746359 (S.w d) a) hud htd q
  have hFrameMul := (coeff_val_le_root D (S.w d) a z hud q).2
  have hPos10 := (coeff_val_le_root D S.projectedUnitValuation a z hu0 q).2
  have hMBound := hM q hq 0
  have hxb := ht.1.2.2.2 d
  set ζ := algebraMap K F z with hζ
  set c := selectedColumn a ζ q with hcAux
  set t0 := n746359 S.projectedUnitValuation a with hPos12
  set t := n746359 (S.w d) a with hTMul
  set e0 := f670928 D S.projectedUnitValuation a with he0
  set A := derivativeBracket D a 1 3 / (a 1 * a 3) with hA
  set C := derivativeBracket D a 2 3 / (a 2 * a 3) with hCEq
  set N := m768693 D S.δ0 a 0 / a 0 ^ 3 with hNSpec
  have hFourK : NondegenerateSolution D c := hRepresentation10.1
  have hBaseCoordSup : n746359 S.projectedUnitValuation c = t0 := val_mul_const_eq _ _ _ hc0
  have hPlaceCoordSup : n746359 (S.w d) c = t := val_mul_const_eq _ _ _ hcd
  have htZero4 : t0 ≠ 0 := by rw [← hProdNonneg2 0]; simpa using hs.ne 0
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
  have hem : e721402 (S.w d) c = 1 := by
    unfold e721402; rw [hcd, hcd, max_self, hPlaceCoordSup]; exact div_self htNe
  have hProductSqLePrimary : (o153732 D (S.w d) c * f670928 D (S.w d) c) ^ 2 ≤ primaryBoundSquared D (S.w d) (S.δ d) c := by
    unfold primaryBoundSquared; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hSymbolSqLePrimary : S.w d (weightedSymbol D (S.δ d) c) ^ 2 ≤ primaryBoundSquared D (S.w d) (S.δ d) c := by
    unfold primaryBoundSquared
    rw [if_pos (by rw [hem, one_pow]; exact hnb)]
    exact le_max_right _ _
  have sq_le : ∀ x y : Γ, x ^ 2 ≤ y ^ 2 → x ≤ y := fun x y h =>
    (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp h
  have hComponentProductLe : o153732 D (S.w d) c * f670928 D (S.w d) c ≤ e0 ^ 2 := sq_le _ _ (le_trans hProductSqLePrimary hzb)
  have hSymbolBound2 : S.w d (weightedSymbol D (S.δ d) c) ≤ e0 ^ 2 := sq_le _ _ (le_trans hSymbolSqLePrimary hzb)
  have hFEq8 : f670928 D (S.w d) c = max (S.w d A) (S.w d C) := by rw [hFrameMul]; exact hE d
  have hY : S.projectedUnitValuation (A * A) = e0 ^ 2 := by rw [map_mul, hF.1, sq]
  set la := derivativeBracket D c 1 3 / (c 1 * c 3) with hla
  obtain ⟨P, Q, hPQ, hPrimePowLe, hSignCases⟩ : ∃ P Q : F, ((P = C ∧ Q = A) ∨ (P = A ∧ Q = C)) ∧
      S.w d P ≤ o153732 D (S.w d) c ∧ (la = Q ∨ la = -Q) := by
    rcases hFrameCond with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨C, A, Or.inl ⟨rfl, rfl⟩, h1, h2⟩
    · exact ⟨A, C, Or.inr ⟨rfl, rfl⟩, h1, h2⟩
  have hQNonneg : S.projectedUnitValuation Q = e0 := by
    rcases hPQ with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact hF.1
    · exact hF.2.1
  have hLambdaAux5 : S.projectedUnitValuation la = e0 := by
    rcases hSignCases with h | h <;> rw [h]
    · exact hQNonneg
    · rw [Valuation.map_neg]; exact hQNonneg
  have hLaVal : S.w d la = S.w d Q := by
    rcases hSignCases with h | h <;> rw [h]
    rw [Valuation.map_neg]
  have hmax : max (S.w d A) (S.w d C) = max (S.w d P) (S.w d Q) := by
    rcases hPQ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact max_comm _ _
    · rfl
  have hlt : S.w d P < S.w d Q := by
    have h := lt_of_le_of_lt hPrimePowLe hnn
    rw [hFEq8, hmax] at h
    rcases max_choice (S.w d P) (S.w d Q) with hm | hm
    · rw [hm] at h; exact absurd h (lt_irrefl _)
    · rw [hm] at h; exact h
  have hPQProductLe : S.w d P * S.w d Q ≤ e0 ^ 2 := by
    refine le_trans (mul_le_mul' hPrimePowLe ?_) hComponentProductLe
    rw [hFEq8, hmax]; exact le_max_right _ _
  have hN2 : S.w d (N ^ 2) ≤ e0 ^ 2 := by
    have hNBound2 := ext_coeff_mem S _ (A * A) _ hY hN d
    have hAC : S.w d (A * C) = S.w d P * S.w d Q := by
      rw [map_mul]
      rcases hPQ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact mul_comm _ _
      · rfl
    have e : N ^ 2 = (N ^ 2 + A * C) - A * C := by ring
    rw [e]
    refine le_trans (Valuation.map_sub _ _ _) (max_le (le_of_lt hNBound2) ?_)
    rw [hAC]; exact hPQProductLe
  have hdiff : ∀ j k, S.projectedUnitValuation (c j - c k) < t0 := by
    intro j k
    obtain ⟨j', hj⟩ := hEntryBound j
    obtain ⟨k', hk⟩ := hEntryBound k
    rw [hj, hk]; exact hO j' k'
  have hNz2 : ∀ i, S.projectedUnitValuation (c i) = n746359 S.projectedUnitValuation c := fun i => by rw [hBaseCoordSup, hc0]
  have hBaseDefectNe : f670928 D S.projectedUnitValuation c ≠ 0 := by rw [hPos10]; exact heNeZero2
  have hNLeMax23 : S.projectedUnitValuation (c 2 / c 3 - 1) < 1 := by
    have e : c 2 / c 3 - 1 = (c 2 - c 3) / c 3 := by rw [sub_div, div_self (hFourK.ne 3)]
    rw [e, map_div₀, hc0 3, div_lt_one₀ (zero_lt_iff.mpr htZero4)]
    exact hdiff 2 3
  have hONe : o097893 S.projectedUnitValuation c < 1 := by
    unfold o097893 octicDifference
    rw [hBaseCoordSup, div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero _ htZero4)), ← geom_sum₂_mul, map_mul]
    calc _ ≤ t0 ^ 7 * S.projectedUnitValuation (c 0 - c 1) := by
          apply mul_le_mul_left ?_ _
          apply Valuation.map_sum_le
          intro i hi
          rw [map_mul, map_pow, map_pow, hc0, hc0, ← pow_add]
          rw [Finset.mem_range] at hi
          exact le_of_eq (congrArg _ (by omega))
      _ < t0 ^ 7 * t0 := mul_lt_mul_of_pos_left (hdiff 0 1) (zero_lt_iff.mpr (pow_ne_zero _ htZero4))
      _ = t0 ^ 8 := (pow_succ t0 7).symm
  have hDE := height_root_val_lt hHeightEstimates D S.projectedUnitValuation S.δ0 hPow20 S.alpha_grade_zero_projection c hFourK.eq hFourK.ne hFourK.off.1 hNz2 hNLeMax23
    hBaseDefectNe
  have hDF := (ext_poly_sep S d c hFourK.ne hNz2 hBaseDefectNe hONe).2
  rw [hPos10] at hDE hDF
  set ten_pow_eight_le_T := la * (m768693 D S.δ0 c 0 / (c 1 * c 2 * c 3)) * (c 2 ^ 8 / (c 1 ^ 4 * c 3 ^ 4)) with hT0
  have hg2 : S.projectedUnitValuation (weightedSymbol D (S.δ d) c + ten_pow_eight_le_T) < e0 ^ 2 := by
    have e : weightedSymbol D (S.δ d) c + ten_pow_eight_le_T =
        (weightedSymbol D (S.δ d) c - weightedSymbol D S.δ0 c) + (weightedSymbol D S.δ0 c + ten_pow_eight_le_T) := by ring
    rw [e]; exact Valuation.map_add_lt _ hDF hDE
  have hPlaceBound10 : S.w d ten_pow_eight_le_T ≤ e0 ^ 2 := by
    have hgTwo3 := ext_coeff_mem S _ (A * A) _ hY hg2 d
    have e : ten_pow_eight_le_T = (weightedSymbol D (S.δ d) c + ten_pow_eight_le_T) - weightedSymbol D (S.δ d) c := by ring
    rw [e]; exact le_trans (Valuation.map_sub _ _ _) (max_le (le_of_lt hgTwo3) hSymbolBound2)
  set U := (c 2 / c 1) ^ 4 * (c 2 / c 3) ^ 4 * (a 0 / c 1) * (a 0 / c 2) * (a 0 / c 3) with hU
  set E := la * U * ((m768693 D S.δ0 c 0 - m768693 D S.δ0 a 0) / a 0 ^ 3) with hEEq
  have hQuotient : ∀ (v : Valuation F Γ) (s : Γ), s ≠ 0 → (∀ k, v (c k) = s) → v (a 0) = s →
      v U = 1 := by
    intro v s hs0 hcs has_transfer
    simp only [hU, map_mul, map_pow, map_div₀, hcs, has_transfer, div_self hs0, one_pow, mul_one]
  have key : ten_pow_eight_le_T = la * U * N + E :=
    lambda_coeff_identity la _ _ (a 0) (c 1) (c 2) (c 3) (hs.ne 0) (hFourK.ne 1) (hFourK.ne 2) (hFourK.ne 3)
  have hENonneg : S.projectedUnitValuation E < e0 ^ 2 := by
    rw [hEEq, map_mul, map_mul, hQuotient S.projectedUnitValuation t0 htZero4 hc0 (hProdNonneg2 0), mul_one, hLambdaAux5, sq]
    apply mul_lt_mul_of_pos_left _ (zero_lt_iff.mpr heNeZero2)
    rw [map_div₀, map_pow, hProdNonneg2 0, div_lt_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ htZero4))]
    exact hMBound
  have hNUpper : S.w d (Q * N) ≤ e0 ^ 2 := by
    have hDiff2 := ext_coeff_mem S E (A * A) _ hY hENonneg d
    have h : S.w d (la * U * N) ≤ e0 ^ 2 := by
      have e : la * U * N = ten_pow_eight_le_T - E := by rw [key]; ring
      rw [e]; exact le_trans (Valuation.map_sub _ _ _) (max_le hPlaceBound10 (le_of_lt hDiff2))
    rwa [map_mul, map_mul, hQuotient (S.w d) t htNe hcd (htd 0), mul_one, hLaVal, ← map_mul] at h
  have hfin := val_le_N_pow (S.w d) N P Q (e0 ^ 2) hlt hPQProductLe hNUpper hN2
  rcases hPQ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hfin.2, hfin.1⟩
  · exact hfin

namespace Auxiliary26

theorem val_delta_le_one {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : IsApproximateDerivation2 2 w δ)
    (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    w (δ (g / h) / (g / h) - (δ g / g - δ h / h)) ≤ w 2 := by
  have hm := hap.mul (g / h) h
  rw [div_mul_cancel₀ g hh, map_div₀, div_mul_cancel₀ _ ((map_ne_zero w).mpr hh)] at hm
  have hgEq : w g ≠ 0 := (map_ne_zero w).mpr hg
  have key : δ (g / h) / (g / h) - (δ g / g - δ h / h) =
      -((δ g - g / h * δ h - h * δ (g / h)) / g) := by
    field_simp
    ring
  rw [key, Valuation.map_neg, map_div₀, div_le_iff₀ (zero_lt_iff.mpr hgEq)]
  simpa using hm

theorem ext_deriv_val_eq {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) (hNonzero : ∀ i, c i ≠ 0) :
    4 * symbol D δ (c 2 / c 3) (c 1 / c 3) * (c 1 * c 2 * c 3) - m768693 D δ c 0 =
      4 * (c 1 * c 2 * c 3) *
        ((δ (c 2 / c 3) / (c 2 / c 3) - (δ (c 2) / c 2 - δ (c 3) / c 3)) *
            (derivativeBracket D c 3 1 / (c 1 * c 3)) -
          (δ (c 1 / c 3) / (c 1 / c 3) - (δ (c 1) / c 1 - δ (c 3) / c 3)) *
            (derivativeBracket D c 3 2 / (c 2 * c 3))) := by
  have h1 := hNonzero 1
  have h2 := hNonzero 2
  have h3 := hNonzero 3
  have hEntry2 : (Fin.succAbove (0 : Fin 4) 0) = 1 := rfl
  have hPowEq : (Fin.succAbove (0 : Fin 4) 1) = 2 := rfl
  have hBlockUpperRight : (Fin.succAbove (0 : Fin 4) 2) = 3 := rfl
  simp only [m768693, deletedRowDerivativeMinor, symbol, derivativeBracket, Derivation.leibniz_div, smul_eq_mul, Matrix.det_fin_three,
    Matrix.of_apply, Function.comp_apply, hEntry2, hPowEq, hBlockUpperRight, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  field_simp
  ring

theorem ext_deriv_val_ne {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F)
    (hc : ∀ i, w (c i) = n746359 w c) (i j : Fin 4) :
    w (derivativeBracket D c i j / (c j * c i)) ≤ f670928 D w c := by
  have hle : w (derivativeBracket D c i j) ≤ Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D c q.1 q.2) :=
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D c q.1 q.2)) (Finset.mem_univ (i, j))
  rw [f670928, Valuation.map_div, Valuation.map_mul, hc, hc, ← sq, div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul' hle le_rfl

theorem ext_deriv_val_lt {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : IsApproximateDerivation2 2 w δ) (c : Fin 4 → F) (hNonzero : ∀ i, c i ≠ 0)
    (hc : ∀ i, w (c i) = n746359 w c) :
    w (4 * symbol D δ (c 2 / c 3) (c 1 / c 3) * (c 1 * c 2 * c 3) - m768693 D δ c 0) ≤
      w 8 * f670928 D w c * n746359 w c ^ 3 := by
  have hA := val_delta_le_one w δ hap (c 2) (c 3) (hNonzero 2) (hNonzero 3)
  have hB := val_delta_le_one w δ hap (c 1) (c 3) (hNonzero 1) (hNonzero 3)
  have hX1 := ext_deriv_val_ne D w c hc 3 1
  have hX2 := ext_deriv_val_ne D w c hc 3 2
  have hP : w (c 1 * c 2 * c 3) = n746359 w c ^ 3 := by
    rw [Valuation.map_mul, Valuation.map_mul, hc, hc, hc, pow_three, mul_assoc]
  have hMulLe33 : w 8 = w 4 * w 2 := by
    rw [← Valuation.map_mul]; norm_num
  rw [ext_deriv_val_eq D δ c hNonzero, Valuation.map_mul, Valuation.map_mul, hP]
  have hS : w ((δ (c 2 / c 3) / (c 2 / c 3) - (δ (c 2) / c 2 - δ (c 3) / c 3)) *
            (derivativeBracket D c 3 1 / (c 1 * c 3)) -
          (δ (c 1 / c 3) / (c 1 / c 3) - (δ (c 1) / c 1 - δ (c 3) / c 3)) *
            (derivativeBracket D c 3 2 / (c 2 * c 3))) ≤ w 2 * f670928 D w c := by
    apply Valuation.map_sub_le
    · rw [Valuation.map_mul]; exact mul_le_mul' hA hX1
    · rw [Valuation.map_mul]; exact mul_le_mul' hB hX2
  calc w 4 * n746359 w c ^ 3 * _ ≤ w 4 * n746359 w c ^ 3 * (w 2 * f670928 D w c) := mul_le_mul' le_rfl hS
    _ = w 8 * f670928 D w c * n746359 w c ^ 3 := by rw [hMulLe33]; ac_rfl

theorem ext_deriv_val_le {K F : Type} [Field K] [Field F] [Algebra K F]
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
  · have hHeightSum : D B = 0 := by
      have h7 : (8 : F) * B ^ 7 ≠ 0 := mul_ne_zero hMulLe33 (pow_ne_zero _ hB)
      have : 8 * B ^ 7 * D B = 0 := by rw [← hD, hg, map_zero]
      exact (mul_eq_zero.mp this).resolve_left h7
    rw [hg, h0]
    unfold symbol
    rw [hHeightSum]
    field_simp
    ring
  · unfold symbol
    rw [hD]
    field_simp
    ring

theorem ext_disc_val_lt {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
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
  have hLamBound : lam D c = D (c 1 / c 3) / (c 1 / c 3) := by
    unfold lam derivativeBracket
    rw [Derivation.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
  have key := ext_deriv_val_le D δ hMulLe33 h0 (c 2 / c 3) (c 1 / c 3)
    (div_ne_zero h2 h3) (div_ne_zero h1 h3)
  rw [← hLamBound] at key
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

theorem val_sub_eq_of_lt {F : Type} [Field F] (w : Valuation F Γ) (x : F)
    (hx : 1 ≤ w x) (n k : ℕ) (hk : k ≤ 7) : w ((n : F) * x ^ k) ≤ w x ^ 7 := by
  rw [w.map_mul, w.map_pow]
  calc w (n : F) * w x ^ k ≤ 1 * w x ^ k :=
        mul_le_mul_of_nonneg_right (val_natCast_le_one2 w n) zero_le'
    _ = w x ^ k := one_mul _
    _ ≤ w x ^ 7 := pow_le_pow_right₀ hx hk

theorem val_two_eq_one {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (B : F)
    (hB : w (B ^ 8 - 1) < 1) : w (B - 1) < 1 := by
  by_contra hx'
  have hx := not_lt.mp hx'
  set x := B - 1 with hxDef
  have auxiliaryBlockCompatibility : x ^ 8 = (B ^ 8 - 1) - 2 * ((4 : ℕ) * x ^ 7 + (14 : ℕ) * x ^ 6 + (28 : ℕ) * x ^ 5
      + (35 : ℕ) * x ^ 4 + (28 : ℕ) * x ^ 3 + (14 : ℕ) * x ^ 2 + (4 : ℕ) * x ^ 1) := by
    rw [hxDef]; push_cast; ring
  have hpos : 0 < w x := lt_of_lt_of_le zero_lt_one hx
  have h7 : 0 < w x ^ 7 := pow_pos hpos 7
  have hQ : w ((4 : ℕ) * x ^ 7 + (14 : ℕ) * x ^ 6 + (28 : ℕ) * x ^ 5 + (35 : ℕ) * x ^ 4
      + (28 : ℕ) * x ^ 3 + (14 : ℕ) * x ^ 2 + (4 : ℕ) * x ^ 1) ≤ w x ^ 7 := by
    have t := val_sub_eq_of_lt w x hx
    refine w.map_add_le (w.map_add_le (w.map_add_le (w.map_add_le (w.map_add_le
      (w.map_add_le (t _ _ (by norm_num)) (t _ _ (by norm_num))) (t _ _ (by norm_num)))
      (t _ _ (by norm_num))) (t _ _ (by norm_num))) (t _ _ (by norm_num))) (t _ _ (by norm_num))
  have hPosDiv : w x ^ 7 ≤ w x ^ 8 := pow_le_pow_right₀ hx (by norm_num)
  have hPow18 : 1 ≤ w x ^ 8 := one_le_pow₀ hx
  have hTwoQ : w (2 * ((4 : ℕ) * x ^ 7 + (14 : ℕ) * x ^ 6 + (28 : ℕ) * x ^ 5 + (35 : ℕ) * x ^ 4
      + (28 : ℕ) * x ^ 3 + (14 : ℕ) * x ^ 2 + (4 : ℕ) * x ^ 1)) < w x ^ 8 := by
    rw [w.map_mul]
    calc _ ≤ w 2 * w x ^ 7 := mul_le_mul_of_nonneg_left hQ zero_le'
      _ < w x ^ 7 := mul_lt_of_lt_one_left h7 h2
      _ ≤ w x ^ 8 := hPosDiv
  have hlt : w (x ^ 8) < w x ^ 8 := by
    rw [auxiliaryBlockCompatibility]
    exact w.map_sub_lt (lt_of_lt_of_le hB hPow18) hTwoQ
  rw [w.map_pow] at hlt
  exact lt_irrefl _ hlt

theorem val_two_lt_one {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (hPow20 : (2 : F) ≠ 0)
    (B u : F) (T : Γ) (hB1 : w (B - 1) < 1)
    (hr : w (u - (B ^ 4 - 1)) ≤ max (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1)))) :
    (w u * T ^ 2) ^ 2 ≤
      max (T ^ 4 * w (B ^ 8 - 1) ^ 2 / max (w (B ^ 8 - 1)) (w 4)) ((w 2 * T ^ 2) ^ 2) := by
  have hB : w B = 1 := by
    have := w.map_one_add_of_lt hB1
    rwa [add_sub_cancel] at this
  have hPowBound8 : ∀ k : ℕ, w (B ^ k - 1) ≤ 1 := fun k => by
    refine (w.map_sub _ _).trans (max_le ?_ ?_) <;> simp [hB]
  have h4 : w 4 = w 2 ^ 2 := by
    rw [show (4 : F) = 2 ^ 2 by norm_num, w.map_pow]
  set rho_inv_mul_rho := w 2 with hHalfBound
  set s := w (B ^ 2 - 1) with hs
  set t := w (B ^ 4 - 1) with ht
  set n := w (B ^ 8 - 1) with hn
  have hs1 : s ≤ 1 := hPowBound8 2
  have hnt : n ≤ t := by
    have e : B ^ 8 - 1 = (B ^ 4 - 1) * (B ^ 4 + 1) := by ring
    have hPowFortyOne : w (B ^ 4 + 1) ≤ 1 := by
      refine (w.map_add _ _).trans (max_le ?_ ?_) <;> simp [hB]
    rw [hn, e, w.map_mul]
    simpa using mul_le_mul_right hPowFortyOne t
  have hTwoAux3 : rho_inv_mul_rho ≤ 1 := h2.le
  have hUpperBound27 : w (2 * (B ^ 2 - 1)) ≤ rho_inv_mul_rho := by
    rw [w.map_mul]; simpa using mul_le_mul_right hs1 rho_inv_mul_rho
  have hmFour : w 4 ≤ rho_inv_mul_rho := by
    rw [h4, pow_two]; simpa using mul_le_mul_right hTwoAux3 rho_inv_mul_rho
  have hu : w u ≤ max (w (u - (B ^ 4 - 1))) t := by
    have := w.map_add (u - (B ^ 4 - 1)) (B ^ 4 - 1)
    rwa [sub_add_cancel] at this
  rcases le_or_gt t rho_inv_mul_rho with hc | hc
  · have hum : w u ≤ rho_inv_mul_rho :=
      hu.trans (max_le (hr.trans (max_le hUpperBound27 (max_le hmFour (hnt.trans hc)))) hc)
    refine le_max_of_le_right ?_
    exact pow_le_pow_left' (mul_le_mul_left hum _) 2
  · have hPos12 : t ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le' hc)
    have htBound6 : t ^ 2 ≤ n := by
      have e : (B ^ 4 - 1) ^ 2 = (B ^ 8 - 1) - 2 * (B ^ 4 - 1) := by ring
      have h1 : t ^ 2 ≤ max n (rho_inv_mul_rho * t) := by
        have := w.map_sub (B ^ 8 - 1) (2 * (B ^ 4 - 1))
        rwa [← e, w.map_pow, w.map_mul] at this
      rcases le_max_iff.mp h1 with h | h
      · exact h
      · exfalso
        have h' := mul_le_mul_left h t⁻¹
        rw [pow_two, mul_inv_cancel_right₀ hPos12, mul_inv_cancel_right₀ hPos12] at h'
        exact absurd h' (not_le.mpr hc)
    have hnNonneg : n ≠ 0 := by
      intro h0; rw [h0] at htBound6
      exact hPos12 (pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm htBound6 zero_le'))
    have hmax : max n (w 4) = n := by
      refine max_eq_left ?_
      rw [h4]; exact (pow_le_pow_left' hc.le 2).trans htBound6
    have hut : w u ≤ t :=
      hu.trans (max_le (hr.trans (max_le (hUpperBound27.trans hc.le)
        (max_le (hmFour.trans hc.le) hnt))) le_rfl)
    refine le_max_of_le_left ?_
    rw [hmax, pow_two n, ← mul_assoc, mul_div_cancel_right₀ _ hnNonneg]
    calc (w u * T ^ 2) ^ 2 ≤ (t * T ^ 2) ^ 2 := pow_le_pow_left' (mul_le_mul_left hut _) 2
      _ = T ^ 4 * t ^ 2 := by rw [mul_pow, ← pow_mul]; exact mul_comm _ _
      _ ≤ T ^ 4 * n := mul_le_mul_right htBound6 _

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

theorem height_disc_bound (hHeightEstimates : DyadicOcticApproximationBounds) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F)
    (h2 : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (hNonzero : ∀ i, c i ≠ 0) (hc : ∀ i, w (c i) = n746359 w c) (hb : o097893 w c < 1) :
    (w (lam D c * m768693 D δ c 0) / n746359 w c ^ 3) ^ 2 ≤ max (primaryBoundSquared D w δ c) ((w 2 * f670928 D w c ^ 2) ^ 2) := by
  have hMulLe33 : (8 : F) ≠ 0 := by
    exact_mod_cast charZero_root_simple (K := K) (F := F) 8 (by norm_num)
  have hPow20 : (2 : F) ≠ 0 := by
    exact_mod_cast charZero_root_simple (K := K) (F := F) 2 (by norm_num)
  have h0 : δ 0 = 0 := by simpa using hap.add 0 0
  have hNBound : n746359 w c ≠ 0 := by rw [← hc 0]; exact (map_ne_zero w).mpr (hNonzero 0)
  have hBase4 : ∀ i j, w (c i / c j) = 1 := fun i j => by rw [map_div₀, hc, hc, div_self hNBound]
  have hwB : w (c 2 / c 3) = 1 := hBase4 2 3
  have hRatio31Unit : w (c 3 / c 1) = 1 := hBase4 3 1
  have hPowBound : w (c 1 * c 2 * c 3) = n746359 w c ^ 3 := by rw [map_mul, map_mul, hc, hc, hc, pow_three']
  have hbe : octicDifference c = c 3 ^ 8 * ((c 2 / c 3) ^ 8 - 1) := by
    rw [octicDifference, mul_sub, mul_one, ← mul_pow, mul_div_cancel₀ _ (hNonzero 3)]
    linear_combination heq
  have hnb : o097893 w c = w ((c 2 / c 3) ^ 8 - 1) := by
    rw [o097893, hbe, map_mul, map_pow, hc 3, mul_comm, mul_div_assoc, div_self (pow_ne_zero 8 hNBound),
      mul_one]
  have hem : e721402 w c = 1 := by rw [e721402, hc, hc, max_self, div_self hNBound]
  have hL : w (lam D c) ≤ f670928 D w c := by
    rw [lam, map_div₀, map_mul, hc, hc, ← pow_two, f670928, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_left (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D c q.1 q.2))
      (Finset.mem_univ (3, 1))) _
  have hLt : w (weightedSymbol D δ c) ^ 2 ≤ primaryBoundSquared D w δ c := by
    rw [primaryBoundSquared, if_pos (by rw [hem, one_pow]; exact hb)]
    exact le_max_right _ _
  have hz2 : p531163 D w c ≤ primaryBoundSquared D w δ c := by
    rw [primaryBoundSquared]
    exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hpos : p531163 D w c =
      f670928 D w c ^ 4 * w ((c 2 / c 3) ^ 8 - 1) ^ 2 / max (w ((c 2 / c 3) ^ 8 - 1)) (w 4) := by
    rw [p531163, hem, hnb]
    simp only [one_pow, one_mul, mul_one]
  have hB1 := val_two_eq_one w h2 (c 2 / c 3) (by rw [← hnb]; exact hb)
  have hr := (hHeightEstimates K F w δ h2 hap).2 (c 2 / c 3) hB1
  have hE := val_two_lt_one w h2 hPow20 (c 2 / c 3) _ (f670928 D w c) hB1 hr
  have hC := ext_disc_val_lt D δ c hMulLe33 h0 heq hNonzero
  have hAbsLogLe := ext_deriv_val_lt D w δ hap c hNonzero hc
  have hP : w (weightedSymbol D δ c) =
      w (lam D c * (4 * (c 2 / c 3) ^ 8 * symbol D δ (c 2 / c 3) (c 1 / c 3) +
        (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3)) * lam D c)) := by
    rw [hC, map_mul, map_mul, map_mul, map_pow, hRatio31Unit, one_pow, one_mul]
  have hAux : (c 2 / c 3) ^ 8 * (lam D c * m768693 D δ c 0) =
      c 1 * c 2 * c 3 * (lam D c * (4 * (c 2 / c 3) ^ 8 * symbol D δ (c 2 / c 3) (c 1 / c 3) +
        (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3)) * lam D c) -
        (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3)) * lam D c ^ 2) -
      (c 2 / c 3) ^ 8 * lam D c *
        (4 * symbol D δ (c 2 / c 3) (c 1 / c 3) * (c 1 * c 2 * c 3) - m768693 D δ c 0) := by
    ring
  have hx : w ((c 2 / c 3) ^ 8 * (lam D c * m768693 D δ c 0)) = w (lam D c * m768693 D δ c 0) := by
    rw [map_mul, map_pow, hwB, one_pow, one_mul]
  have h1 : w (lam D c * m768693 D δ c 0) ≤ max (n746359 w c ^ 3 * max (w (weightedSymbol D δ c))
      (w (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3)) * f670928 D w c ^ 2))
      (f670928 D w c * (w 8 * f670928 D w c * n746359 w c ^ 3)) := by
    rw [← hx, hAux]
    refine le_trans (Valuation.map_sub _ _ _) (max_le_max ?_ ?_)
    · rw [map_mul, hPowBound, hP]
      refine mul_le_mul_right (le_trans (Valuation.map_sub _ _ _) (max_le_max le_rfl ?_)) _
      rw [map_mul, map_pow]
      exact mul_le_mul_right (pow_le_pow_left' hL 2) _
    · rw [map_mul, map_mul, map_pow, hwB, one_pow, one_mul]
      exact mul_le_mul' hL hAbsLogLe
  have hY : w (lam D c * m768693 D δ c 0) ≤ n746359 w c ^ 3 * max (w (weightedSymbol D δ c))
      (max (w (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3)) * f670928 D w c ^ 2)
        (w 2 * f670928 D w c ^ 2)) := by
    refine le_trans h1 (max_le ?_ ?_)
    · exact mul_le_mul_right (max_le_max le_rfl (le_max_left _ _)) _
    · have e : f670928 D w c * (w 8 * f670928 D w c * n746359 w c ^ 3) = n746359 w c ^ 3 * (w 8 * f670928 D w c ^ 2) := by
        rw [pow_two]; ac_rfl
      rw [e]
      refine mul_le_mul_right (le_trans ?_ (le_trans (le_max_right _ _) (le_max_right _ _))) _
      exact mul_le_mul_left (val_half_le w h2) _
  refine le_trans (pow_le_pow_left' (mul_inv_le_of_le_mul (pow_ne_zero 3 hNBound) hY) 2) ?_
  rcases max_choice (w (weightedSymbol D δ c))
      (max (w (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3)) * f670928 D w c ^ 2)
        (w 2 * f670928 D w c ^ 2)) with h | h <;> rw [h]
  · exact le_trans hLt (le_max_left _ _)
  · rcases max_choice
        (w (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3)) * f670928 D w c ^ 2)
        (w 2 * f670928 D w c ^ 2) with h' | h' <;> rw [h']
    · exact le_trans hE (max_le_max (by rw [← hpos]; exact hz2) le_rfl)
    · exact le_max_right _ _

theorem ext_eval_val_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (g : F) (Y : Γ) (hY : Y ≠ 0)
    (hg : S.projectedUnitValuation g = Y) : S.w d 2 * S.w d g ^ 2 < Y ^ 2 := by
  have hg0 : g ≠ 0 := fun h => hY (by rw [← hg, h, map_zero])
  have hYAux : Y ^ 2 ≠ 0 := pow_ne_zero 2 hY
  rw [← map_pow, ← map_mul]
  by_cases h0 : S.w d (2 * g ^ 2) = 0
  · rw [h0]; exact zero_lt_iff.mpr hYAux
  have hLeftNeZero : (2 : F) * g ^ 2 ≠ 0 := fun h => h0 (by rw [h, map_zero])
  have hOff2 : S.projectedUnitValuation (2 : F) < 1 := by simpa using S.small
  have hgp : S.projectedUnitValuation (g ^ 2) ≠ 0 := by simpa using pow_ne_zero 2 hg0
  apply lt_of_dim_lt_right hYAux
  rw [S.size]
  have e : Y ^ 2 = S.projectedUnitValuation (g ^ 2) := by rw [map_pow, hg]
  rw [e]
  apply le_of_dim_eq_of_ord_le (by simpa using hLeftNeZero) hgp (by rw [S.real2, S.real2])
  rw [map_mul]
  calc S.projectedUnitValuation 2 * S.projectedUnitValuation (g ^ 2) < 1 * S.projectedUnitValuation (g ^ 2) :=
        mul_lt_mul_of_pos_right hOff2 (zero_lt_iff.mpr hgp)
    _ = S.projectedUnitValuation (g ^ 2) := one_mul _


theorem step_deriv_bound (hHeightEstimates : DyadicOcticApproximationBounds) (hCBound : Choice) (hCAux7 : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X) (ho : IsSelectionBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.projectedUnitValuation a ^ 4)
    (hO : ∀ i j, S.projectedUnitValuation (a i - a j) < n746359 S.projectedUnitValuation a) (hC : ∀ d q, ¬ e721402 (S.w d) (selectedColumn a (algebraMap K F z) q) < 1)
    (hF : S.projectedUnitValuation (derivativeBracket D a 1 3 / (a 1 * a 3)) = f670928 D S.projectedUnitValuation a ∧ S.projectedUnitValuation (derivativeBracket D a 2 3 / (a 2 * a 3)) = f670928 D S.projectedUnitValuation a ∧ S.projectedUnitValuation ((derivativeBracket D a 1 3 / (a 1 * a 3)) - (derivativeBracket D a 2 3 / (a 2 * a 3))) = f670928 D S.projectedUnitValuation a)
    (hE : ∀ d, f670928 D (S.w d) a = max (S.w d (derivativeBracket D a 1 3 / (a 1 * a 3))) (S.w d (derivativeBracket D a 2 3 / (a 2 * a 3)))) :
    ∀ d s, IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (2, s)) →
      S.w d (derivativeBracket D a 1 3 / (a 1 * a 3) * m768693 D (S.δ d) (selectedColumn a (algebraMap K F z) (2, s)) 0) ≤
        f670928 D S.projectedUnitValuation a ^ 2 * n746359 (S.w d) a ^ 3 := by
  intro d s hR
  have hζ1 : S.w d (algebraMap K F z) = 1 := ext_norm_val_le _ z hz
  have h2 : S.w d 2 < 1 := by
    by_cases hPow20 : S.w d (2 : F) = 0
    · rw [hPow20]; exact zero_lt_one
    have h0 : S.projectedUnitValuation (2 : F) < 1 := by simpa using S.small
    have hLeftNeZero : (2 : F) ≠ 0 := fun h => hPow20 (by rw [h, map_zero])
    apply lt_of_dim_lt_right one_ne_zero
    rw [S.size]
    have := le_of_dim_eq_of_ord_le (γ := S.projectedUnitValuation (2 : F)) (γ' := S.projectedUnitValuation 1) (by simpa using hLeftNeZero)
      (by simp) (by rw [S.real2, S.real2]) (by simpa using h0)
    simpa using this
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hRepresentation10 := hCBound K F D (S.w d) (S.δ d) a (algebraMap K F z) h2 (S.ap d) hz' hs (2, s)
  have hxi := (hRepresentation10.2 hR).1
  have htop := root_val_ge_bound S a hO d
  have hcSpec : ∀ i, S.w d (selectedColumn a (algebraMap K F z) (2, s) i) = n746359 (S.w d) a := by
    intro i
    fin_cases i <;> cases s <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, map_mul, hζ1, htop]
  have hnc : n746359 (S.w d) (selectedColumn a (algebraMap K F z) (2, s)) = n746359 (S.w d) a :=
    val_mul_const_eq _ _ _ hcSpec
  have hDA := coeff_val_le_root D (S.w d) a z hζ1 (2, s)
  have hb : o097893 (S.w d) (selectedColumn a (algebraMap K F z) (2, s)) < 1 := by
    have hR' := hR
    unfold IsAdmissibleBlock at hR'
    rw [if_neg (hC d (2, s))] at hR'
    exact hR'.2.1
  have hF' := height_disc_bound hHeightEstimates D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (2, s)) h2
    (S.ap d) hRepresentation10.1.eq hRepresentation10.1.ne (fun i => by rw [hcSpec, hnc]) hb
  have hLamBound : S.w d (lam D (selectedColumn a (algebraMap K F z) (2, s)) *
      m768693 D (S.δ d) (selectedColumn a (algebraMap K F z) (2, s)) 0) =
      S.w d (derivativeBracket D a 1 3 / (a 1 * a 3) * m768693 D (S.δ d) (selectedColumn a (algebraMap K F z) (2, s)) 0) := by
    have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
    have hZeta : algebraMap K F z ≠ 0 := fun h => by
      rw [h, map_zero] at hζ1; exact zero_ne_one hζ1
    have hA7 := hs.ne 1
    have haLower2 := hs.ne 3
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
  rw [hLamBound, hnc, hDA.2, ← hxi] at hF'
  have hX := ht.1.2.2.2 d
  rw [hB] at hX
  have hPos10 : f670928 D S.projectedUnitValuation a ≠ 0 := by
    intro h0
    apply ht.1.1
    have : X ^ 2 = 0 := by rw [hB, h0]; simp
    exact (pow_eq_zero_iff two_ne_zero).mp this
  have hlt : S.w d 2 * f670928 D (S.w d) a ^ 2 < f670928 D S.projectedUnitValuation a ^ 2 := by
    rw [hE d]
    rcases max_choice (S.w d (derivativeBracket D a 1 3 / (a 1 * a 3))) (S.w d (derivativeBracket D a 2 3 / (a 2 * a 3)))
      with hm | hm
    · rw [hm]; exact ext_eval_val_bound S d _ _ hPos10 hF.1
    · rw [hm]; exact ext_eval_val_bound S d _ _ hPos10 hF.2.1
  have hEstimate12 : (f670928 D S.projectedUnitValuation a ^ 2) ^ 2 = f670928 D S.projectedUnitValuation a ^ 4 := by rw [← pow_mul]
  have hsq : (S.w d 2 * f670928 D (S.w d) a ^ 2) ^ 2 ≤ f670928 D S.projectedUnitValuation a ^ 4 := by
    rw [← hEstimate12]; exact pow_le_pow_left' (le_of_lt hlt) 2
  have hk : (S.w d (derivativeBracket D a 1 3 / (a 1 * a 3) * m768693 D (S.δ d) (selectedColumn a (algebraMap K F z) (2, s)) 0) /
      n746359 (S.w d) a ^ 3) ^ 2 ≤ (f670928 D S.projectedUnitValuation a ^ 2) ^ 2 := by
    rw [hEstimate12]; exact le_trans hF' (max_le hX hsq)
  have hkBound6 := (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp hk
  have hnNonneg : n746359 (S.w d) a ^ 3 ≠ 0 :=
    pow_ne_zero 3 (by rw [← htop 0]; simpa using hs.ne 0)
  calc _ = S.w d (derivativeBracket D a 1 3 / (a 1 * a 3) * m768693 D (S.δ d) (selectedColumn a (algebraMap K F z) (2, s)) 0) /
        n746359 (S.w d) a ^ 3 * n746359 (S.w d) a ^ 3 := (div_mul_cancel₀ _ hnNonneg).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hkBound6 zero_le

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

theorem ext_val_sum_le {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ δ' : F → F) (b : Fin 4 → F) (φ : F) :
    m768693 D δ b 0 - m768693 D δ' b 0 = 4 * ((δ (b 1) - δ' (b 1) - φ * D (b 1)) * derivativeBracket D b 2 3 -
      (δ (b 2) - δ' (b 2) - φ * D (b 2)) * derivativeBracket D b 1 3 +
      (δ (b 3) - δ' (b 3) - φ * D (b 3)) * derivativeBracket D b 1 2) := by
  simp [m768693, deletedRowDerivativeMinor, Matrix.det_fin_three, derivativeBracket, Fin.succAbove]
  ring

theorem step_sum_bound (hHeightEstimates : DyadicOcticApproximationBounds) (hCBound : Choice) (hCAux7 : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X) (ho : IsSelectionBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.projectedUnitValuation a ^ 4)
    (hO : ∀ i j, S.projectedUnitValuation (a i - a j) < n746359 S.projectedUnitValuation a) (hC : ∀ d q, ¬ e721402 (S.w d) (selectedColumn a (algebraMap K F z) q) < 1)
    (hF : S.projectedUnitValuation (derivativeBracket D a 1 3 / (a 1 * a 3)) = f670928 D S.projectedUnitValuation a ∧ S.projectedUnitValuation (derivativeBracket D a 2 3 / (a 2 * a 3)) = f670928 D S.projectedUnitValuation a ∧ S.projectedUnitValuation ((derivativeBracket D a 1 3 / (a 1 * a 3)) - (derivativeBracket D a 2 3 / (a 2 * a 3))) = f670928 D S.projectedUnitValuation a)
    (hE : ∀ d, f670928 D (S.w d) a = max (S.w d (derivativeBracket D a 1 3 / (a 1 * a 3))) (S.w d (derivativeBracket D a 2 3 / (a 2 * a 3)))) :
    ∀ d s, S.w d (derivativeBracket D a 1 3 / (a 1 * a 3) * (m768693 D (S.δ d) (selectedColumn a (algebraMap K F z) (2, s)) 0 -
      m768693 D S.δ0 (selectedColumn a (algebraMap K F z) (2, s)) 0)) < f670928 D S.projectedUnitValuation a ^ 2 * n746359 (S.w d) a ^ 3 := by
  intro d s
  have hu0 : S.projectedUnitValuation (algebraMap K F z) = 1 := ext_norm_val_le _ z hz
  obtain ⟨hnA, hep⟩ := coeff_val_le_root D S.projectedUnitValuation a z hu0 (2, s)
  obtain ⟨φ, hφ⟩ := S.compat d
  have hProdNonneg2 : ∀ i, S.projectedUnitValuation (a i) = n746359 S.projectedUnitValuation a := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.projectedUnitValuation (a i))
    have hk' : n746359 S.projectedUnitValuation a = S.projectedUnitValuation (a k) := hk
    intro i
    rw [hk']
    apply Valuation.map_eq_of_sub_lt
    rw [← hk']; exact hO i k
  set c := selectedColumn a (algebraMap K F z) (2, s) with hc
  set g := derivativeBracket D a 1 3 / (a 1 * a 3) with hg
  have hcSpec : ∀ i, S.projectedUnitValuation (c i) = n746359 S.projectedUnitValuation a := by
    intro i
    cases s <;> fin_cases i <;> simp [hc, selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, map_mul, hu0, hProdNonneg2]
  have hnz : n746359 S.projectedUnitValuation a ≠ 0 := by rw [← hProdNonneg2 0]; simpa using hs.ne 0
  have hg0 : g ≠ 0 :=
    div_ne_zero (hs.exists_nondegenerate_index 1 3 (by decide)) (mul_ne_zero (hs.ne 1) (hs.ne 3))
  have hGVal2 : f670928 D S.projectedUnitValuation a ≠ 0 := by rw [← hF.1]; simpa using hg0
  have hLabelBound : ∀ j k, S.projectedUnitValuation (derivativeBracket D c j k) ≤ f670928 D S.projectedUnitValuation a * n746359 S.projectedUnitValuation a ^ 2 := by
    intro j k
    have h1 : S.projectedUnitValuation (derivativeBracket D c j k) ≤
        Finset.univ.sup (fun q : Fin 4 × Fin 4 => S.projectedUnitValuation (derivativeBracket D c q.1 q.2)) :=
      Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.projectedUnitValuation (derivativeBracket D c q.1 q.2)) (Finset.mem_univ (j, k))
    have h2 : Finset.univ.sup (fun q : Fin 4 × Fin 4 => S.projectedUnitValuation (derivativeBracket D c q.1 q.2)) =
        f670928 D S.projectedUnitValuation c * n746359 S.projectedUnitValuation c ^ 2 := by
      rw [f670928, div_mul_cancel₀ _ (pow_ne_zero _ (by rw [hnA]; exact hnz))]
    rw [h2, hep, hnA] at h1
    exact h1
  have h2 : S.projectedUnitValuation (2 : F) < 1 := by simpa using S.small
  have he : ∀ i, S.projectedUnitValuation (S.δ d (c i) - S.δ0 (c i) - φ * D (c i)) ≤ S.projectedUnitValuation 2 * n746359 S.projectedUnitValuation a := by
    intro i
    have := hφ (c i)
    rw [hcSpec i] at this
    simpa using this
  have hPointwise : ∀ i j k, S.projectedUnitValuation ((S.δ d (c i) - S.δ0 (c i) - φ * D (c i)) * derivativeBracket D c j k) ≤
      S.projectedUnitValuation 2 * n746359 S.projectedUnitValuation a * (f670928 D S.projectedUnitValuation a * n746359 S.projectedUnitValuation a ^ 2) := by
    intro i j k
    rw [map_mul]
    exact mul_le_mul' (he i) (hLabelBound j k)
  have hdiff : S.projectedUnitValuation (m768693 D (S.δ d) c 0 - m768693 D S.δ0 c 0) ≤
      S.projectedUnitValuation 4 * (S.projectedUnitValuation 2 * n746359 S.projectedUnitValuation a * (f670928 D S.projectedUnitValuation a * n746359 S.projectedUnitValuation a ^ 2)) := by
    rw [ext_val_sum_le D (S.δ d) S.δ0 c φ, map_mul]
    refine mul_le_mul' le_rfl ?_
    exact Valuation.map_add_le _ (Valuation.map_sub_le _ (hPointwise 1 2 3) (hPointwise 2 1 3)) (hPointwise 3 1 2)
  set y := g ^ 2 * a 0 ^ 3 with hy
  have hwy : S.projectedUnitValuation y = f670928 D S.projectedUnitValuation a ^ 2 * n746359 S.projectedUnitValuation a ^ 3 := by
    rw [hy, map_mul, map_pow, map_pow, hF.1, hProdNonneg2]
  have hy0 : S.projectedUnitValuation y ≠ 0 := by
    rw [hwy]; exact mul_ne_zero (pow_ne_zero _ hGVal2) (pow_ne_zero _ hnz)
  have hMulLe33 : S.projectedUnitValuation (8 : F) = S.projectedUnitValuation 4 * S.projectedUnitValuation 2 := by rw [← map_mul]; norm_num
  have hInvPow8 : S.projectedUnitValuation (8 : F) < 1 := by
    have e : (8 : F) = 2 ^ 3 := by norm_num
    rw [e, map_pow]
    exact pow_lt_one₀ zero_le h2 (by norm_num)
  have hAuxBound15 : S.projectedUnitValuation (g * (m768693 D (S.δ d) c 0 - m768693 D S.δ0 c 0)) < S.projectedUnitValuation y := by
    rw [map_mul, hF.1]
    calc f670928 D S.projectedUnitValuation a * S.projectedUnitValuation (m768693 D (S.δ d) c 0 - m768693 D S.δ0 c 0)
        ≤ f670928 D S.projectedUnitValuation a * (S.projectedUnitValuation 4 * (S.projectedUnitValuation 2 * n746359 S.projectedUnitValuation a * (f670928 D S.projectedUnitValuation a * n746359 S.projectedUnitValuation a ^ 2))) :=
          mul_le_mul' le_rfl hdiff
      _ = S.projectedUnitValuation (8 : F) * S.projectedUnitValuation y := by
          rw [hMulLe33, hwy]
          simp only [pow_succ, pow_zero, one_mul]
          ac_rfl
      _ < S.projectedUnitValuation y := mul_lt_of_lt_one_left (zero_lt_iff.mpr hy0) hInvPow8
  have hnd : S.w d (a 0) = n746359 (S.w d) a := root_val_ge_bound S a hO d 0
  have hNormANeZero : n746359 (S.w d) a ≠ 0 := by rw [← hnd]; simpa using hs.ne 0
  have hRBound : f670928 D S.projectedUnitValuation a ^ 2 * n746359 (S.w d) a ^ 3 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hGVal2) (pow_ne_zero _ hNormANeZero)
  by_cases hx : g * (m768693 D (S.δ d) c 0 - m768693 D S.δ0 c 0) = 0
  · rw [hx, map_zero]; exact zero_lt_iff.mpr hRBound
  apply lt_of_dim_lt_right hRBound
  rw [S.size]
  have hl := le_of_dim_eq_of_ord_le (by simpa using hx) hy0 (by rw [S.real2, S.real2]) hAuxBound15
  have hlg : size2 (n746359 (S.w d) a) = size2 (n746359 S.projectedUnitValuation a) := by rw [← hnd, ← hProdNonneg2 0, S.size]
  rw [hwy, dim_div4 (pow_ne_zero _ hGVal2) (pow_ne_zero _ hnz),
    dim_pow8 hnz, ← hlg, ← dim_pow8 hNormANeZero,
    ← dim_div4 (pow_ne_zero _ hGVal2) (pow_ne_zero _ hNormANeZero)] at hl
  exact hl

theorem step_prod_bound (hHeightEstimates : DyadicOcticApproximationBounds) (hCBound : Choice) (hCAux7 : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X) (ho : IsSelectionBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.projectedUnitValuation a ^ 4)
    (hO : ∀ i j, S.projectedUnitValuation (a i - a j) < n746359 S.projectedUnitValuation a) (hC : ∀ d q, ¬ e721402 (S.w d) (selectedColumn a (algebraMap K F z) q) < 1)
    (hF : S.projectedUnitValuation (derivativeBracket D a 1 3 / (a 1 * a 3)) = f670928 D S.projectedUnitValuation a ∧ S.projectedUnitValuation (derivativeBracket D a 2 3 / (a 2 * a 3)) = f670928 D S.projectedUnitValuation a ∧ S.projectedUnitValuation ((derivativeBracket D a 1 3 / (a 1 * a 3)) - (derivativeBracket D a 2 3 / (a 2 * a 3))) = f670928 D S.projectedUnitValuation a)
    (hE : ∀ d, f670928 D (S.w d) a = max (S.w d (derivativeBracket D a 1 3 / (a 1 * a 3))) (S.w d (derivativeBracket D a 2 3 / (a 2 * a 3))))
    (hM2 : ∀ s k, S.projectedUnitValuation (m768693 D S.δ0 (selectedColumn a (algebraMap K F z) (2, s)) k - (m768693 D S.δ0 a 0 + a 0 ^ 3 * (derivativeBracket D a 1 3 / (a 1 * a 3)))) <
      f670928 D S.projectedUnitValuation a * n746359 S.projectedUnitValuation a ^ 3)
    (hK : ∀ d s, IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (2, s)) →
      S.w d (derivativeBracket D a 1 3 / (a 1 * a 3) * m768693 D (S.δ d) (selectedColumn a (algebraMap K F z) (2, s)) 0) ≤
        f670928 D S.projectedUnitValuation a ^ 2 * n746359 (S.w d) a ^ 3)
    (hK' : ∀ d s, S.w d (derivativeBracket D a 1 3 / (a 1 * a 3) * (m768693 D (S.δ d) (selectedColumn a (algebraMap K F z) (2, s)) 0 -
      m768693 D S.δ0 (selectedColumn a (algebraMap K F z) (2, s)) 0)) < f670928 D S.projectedUnitValuation a ^ 2 * n746359 (S.w d) a ^ 3) :
    ∀ d s, IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (2, s)) →
      S.w d (derivativeBracket D a 1 3 / (a 1 * a 3) * (m768693 D S.δ0 a 0 / a 0 ^ 3 + derivativeBracket D a 1 3 / (a 1 * a 3))) ≤
        f670928 D S.projectedUnitValuation a ^ 2 := by
  intro d s hR
  set A := derivativeBracket D a 1 3 / (a 1 * a 3) with hADef2
  set c := selectedColumn a (algebraMap K F z) (2, s) with hcDef
  have hYNonneg : f670928 D S.projectedUnitValuation a ≠ 0 := by
    intro h0
    apply ht.1.1
    have : X ^ 2 = 0 := by rw [hB, h0]; simp
    exact (pow_eq_zero_iff two_ne_zero).mp this
  have hProdNonneg2 : ∀ i, S.projectedUnitValuation (a i) = n746359 S.projectedUnitValuation a := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.projectedUnitValuation (a i))
    have hk' : n746359 S.projectedUnitValuation a = S.projectedUnitValuation (a k) := hk
    intro i
    rw [hk']
    apply Valuation.map_eq_of_sub_lt
    rw [← hk']; exact hO i k
  have hMaxNe2 : n746359 S.projectedUnitValuation a ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le (hO 0 0))
  have ha0 : a 0 ≠ 0 := fun h => hMaxNe2 (by rw [← hProdNonneg2 0, h, map_zero])
  have hdNonneg : S.w d (a 0) = n746359 (S.w d) a := root_val_ge_bound S a hO d 0
  have hCoordNorm : n746359 (S.w d) a ≠ 0 := by rw [← hdNonneg]; simpa using ha0
  have h1 : S.w d (A * m768693 D S.δ0 c 0) ≤ f670928 D S.projectedUnitValuation a ^ 2 * n746359 (S.w d) a ^ 3 := by
    have e : A * m768693 D S.δ0 c 0 =
        A * m768693 D (S.δ d) c 0 - A * (m768693 D (S.δ d) c 0 - m768693 D S.δ0 c 0) := by ring
    rw [e]
    exact le_trans (Valuation.map_sub _ _ _) (max_le (hK d s hR) (le_of_lt (hK' d s)))
  have h2 : S.w d (A * (m768693 D S.δ0 c 0 - (m768693 D S.δ0 a 0 + a 0 ^ 3 * A))) <
      f670928 D S.projectedUnitValuation a ^ 2 * n746359 (S.w d) a ^ 3 := by
    have hw0 : S.projectedUnitValuation (A * (m768693 D S.δ0 c 0 - (m768693 D S.δ0 a 0 + a 0 ^ 3 * A))) <
        f670928 D S.projectedUnitValuation a ^ 2 * n746359 S.projectedUnitValuation a ^ 3 := by
      rw [map_mul, hF.1]
      calc f670928 D S.projectedUnitValuation a * S.projectedUnitValuation (m768693 D S.δ0 c 0 - (m768693 D S.δ0 a 0 + a 0 ^ 3 * A))
          < f670928 D S.projectedUnitValuation a * (f670928 D S.projectedUnitValuation a * n746359 S.projectedUnitValuation a ^ 3) :=
            mul_lt_mul_of_pos_left (hM2 s 0) (zero_lt_iff.mpr hYNonneg)
        _ = f670928 D S.projectedUnitValuation a ^ 2 * n746359 S.projectedUnitValuation a ^ 3 := by rw [← mul_assoc, ← sq]
    obtain ⟨κ, hκ⟩ := S.scale A
    have hKappaPos : S.projectedUnitValuation (algebraMap K F κ) = f670928 D S.projectedUnitValuation a := hκ.symm.trans hF.1
    have hCastNeZero5 : algebraMap K F κ ≠ 0 := fun h => hYNonneg (by rw [← hKappaPos, h, map_zero])
    have hKappaAux3 : S.w d (algebraMap K F κ) = f670928 D S.projectedUnitValuation a := by
      rw [← hKappaPos]
      exact eq_of_dim_eq_of_valuation_order_eq8 (by simpa using hCastNeZero5) (by simpa using hCastNeZero5) (S.size _ _)
        (by rw [S.const, S.real2])
    have hNonemptyAux : algebraMap K F κ ^ 2 * a 0 ^ 3 ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hCastNeZero5) (pow_ne_zero _ ha0)
    have hDiff2 : S.w d (algebraMap K F κ ^ 2 * a 0 ^ 3) = f670928 D S.projectedUnitValuation a ^ 2 * n746359 (S.w d) a ^ 3 := by
      rw [map_mul, map_pow, map_pow, hKappaAux3, hdNonneg]
    have hENonneg : S.projectedUnitValuation (algebraMap K F κ ^ 2 * a 0 ^ 3) = f670928 D S.projectedUnitValuation a ^ 2 * n746359 S.projectedUnitValuation a ^ 3 := by
      rw [map_mul, map_pow, map_pow, hKappaPos, hProdNonneg2 0]
    rw [← hDiff2]
    by_cases hZero : A * (m768693 D S.δ0 c 0 - (m768693 D S.δ0 a 0 + a 0 ^ 3 * A)) = 0
    · rw [hZero, map_zero]; exact zero_lt_iff.mpr (by simpa using hNonemptyAux)
    apply lt_of_dim_lt_right (by simpa using hNonemptyAux)
    rw [S.size, S.size]
    exact le_of_dim_eq_of_ord_le (by simpa using hZero) (by simpa using hNonemptyAux) (by rw [S.real2, S.real2])
      (hENonneg ▸ hw0)
  have h3 : S.w d (A * (m768693 D S.δ0 a 0 + a 0 ^ 3 * A)) ≤ f670928 D S.projectedUnitValuation a ^ 2 * n746359 (S.w d) a ^ 3 := by
    have e : A * (m768693 D S.δ0 a 0 + a 0 ^ 3 * A) =
        A * m768693 D S.δ0 c 0 - A * (m768693 D S.δ0 c 0 - (m768693 D S.δ0 a 0 + a 0 ^ 3 * A)) := by ring
    rw [e]
    exact le_trans (Valuation.map_sub _ _ _) (max_le h1 (le_of_lt h2))
  have e : A * (m768693 D S.δ0 a 0 / a 0 ^ 3 + A) = A * (m768693 D S.δ0 a 0 + a 0 ^ 3 * A) / a 0 ^ 3 := by
    field_simp
  rw [e, map_div₀, map_pow, hdNonneg]
  exact (div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hCoordNorm))).mpr h3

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

theorem step_root_unique (hHeightEstimates : DyadicOcticApproximationBounds) (hCBound : Choice) (hCAux7 : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X) (ho : IsSelectionBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.projectedUnitValuation a ^ 4)
    (hO : ∀ i j, S.projectedUnitValuation (a i - a j) < n746359 S.projectedUnitValuation a) (hC : ∀ d q, ¬ e721402 (S.w d) (selectedColumn a (algebraMap K F z) q) < 1)
    (hF : S.projectedUnitValuation (derivativeBracket D a 1 3 / (a 1 * a 3)) = f670928 D S.projectedUnitValuation a ∧ S.projectedUnitValuation (derivativeBracket D a 2 3 / (a 2 * a 3)) = f670928 D S.projectedUnitValuation a ∧ S.projectedUnitValuation ((derivativeBracket D a 1 3 / (a 1 * a 3)) - (derivativeBracket D a 2 3 / (a 2 * a 3))) = f670928 D S.projectedUnitValuation a)
    (hE : ∀ d, f670928 D (S.w d) a = max (S.w d (derivativeBracket D a 1 3 / (a 1 * a 3))) (S.w d (derivativeBracket D a 2 3 / (a 2 * a 3)))) :
    ∀ d s, IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (2, s)) →
      S.w d (derivativeBracket D a 1 3 / (a 1 * a 3) - derivativeBracket D a 2 3 / (a 2 * a 3)) *
          max (S.w d (derivativeBracket D a 1 3 / (a 1 * a 3))) (S.w d (derivativeBracket D a 2 3 / (a 2 * a 3))) ≤ f670928 D S.projectedUnitValuation a ^ 2 ∧
        S.w d 2 * max (S.w d (derivativeBracket D a 1 3 / (a 1 * a 3))) (S.w d (derivativeBracket D a 2 3 / (a 2 * a 3))) ^ 2 <
          f670928 D S.projectedUnitValuation a ^ 2 := by
  intro d s hR
  have hY : f670928 D S.projectedUnitValuation a ≠ 0 := by
    intro h0
    apply ht.1.1
    have : X ^ 2 = 0 := by rw [hB, h0]; simp
    exact (pow_eq_zero_iff two_ne_zero).mp this
  have ht' := root_val_ge_bound S a hO d
  have hu := ext_norm_val_le (S.w d) z hz
  have h2 : S.w d 2 < 1 := by
    by_cases hPow20 : S.w d (2 : F) = 0
    · rw [hPow20]; exact zero_lt_one
    have h0 : S.projectedUnitValuation (2 : F) < 1 := by simpa using S.small
    have hLeftNeZero : (2 : F) ≠ 0 := fun h => hPow20 (by rw [h, map_zero])
    apply lt_of_dim_lt_right one_ne_zero
    rw [S.size]
    have := le_of_dim_eq_of_ord_le (γ := S.projectedUnitValuation (2 : F)) (γ' := S.projectedUnitValuation 1) (by simpa using hLeftNeZero)
      (by simp) (by rw [S.real2, S.real2]) (by simpa using h0)
    simpa using this
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hRepresentation10 := (hCBound K F D (S.w d) (S.δ d) a (algebraMap K F z) h2 (S.ap d) hz' hs (2, s)).2 hR
  have hb := ht.1.2.2.2 d
  rw [hRepresentation10.1, hB] at hb
  have hz2 : (o153732 D (S.w d) (selectedColumn a (algebraMap K F z) (2, s)) *
      f670928 D (S.w d) (selectedColumn a (algebraMap K F z) (2, s))) ^ 2 ≤
      primaryBoundSquared D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (2, s)) := by
    unfold primaryBoundSquared
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hnn : o153732 D (S.w d) (selectedColumn a (algebraMap K F z) (2, s)) *
      f670928 D (S.w d) (selectedColumn a (algebraMap K F z) (2, s)) ≤ f670928 D S.projectedUnitValuation a ^ 2 := by
    have h4 : (o153732 D (S.w d) (selectedColumn a (algebraMap K F z) (2, s)) *
        f670928 D (S.w d) (selectedColumn a (algebraMap K F z) (2, s))) ^ 2 ≤ (f670928 D S.projectedUnitValuation a ^ 2) ^ 2 := by
      rw [← pow_mul]; exact le_trans hz2 hb
    exact (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h4
  have hControl4 := ext_coeff_val_eq D (S.w d) a z (n746359 (S.w d) a) hu ht' (2, s)
  have hNonzero := hs.ne
  have e : derivativeBracket D a 1 3 / (a 1 * a 3) - derivativeBracket D a 2 3 / (a 2 * a 3) = derivativeBracket D a 1 2 / (a 1 * a 2) := by
    have h1 := hNonzero 1
    have h2' := hNonzero 2
    have h3 := hNonzero 3
    simp only [derivativeBracket]
    field_simp
    ring
  have hAC : S.w d (derivativeBracket D a 1 3 / (a 1 * a 3) - derivativeBracket D a 2 3 / (a 2 * a 3)) ≤
      o153732 D (S.w d) (selectedColumn a (algebraMap K F z) (2, s)) := by
    rw [e, map_div₀, map_mul, ht', ht', ← sq]
    simpa using hControl4
  have hep : f670928 D (S.w d) (selectedColumn a (algebraMap K F z) (2, s)) =
      max (S.w d (derivativeBracket D a 1 3 / (a 1 * a 3))) (S.w d (derivativeBracket D a 2 3 / (a 2 * a 3))) := by
    rw [(coeff_val_le_root D (S.w d) a z hu (2, s)).2, hE d]
  constructor
  · rw [← hep]
    exact le_trans (mul_le_mul_left hAC _) hnn
  · set M := max (S.w d (derivativeBracket D a 1 3 / (a 1 * a 3))) (S.w d (derivativeBracket D a 2 3 / (a 2 * a 3))) with hMDef
    have hNonneg : derivativeBracket D a 1 3 / (a 1 * a 3) ≠ 0 := by
      intro h0; apply hY; rw [← hF.1, h0, map_zero]
    have hMBound : M ≠ 0 := by
      intro h0
      have : S.w d (derivativeBracket D a 1 3 / (a 1 * a 3)) ≤ 0 := h0 ▸ le_max_left _ _
      exact hNonneg ((S.w d).zero_iff.mp (le_antisymm this zero_le))
    have hBaseEq : size2 M = size2 (f670928 D S.projectedUnitValuation a) := by
      rcases max_choice (S.w d (derivativeBracket D a 1 3 / (a 1 * a 3))) (S.w d (derivativeBracket D a 2 3 / (a 2 * a 3)))
        with h | h
      · rw [hMDef, h, S.size, hF.1]
      · rw [hMDef, h, S.size, hF.2.1]
    by_cases hPow20 : (2 : F) = 0
    · rw [hPow20, map_zero, zero_mul]
      exact zero_lt_iff.mpr (pow_ne_zero 2 hY)
    have hWeightAux4 : S.w d (2 : F) ≠ 0 := by simpa using hPow20
    have hLogTwo3 : size2 (S.w d 2) < 0 := by
      rw [S.size, ← dim_one7]
      have h0 : S.projectedUnitValuation (2 : F) < 1 := by simpa using S.small
      have := le_of_dim_eq_of_ord_le (γ := S.projectedUnitValuation (2 : F)) (γ' := S.projectedUnitValuation 1) (by simpa using hPow20)
        (by simp) (by rw [S.real2, S.real2]) (by simpa using h0)
      simpa using this
    apply lt_of_dim_lt_right (pow_ne_zero 2 hY)
    rw [sq, sq, dim_mul6 hWeightAux4 (mul_ne_zero hMBound hMBound),
      dim_mul6 hMBound hMBound, dim_mul6 hY hY, hBaseEq]
    linarith

theorem ext_val_lt_of_ne {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) :
    ∃ g : F, f670928 D S.projectedUnitValuation a ^ 2 = S.projectedUnitValuation g := by
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => S.projectedUnitValuation (derivativeBracket D a q.1 q.2))
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => S.projectedUnitValuation (a i))
  have hk' : n746359 S.projectedUnitValuation a = S.projectedUnitValuation (a k) := hk
  refine ⟨(derivativeBracket D a q.1 q.2 / a k ^ 2) ^ 2, ?_⟩
  have he : f670928 D S.projectedUnitValuation a = S.projectedUnitValuation (derivativeBracket D a q.1 q.2) / n746359 S.projectedUnitValuation a ^ 2 := by
    unfold f670928; rw [hq]
  rw [he, hk', map_pow, map_div₀, map_pow]

theorem ext_val_le_of_ne {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (hN : S.projectedUnitValuation ((m768693 D S.δ0 a 0 / a 0 ^ 3) ^ 2 + (derivativeBracket D a 1 3 / (a 1 * a 3)) * (derivativeBracket D a 2 3 / (a 2 * a 3))) < f670928 D S.projectedUnitValuation a ^ 2) :
    ∀ d, S.w d ((m768693 D S.δ0 a 0 / a 0 ^ 3) ^ 2 + (derivativeBracket D a 1 3 / (a 1 * a 3)) * (derivativeBracket D a 2 3 / (a 2 * a 3))) <
      f670928 D S.projectedUnitValuation a ^ 2 := by
  intro d
  obtain ⟨g, hg⟩ := ext_val_lt_of_ne S a
  have hpos : 0 < f670928 D S.projectedUnitValuation a ^ 2 := lt_of_le_of_lt zero_le hN
  have hg0 : S.projectedUnitValuation g ≠ 0 := by rw [← hg]; exact ne_of_gt hpos
  by_cases hx : (m768693 D S.δ0 a 0 / a 0 ^ 3) ^ 2 +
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
  have hStepLe9 : ∀ x y z : F, w (x - y - z) ≤ max (max (w x) (w y)) (w z) := fun x y z =>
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
    have hControl : w (N * (N + A)) ≤ e ^ 2 := by
      rw [w.map_mul, hN, ← ha, ← w.map_mul]; exact hAN
    have h2' : ∀ X : F, w X = v → w (2 * N * X) < e ^ 2 := by
      intro X hX
      rw [w.map_mul, w.map_mul, hN, hX, mul_assoc, ← sq]; exact h2
    constructor
    · have h : N * (N - A) = N * (N + A) - 2 * N * A := by ring
      rw [h]
      exact le_trans (w.map_sub _ _) (max_le hControl (h2' A ha).le)
    · have h : N * (N - C) = N * (N + A) - N * (A - C) - 2 * N * C := by ring
      have hm : w (N * (A - C)) ≤ e ^ 2 := by
        rw [w.map_mul, hN, mul_comm]; exact hAC
      rw [h]
      exact le_trans (hStepLe9 _ _ _) (max_le (max_le hControl hm) (h2' C hc).le)

end Auxiliary26

theorem step_final_estimate (hHeightEstimates : DyadicOcticApproximationBounds) (hCBound : Choice) (hCAux7 : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X) (ho : IsSelectionBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.projectedUnitValuation a ^ 4)
    (hO : ∀ i j, S.projectedUnitValuation (a i - a j) < n746359 S.projectedUnitValuation a) (hC : ∀ d q, ¬ e721402 (S.w d) (selectedColumn a (algebraMap K F z) q) < 1)
    (hN : S.projectedUnitValuation ((m768693 D S.δ0 a 0 / a 0 ^ 3) ^ 2 + (derivativeBracket D a 1 3 / (a 1 * a 3)) * (derivativeBracket D a 2 3 / (a 2 * a 3))) < f670928 D S.projectedUnitValuation a ^ 2)
    (hM2 : ∀ s k, S.projectedUnitValuation (m768693 D S.δ0 (selectedColumn a (algebraMap K F z) (2, s)) k - (m768693 D S.δ0 a 0 + a 0 ^ 3 * (derivativeBracket D a 1 3 / (a 1 * a 3)))) <
      f670928 D S.projectedUnitValuation a * n746359 S.projectedUnitValuation a ^ 3)
    (hF : S.projectedUnitValuation (derivativeBracket D a 1 3 / (a 1 * a 3)) = f670928 D S.projectedUnitValuation a ∧ S.projectedUnitValuation (derivativeBracket D a 2 3 / (a 2 * a 3)) = f670928 D S.projectedUnitValuation a ∧ S.projectedUnitValuation ((derivativeBracket D a 1 3 / (a 1 * a 3)) - (derivativeBracket D a 2 3 / (a 2 * a 3))) = f670928 D S.projectedUnitValuation a)
    (hE : ∀ d, f670928 D (S.w d) a = max (S.w d (derivativeBracket D a 1 3 / (a 1 * a 3))) (S.w d (derivativeBracket D a 2 3 / (a 2 * a 3)))) :
    ∀ d s, IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (2, s)) → S.w d ((m768693 D S.δ0 a 0 / a 0 ^ 3) * ((m768693 D S.δ0 a 0 / a 0 ^ 3) - (derivativeBracket D a 1 3 / (a 1 * a 3)))) ≤ f670928 D S.projectedUnitValuation a ^ 2 ∧ S.w d ((m768693 D S.δ0 a 0 / a 0 ^ 3) * ((m768693 D S.δ0 a 0 / a 0 ^ 3) - (derivativeBracket D a 2 3 / (a 2 * a 3)))) ≤ f670928 D S.projectedUnitValuation a ^ 2 := by
  intro d s hR
  obtain ⟨h1, h2⟩ := Auxiliary26.step_root_unique hHeightEstimates hCBound hCAux7 D S a z X hz hs ht ho hA hB
    hO hC hF hE d s hR
  exact Auxiliary26.val_bound_by_A (S.w d) _ _ _ _
    (Auxiliary26.step_prod_bound hHeightEstimates hCBound hCAux7 D S a z X hz hs ht ho hA hB hO hC hF hE hM2
      (Auxiliary26.step_deriv_bound hHeightEstimates hCBound hCAux7 D S a z X hz hs ht ho hA hB hO hC hF hE)
      (Auxiliary26.step_sum_bound hHeightEstimates hCBound hCAux7 D S a z X hz hs ht ho hA hB hO hC hF hE)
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
  have hStepAux5 : S.projectedUnitValuation g ≠ 0 := S.projectedUnitValuation.ne_zero_iff.mpr hg
  have hl : size2 (S.projectedUnitValuation g) < size2 (S.projectedUnitValuation h) := by
    by_contra H
    rcases (not_lt.mp H).lt_or_eq with H | H
    · exact absurd hlt (not_lt.mpr (le_of_dim_lt h0 hStepAux5 H).le)
    · exact absurd hlt (by rw [eq_of_dim_eq_of_valuation_order_eq8 h0 hStepAux5 H (by rw [S.real2, S.real2])]; exact lt_irrefl _)
  exact le_of_dim_lt ((S.w d).ne_zero_iff.mpr hg) hd
    (by rw [S.size, S.size]; exact hl)

theorem charP_root_val_le {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem p K F D) {g : F} (hg : g ≠ 0)
    (hle : ∀ d, S.w d g ≤ S.projectedUnitValuation g) (d : S.Dir) : S.w d g = S.projectedUnitValuation g :=
  charP_root_val_eq S (S.projectedUnitValuation g) (S.projectedUnitValuation.ne_zero_iff.mpr hg) (S.real2 g) (fun d => S.w d g)
    (fun d => (S.w d).ne_zero_iff.mpr hg) hle (fun d => S.size d g) g hg rfl
    (fun _ => le_rfl) d

theorem val_two_inv_eq {F : Type} [Field F] (v : Valuation F Γ) (h2 : v 2 < 1)
    {x : F} {b : Γ} (hb : 0 < b) (hx : v x ≤ b) : v (2 * x) < b := by
  rw [map_mul]
  calc v 2 * v x ≤ v 2 * b := mul_le_mul_of_nonneg_left hx zero_le'
    _ < 1 * b := mul_lt_mul_of_pos_right h2 hb
    _ = b := one_mul b

theorem val_two_inv_le {F : Type} [Field F] (v : Valuation F Γ) (h2 : v 2 < 1)
    {N X Y : F} {e : Γ} (he : 0 < e) (hX : v X = e) (hY : v Y = e) (hXY : v (X - Y) = e)
    (hN : v (N ^ 2 + X * Y) < e ^ 2) (hNe : v N = e) : v (Y + N) = e := by
  have hle : v (Y + N) ≤ e := (Valuation.map_add _ _ _).trans (by rw [hY, hNe, max_self])
  refine le_antisymm hle (not_lt.mp fun hlt => ?_)
  have hNY : v (N - Y) ≤ e := (Valuation.map_sub _ _ _).trans (by rw [hY, hNe, max_self])
  have hProdBound : v ((Y + N) * (N - Y)) < e ^ 2 := by
    rw [map_mul, sq]
    exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hlt hNY zero_le' he
  have auxiliaryBlockCompatibility : Y * (Y + X) = (N ^ 2 + X * Y) - (Y + N) * (N - Y) := by ring
  have hOff2 : v (Y * (Y + X)) < e ^ 2 := by
    rw [auxiliaryBlockCompatibility]; exact Valuation.map_sub_lt _ hN hProdBound
  have hYX : v (Y + X) < e := by
    by_contra H
    rw [map_mul, hY, sq] at hOff2
    exact absurd hOff2 (not_lt.mpr (mul_le_mul_of_nonneg_left (not_lt.mp H) zero_le'))
  have hIdentity11 : X - Y = (Y + X) - 2 * Y := by ring
  have : v (X - Y) < e := by
    rw [hIdentity11]; exact Valuation.map_sub_lt _ hYX (val_two_inv_eq v h2 he hY.le)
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
  have hESq : 0 < e ^ 2 := pow_pos he0 2
  have hValACEq : v (A * C) = e ^ 2 := by rw [map_mul, hA, hC, sq]
  have hN2 : v (N ^ 2) = e ^ 2 := by
    have auxiliaryBlockCompatibility : N ^ 2 = (N ^ 2 + A * C) - A * C := by ring
    rw [auxiliaryBlockCompatibility, Valuation.map_sub_eq_of_lt_right _ (by rw [hValACEq]; exact hN), hValACEq]
  have hNe : v N = e := eq_of_sq_eq2 (by rw [← map_pow, hN2])
  have hScaled : v (C + N) = e := val_two_inv_le v h2 he0 hA hC hAC hN hNe
  have hAN : v (A + N) = e := by
    refine val_two_inv_le v h2 he0 hC hA ?_ (by rw [mul_comm]; exact hN) hNe
    rw [Valuation.map_sub_swap]; exact hAC
  have hs1 : v (N * (N - A)) = e ^ 2 := by
    have auxiliaryBlockCompatibility : N * (N - A) = (N ^ 2 + A * C) - A * (C + N) := by ring
    have hWitness : v (A * (C + N)) = e ^ 2 := by rw [map_mul, hA, hScaled, sq]
    rw [auxiliaryBlockCompatibility, Valuation.map_sub_eq_of_lt_right _ (by rw [hWitness]; exact hN), hWitness]
  have hSqrtLe4 : v (N * (N - C)) = e ^ 2 := by
    have auxiliaryBlockCompatibility : N * (N - C) = (N ^ 2 + A * C) - C * (A + N) := by ring
    have hWitness : v (C * (A + N)) = e ^ 2 := by rw [map_mul, hC, hAN, sq]
    rw [auxiliaryBlockCompatibility, Valuation.map_sub_eq_of_lt_right _ (by rw [hWitness]; exact hN), hWitness]
  have ht : v (N * (N - A) + N * (N - C)) = e ^ 2 := by
    have auxiliaryBlockCompatibility : N * (N - A) + N * (N - C) = N * ((A - C) + 2 * (N - A)) := by ring
    have hControl : v (N - A) ≤ e := (Valuation.map_sub _ _ _).trans (by rw [hA, hNe, max_self])
    rw [auxiliaryBlockCompatibility, map_mul, Valuation.map_add_eq_of_lt_left _
      (by rw [hAC]; exact val_two_inv_eq v h2 he0 hControl), hNe, hAC, sq]
  have hOff2 : v (N ^ 2 - A * C) < e ^ 2 := by
    have auxiliaryBlockCompatibility : N ^ 2 - A * C = (N ^ 2 + A * C) - 2 * (A * C) := by ring
    rw [auxiliaryBlockCompatibility]
    exact Valuation.map_sub_lt _ hN (val_two_inv_eq v h2 hESq hValACEq.le)
  refine ⟨hNe, hs1, hSqrtLe4, ht, ?_⟩
  rw [map_mul, hN2, show e ^ 4 = e ^ 2 * e ^ 2 by rw [← pow_add]]
  exact mul_lt_mul_of_pos_left hOff2 hESq

theorem charP_frobenius_val {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem p K F D) (h2 : S.projectedUnitValuation 2 < 1) {N A C : F} {e : Γ}
    (hA : S.projectedUnitValuation A = e) (hC : S.projectedUnitValuation C = e) (hAC : S.projectedUnitValuation (A - C) = e)
    (hN : S.projectedUnitValuation (N ^ 2 + A * C) < e ^ 2)
    (hS : ∀ d, S.w d (N * (N - A)) ≤ e ^ 2 ∧ S.w d (N * (N - C)) ≤ e ^ 2) (d : S.Dir) :
    S.w d A = e ∧ S.w d C = e ∧ S.w d (A - C) = e := by
  obtain ⟨hNe, h1, h2', ht, hOff2⟩ := val_two_inv_lt S.projectedUnitValuation h2 hA hC hAC hN
  have he : e ≠ 0 := by
    rintro rfl
    simp at hN
  have he0 : 0 < e := lt_of_le_of_ne zero_le' (Ne.symm he)
  have hNBound : N ≠ 0 := S.projectedUnitValuation.ne_zero_iff.mp (by rw [hNe]; exact he)
  have hNonzero : ∀ {g : F}, S.projectedUnitValuation g = e ^ 2 → g ≠ 0 := fun hg =>
    S.projectedUnitValuation.ne_zero_iff.mp (by rw [hg]; exact pow_ne_zero 2 he)
  have hs1 : ∀ d, S.w d (N * (N - A)) = e ^ 2 := fun d => by
    rw [← h1]; exact charP_root_val_le S (hNonzero h1) (fun d => by rw [h1]; exact (hS d).1) d
  have hSqrtLe4 : ∀ d, S.w d (N * (N - C)) = e ^ 2 := fun d => by
    rw [← h2']; exact charP_root_val_le S (hNonzero h2') (fun d => by rw [h2']; exact (hS d).2) d
  have hst : ∀ d, S.w d (N * (N - A) + N * (N - C)) = e ^ 2 := fun d => by
    rw [← ht]
    refine charP_root_val_le S (hNonzero ht) (fun d => ?_) d
    rw [ht]
    exact (Valuation.map_add _ _ _).trans (by rw [hs1, hSqrtLe4, max_self])
  have hpr : ∀ d, S.w d (N * (N - A) * (N * (N - C))) = e ^ 4 := fun d => by
    rw [map_mul, hs1, hSqrtLe4, ← pow_add]
  have hNBound2 : ∀ d, S.w d N = e := fun d => by
    have hlt : S.w d (N ^ 2 * (N ^ 2 - A * C)) < S.w d (N * (N - A) * (N * (N - C))) :=
      charP_root_val_lt S (hNonzero h1 |> fun h => mul_ne_zero h (hNonzero h2'))
        (by rw [map_mul S.projectedUnitValuation (N * (N - A)), h1, h2', ← pow_add]; exact hOff2) d
    have auxiliaryBlockCompatibility : (N * (N - A) + N * (N - C)) * N ^ 2 =
        N * (N - A) * (N * (N - C)) + N ^ 2 * (N ^ 2 - A * C) := by ring
    have hWitness := congrArg (S.w d) auxiliaryBlockCompatibility
    rw [Valuation.map_add_eq_of_lt_left _ hlt, hpr, map_mul, hst,
      show e ^ 4 = e ^ 2 * e ^ 2 by rw [← pow_add]] at hWitness
    exact eq_of_sq_eq2 (by rw [← map_pow]; exact mul_left_cancel₀ (pow_ne_zero 2 he) hWitness)
  have hq : ∀ d {s : F}, S.w d s ≤ e ^ 2 → S.w d (s * N⁻¹) ≤ e := fun d s hs => by
    rw [map_mul, map_inv₀, hNBound2]
    calc S.w d s * e⁻¹ ≤ e ^ 2 * e⁻¹ := mul_le_mul_of_nonneg_right hs zero_le'
      _ = e := by rw [sq, mul_assoc, mul_inv_cancel₀ he, mul_one]
  have hUpper3 : ∀ d, S.w d A ≤ S.projectedUnitValuation A := fun d => by
    have auxiliaryBlockCompatibility : A = N - N * (N - A) * N⁻¹ := by field_simp; ring
    rw [hA, auxiliaryBlockCompatibility]
    exact (Valuation.map_sub _ _ _).trans (max_le (hNBound2 d).le (hq d (hs1 d).le))
  have hUpperBound3 : ∀ d, S.w d C ≤ S.projectedUnitValuation C := fun d => by
    have auxiliaryBlockCompatibility : C = N - N * (N - C) * N⁻¹ := by field_simp; ring
    rw [hC, auxiliaryBlockCompatibility]
    exact (Valuation.map_sub _ _ _).trans (max_le (hNBound2 d).le (hq d (hSqrtLe4 d).le))
  have hDBound2 : ∀ d, S.w d (A - C) ≤ S.projectedUnitValuation (A - C) := fun d => by
    have auxiliaryBlockCompatibility : A - C = (N * (N - C) - N * (N - A)) * N⁻¹ := by field_simp; ring
    rw [hAC, auxiliaryBlockCompatibility]
    exact hq d ((Valuation.map_sub _ _ _).trans (by rw [hs1, hSqrtLe4, max_self]))
  have n0 : ∀ {g : F}, S.projectedUnitValuation g = e → g ≠ 0 := fun hg =>
    S.projectedUnitValuation.ne_zero_iff.mp (by rw [hg]; exact he)
  exact ⟨(charP_root_val_le S (n0 hA) hUpper3 d).trans hA,
    (charP_root_val_le S (n0 hC) hUpperBound3 d).trans hC,
    (charP_root_val_le S (n0 hAC) hDBound2 d).trans hAC⟩

theorem step_frob_bound (hHeightEstimates : DyadicOcticApproximationBounds) (hCBound : Choice) (hCAux7 : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X) (ho : IsSelectionBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.projectedUnitValuation a ^ 4)
    (hO : ∀ i j, S.projectedUnitValuation (a i - a j) < n746359 S.projectedUnitValuation a) (hC : ∀ d q, ¬ e721402 (S.w d) (selectedColumn a (algebraMap K F z) q) < 1)
    (hN : S.projectedUnitValuation ((m768693 D S.δ0 a 0 / a 0 ^ 3) ^ 2 + (derivativeBracket D a 1 3 / (a 1 * a 3)) * (derivativeBracket D a 2 3 / (a 2 * a 3))) < f670928 D S.projectedUnitValuation a ^ 2)
    (hF : S.projectedUnitValuation (derivativeBracket D a 1 3 / (a 1 * a 3)) = f670928 D S.projectedUnitValuation a ∧ S.projectedUnitValuation (derivativeBracket D a 2 3 / (a 2 * a 3)) = f670928 D S.projectedUnitValuation a ∧ S.projectedUnitValuation ((derivativeBracket D a 1 3 / (a 1 * a 3)) - (derivativeBracket D a 2 3 / (a 2 * a 3))) = f670928 D S.projectedUnitValuation a)
    (hS : ∀ d, S.w d ((m768693 D S.δ0 a 0 / a 0 ^ 3) * ((m768693 D S.δ0 a 0 / a 0 ^ 3) - (derivativeBracket D a 1 3 / (a 1 * a 3)))) ≤ f670928 D S.projectedUnitValuation a ^ 2 ∧ S.w d ((m768693 D S.δ0 a 0 / a 0 ^ 3) * ((m768693 D S.δ0 a 0 / a 0 ^ 3) - (derivativeBracket D a 2 3 / (a 2 * a 3)))) ≤ f670928 D S.projectedUnitValuation a ^ 2) :
    ∀ d (f : Fin 3), S.w d (![derivativeBracket D a 2 3 / (a 2 * a 3), derivativeBracket D a 1 3 / (a 1 * a 3), derivativeBracket D a 1 2 / (a 1 * a 2)] f) = f670928 D S.projectedUnitValuation a := by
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

theorem step_char_bound (hHeightEstimates : DyadicOcticApproximationBounds) (hCBound : Choice) (hCAux7 : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X) (ho : IsSelectionBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.projectedUnitValuation a ^ 4)
    (hO : ∀ i j, S.projectedUnitValuation (a i - a j) < n746359 S.projectedUnitValuation a) (hC : ∀ d q, ¬ e721402 (S.w d) (selectedColumn a (algebraMap K F z) q) < 1) :
    ∀ d, (∀ q, ¬ IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) q)) ∧ X ^ 2 ≤ f670928 D (S.w d) a ^ 4 := by
  have hN := Proof2.step_root_bound hHeightEstimates hCBound hCAux7 D S a z X hz hs ht ho hA hB hO hC
  have hM := Proof2.step_val_estimate hHeightEstimates hCBound hCAux7 D S a z X hz hs ht ho hA hB hO hC
  have hM2 := Proof2.step_newton_bound hHeightEstimates hCBound hCAux7 D S a z X hz hs ht ho hA hB hO hC hM
  have hF := Proof2.step_singular_bound hHeightEstimates hCBound hCAux7 D S a z X hz hs ht ho hA hB hO hC hN hM hM2
  have hE := Proof2.step_coeff_estimate hHeightEstimates hCBound hCAux7 D S a z X hz hs ht ho hA hB hO hC hF
  have hS : ∀ d, S.w d ((m768693 D S.δ0 a 0 / a 0 ^ 3) * ((m768693 D S.δ0 a 0 / a 0 ^ 3) - (derivativeBracket D a 1 3 / (a 1 * a 3)))) ≤ f670928 D S.projectedUnitValuation a ^ 2 ∧
      S.w d ((m768693 D S.δ0 a 0 / a 0 ^ 3) * ((m768693 D S.δ0 a 0 / a 0 ^ 3) - (derivativeBracket D a 2 3 / (a 2 * a 3)))) ≤ f670928 D S.projectedUnitValuation a ^ 2 := by
    intro d
    by_cases h : ∃ q, IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) q)
    · obtain ⟨⟨i, s⟩, hq⟩ := h
      by_cases hi : i = 2
      · subst hi
        exact Proof2.step_final_estimate hHeightEstimates hCBound hCAux7 D S a z X hz hs ht ho hA hB hO hC hN hM2 hF hE d s hq
      · exact Proof2.step_unique_root hHeightEstimates hCBound hCAux7 D S a z X hz hs ht ho hA hB hO hC hN hM hF hE d (i, s) hi hq
    · exact Proof2.step_error_bound hHeightEstimates hCBound hCAux7 D S a z X hz hs ht ho hA hB hO hC d (fun q hq => h ⟨q, hq⟩)
  have hL := Proof2.step_frob_bound hHeightEstimates hCBound hCAux7 D S a z X hz hs ht ho hA hB hO hC hN hF hS
  have hR := choice_root_val_bound hCBound D S a z X hz hs ht hB hO hC hL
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
  have hCNonneg : S.projectedUnitValuation (algebraMap K F c) ≠ 0 := by simpa using hC
  have hVariance : ∀ d, S.w d (algebraMap K F c) = S.projectedUnitValuation (algebraMap K F c) := fun d =>
    eq_of_dim_eq_of_valuation_order_eq8 (by simpa using hC) hCNonneg (S.size d _) (by rw [S.const d c, S.real2])
  have hpos : 0 < S.projectedUnitValuation (algebraMap K F c) := zero_lt_iff.mpr hCNonneg
  obtain ⟨c', hc'⟩ := S.regular (g / algebraMap K F c) fun d => by
    rw [map_div₀, hVariance, ← hc, div_le_one₀ (by rw [hc]; exact hpos)]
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
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (hN : n746359 S.projectedUnitValuation a ≠ 0)
    (hP : S.projectedUnitValuation (a 0 ^ 4 - a 1 ^ 4) = n746359 S.projectedUnitValuation a ^ 4)
    (hR : S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) = n746359 S.projectedUnitValuation a ^ 4)
    (hQ : S.projectedUnitValuation (a 1 ^ 4 - a 2 ^ 4) = n746359 S.projectedUnitValuation a ^ 4)
    (hd : ∀ d, S.w d ((a 0 ^ 4 - a 1 ^ 4) / (a 0 ^ 4 - a 2 ^ 4)) ≤ 1) :
    ∃ c : K, S.projectedUnitValuation (algebraMap K F c) = 1 ∧ S.projectedUnitValuation (algebraMap K F c - 1) = 1 ∧
      S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) = n746359 S.projectedUnitValuation a ^ 4 ∧
      S.projectedUnitValuation ((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) <
        n746359 S.projectedUnitValuation a ^ 4 := by
  have hNFourth : n746359 S.projectedUnitValuation a ^ 4 ≠ 0 := pow_ne_zero _ hN
  have hRBound : a 0 ^ 4 - a 2 ^ 4 ≠ 0 := by
    intro h; rw [h, map_zero] at hR; exact hNFourth hR.symm
  have hP0 : a 0 ^ 4 - a 1 ^ 4 ≠ 0 := by
    intro h; rw [h, map_zero] at hP; exact hNFourth hP.symm
  set g := (a 0 ^ 4 - a 1 ^ 4) / (a 0 ^ 4 - a 2 ^ 4) with hgDef
  have hg1 : S.projectedUnitValuation g = 1 := by rw [hgDef, map_div₀, hP, hR, div_self hNFourth]
  obtain ⟨κ, hκ, hMapEq4⟩ := charP_poly_sep S g (div_ne_zero hP0 hRBound)
    (fun d => by rw [hg1]; exact hd d)
  rw [hg1] at hκ hMapEq4
  have hgAux16 : S.projectedUnitValuation (g - 1) = 1 := by
    have e : g - 1 = -(a 1 ^ 4 - a 2 ^ 4) / (a 0 ^ 4 - a 2 ^ 4) := by
      rw [hgDef]; field_simp; ring
    rw [e, map_div₀, Valuation.map_neg, hQ, hR, div_self hNFourth]
  refine ⟨κ, hκ, ?_, hR, ?_⟩
  · have e : algebraMap K F κ - 1 = -(g - algebraMap K F κ) + (g - 1) := by ring
    rw [e, Valuation.map_add_eq_of_lt_right _ (by rw [Valuation.map_neg, hgAux16]; exact hMapEq4),
      hgAux16]
  · have e : (a 0 ^ 4 - a 1 ^ 4) - algebraMap K F κ * (a 0 ^ 4 - a 2 ^ 4) =
        (g - algebraMap K F κ) * (a 0 ^ 4 - a 2 ^ 4) := by
      rw [hgDef]; field_simp
    rw [e, map_mul, hR]
    exact mul_lt_of_lt_one_left (zero_lt_iff.mpr hNFourth) hMapEq4

theorem ext_poly_eval_val {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (hs : NondegenerateSolution D a)
    (h : ∀ i j, i ≠ j → S.projectedUnitValuation (a i) = n746359 S.projectedUnitValuation a → S.projectedUnitValuation (a j) = n746359 S.projectedUnitValuation a →
      S.projectedUnitValuation (derivativeBracket D a i j / (a i * a j)) = f670928 D S.projectedUnitValuation a ∧
      ∀ d, S.w d (derivativeBracket D a i j / (a i * a j)) ≤ f670928 D S.projectedUnitValuation a) :
    ∀ i j, i ≠ j → S.projectedUnitValuation (a i) = n746359 S.projectedUnitValuation a → S.projectedUnitValuation (a j) = n746359 S.projectedUnitValuation a → ∃ κ : K,
      S.projectedUnitValuation (algebraMap K F κ) = f670928 D S.projectedUnitValuation a ∧
      S.projectedUnitValuation (derivativeBracket D a i j / (a i * a j) - algebraMap K F κ) < f670928 D S.projectedUnitValuation a := by
  intro i j hij hi hj
  obtain ⟨h0, hd⟩ := h i j hij hi hj
  have hNonzero : derivativeBracket D a i j / (a i * a j) ≠ 0 :=
    div_ne_zero (hs.exists_nondegenerate_index i j hij) (mul_ne_zero (hs.ne i) (hs.ne j))
  obtain ⟨κ, hκ, hMapEq4⟩ := charP_poly_sep S _ hNonzero (fun d => by rw [h0]; exact hd d)
  exact ⟨κ, hκ.trans h0, h0 ▸ hMapEq4⟩

namespace Construction13

theorem val_c_lt_one {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (h : ¬ e721402 w c < 1) : max (w (c 0)) (w (c 1)) = n746359 w c := by
  have hle : max (w (c 0)) (w (c 1)) ≤ n746359 w c :=
    max_le (Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 0))
      (Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 1))
  by_cases h0 : n746359 w c = 0
  · exfalso
    apply h
    simp only [e721402, h0, div_zero]
    exact zero_lt_one
  · refine le_antisymm hle ?_
    have h1 := not_lt.mp h
    unfold e721402 at h1
    exact (one_le_div₀ (zero_lt_iff.mpr h0)).mp h1

theorem val_c_le_one {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    n746359 w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  simp only [n746359]
  rw [show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} from by decide]
  simp [Finset.sup_insert, max_assoc]

theorem val_zeta_pow_eq {F : Type} [Field F] (w : Valuation F Γ) (ζ : F)
    (h : ζ ^ 8 = -1) : w ζ = 1 := by
  have hMulLe33 : w ζ ^ 8 = 1 ^ 8 := by rw [← map_pow, h, Valuation.map_neg, map_one, one_pow]
  exact (pow_left_inj₀ zero_le zero_le (by norm_num)).mp hMulLe33

theorem step_zeta_bound (hHeightEstimates : DyadicOcticApproximationBounds) (hCBound : Choice) (hCAux7 : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X)
    (ho : IsSelectionBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.projectedUnitValuation a ^ 4)
    (hO : ¬ ∀ i j, S.projectedUnitValuation (a i - a j) < n746359 S.projectedUnitValuation a) :
    (∀ i j, i ≠ j → max (S.projectedUnitValuation (a i)) (S.projectedUnitValuation (a j)) = n746359 S.projectedUnitValuation a) ∧
    X = f670928 D S.projectedUnitValuation a ^ 2 ∧ normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a ≤ f670928 D S.projectedUnitValuation a ∧
    ∀ k, chartBound5 D S.projectedUnitValuation S.δ0 (kleinFourPermute k a) ≤ S.projectedUnitValuation 2 * f670928 D S.projectedUnitValuation a ^ 2 := by
  set ζ := algebraMap K F z with hζ
  have hu : S.projectedUnitValuation ζ = 1 :=
    val_zeta_pow_eq S.projectedUnitValuation ζ (by rw [hζ, ← map_pow, hz, map_neg, map_one])
  have hA' : ¬ ∃ q, e721402 S.projectedUnitValuation (selectedColumn a ζ q) < 1 := fun ⟨q, hq⟩ => hA q hq
  have hq : ∀ q, max (S.projectedUnitValuation (selectedColumn a ζ q 0)) (S.projectedUnitValuation (selectedColumn a ζ q 1)) = n746359 S.projectedUnitValuation (selectedColumn a ζ q) :=
    fun q => val_c_lt_one S.projectedUnitValuation _ (hA q)
  have key : ∀ q, n746359 S.projectedUnitValuation a ≤ max (S.projectedUnitValuation (selectedColumn a ζ q 0)) (S.projectedUnitValuation (selectedColumn a ζ q 1)) := by
    intro q
    rw [hq q, val_c_le_one S.projectedUnitValuation a, val_c_le_one S.projectedUnitValuation (selectedColumn a ζ q)]
    rcases q with ⟨i, s⟩
    simp only [max_le_iff]
    fin_cases i <;> cases s <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, hu, le_max_iff]
  have hle : ∀ i j, max (S.projectedUnitValuation (a i)) (S.projectedUnitValuation (a j)) ≤ n746359 S.projectedUnitValuation a := fun i j =>
    max_le (Finset.le_sup (f := fun i => S.projectedUnitValuation (a i)) (Finset.mem_univ i))
      (Finset.le_sup (f := fun i => S.projectedUnitValuation (a i)) (Finset.mem_univ j))
  have k1_2 : n746359 S.projectedUnitValuation a ≤ max (S.projectedUnitValuation (a 0)) (S.projectedUnitValuation (a 1)) := by
    simpa [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, hu] using key (0, false)
  have k2 : n746359 S.projectedUnitValuation a ≤ max (S.projectedUnitValuation (a 2)) (S.projectedUnitValuation (a 3)) := by
    simpa [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, hu] using key (0, true)
  have hLower8 : n746359 S.projectedUnitValuation a ≤ max (S.projectedUnitValuation (a 0)) (S.projectedUnitValuation (a 2)) := by
    simpa [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, hu] using key (1, false)
  have hFirstTerm : n746359 S.projectedUnitValuation a ≤ max (S.projectedUnitValuation (a 1)) (S.projectedUnitValuation (a 3)) := by
    simpa [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, hu] using key (1, true)
  have hMulLe18 : n746359 S.projectedUnitValuation a ≤ max (S.projectedUnitValuation (a 0)) (S.projectedUnitValuation (a 3)) := by
    simpa [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, hu] using key (2, false)
  have hLeMulL : n746359 S.projectedUnitValuation a ≤ max (S.projectedUnitValuation (a 2)) (S.projectedUnitValuation (a 1)) := by
    simpa [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, hu] using key (2, true)
  have hX : X = f670928 D S.projectedUnitValuation a ^ 2 :=
    (pow_left_inj₀ zero_le zero_le two_ne_zero).mp (by rw [hB, ← pow_mul])
  have hxi : selectedPrimaryBoundSquared D S.projectedUnitValuation S.δ0 a ζ = max (f670928 D S.projectedUnitValuation a) (normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a) ^ 4 := by
    unfold selectedPrimaryBoundSquared
    rw [dite_eq_right ho.1, dite_eq_right hA']
  have hmax : max (f670928 D S.projectedUnitValuation a) (normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a) = f670928 D S.projectedUnitValuation a :=
    (pow_left_inj₀ zero_le zero_le (by norm_num : (4 : ℕ) ≠ 0)).mp (by rw [← hxi, ho.2.1, hB])
  have hElim2 : selectedSecondaryBound D S.projectedUnitValuation S.δ0 a ζ = chartBoundSup D S.projectedUnitValuation S.δ0 a := by
    unfold selectedSecondaryBound
    rw [dite_eq_right ho.1, dite_eq_right hA']
  have hjm : normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a ≤ f670928 D S.projectedUnitValuation a := by
    rw [← hmax]
    exact le_max_right _ _
  have hij : ∀ i j, i ≠ j → n746359 S.projectedUnitValuation a ≤ max (S.projectedUnitValuation (a i)) (S.projectedUnitValuation (a j)) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first
      | exact absurd rfl hij
      | exact k1_2 | exact k2 | exact hLower8 | exact hFirstTerm | exact hMulLe18 | exact hLeMulL
      | exact k1_2.trans_eq (max_comm _ _) | exact k2.trans_eq (max_comm _ _)
      | exact hLower8.trans_eq (max_comm _ _) | exact hFirstTerm.trans_eq (max_comm _ _)
      | exact hMulLe18.trans_eq (max_comm _ _) | exact hLeMulL.trans_eq (max_comm _ _)
  refine ⟨fun i j h => le_antisymm (hle i j) (hij i j h), hX, hjm, fun k => ?_⟩
  calc chartBound5 D S.projectedUnitValuation S.δ0 (kleinFourPermute k a) ≤ chartBoundSup D S.projectedUnitValuation S.δ0 a :=
          Finset.le_sup (f := fun k => chartBound5 D S.projectedUnitValuation S.δ0 (kleinFourPermute k a)) (Finset.mem_univ k)
      _ = selectedSecondaryBound D S.projectedUnitValuation S.δ0 a ζ := hElim2.symm
      _ ≤ S.projectedUnitValuation 2 * X := ho.2.2
      _ = S.projectedUnitValuation 2 * f670928 D S.projectedUnitValuation a ^ 2 := by rw [hX]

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
    (hNonneg : w (n ^ 2 + b 2 * derivativeBracket D b 1 3 * (b 1 * derivativeBracket D b 2 3)) ≤ w 2 * (E ^ 2 * N ^ 6))
    (hA2 : w (m ^ 2 + b 3 * b 0 * derivativeBracket D b 3 1 * derivativeBracket D b 0 1) ≤ w 2 * (E ^ 2 * N ^ 6)) :
    w (n * (b 0 ^ 4 - b 2 ^ 4) - (b 0 ^ 4 - b 1 ^ 4) * (b 2 * derivativeBracket D b 1 3)) < E * N ^ 7 := by
  obtain ⟨P, hP⟩ : ∃ P, P = b 0 ^ 4 - b 1 ^ 4 := ⟨_, rfl⟩
  obtain ⟨R, hR'⟩ : ∃ R, R = b 0 ^ 4 - b 2 ^ 4 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4 := ⟨_, rfl⟩
  obtain ⟨q, hq'⟩ : ∃ q, q = derivativeBracket D b 1 3 := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = h + P * R := ⟨_, rfl⟩
  have auxiliaryBlockCompatibility := ext_zeta_val_eq D b n m h P R q g heq hD hP hR' hq' hg (by rw [hm, hq'])
  rw [← hP, ← hR', ← hq']
  rw [← he] at hR
  rw [← hq'] at hq hNonneg
  have hTwoLe2 : w 2 ≤ 1 := h2.le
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
  have hEpsilonFour : w e ≤ N ^ 4 := by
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
    have h6 : w 2 * N ^ 4 < N ^ 4 :=
      mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ hN)) h2
    exact absurd (lt_of_le_of_lt h5 h6) (not_lt.mpr hlt.le)
  have hESq : w e ^ 2 ≤ w 2 * N ^ 8 := by
    rw [hee]
    refine mul_le_mul' le_rfl (Valuation.map_add_le _ hPR ?_)
    rw [map_mul, h4]
    calc w e * N ^ 4 ≤ N ^ 4 * N ^ 4 := mul_le_mul' hEpsilonFour le_rfl
      _ = N ^ 8 := by rw [← pow_add]
  have hgExpand : g = (h + e ^ 2 / 2) - e * b 3 ^ 4 := by
    rw [hg, hI1]; ring
  have hgBound6 : w g ≤ N ^ 8 := by
    rw [hgExpand]
    refine Valuation.map_sub_le _ (le_trans hR ?_) ?_
    · calc w 2 * N ^ 8 ≤ 1 * N ^ 8 := mul_le_mul' hTwoLe2 le_rfl
        _ = N ^ 8 := one_mul _
    · rw [map_mul, h4]
      calc w e * N ^ 4 ≤ N ^ 4 * N ^ 4 := mul_le_mul' hEpsilonFour le_rfl
        _ = N ^ 8 := by rw [← pow_add]
  have hg2 : w g ^ 2 ≤ w 2 * N ^ 16 := by
    have hle : w g ≤ max (w (h + e ^ 2 / 2)) (w (e * b 3 ^ 4)) := by
      rw [hgExpand]; exact Valuation.map_sub _ _ _
    rcases le_total (w (h + e ^ 2 / 2)) (w (e * b 3 ^ 4)) with hab | hab
    · rw [max_eq_right hab, map_mul, h4] at hle
      calc w g ^ 2 ≤ (w e * N ^ 4) ^ 2 := pow_le_pow_left' hle 2
        _ = w e ^ 2 * N ^ 8 := by rw [mul_pow, ← pow_mul]
        _ ≤ (w 2 * N ^ 8) * N ^ 8 := mul_le_mul' hESq le_rfl
        _ = w 2 * N ^ 16 := by rw [mul_assoc, ← pow_add]
    · rw [max_eq_left hab] at hle
      calc w g ^ 2 ≤ (w 2 * N ^ 8) ^ 2 := pow_le_pow_left' (le_trans hle hR) 2
        _ = w 2 * (w 2 * N ^ 16) := by
          rw [mul_pow, sq, mul_assoc, ← pow_mul]
        _ ≤ 1 * (w 2 * N ^ 16) := mul_le_mul' hTwoLe2 le_rfl
        _ = w 2 * N ^ 16 := one_mul _
  have hhBound3 : w h ≤ N ^ 8 := by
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
  have hEstimate13 : w (h * q * b 2 ^ 7 * n) ≤ E ^ 2 * N ^ 20 := by
    simp only [map_mul, map_pow, hb]
    calc w h * w q * N ^ 7 * w n ≤ N ^ 8 * (E * N ^ 2) * N ^ 7 * (E * N ^ 3) := by
          gcongr
      _ = E ^ 2 * N ^ 20 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have zilber_pink_of_orthogonal_to_both : w (P * R * g * q ^ 2) ≤ E ^ 2 * N ^ 20 := by
    simp only [map_mul, map_pow]
    calc w P * w R * w g * w q ^ 2 ≤ N ^ 4 * N ^ 4 * N ^ 8 * (E * N ^ 2) ^ 2 := by
          gcongr
      _ = E ^ 2 * N ^ 20 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hPowP2 : w (P * b 2 ^ 4 - b 0 ^ 8) ≤ N ^ 8 := by
    refine Valuation.map_sub_le _ ?_ ?_
    · rw [map_mul, h4]
      calc w P * N ^ 4 ≤ N ^ 4 * N ^ 4 := mul_le_mul' hPb le_rfl
        _ = N ^ 8 := by rw [← pow_add]
    · rw [map_pow, hb]
  have all_statements_of_orthogonal_to_both : w (q ^ 2 * P * b 0 ^ 4 * (P * b 2 ^ 4 - b 0 ^ 8)) ≤ E ^ 2 * N ^ 20 := by
    rw [map_mul, map_mul, map_mul, map_pow, h4]
    calc w q ^ 2 * w P * N ^ 4 * w (P * b 2 ^ 4 - b 0 ^ 8) ≤
          (E * N ^ 2) ^ 2 * N ^ 4 * N ^ 4 * N ^ 8 := by
          gcongr
      _ = E ^ 2 * N ^ 20 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hTauInv := hB _ (Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _
    (Valuation.map_add_le _ (by rw [Valuation.map_neg]; exact t1) t2) hEstimate13) zilber_pink_of_orthogonal_to_both) all_statements_of_orthogonal_to_both)
  have powActRingHom : w (q ^ 2 * g ^ 2) ≤ w 2 * (E ^ 2 * N ^ 20) := by
    simp only [map_mul, map_pow]
    calc w q ^ 2 * w g ^ 2 ≤ (E * N ^ 2) ^ 2 * (w 2 * N ^ 16) :=
          mul_le_mul' (pow_le_pow_left' hq 2) hg2
      _ = w 2 * (E ^ 2 * N ^ 20) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hNTermBound : w (b 0 ^ 8 * b 2 ^ 6 * (n ^ 2 + b 2 * q * (b 1 * derivativeBracket D b 2 3))) ≤
      w 2 * (E ^ 2 * N ^ 20) := by
    rw [map_mul, map_mul, map_pow, map_pow, hb, hb]
    calc N ^ 8 * N ^ 6 * w (n ^ 2 + b 2 * q * (b 1 * derivativeBracket D b 2 3)) ≤
          N ^ 8 * N ^ 6 * (w 2 * (E ^ 2 * N ^ 6)) := mul_le_mul' le_rfl hNonneg
      _ = w 2 * (E ^ 2 * N ^ 20) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hMTermBound : w (b 0 ^ 14 * (m ^ 2 + b 3 * b 0 * derivativeBracket D b 3 1 * derivativeBracket D b 0 1)) ≤
      w 2 * (E ^ 2 * N ^ 20) := by
    rw [map_mul, map_pow, hb]
    calc N ^ 14 * w (m ^ 2 + b 3 * b 0 * derivativeBracket D b 3 1 * derivativeBracket D b 0 1) ≤
          N ^ 14 * (w 2 * (E ^ 2 * N ^ 6)) := mul_le_mul' le_rfl hA2
      _ = w 2 * (E ^ 2 * N ^ 20) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have imported_bound_spec : w (b 2 ^ 6 * (n * R + P * (b 2 * q)) ^ 2) ≤ w 2 * (E ^ 2 * N ^ 20) := by
    rw [auxiliaryBlockCompatibility]
    exact Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_sub_le _ hTauInv powActRingHom) hNTermBound) hMTermBound
  have hT : w (n * R + P * (b 2 * q)) ^ 2 ≤ w 2 * (E ^ 2 * N ^ 14) := by
    rw [map_mul, map_pow, map_pow, hb] at imported_bound_spec
    have h6 : N ^ 6 * w (n * R + P * (b 2 * q)) ^ 2 ≤ N ^ 6 * (w 2 * (E ^ 2 * N ^ 14)) := by
      calc _ ≤ w 2 * (E ^ 2 * N ^ 20) := imported_bound_spec
        _ = N ^ 6 * (w 2 * (E ^ 2 * N ^ 14)) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    exact le_of_mul_le_mul_left h6 (zero_lt_iff.mpr (pow_ne_zero _ hN))
  have hXZero : E * N ^ 7 ≠ 0 := mul_ne_zero hE (pow_ne_zero _ hN)
  have hT' : w (n * R + P * (b 2 * q)) < E * N ^ 7 := by
    refine lt_of_pow_lt_pow_left₀ 2 zero_le' (lt_of_le_of_lt hT ?_)
    have hNonzero : E ^ 2 * N ^ 14 ≠ 0 := by
      rw [show E ^ 2 * N ^ 14 = (E * N ^ 7) ^ 2 by rw [mul_pow, ← pow_mul]]
      exact pow_ne_zero _ hXZero
    calc w 2 * (E ^ 2 * N ^ 14) < E ^ 2 * N ^ 14 :=
          mul_lt_of_lt_one_left (zero_lt_iff.mpr hNonzero) h2
      _ = (E * N ^ 7) ^ 2 := by rw [mul_pow, ← pow_mul]
  have hFixTwoP : w (2 * (P * (b 2 * q))) < E * N ^ 7 := by
    simp only [map_mul]
    rw [hb]
    calc w 2 * (w P * (N * w q)) ≤ w 2 * (N ^ 4 * (N * (E * N ^ 2))) := by gcongr
      _ = w 2 * (E * N ^ 7) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ < E * N ^ 7 := mul_lt_of_lt_one_left (zero_lt_iff.mpr hXZero) h2
  have hsplit : n * R - P * (b 2 * q) = (n * R + P * (b 2 * q)) - 2 * (P * (b 2 * q)) := by ring
  rw [hsplit]
  exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hT' hFixTwoP)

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
    m768693 D δ (swapPairs3 b) 0 = m768693 D δ b 2 := by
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
    b 0 ^ 7 * m768693 D δ b 2 = 4 * (b 0 ^ 7 * δ (b 0) + b 3 ^ 7 * δ (b 3) - b 1 ^ 7 * δ (b 1) -
      b 2 ^ 7 * δ (b 2)) * derivativeBracket D b 1 3 - b 2 ^ 7 * m768693 D δ b 0 := by
  show b 0 ^ 7 * (4 * deletedRowDerivativeMinor D b (δ ∘ b) 2) = _ - b 2 ^ 7 * (4 * deletedRowDerivativeMinor D b (δ ∘ b) 0)
  rw [ext_poly_coeff_val, ext_poly_lead_val]
  simp only [derivativeBracket]
  linear_combination (-4 * δ (b 1) * D (b 3) + 4 * δ (b 3) * D (b 1)) * heq +
    (4 * δ (b 1) * b 3 - 4 * δ (b 3) * b 1) * hD

theorem ext_root_sub_val {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (k : Fin 4) :
    ∃ j, m768693 D δ (kleinFourPermute k a) 0 = m768693 D δ a j ∨ m768693 D δ (kleinFourPermute k a) 0 = -m768693 D δ a j := by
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
    (hN : N ≠ 0) (hNonneg6 : w (b 0) = N) (hnA : n746359 w b = N) (h : chartBound5 D w δ b ≤ w 2 * E ^ 2) :
    w (m768693 D δ b 0 ^ 2 + b 1 * b 2 * derivativeBracket D b 1 3 * derivativeBracket D b 2 3) ≤ w 2 * (E ^ 2 * N ^ 6) := by
  rw [chartBound5, if_pos (by rw [hnA, hNonneg6]), hnA, firstChartExpression, map_div₀, map_pow, hNonneg6] at h
  have hPowAux : N ^ 7 ≠ 0 := pow_ne_zero _ hN
  have hSeven : N ^ 7 = N * N ^ 6 := by rw [← pow_succ']
  have key : N * (w (m768693 D δ b 0 ^ 2 + b 1 * b 2 * derivativeBracket D b 1 3 * derivativeBracket D b 2 3) / N ^ 7) * N ^ 6 =
      w (m768693 D δ b 0 ^ 2 + b 1 * b 2 * derivativeBracket D b 1 3 * derivativeBracket D b 2 3) := by
    rw [mul_comm N, mul_assoc, ← hSeven, div_mul_cancel₀ _ hPowAux]
  rw [← key, ← mul_assoc]
  exact mul_le_mul' h le_rfl

theorem step_sq_bound (hHeightEstimates : DyadicOcticApproximationBounds) (hCBound : Choice) (hCAux7 : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X)
    (ho : IsSelectionBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.projectedUnitValuation a ^ 4)
    (hO : ¬ ∀ i j, S.projectedUnitValuation (a i - a j) < n746359 S.projectedUnitValuation a)
    (hNondeg : ∀ i j, i ≠ j → max (S.projectedUnitValuation (a i)) (S.projectedUnitValuation (a j)) = n746359 S.projectedUnitValuation a)
    (hX : X = f670928 D S.projectedUnitValuation a ^ 2) (hjm : normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a ≤ f670928 D S.projectedUnitValuation a)
    (hUnit : ∀ k, chartBound5 D S.projectedUnitValuation S.δ0 (kleinFourPermute k a) ≤ S.projectedUnitValuation 2 * f670928 D S.projectedUnitValuation a ^ 2)
    (imported_bound_spec : ∀ i, S.projectedUnitValuation (a i) = n746359 S.projectedUnitValuation a) :
    ∀ k, S.projectedUnitValuation (m768693 D S.δ0 (kleinFourPermute k a) 0 ^ 2 +
      (kleinFourPermute k a 2 * derivativeBracket D (kleinFourPermute k a) 1 3) * (kleinFourPermute k a 1 * derivativeBracket D (kleinFourPermute k a) 2 3)) <
        f670928 D S.projectedUnitValuation a ^ 2 * n746359 S.projectedUnitValuation a ^ 6 ∧
    S.projectedUnitValuation (m768693 D S.δ0 (kleinFourPermute k a) 0 * (kleinFourPermute k a 0 ^ 4 - kleinFourPermute k a 2 ^ 4) -
      (kleinFourPermute k a 0 ^ 4 - kleinFourPermute k a 1 ^ 4) * (kleinFourPermute k a 2 * derivativeBracket D (kleinFourPermute k a) 1 3)) <
        f670928 D S.projectedUnitValuation a * n746359 S.projectedUnitValuation a ^ 7 := by
  intro k
  have hCF : CharZero F := ⟨fun x y hxy => by
    have h' : algebraMap K F (x : K) = algebraMap K F (y : K) := by simpa using hxy
    exact Nat.cast_injective ((algebraMap K F).injective h')⟩
  have hNBound : n746359 S.projectedUnitValuation a ≠ 0 := by
    rw [← imported_bound_spec 0]; exact (Valuation.ne_zero_iff _).mpr (hs.ne 0)
  have hCeil : ∀ k i, ∃ j, kleinFourPermute k a i = a j := by
    intro k i
    fin_cases k <;> fin_cases i
    all_goals
      first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩
  have hkLe : ∀ k i, S.projectedUnitValuation (kleinFourPermute k a i) = n746359 S.projectedUnitValuation a := fun k i => by
    obtain ⟨j, hj⟩ := hCeil k i; rw [hj, imported_bound_spec]
  have hPermNorm : ∀ k, n746359 S.projectedUnitValuation (kleinFourPermute k a) = n746359 S.projectedUnitValuation a := by
    intro k
    show Finset.univ.sup (fun i => S.projectedUnitValuation (kleinFourPermute k a i)) = _
    rw [show (fun i => S.projectedUnitValuation (kleinFourPermute k a i)) = fun _ => n746359 S.projectedUnitValuation a from funext (hkLe k)]
    exact Finset.sup_const Finset.univ_nonempty _
  have hsup : (Finset.univ.sup fun q : Fin 4 × Fin 4 => S.projectedUnitValuation (derivativeBracket D a q.1 q.2)) =
      f670928 D S.projectedUnitValuation a * n746359 S.projectedUnitValuation a ^ 2 := by
    rw [f670928, div_mul_cancel₀ _ (pow_ne_zero _ hNBound)]
  have hLabelBound : ∀ i j, S.projectedUnitValuation (derivativeBracket D a i j) ≤ f670928 D S.projectedUnitValuation a * n746359 S.projectedUnitValuation a ^ 2 := fun i j => by
    rw [← hsup]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.projectedUnitValuation (derivativeBracket D a q.1 q.2))
      (Finset.mem_univ (i, j))
  have hENonneg : f670928 D S.projectedUnitValuation a ≠ 0 := by
    intro h0
    have h1 := hLabelBound 0 1
    rw [h0, zero_mul, le_zero_iff, Valuation.zero_iff] at h1
    exact hs.exists_nondegenerate_index 0 1 (by decide) h1
  have hmi : ∀ j, S.projectedUnitValuation (m768693 D S.δ0 a j) ≤ f670928 D S.projectedUnitValuation a * n746359 S.projectedUnitValuation a ^ 3 := fun j => by
    have h1 : normalizedCubicMinor D S.projectedUnitValuation S.δ0 a j ≤ f670928 D S.projectedUnitValuation a :=
      le_trans (Finset.le_sup (f := normalizedCubicMinor D S.projectedUnitValuation S.δ0 a) (Finset.mem_univ j)) hjm
    have h2 : S.projectedUnitValuation (m768693 D S.δ0 a j) = normalizedCubicMinor D S.projectedUnitValuation S.δ0 a j * n746359 S.projectedUnitValuation a ^ 3 := by
      rw [normalizedCubicMinor, div_mul_cancel₀ _ (pow_ne_zero _ hNBound)]
    rw [h2]; exact mul_le_mul' h1 le_rfl
  have hkEq5 : ∀ k, kleinFourPermute k a 0 ^ 8 + kleinFourPermute k a 3 ^ 8 = kleinFourPermute k a 1 ^ 8 + kleinFourPermute k a 2 ^ 8 := by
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
  have hMaxSwap : ∀ k, ∃ k', kleinFourPermute k' a = swapPairs3 (kleinFourPermute k a) := by
    intro k
    fin_cases k
    · exact ⟨2, by funext i; fin_cases i <;> rfl⟩
    · exact ⟨3, by funext i; fin_cases i <;> rfl⟩
    · exact ⟨0, by funext i; fin_cases i <;> rfl⟩
    · exact ⟨1, by funext i; fin_cases i <;> rfl⟩
  have h2 : S.projectedUnitValuation 2 < 1 := by simpa using S.small
  obtain ⟨k', hk'⟩ := hMaxSwap k
  have hNonneg := ext_root_sq_val D S.projectedUnitValuation S.δ0 (kleinFourPermute k a) _ _ hNBound (hkLe k 0) (hPermNorm k) (hUnit k)
  have hA2 := ext_root_sq_val D S.projectedUnitValuation S.δ0 (swapPairs3 (kleinFourPermute k a)) _ _ hNBound
    (by rw [← hk']; exact hkLe k' 0) (by rw [← hk']; exact hPermNorm k')
    (by rw [← hk']; exact hUnit k')
  rw [ext_root_mul_val] at hA2
  have hDvdProd2 : S.projectedUnitValuation (m768693 D S.δ0 (kleinFourPermute k a) 2 ^ 2 + kleinFourPermute k a 3 * kleinFourPermute k a 0 *
      derivativeBracket D (kleinFourPermute k a) 3 1 * derivativeBracket D (kleinFourPermute k a) 0 1) ≤
      S.projectedUnitValuation 2 * (f670928 D S.projectedUnitValuation a ^ 2 * n746359 S.projectedUnitValuation a ^ 6) := hA2
  have hCoeffAux16 : S.projectedUnitValuation (m768693 D S.δ0 (kleinFourPermute k a) 0 ^ 2 +
      kleinFourPermute k a 2 * derivativeBracket D (kleinFourPermute k a) 1 3 * (kleinFourPermute k a 1 * derivativeBracket D (kleinFourPermute k a) 2 3)) ≤
      S.projectedUnitValuation 2 * (f670928 D S.projectedUnitValuation a ^ 2 * n746359 S.projectedUnitValuation a ^ 6) := by
    rw [show m768693 D S.δ0 (kleinFourPermute k a) 0 ^ 2 +
      kleinFourPermute k a 2 * derivativeBracket D (kleinFourPermute k a) 1 3 * (kleinFourPermute k a 1 * derivativeBracket D (kleinFourPermute k a) 2 3) =
      m768693 D S.δ0 (kleinFourPermute k a) 0 ^ 2 + kleinFourPermute k a 1 * kleinFourPermute k a 2 * derivativeBracket D (kleinFourPermute k a) 1 3 *
        derivativeBracket D (kleinFourPermute k a) 2 3 by ring]
    exact hNonneg
  have hq : S.projectedUnitValuation (derivativeBracket D (kleinFourPermute k a) 1 3) ≤ f670928 D S.projectedUnitValuation a * n746359 S.projectedUnitValuation a ^ 2 := by
    obtain ⟨j, hj⟩ := hCeil k 1
    obtain ⟨j', hj'⟩ := hCeil k 3
    rw [show derivativeBracket D (kleinFourPermute k a) 1 3 = derivativeBracket D a j j' by simp only [derivativeBracket, hj, hj']]
    exact hLabelBound j j'
  have hn : S.projectedUnitValuation (m768693 D S.δ0 (kleinFourPermute k a) 0) ≤ f670928 D S.projectedUnitValuation a * n746359 S.projectedUnitValuation a ^ 3 := by
    obtain ⟨j, hj | hj⟩ := ext_root_sub_val D S.δ0 a k
    · rw [hj]; exact hmi j
    · rw [hj, Valuation.map_neg]; exact hmi j
  have hR := (hHeightEstimates K F S.projectedUnitValuation S.δ0 h2 S.alpha_grade_zero_projection).1 (kleinFourPermute k a) (hkEq5 k)
  rw [hPermNorm k] at hR
  have hD := charZero_sep_poly D (kleinFourPermute k a) (hkEq5 k)
  refine ⟨?_, ?_⟩
  · exact lt_of_le_of_lt hCoeffAux16 (mul_lt_of_lt_one_left (zero_lt_iff.mpr
      (mul_ne_zero (pow_ne_zero 2 hENonneg) (pow_ne_zero 6 hNBound))) h2)
  · exact charZero_disc_ne_zero D S.projectedUnitValuation (kleinFourPermute k a) _ _ _ _ _ (hkLe k) hq hn h2 hENonneg hNBound
      (hkEq5 k) hD (ext_root_add_val D S.δ0 (kleinFourPermute k a) (hkEq5 k) hD) hR hCoeffAux16 hDvdProd2

theorem char_two_sum_sq_eq {k : Type} [Field k] (h2 : (2 : k) = 0)
    (x1 scaled_C_zero_add_beta_le_C_zero_aux cubic_constant_bound_le_n hLeftBound3 hBound03 hBound13_2 hBlock23Prod u v : k) (hx1 : x1 ≠ 0) (hx2 : scaled_C_zero_add_beta_le_C_zero_aux ≠ 0)
    (heq : 1 + cubic_constant_bound_le_n ^ 8 - x1 ^ 8 - scaled_C_zero_add_beta_le_C_zero_aux ^ 8 = 0)
    (hAction4 : hBound03 - (x1 ^ 7 * hBound13_2 + scaled_C_zero_add_beta_le_C_zero_aux ^ 7 * hBlock23Prod) = 0)
    (hPush : hBlock23Prod - scaled_C_zero_add_beta_le_C_zero_aux * hBound03 + cubic_constant_bound_le_n * hLeftBound3 = 0)
    (hEBound : u ^ 2 + scaled_C_zero_add_beta_le_C_zero_aux * hBound13_2 * (x1 * hBlock23Prod) = 0)
    (hTwoLeE : u * (1 - scaled_C_zero_add_beta_le_C_zero_aux ^ 4) - (1 - x1 ^ 4) * (scaled_C_zero_add_beta_le_C_zero_aux * hBound13_2) = 0)
    (hOneLeE : v ^ 2 + cubic_constant_bound_le_n * hLeftBound3 * -hBlock23Prod = 0)
    (hEBound6 : v * (x1 ^ 4 - cubic_constant_bound_le_n ^ 4) - (x1 ^ 4 - 1) * (cubic_constant_bound_le_n * hLeftBound3) = 0) :
    u * (1 - x1 ^ 4) - (1 - scaled_C_zero_add_beta_le_C_zero_aux ^ 4) * (x1 * hBlock23Prod) = 0 := by
  by_cases hq : hBound13_2 = 0
  · subst hq
    have hu : u = 0 := by
      have h : u ^ 2 = 0 := by linear_combination hEBound
      exact (pow_eq_zero_iff two_ne_zero).mp h
    have hA : cubic_constant_bound_le_n * hLeftBound3 = (scaled_C_zero_add_beta_le_C_zero_aux ^ 8 - 1) * hBlock23Prod := by linear_combination hPush + scaled_C_zero_add_beta_le_C_zero_aux * hAction4
    have hB : v = hBlock23Prod * (1 - scaled_C_zero_add_beta_le_C_zero_aux ^ 4) := by
      have h : (v - hBlock23Prod * (1 - scaled_C_zero_add_beta_le_C_zero_aux ^ 4)) ^ 2 = 0 := by
        linear_combination hOneLeE + hBlock23Prod * hA + hBlock23Prod * (scaled_C_zero_add_beta_le_C_zero_aux ^ 4 - 1) * (hBlock23Prod * scaled_C_zero_add_beta_le_C_zero_aux ^ 4 + v) * h2
      linear_combination (pow_eq_zero_iff two_ne_zero).mp h
    have hC : x1 ^ 4 - cubic_constant_bound_le_n ^ 4 = 1 - scaled_C_zero_add_beta_le_C_zero_aux ^ 4 := by
      have h : (x1 ^ 4 - cubic_constant_bound_le_n ^ 4 - (1 - scaled_C_zero_add_beta_le_C_zero_aux ^ 4)) ^ 2 = 0 := by
        linear_combination -heq + (x1 ^ 4 * scaled_C_zero_add_beta_le_C_zero_aux ^ 4 - x1 ^ 4 * cubic_constant_bound_le_n ^ 4 - x1 ^ 4 - scaled_C_zero_add_beta_le_C_zero_aux ^ 4 * cubic_constant_bound_le_n ^ 4
          - scaled_C_zero_add_beta_le_C_zero_aux ^ 4 + cubic_constant_bound_le_n ^ 8 + cubic_constant_bound_le_n ^ 4 + 1) * h2
      linear_combination (pow_eq_zero_iff two_ne_zero).mp h
    have hD : x1 ^ 4 * (hBlock23Prod * (1 - scaled_C_zero_add_beta_le_C_zero_aux ^ 4) ^ 2) = 0 := by
      linear_combination -(hEBound6 - v * hC - (1 - scaled_C_zero_add_beta_le_C_zero_aux ^ 4) * hB + (x1 ^ 4 - 1) * hA)
        - hBlock23Prod * (x1 ^ 4 - scaled_C_zero_add_beta_le_C_zero_aux ^ 4) * (scaled_C_zero_add_beta_le_C_zero_aux ^ 4 - 1) * h2
    have hE : hBlock23Prod * (1 - scaled_C_zero_add_beta_le_C_zero_aux ^ 4) = 0 := by
      have h3 : hBlock23Prod * (1 - scaled_C_zero_add_beta_le_C_zero_aux ^ 4) ^ 2 = 0 := (mul_eq_zero.mp hD).resolve_left (pow_ne_zero _ hx1)
      have h4 : (hBlock23Prod * (1 - scaled_C_zero_add_beta_le_C_zero_aux ^ 4)) ^ 2 = 0 := by linear_combination hBlock23Prod * h3
      exact (pow_eq_zero_iff two_ne_zero).mp h4
    linear_combination (1 - x1 ^ 4) * hu - x1 * hE
  · have h : scaled_C_zero_add_beta_le_C_zero_aux * hBound13_2 * (u * (1 - x1 ^ 4) - (1 - scaled_C_zero_add_beta_le_C_zero_aux ^ 4) * (x1 * hBlock23Prod)) = 0 := by
      linear_combination u * hTwoLeE - (1 - scaled_C_zero_add_beta_le_C_zero_aux ^ 4) * hEBound - hBound13_2 * u * scaled_C_zero_add_beta_le_C_zero_aux * (x1 ^ 4 - 1) * h2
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
    (x0 x1 scaled_C_zero_add_beta_le_C_zero_aux cubic_constant_bound_le_n hPP02Le error_zero_three_decomposition hPP13 hPP23Le m0 m1 e : F) (hx0 : x0 ≠ 0) (he : e ≠ 0)
    (hx1 : w x1 = w x0) (hx2 : w scaled_C_zero_add_beta_le_C_zero_aux = w x0) (hx3 : w cubic_constant_bound_le_n = w x0)
    (hSwap12 : w hPP02Le ≤ w e) (hPair03_2 : w error_zero_three_decomposition ≤ w e) (hComboSwap13 : w hPP13 ≤ w e) (hPair23 : w hPP23Le ≤ w e)
    (heq : x0 ^ 8 + cubic_constant_bound_le_n ^ 8 = x1 ^ 8 + scaled_C_zero_add_beta_le_C_zero_aux ^ 8)
    (hAction4 : x0 ^ 7 * error_zero_three_decomposition = x1 ^ 7 * hPP13 + scaled_C_zero_add_beta_le_C_zero_aux ^ 7 * hPP23Le)
    (hPush : x0 * hPP23Le - scaled_C_zero_add_beta_le_C_zero_aux * error_zero_three_decomposition + cubic_constant_bound_le_n * hPP02Le = 0)
    (hEBound : w (m0 ^ 2 + scaled_C_zero_add_beta_le_C_zero_aux * hPP13 * (x1 * hPP23Le)) < (w e * w x0) ^ 2)
    (hTwoLeE : w (m0 * (x0 ^ 4 - scaled_C_zero_add_beta_le_C_zero_aux ^ 4) - (x0 ^ 4 - x1 ^ 4) * (scaled_C_zero_add_beta_le_C_zero_aux * hPP13)) < w e * w x0 ^ 5)
    (hOneLeE : w (m1 ^ 2 + cubic_constant_bound_le_n * hPP02Le * (x0 * -hPP23Le)) < (w e * w x0) ^ 2)
    (hEBound6 : w (m1 * (x1 ^ 4 - cubic_constant_bound_le_n ^ 4) - (x1 ^ 4 - x0 ^ 4) * (cubic_constant_bound_le_n * hPP02Le)) < w e * w x0 ^ 5) :
    w (m0 * (x0 ^ 4 - x1 ^ 4) - (x0 ^ 4 - scaled_C_zero_add_beta_le_C_zero_aux ^ 4) * (x1 * hPP23Le)) < w e * w x0 ^ 5 := by
  have hw0 : w x0 ≠ 0 := (Valuation.ne_zero_iff w).2 hx0
  have hwe : w e ≠ 0 := (Valuation.ne_zero_iff w).2 he
  have hex : e * x0 ≠ 0 := mul_ne_zero he hx0
  have hwAux6 : w (e * x0) = w e * w x0 := Valuation.map_mul w _ _
  have hmb : ∀ m q : F, w (m ^ 2 + q) < (w e * w x0) ^ 2 → w q ≤ (w e * w x0) ^ 2 →
      w m ≤ w (e * x0) := by
    intro m q h1 hFirst
    have h3 : w (m ^ 2) ≤ (w e * w x0) ^ 2 := by
      rw [show m ^ 2 = (m ^ 2 + q) - q by ring]
      exact Valuation.map_sub_le w h1.le hFirst
    rw [Valuation.map_pow] at h3
    rw [hwAux6]
    exact le_of_pow_le_pow_left₀ two_ne_zero zero_le h3
  have hqLower : w (scaled_C_zero_add_beta_le_C_zero_aux * hPP13 * (x1 * hPP23Le)) ≤ (w e * w x0) ^ 2 := by
    simp only [Valuation.map_mul, hx1, hx2]
    calc _ ≤ w x0 * w e * (w x0 * w e) :=
          mul_le_mul' (mul_le_mul' le_rfl hComboSwap13) (mul_le_mul' le_rfl hPair23)
      _ = (w e * w x0) ^ 2 := by rw [sq]; ac_rfl
  have hTwoLe7 : w (cubic_constant_bound_le_n * hPP02Le * (x0 * -hPP23Le)) ≤ (w e * w x0) ^ 2 := by
    simp only [Valuation.map_mul, Valuation.map_neg, hx3]
    calc _ ≤ w x0 * w e * (w x0 * w e) :=
          mul_le_mul' (mul_le_mul' le_rfl hSwap12) (mul_le_mul' le_rfl hPair23)
      _ = (w e * w x0) ^ 2 := by rw [sq]; ac_rfl
  have hl : ∀ x c : F, c ≠ 0 → w x ≤ w c → w (x / c) ≤ 1 := fun x c hc h => by
    rw [Valuation.map_div]
    exact (div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hc))).2 h
  have hd : ∀ x c : F, c ≠ 0 → x = x / c * c := fun x c hc => (div_mul_cancel₀ x hc).symm
  obtain ⟨hOneLeY6, hYBound⟩ := val_x_cube_le w (x1 / x0) (hl _ _ hx0 hx1.le)
  obtain ⟨HomogenizationAndValuations, hYAux⟩ := val_x_cube_le w (scaled_C_zero_add_beta_le_C_zero_aux / x0) (hl _ _ hx0 hx2.le)
  obtain ⟨LocalizedAnalyticEvaluation, hYPowBound⟩ := val_x_cube_le w (cubic_constant_bound_le_n / x0) (hl _ _ hx0 hx3.le)
  obtain ⟨ratio02, hCasesAux⟩ := val_x_cube_le w (hPP02Le / e) (hl _ _ he hSwap12)
  obtain ⟨ratio03, hRatio03⟩ := val_x_cube_le w (error_zero_three_decomposition / e) (hl _ _ he hPair03_2)
  obtain ⟨Scale2, hRatio13⟩ := val_x_cube_le w (hPP13 / e) (hl _ _ he hComboSwap13)
  obtain ⟨ratio23, hNotLt32Aux⟩ := val_x_cube_le w (hPP23Le / e) (hl _ _ he hPair23)
  obtain ⟨U, hU⟩ := val_x_cube_le w (m0 / (e * x0)) (hl _ _ hex (hmb m0 _ hEBound hqLower))
  obtain ⟨V, hV⟩ := val_x_cube_le w (m1 / (e * x0)) (hl _ _ hex (hmb m1 _ hOneLeE hTwoLe7))
  have hxOneMul : x1 = (hOneLeY6 : F) * x0 := by rw [hYBound]; exact hd _ _ hx0
  have hxTwoMul : scaled_C_zero_add_beta_le_C_zero_aux = (HomogenizationAndValuations : F) * x0 := by rw [hYAux]; exact hd _ _ hx0
  have hxThreeMul : cubic_constant_bound_le_n = (LocalizedAnalyticEvaluation : F) * x0 := by rw [hYPowBound]; exact hd _ _ hx0
  have hPair02Mul : hPP02Le = (ratio02 : F) * e := by rw [hCasesAux]; exact hd _ _ he
  have hPair03Mul : error_zero_three_decomposition = (ratio03 : F) * e := by rw [hRatio03]; exact hd _ _ he
  have hPair13Mul : hPP13 = (Scale2 : F) * e := by rw [hRatio13]; exact hd _ _ he
  have hPair23Mul : hPP23Le = (ratio23 : F) * e := by rw [hNotLt32Aux]; exact hd _ _ he
  have coordValue : m0 = (U : F) * (e * x0) := by rw [hU]; exact hd _ _ hex
  have hEq9 : m1 = (V : F) * (e * x0) := by rw [hV]; exact hd _ _ hex
  have hu1 : ∀ (Y : w.valuationSubring) (x : F), (Y : F) = x / x0 → w x = w x0 →
      IsLocalRing.residue w.valuationSubring Y ≠ 0 := by
    intro Y x hY hx
    apply val_y_sq_lt
    rw [hY, Valuation.map_div, hx, div_self hw0]
  have hOff2 : ∀ (P s E : F) (c : Γ), P * s = E → w E < c → w s = c → w P < 1 := by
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
  have hMulNeZero : x0 * e ≠ 0 := mul_ne_zero hx0 he
  have r1 := hr (1 + LocalizedAnalyticEvaluation ^ 8 - hOneLeY6 ^ 8 - HomogenizationAndValuations ^ 8) (by
    push_cast
    exact hz _ (x0 ^ 8) _ (by simp only [hxOneMul, hxTwoMul, hxThreeMul]; ring) (sub_eq_zero.2 heq)
      (pow_ne_zero _ hx0))
  have r2 := hr (ratio03 - (hOneLeY6 ^ 7 * Scale2 + HomogenizationAndValuations ^ 7 * ratio23)) (by
    push_cast
    exact hz _ (x0 ^ 7 * e) _ (by simp only [hxOneMul, hxTwoMul, hPair03Mul, hPair13Mul, hPair23Mul]; ring)
      (sub_eq_zero.2 hAction4) (mul_ne_zero (pow_ne_zero _ hx0) he))
  have hImageEq2 := hr (ratio23 - HomogenizationAndValuations * ratio03 + LocalizedAnalyticEvaluation * ratio02) (by
    push_cast
    exact hz _ (x0 * e) _ (by simp only [hxTwoMul, hxThreeMul, hPair02Mul, hPair03Mul, hPair23Mul]; ring) hPush hMulNeZero)
  have evalFour := hr (U ^ 2 + HomogenizationAndValuations * Scale2 * (hOneLeY6 * ratio23)) (by
    push_cast
    exact hOff2 _ ((e * x0) ^ 2) _ _ (by simp only [coordValue, hxOneMul, hxTwoMul, hPair13Mul, hPair23Mul]; ring) hEBound
      (by rw [Valuation.map_pow, hwAux6]))
  have hRAux2 := hr (U * (1 - HomogenizationAndValuations ^ 4) - (1 - hOneLeY6 ^ 4) * (HomogenizationAndValuations * Scale2)) (by
    push_cast
    exact hOff2 _ (e * x0 ^ 5) _ _ (by simp only [coordValue, hxOneMul, hxTwoMul, hPair13Mul]; ring) hTwoLeE
      (by rw [Valuation.map_mul, Valuation.map_pow]))
  have hGrowth4 := hr (V ^ 2 + LocalizedAnalyticEvaluation * ratio02 * -ratio23) (by
    push_cast
    exact hOff2 _ ((e * x0) ^ 2) _ _ (by simp only [hEq9, hxThreeMul, hPair02Mul, hPair23Mul]; ring) hOneLeE
      (by rw [Valuation.map_pow, hwAux6]))
  have hCoordEq2 := hr (V * (hOneLeY6 ^ 4 - LocalizedAnalyticEvaluation ^ 4) - (hOneLeY6 ^ 4 - 1) * (LocalizedAnalyticEvaluation * ratio02)) (by
    push_cast
    exact hOff2 _ (e * x0 ^ 5) _ _ (by simp only [hEq9, hxOneMul, hxThreeMul, hPair02Mul]; ring) hEBound6
      (by rw [Valuation.map_mul, Valuation.map_pow]))
  have hThetaEstimate2 := hr (1 + 1) (by
    rw [show (((1 + 1 : w.valuationSubring)) : F) = 2 by push_cast; ring]
    exact h2)
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_neg] at r1 r2 hImageEq2 evalFour hRAux2 hGrowth4 hCoordEq2 hThetaEstimate2
  have key := char_two_sum_sq_eq (by linear_combination hThetaEstimate2)
    (IsLocalRing.residue w.valuationSubring hOneLeY6) (IsLocalRing.residue w.valuationSubring HomogenizationAndValuations)
    (IsLocalRing.residue w.valuationSubring LocalizedAnalyticEvaluation) (IsLocalRing.residue w.valuationSubring ratio02)
    (IsLocalRing.residue w.valuationSubring ratio03) (IsLocalRing.residue w.valuationSubring Scale2)
    (IsLocalRing.residue w.valuationSubring ratio23) (IsLocalRing.residue w.valuationSubring U)
    (IsLocalRing.residue w.valuationSubring V)
    (hu1 hOneLeY6 x1 hYBound hx1) (hu1 HomogenizationAndValuations scaled_C_zero_add_beta_le_C_zero_aux hYAux hx2) (by linear_combination r1) (by linear_combination r2)
    (by linear_combination hImageEq2) (by linear_combination evalFour) (by linear_combination hRAux2)
    (by linear_combination hGrowth4) (by linear_combination hCoordEq2)
  have hT : w ((U * (1 - hOneLeY6 ^ 4) - (1 - HomogenizationAndValuations ^ 4) * (hOneLeY6 * ratio23) : w.valuationSubring) : F) < 1 :=
    (val_y_sq_le w _).1 (by
      simp only [map_sub, map_mul, map_pow, map_one]
      linear_combination key)
  push_cast at hT
  have hfac : m0 * (x0 ^ 4 - x1 ^ 4) - (x0 ^ 4 - scaled_C_zero_add_beta_le_C_zero_aux ^ 4) * (x1 * hPP23Le) =
      ((U : F) * (1 - hOneLeY6 ^ 4) - (1 - HomogenizationAndValuations ^ 4) * (hOneLeY6 * ratio23)) * (e * x0 ^ 5) := by
    simp only [coordValue, hxOneMul, hxTwoMul, hPair23Mul]; ring
  rw [hfac, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow]
  calc _ < 1 * (w e * w x0 ^ 5) :=
        mul_lt_mul_of_pos_right hT (zero_lt_iff.2 (mul_ne_zero hwe (pow_ne_zero _ hw0)))
    _ = w e * w x0 ^ 5 := one_mul _

theorem step_two_adic_bound (hHeightEstimates : DyadicOcticApproximationBounds) (hCBound : Choice) (hCAux7 : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X)
    (ho : IsSelectionBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.projectedUnitValuation a ^ 4)
    (hO : ¬ ∀ i j, S.projectedUnitValuation (a i - a j) < n746359 S.projectedUnitValuation a)
    (hNondeg : ∀ i j, i ≠ j → max (S.projectedUnitValuation (a i)) (S.projectedUnitValuation (a j)) = n746359 S.projectedUnitValuation a)
    (hX : X = f670928 D S.projectedUnitValuation a ^ 2) (hjm : normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a ≤ f670928 D S.projectedUnitValuation a)
    (hUnit : ∀ k, chartBound5 D S.projectedUnitValuation S.δ0 (kleinFourPermute k a) ≤ S.projectedUnitValuation 2 * f670928 D S.projectedUnitValuation a ^ 2)
    (imported_bound_spec : ∀ i, S.projectedUnitValuation (a i) = n746359 S.projectedUnitValuation a) :
    ∀ k, S.projectedUnitValuation (m768693 D S.δ0 (kleinFourPermute k a) 0 * (kleinFourPermute k a 0 ^ 4 - kleinFourPermute k a 1 ^ 4) -
      (kleinFourPermute k a 0 ^ 4 - kleinFourPermute k a 2 ^ 4) * (kleinFourPermute k a 1 * derivativeBracket D (kleinFourPermute k a) 2 3)) <
        f670928 D S.projectedUnitValuation a * n746359 S.projectedUnitValuation a ^ 7 := by
  intro k
  have h2 : S.projectedUnitValuation 2 < 1 := by simpa using S.small
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hnA : n746359 S.projectedUnitValuation a ≠ 0 := by rw [← imported_bound_spec 0]; exact (Valuation.ne_zero_iff _).2 (hs.ne 0)
  have hMapEq12 : ∀ k' i, ∃ j, kleinFourPermute k' a i = a j := by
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
  have hDBound6 : kleinFourPermute k a 0 ^ 7 * D (kleinFourPermute k a 0) + kleinFourPermute k a 3 ^ 7 * D (kleinFourPermute k a 3) =
      kleinFourPermute k a 1 ^ 7 * D (kleinFourPermute k a 1) + kleinFourPermute k a 2 ^ 7 * D (kleinFourPermute k a 2) := by
    have h := congrArg D hOcticEq
    simp [Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h
    have hMulLe33 : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ hMulLe33
    linear_combination h
  have hPermComboEq : kleinFourPermute k a 0 ^ 7 * derivativeBracket D (kleinFourPermute k a) 0 3 =
      kleinFourPermute k a 1 ^ 7 * derivativeBracket D (kleinFourPermute k a) 1 3 + kleinFourPermute k a 2 ^ 7 * derivativeBracket D (kleinFourPermute k a) 2 3 := by
    simp only [derivativeBracket]
    linear_combination D (kleinFourPermute k a 3) * hOcticEq - kleinFourPermute k a 3 * hDBound6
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
  have hep : f670928 D S.projectedUnitValuation a * n746359 S.projectedUnitValuation a ^ 2 = S.projectedUnitValuation (derivativeBracket D a q.1 q.2) := by
    rw [← hq']
    exact div_mul_cancel₀ _ (pow_ne_zero _ hnA)
  have he : derivativeBracket D a q.1 q.2 ≠ 0 := by
    intro h0
    have hPair2 := hle 0 1
    rw [h0, Valuation.map_zero] at hPair2
    exact hs.exists_nondegenerate_index 0 1 (by decide) ((Valuation.zero_iff _).1 (le_antisymm hPair2 zero_le))
  have hwb : ∀ i, S.projectedUnitValuation (kleinFourPermute k a i) = n746359 S.projectedUnitValuation a := fun i => by
    obtain ⟨j, hj⟩ := hMapEq12 k i
    rw [hj, imported_bound_spec]
  have hNonneg6 : kleinFourPermute k a 0 ≠ 0 := (Valuation.ne_zero_iff _).1 (by rw [hwb 0]; exact hnA)
  have hLabelBound : ∀ i j, S.projectedUnitValuation (derivativeBracket D (kleinFourPermute k a) i j) ≤ S.projectedUnitValuation (derivativeBracket D a q.1 q.2) := by
    intro i j
    obtain ⟨i', hi⟩ := hMapEq12 k i
    obtain ⟨j', hj⟩ := hMapEq12 k j
    have h : derivativeBracket D (kleinFourPermute k a) i j = derivativeBracket D a i' j' := by simp only [derivativeBracket, hi, hj]
    rw [h]
    exact hle i' j'
  have hc1 : f670928 D S.projectedUnitValuation a ^ 2 * n746359 S.projectedUnitValuation a ^ 6 =
      (S.projectedUnitValuation (derivativeBracket D a q.1 q.2) * S.projectedUnitValuation (kleinFourPermute k a 0)) ^ 2 := by
    rw [← hep, hwb 0]
    simp only [pow_succ, pow_zero, one_mul]
    ac_rfl
  have hcBound3 : f670928 D S.projectedUnitValuation a * n746359 S.projectedUnitValuation a ^ 7 =
      S.projectedUnitValuation (derivativeBracket D a q.1 q.2) * S.projectedUnitValuation (kleinFourPermute k a 0) ^ 5 := by
    rw [← hep, hwb 0]
    simp only [pow_succ, pow_zero, one_mul]
    ac_rfl
  have hTowerMono := step_sq_bound hHeightEstimates hCBound hCAux7 D S a z X hz hs ht ho hA hB hO hNondeg hX hjm hUnit imported_bound_spec
  obtain ⟨k', hk'⟩ := hk
  have H0 := hTowerMono k
  have H1 := hTowerMono k'
  rw [hk'] at H1
  have hSmulApprox : S.projectedUnitValuation (m768693 D S.δ0 (kleinFourPermute 1 (kleinFourPermute k a)) 0 ^ 2 +
      kleinFourPermute k a 3 * derivativeBracket D (kleinFourPermute k a) 0 2 * (kleinFourPermute k a 0 * derivativeBracket D (kleinFourPermute k a) 3 2)) <
        f670928 D S.projectedUnitValuation a ^ 2 * n746359 S.projectedUnitValuation a ^ 6 := H1.1
  have rescale6 : S.projectedUnitValuation (m768693 D S.δ0 (kleinFourPermute 1 (kleinFourPermute k a)) 0 * (kleinFourPermute k a 1 ^ 4 - kleinFourPermute k a 3 ^ 4) -
      (kleinFourPermute k a 1 ^ 4 - kleinFourPermute k a 0 ^ 4) * (kleinFourPermute k a 3 * derivativeBracket D (kleinFourPermute k a) 0 2)) <
        f670928 D S.projectedUnitValuation a * n746359 S.projectedUnitValuation a ^ 7 := H1.2
  rw [show derivativeBracket D (kleinFourPermute k a) 3 2 = -derivativeBracket D (kleinFourPermute k a) 2 3 by simp only [derivativeBracket]; ring] at hSmulApprox
  rw [hc1] at hSmulApprox
  rw [hcBound3] at rescale6
  have hFirstBound11 := H0.1
  have hSecondBound13 := H0.2
  rw [hc1] at hFirstBound11
  rw [hcBound3] at hSecondBound13
  have hfin := val_two_mul_le S.projectedUnitValuation h2 (kleinFourPermute k a 0) (kleinFourPermute k a 1) (kleinFourPermute k a 2)
    (kleinFourPermute k a 3) (derivativeBracket D (kleinFourPermute k a) 0 2) (derivativeBracket D (kleinFourPermute k a) 0 3) (derivativeBracket D (kleinFourPermute k a) 1 3)
    (derivativeBracket D (kleinFourPermute k a) 2 3) (m768693 D S.δ0 (kleinFourPermute k a) 0) (m768693 D S.δ0 (kleinFourPermute 1 (kleinFourPermute k a)) 0)
    (derivativeBracket D a q.1 q.2) hNonneg6 he (by rw [hwb, hwb]) (by rw [hwb, hwb]) (by rw [hwb, hwb])
    (hLabelBound 0 2) (hLabelBound 0 3) (hLabelBound 1 3) (hLabelBound 2 3) hOcticEq hPermComboEq hPermComboRelation hFirstBound11 hSecondBound13 hSmulApprox rescale6
  rw [← hcBound3] at hfin
  exact hfin

theorem val_le_N_of_coeff {F : Type} [Field F] (w : Valuation F Γ) {N : Γ} {x y : F}
    (hx : w x = N) (hy : w y < N) : w (y ^ 8) < w (x ^ 8) ∧ w (x ^ 8) = N ^ 8 := by
  rw [map_pow, map_pow, hx]
  exact ⟨pow_lt_pow_left₀ hy zero_le (by norm_num), rfl⟩

theorem val_lt_N_of_coeff {F : Type} [Field F] (w : Valuation F Γ) {N : Γ} (hN : N ≠ 0)
    {x y : F} (hx : w x ≤ N) (hy : w y ≤ N) (h : N ^ 8 ≤ w (x ^ 8 - y ^ 8)) :
    w (x ^ 4 - y ^ 4) = N ^ 4 := by
  have hxBound : w (x ^ 4) ≤ N ^ 4 := by rw [map_pow]; exact pow_le_pow_left₀ zero_le hx 4
  have hFourth : w (y ^ 4) ≤ N ^ 4 := by rw [map_pow]; exact pow_le_pow_left₀ zero_le hy 4
  have hs : w (x ^ 4 - y ^ 4) ≤ N ^ 4 := (Valuation.map_sub _ _ _).trans (max_le hxBound hFourth)
  have ha : w (x ^ 4 + y ^ 4) ≤ N ^ 4 := (Valuation.map_add _ _ _).trans (max_le hxBound hFourth)
  refine le_antisymm hs (not_lt.mp fun hlt => ?_)
  have e : x ^ 8 - y ^ 8 = (x ^ 4 - y ^ 4) * (x ^ 4 + y ^ 4) := by ring
  rw [e, map_mul] at h
  have hNFourth : 0 < N ^ 4 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have hEighthDiffLt : w (x ^ 4 - y ^ 4) * w (x ^ 4 + y ^ 4) < N ^ 8 :=
    calc _ ≤ w (x ^ 4 - y ^ 4) * N ^ 4 := mul_le_mul' le_rfl ha
      _ < N ^ 4 * N ^ 4 := mul_lt_mul_of_pos_right hlt hNFourth
      _ = N ^ 8 := by rw [← pow_add]
  exact absurd h (not_le.mpr hEighthDiffLt)

theorem val_two_mul_lt {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {N : Γ}
    (hN : N ≠ 0) {x y : F} (hx : w x ≤ N) (hy : w y ≤ N) (h : N ^ 8 ≤ w (x ^ 8 + y ^ 8)) :
    w (x ^ 4 - y ^ 4) = N ^ 4 := by
  have hxBound : w (x ^ 4) ≤ N ^ 4 := by rw [map_pow]; exact pow_le_pow_left₀ zero_le hx 4
  have hFourth : w (y ^ 4) ≤ N ^ 4 := by rw [map_pow]; exact pow_le_pow_left₀ zero_le hy 4
  have hs : w (x ^ 4 - y ^ 4) ≤ N ^ 4 := (Valuation.map_sub _ _ _).trans (max_le hxBound hFourth)
  refine le_antisymm hs (not_lt.mp fun hlt => ?_)
  have e : x ^ 8 + y ^ 8 = (x ^ 4 - y ^ 4) ^ 2 + 2 * (x ^ 4 * y ^ 4) := by ring
  have hEightLower : 0 < N ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have h1 : w ((x ^ 4 - y ^ 4) ^ 2) < N ^ 8 := by
    rw [map_pow]
    calc _ < (N ^ 4) ^ 2 := pow_lt_pow_left₀ hlt zero_le (by norm_num)
      _ = N ^ 8 := by rw [← pow_mul]
  have h3 : w (2 * (x ^ 4 * y ^ 4)) < N ^ 8 := by
    rw [map_mul, map_mul]
    calc _ ≤ w 2 * (N ^ 4 * N ^ 4) := mul_le_mul' le_rfl (mul_le_mul' hxBound hFourth)
      _ = w 2 * N ^ 8 := by rw [← pow_add]
      _ < N ^ 8 := mul_lt_of_lt_one_left hEightLower h2
  have hEighthDiffLt := (Valuation.map_add w _ _).trans_lt (max_lt h1 h3)
  rw [← e] at hEighthDiffLt
  exact absurd h (not_le.mpr hEighthDiffLt)

theorem step_scaling_bound (hHeightEstimates : DyadicOcticApproximationBounds) (hCBound : Choice) (hCAux7 : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X)
    (ho : IsSelectionBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.projectedUnitValuation a ^ 4)
    (hO : ¬ ∀ i j, S.projectedUnitValuation (a i - a j) < n746359 S.projectedUnitValuation a)
    (hNondeg : ∀ i j, i ≠ j → max (S.projectedUnitValuation (a i)) (S.projectedUnitValuation (a j)) = n746359 S.projectedUnitValuation a)
    (hX : X = f670928 D S.projectedUnitValuation a ^ 2) (hjm : normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a ≤ f670928 D S.projectedUnitValuation a)
    (hUnit : ∀ k, chartBound5 D S.projectedUnitValuation S.δ0 (kleinFourPermute k a) ≤ S.projectedUnitValuation 2 * f670928 D S.projectedUnitValuation a ^ 2)
    (hk : ∃ k, S.projectedUnitValuation (a k) < n746359 S.projectedUnitValuation a) :
    S.projectedUnitValuation (a 0 ^ 4 - a 1 ^ 4) = n746359 S.projectedUnitValuation a ^ 4 ∧ S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) = n746359 S.projectedUnitValuation a ^ 4 ∧
      S.projectedUnitValuation (a 1 ^ 4 - a 2 ^ 4) = n746359 S.projectedUnitValuation a ^ 4 := by
  have h2 : S.projectedUnitValuation 2 < 1 := by exact_mod_cast S.small
  obtain ⟨k, hk⟩ := hk
  have hDistBound : ∀ i, i ≠ k → S.projectedUnitValuation (a i) = n746359 S.projectedUnitValuation a := fun i hi => by
    have h := hNondeg i k hi
    rcases le_total (S.projectedUnitValuation (a k)) (S.projectedUnitValuation (a i)) with hki | hik
    · rwa [max_eq_left hki] at h
    · rw [max_eq_right hik] at h; exact absurd h hk.ne
  have hle : ∀ i, S.projectedUnitValuation (a i) ≤ n746359 S.projectedUnitValuation a := fun i =>
    Finset.le_sup (f := fun i => S.projectedUnitValuation (a i)) (Finset.mem_univ i)
  have hN : n746359 S.projectedUnitValuation a ≠ 0 := by
    obtain ⟨i, hi⟩ := exists_ne k
    rw [← hDistBound i hi]; simpa using hs.ne i
  have Reduction16 := fun i (hi : i ≠ k) => val_le_N_of_coeff S.projectedUnitValuation (hDistBound i hi) hk
  have sub := fun i j => val_lt_N_of_coeff S.projectedUnitValuation hN (hle i) (hle j)
  have add := fun i j => val_two_mul_lt S.projectedUnitValuation h2 hN (hle i) (hle j)
  have hEntry01 : a 0 ^ 8 - a 1 ^ 8 = a 2 ^ 8 - a 3 ^ 8 := by linear_combination hs.eq
  have hIndexAux3 : a 0 ^ 8 - a 2 ^ 8 = a 1 ^ 8 - a 3 ^ 8 := by linear_combination hs.eq
  have hBlockUpperRight : a 1 ^ 8 + a 2 ^ 8 = a 0 ^ 8 + a 3 ^ 8 := by linear_combination (-1 : F) * hs.eq
  have hPowSplit : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
  rcases hPowSplit with rfl | rfl | rfl | rfl
  · have pairedRowProduct := Reduction16 1 (by decide); have BinaryField := Reduction16 2 (by decide); have IntegralScalingHeightBound := Reduction16 3 (by decide)
    refine ⟨sub 0 1 ?_, sub 0 2 ?_, add 1 2 ?_⟩
    · exact ((Valuation.map_sub_eq_of_lt_right _ pairedRowProduct.1).trans pairedRowProduct.2).ge
    · exact ((Valuation.map_sub_eq_of_lt_right _ BinaryField.1).trans BinaryField.2).ge
    · rw [hBlockUpperRight]; exact ((Valuation.map_add_eq_of_lt_right _ IntegralScalingHeightBound.1).trans IntegralScalingHeightBound.2).ge
  · have hFirstFamily := Reduction16 0 (by decide); have BinaryField := Reduction16 2 (by decide); have IntegralScalingHeightBound := Reduction16 3 (by decide)
    refine ⟨sub 0 1 ?_, sub 0 2 ?_, sub 1 2 ?_⟩
    · exact ((Valuation.map_sub_eq_of_lt_left _ hFirstFamily.1).trans hFirstFamily.2).ge
    · rw [hIndexAux3]; exact ((Valuation.map_sub_eq_of_lt_right _ IntegralScalingHeightBound.1).trans IntegralScalingHeightBound.2).ge
    · exact ((Valuation.map_sub_eq_of_lt_right _ BinaryField.1).trans BinaryField.2).ge
  · have hFirstFamily := Reduction16 0 (by decide); have pairedRowProduct := Reduction16 1 (by decide); have IntegralScalingHeightBound := Reduction16 3 (by decide)
    refine ⟨sub 0 1 ?_, sub 0 2 ?_, sub 1 2 ?_⟩
    · rw [hEntry01]; exact ((Valuation.map_sub_eq_of_lt_right _ IntegralScalingHeightBound.1).trans IntegralScalingHeightBound.2).ge
    · exact ((Valuation.map_sub_eq_of_lt_left _ hFirstFamily.1).trans hFirstFamily.2).ge
    · exact ((Valuation.map_sub_eq_of_lt_left _ pairedRowProduct.1).trans pairedRowProduct.2).ge
  · have hFirstFamily := Reduction16 0 (by decide); have pairedRowProduct := Reduction16 1 (by decide); have BinaryField := Reduction16 2 (by decide)
    refine ⟨sub 0 1 ?_, sub 0 2 ?_, add 1 2 ?_⟩
    · rw [hEntry01]; exact ((Valuation.map_sub_eq_of_lt_left _ BinaryField.1).trans BinaryField.2).ge
    · rw [hIndexAux3]; exact ((Valuation.map_sub_eq_of_lt_left _ pairedRowProduct.1).trans pairedRowProduct.2).ge
    · rw [hBlockUpperRight]; exact ((Valuation.map_add_eq_of_lt_left _ hFirstFamily.1).trans hFirstFamily.2).ge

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
  have hNBound : 0 < N := zero_lt_iff.mpr hN
  have e : x ^ 2 - y ^ 2 = (x - y) ^ 2 + 2 * y * (x - y) := by ring
  have hs : w (2 * y * (x - y)) < w ((x - y) ^ 2) := by
    rw [map_mul, map_mul, map_pow, heq, sq]
    calc w 2 * w y * N ≤ w 2 * N * N :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy zero_le') zero_le'
      _ < N * N := mul_lt_mul_of_pos_right (mul_lt_of_lt_one_left hNBound h2) hNBound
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
  have hLogBound : w (n * P) < M * Q := by
    rw [map_mul]
    calc w n * w P ≤ M * w P := mul_le_mul_of_nonneg_right hn zero_le'
      _ < M * Q := mul_lt_mul_of_pos_left hP hM
  have hEval2 : w (R * C) < M * Q := by
    have e : R * C = n * P - (n * P - R * C) := by ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hLogBound h3)
  have hC : w C < M := by
    by_contra hc
    push_neg at hc
    rw [map_mul, hR, mul_comm] at hEval2
    exact absurd hEval2 (not_lt.mpr (mul_le_mul_of_nonneg_right hc zero_le'))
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

theorem val_b_sq_le {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (N : Γ)
    (h : ∀ i, w (b i) = N) : n746359 w b = N := by
  unfold n746359
  apply le_antisymm (Finset.sup_le fun i _ => (h i).le)
  rw [← h 0]
  exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0)

theorem ext_scaled_root_val {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (σ : Fin 4 → Fin 4)
    (hσ : ∀ x, σ (σ x) = x) : n746359 w (a ∘ σ) = n746359 w a ∧ f670928 D w (a ∘ σ) = f670928 D w a := by
  have hn : n746359 w (a ∘ σ) = n746359 w a := by
    unfold n746359
    apply le_antisymm
    · exact Finset.sup_le fun i _ =>
        Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ (σ i))
    · refine Finset.sup_le fun i _ => ?_
      have := Finset.le_sup (f := fun i => w ((a ∘ σ) i)) (Finset.mem_univ (σ i))
      simpa [hσ] using this
  refine ⟨hn, ?_⟩
  unfold f670928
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
    w (m768693 D δ (kleinFourPermute k a) 0) = w (m768693 D δ a k) := by
  have key : m768693 D δ (kleinFourPermute k a) 0 = m768693 D δ a k ∨ m768693 D δ (kleinFourPermute k a) 0 = -m768693 D δ a k := by
    fin_cases k <;>
      first
      | (left; rfl)
      | (left; unfold m768693; congr 1
         simp [deletedRowDerivativeMinor, Matrix.det_fin_three, kleinFourPermute, swapPairs3, Fin.succAbove] <;> ring1)
      | (right; unfold m768693; rw [← mul_neg]; congr 1
         simp [deletedRowDerivativeMinor, Matrix.det_fin_three, kleinFourPermute, swapPairs3, Fin.succAbove] <;> ring1)
  rcases key with h | h <;> rw [h]
  rw [Valuation.map_neg]

theorem ext_scaled_eval_val {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (k : Fin 4) :
    w (m768693 D δ (a ∘ ![0, 2, 1, 3]) k) = w (m768693 D δ a (![0, 2, 1, 3] k)) := by
  have key : m768693 D δ (a ∘ ![0, 2, 1, 3]) k = m768693 D δ a (![0, 2, 1, 3] k) ∨
      m768693 D δ (a ∘ ![0, 2, 1, 3]) k = -m768693 D δ a (![0, 2, 1, 3] k) := by
    fin_cases k <;>
      first
      | (left; simp [m768693, deletedRowDerivativeMinor, Matrix.det_fin_three, Fin.succAbove] <;> ring1)
      | (right; simp [m768693, deletedRowDerivativeMinor, Matrix.det_fin_three, Fin.succAbove] <;> ring1)
  rcases key with h | h <;> rw [h]
  rw [Valuation.map_neg]

theorem ext_scaled_deriv_val {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (E N : Γ)
    (hE : 0 < E) (hN : 0 < N) (hb : ∀ i, w (b i) = N)
    (hLabelBound : ∀ i j, w (derivativeBracket D b i j) ≤ E * N ^ 2) (hn : w (m768693 D δ b 0) ≤ E * N ^ 3)
    (h1 : w (m768693 D δ b 0 ^ 2 + (b 2 * derivativeBracket D b 1 3) * (b 1 * derivativeBracket D b 2 3)) < E ^ 2 * N ^ 6)
    (h2 : w (m768693 D δ b 0 * (b 0 ^ 4 - b 2 ^ 4) - (b 0 ^ 4 - b 1 ^ 4) * (b 2 * derivativeBracket D b 1 3)) <
      E * N ^ 7)
    (h3 : w (m768693 D δ b 0 * (b 0 ^ 4 - b 1 ^ 4) - (b 0 ^ 4 - b 2 ^ 4) * (b 1 * derivativeBracket D b 2 3)) <
      E * N ^ 7) :
    (w (b 0 ^ 4 - b 1 ^ 4) < N ^ 4 → w (b 0 ^ 4 - b 2 ^ 4) = N ^ 4 →
      w (derivativeBracket D b 2 3) < E * N ^ 2 ∧ w (m768693 D δ b 0) < E * N ^ 3) ∧
    (w (b 0 ^ 4 - b 2 ^ 4) < N ^ 4 → w (b 0 ^ 4 - b 1 ^ 4) = N ^ 4 →
      w (derivativeBracket D b 1 3) < E * N ^ 2 ∧ w (m768693 D δ b 0) < E * N ^ 3) := by
  have hM : 0 < E * N ^ 3 := mul_pos hE (pow_pos hN 3)
  have hBlockIdentity : E ^ 2 * N ^ 6 = (E * N ^ 3) ^ 2 := by rw [mul_pow, ← pow_mul]
  have hSplitPowSeven : E * N ^ 7 = E * N ^ 3 * N ^ 4 := by rw [mul_assoc, ← pow_add]
  have e3 : E * N ^ 3 = N * (E * N ^ 2) := by rw [mul_left_comm, ← pow_succ']
  have hx : ∀ i j k, w (b i * derivativeBracket D b j k) ≤ E * N ^ 3 := by
    intro i j k
    rw [map_mul, hb i, e3]
    exact mul_le_mul_of_nonneg_left (hLabelBound j k) zero_le'
  have hUpper : ∀ i (x : F), w (b i * x) < E * N ^ 3 → w x < E * N ^ 2 := by
    intro i x hx'
    rw [map_mul, hb i, e3] at hx'
    by_contra hc
    push_neg at hc
    exact absurd hx' (not_lt.mpr (mul_le_mul_of_nonneg_left hc zero_le'))
  rw [hBlockIdentity] at h1
  rw [hSplitPowSeven] at h2 h3
  refine ⟨fun hP hR => ?_, fun hR hP => ?_⟩
  · obtain ⟨hC, hn'⟩ := val_pow_n_le w _ _ _ _ _ _ _ hM hn (hx 2 1 3) hP hR h1 h3
    exact ⟨hUpper 1 _ hC, hn'⟩
  · have hFirst : w (m768693 D δ b 0 ^ 2 + (b 1 * derivativeBracket D b 2 3) * (b 2 * derivativeBracket D b 1 3)) <
        (E * N ^ 3) ^ 2 := by
      rw [mul_comm (b 1 * _)]
      exact h1
    obtain ⟨hC, hn'⟩ := val_pow_n_le w _ _ _ _ _ _ _ hM hn (hx 1 2 3) hR hP hFirst h2
    exact ⟨hUpper 2 _ hC, hn'⟩

theorem ext_scaled_disc_val {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (E N : Γ)
    (hE : 0 < E) (hN : 0 < N) (hb : ∀ i, w (b i) = N) (hep : E ≤ f670928 D w b)
    (hbe : w (b 0 ^ 8 - b 1 ^ 8) < N ^ 8) (hPair2 : w (derivativeBracket D b 0 1) < E * N ^ 2)
    (h23 : w (derivativeBracket D b 2 3) < E * N ^ 2) (hmi : ∀ k, w (m768693 D δ b k) < E * N ^ 3) :
    IsAdmissibleBlock D w δ b := by
  have hnA : n746359 w b = N := val_b_sq_le w b N hb
  have hem : e721402 w b = 1 := by
    rw [e721402, hnA, hb 0, hb 1, max_self, div_self hN.ne']
  unfold IsAdmissibleBlock
  rw [if_neg (by rw [hem]; exact lt_irrefl 1)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hx : ∀ i, w (swapPairs3 b i) = N := by
      intro i
      fin_cases i <;> simp [swapPairs3, hb]
    rw [e721402, val_b_sq_le w _ N hx, hx 0, hx 1, max_self, div_self hN.ne']
  · rw [o097893, octicDifference, hnA, div_lt_iff₀ (pow_pos hN 8), one_mul]
    exact hbe
  · refine lt_of_lt_of_le ?_ hep
    rw [o153732, hnA, div_lt_iff₀ (pow_pos hN 2)]
    exact max_lt hPair2 h23
  · refine lt_of_lt_of_le ?_ hep
    unfold normalizedCubicMinorSup
    rw [Finset.sup_lt_iff (by simpa using hE)]
    intro k _
    rw [normalizedCubicMinor, hnA, div_lt_iff₀ (pow_pos hN 3)]
    exact hmi k

theorem step_scaled_bound (hHeightEstimates : DyadicOcticApproximationBounds) (hCBound : Choice) (hCAux7 : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X)
    (ho : IsSelectionBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.projectedUnitValuation a ^ 4)
    (hO : ¬ ∀ i j, S.projectedUnitValuation (a i - a j) < n746359 S.projectedUnitValuation a)
    (hNondeg : ∀ i j, i ≠ j → max (S.projectedUnitValuation (a i)) (S.projectedUnitValuation (a j)) = n746359 S.projectedUnitValuation a)
    (hX : X = f670928 D S.projectedUnitValuation a ^ 2) (hjm : normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a ≤ f670928 D S.projectedUnitValuation a)
    (hUnit : ∀ k, chartBound5 D S.projectedUnitValuation S.δ0 (kleinFourPermute k a) ≤ S.projectedUnitValuation 2 * f670928 D S.projectedUnitValuation a ^ 2)
    (imported_bound_spec : ∀ i, S.projectedUnitValuation (a i) = n746359 S.projectedUnitValuation a)
    (hrAux8 : ∀ k, S.projectedUnitValuation (m768693 D S.δ0 (kleinFourPermute k a) 0 ^ 2 +
        (kleinFourPermute k a 2 * derivativeBracket D (kleinFourPermute k a) 1 3) * (kleinFourPermute k a 1 * derivativeBracket D (kleinFourPermute k a) 2 3)) <
          f670928 D S.projectedUnitValuation a ^ 2 * n746359 S.projectedUnitValuation a ^ 6 ∧
      S.projectedUnitValuation (m768693 D S.δ0 (kleinFourPermute k a) 0 * (kleinFourPermute k a 0 ^ 4 - kleinFourPermute k a 2 ^ 4) -
        (kleinFourPermute k a 0 ^ 4 - kleinFourPermute k a 1 ^ 4) * (kleinFourPermute k a 2 * derivativeBracket D (kleinFourPermute k a) 1 3)) <
          f670928 D S.projectedUnitValuation a * n746359 S.projectedUnitValuation a ^ 7)
    (hCube : ∀ k, S.projectedUnitValuation (m768693 D S.δ0 (kleinFourPermute k a) 0 * (kleinFourPermute k a 0 ^ 4 - kleinFourPermute k a 1 ^ 4) -
        (kleinFourPermute k a 0 ^ 4 - kleinFourPermute k a 2 ^ 4) * (kleinFourPermute k a 1 * derivativeBracket D (kleinFourPermute k a) 2 3)) <
          f670928 D S.projectedUnitValuation a * n746359 S.projectedUnitValuation a ^ 7) :
    S.projectedUnitValuation (a 0 ^ 4 - a 1 ^ 4) = n746359 S.projectedUnitValuation a ^ 4 ∧ S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) = n746359 S.projectedUnitValuation a ^ 4 := by
  obtain ⟨N, hNBound2⟩ : ∃ N, n746359 S.projectedUnitValuation a = N := ⟨_, rfl⟩
  obtain ⟨E, hDiff2⟩ : ∃ E, f670928 D S.projectedUnitValuation a = E := ⟨_, rfl⟩
  rw [hNBound2] at imported_bound_spec hO hrAux8 hCube ⊢
  rw [hDiff2] at hjm hrAux8 hCube
  have h2 : S.projectedUnitValuation 2 < 1 := by simpa using S.small
  have hNBound : N ≠ 0 := by
    rw [← imported_bound_spec 0]
    simpa using hs.ne 0
  have hN : 0 < N := zero_lt_iff.mpr hNBound
  have hLabelBound : ∀ i j, S.projectedUnitValuation (derivativeBracket D a i j) ≤ E * N ^ 2 := by
    intro i j
    rw [← hDiff2, f670928, hNBound2, div_mul_cancel₀ _ (pow_ne_zero _ hNBound)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.projectedUnitValuation (derivativeBracket D a q.1 q.2))
      (Finset.mem_univ (i, j))
  have hPair : 0 < E := by
    have hPair2 : S.projectedUnitValuation (derivativeBracket D a 0 1) ≠ 0 := by simpa using hs.exists_nondegenerate_index 0 1 (by decide)
    refine zero_lt_iff.mpr fun hE => hPair2 (le_antisymm ?_ zero_le')
    simpa [hE] using hLabelBound 0 1
  have hmi : ∀ k, S.projectedUnitValuation (m768693 D S.δ0 a k) ≤ E * N ^ 3 := by
    intro k
    have := le_trans (Finset.le_sup (f := normalizedCubicMinor D S.projectedUnitValuation S.δ0 a) (Finset.mem_univ k)) hjm
    rwa [normalizedCubicMinor, hNBound2, div_le_iff₀ (pow_pos hN 3)] at this
  have hAFour : ∀ i, S.projectedUnitValuation (a i ^ 4) = N ^ 4 := fun i => by rw [map_pow, imported_bound_spec]
  have hle : ∀ i j, S.projectedUnitValuation (a i ^ 4 - a j ^ 4) ≤ N ^ 4 := fun i j =>
    le_trans (Valuation.map_sub _ _ _) (max_le (hAFour i).le (hAFour j).le)
  have hMulLe33 : ∀ i j, S.projectedUnitValuation (a i ^ 4 - a j ^ 4) < N ^ 4 → S.projectedUnitValuation (a i ^ 8 - a j ^ 8) < N ^ 8 := by
    intro i j h
    have e : a i ^ 8 - a j ^ 8 = (a i ^ 4 - a j ^ 4) * (a i ^ 4 + a j ^ 4) := by ring
    have hs' : S.projectedUnitValuation (a i ^ 4 + a j ^ 4) ≤ N ^ 4 :=
      le_trans (Valuation.map_add _ _ _) (max_le (hAFour i).le (hAFour j).le)
    rw [e, map_mul, show N ^ 8 = N ^ 4 * N ^ 4 by rw [← pow_add]]
    calc _ ≤ S.projectedUnitValuation (a i ^ 4 - a j ^ 4) * N ^ 4 := mul_le_mul_of_nonneg_left hs' zero_le'
      _ < N ^ 4 * N ^ 4 := mul_lt_mul_of_pos_right h (pow_pos hN 4)
  have h4 : ∀ i j, S.projectedUnitValuation (a i ^ 8 - a j ^ 8) < N ^ 8 → S.projectedUnitValuation (a i ^ 4 - a j ^ 4) < N ^ 4 := by
    intro i j h
    refine val_two_sub_le S.projectedUnitValuation h2 _ _ (N ^ 4) (hAFour i).le (hAFour j).le ?_
    have e1 : ∀ x : F, (x ^ 4) ^ 2 = x ^ 8 := fun x => by ring
    rw [e1, e1, ← pow_mul]
    exact h
  have h1 : ∀ i j, S.projectedUnitValuation (a i ^ 4 - a j ^ 4) < N ^ 4 → S.projectedUnitValuation (a i - a j) < N := fun i j h =>
    val_two_sub_lt S.projectedUnitValuation h2 _ _ N (imported_bound_spec i).le (imported_bound_spec j).le h
  have hBoth3 : ¬ (S.projectedUnitValuation (a 0 ^ 4 - a 1 ^ 4) < N ^ 4 ∧ S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) < N ^ 4) := by
    rintro ⟨hP, hR⟩
    apply hO
    have hThirtyLe : S.projectedUnitValuation (a 3 ^ 4 - a 0 ^ 4) < N ^ 4 := by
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
      · exact h1 3 0 hThirtyLe
    intro i j
    have e : a i - a j = (a i - a 0) - (a j - a 0) := by ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (hd i) (hd j))
  have hRewrite2 : ∀ k, ∃ σ : Fin 4 → Fin 4, kleinFourPermute k a = a ∘ σ := by
    intro k
    fin_cases k
    · exact ⟨id, rfl⟩
    · exact ⟨![1, 0, 3, 2], by funext i; fin_cases i <;> rfl⟩
    · exact ⟨![2, 3, 0, 1], by funext i; fin_cases i <;> rfl⟩
    · exact ⟨![3, 2, 1, 0], by funext i; fin_cases i <;> rfl⟩
  have hI := fun k => ext_scaled_deriv_val D S.projectedUnitValuation S.δ0 (kleinFourPermute k a) E N hPair hN
    (by obtain ⟨σ, hσ⟩ := hRewrite2 k; rw [hσ]; exact fun i => imported_bound_spec (σ i))
    (by obtain ⟨σ, hσ⟩ := hRewrite2 k; rw [hσ]; exact fun i j => hLabelBound (σ i) (σ j))
    (by rw [ext_scaled_coeff_val]; exact hmi k) (hrAux8 k).1 (hrAux8 k).2 (hCube k)
  have hPf : S.projectedUnitValuation (a 0 ^ 4 - a 1 ^ 4) = N ^ 4 := by
    by_contra hNonzero
    have hP := lt_of_le_of_ne (hle 0 1) hNonzero
    have hR : S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) = N ^ 4 := by
      by_contra hne'
      exact hBoth3 ⟨hP, lt_of_le_of_ne (hle 0 2) hne'⟩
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
    obtain ⟨hSecondProduct, rho_inv_mul_rho⟩ := (hI 2).1
      (by show S.projectedUnitValuation (a 2 ^ 4 - a 3 ^ 4) < N ^ 4; exact h23)
      (by show S.projectedUnitValuation (a 2 ^ 4 - a 0 ^ 4) = N ^ 4; rw [Valuation.map_sub_swap]; exact hR)
    obtain ⟨-, hBound2_2⟩ := (hI 3).1
      (by show S.projectedUnitValuation (a 3 ^ 4 - a 2 ^ 4) < N ^ 4; rw [Valuation.map_sub_swap]; exact h23)
      (by show S.projectedUnitValuation (a 3 ^ 4 - a 1 ^ 4) = N ^ 4; rw [Valuation.map_sub_swap]; exact h13)
    rw [ext_scaled_coeff_val] at m0 m1 rho_inv_mul_rho hBound2_2
    have hPP23Le : S.projectedUnitValuation (derivativeBracket D a 2 3) < E * N ^ 2 := q0
    have hInvBounds : S.projectedUnitValuation (derivativeBracket D a 0 1) < E * N ^ 2 := hSecondProduct
    apply ho.1
    refine ⟨(0, false), ?_⟩
    have hch : selectedColumn a (algebraMap K F z) (0, false) = a := rfl
    rw [hch]
    refine ext_scaled_disc_val D S.projectedUnitValuation S.δ0 a E N hPair hN imported_bound_spec hDiff2.ge (hMulLe33 0 1 hP) hInvBounds hPP23Le ?_
    intro k
    fin_cases k
    exacts [m0, m1, rho_inv_mul_rho, hBound2_2]
  have hTenBound : S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) = N ^ 4 := by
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
    obtain ⟨hFirstProduct, m1⟩ := (hI 1).2
      (by show S.projectedUnitValuation (a 1 ^ 4 - a 3 ^ 4) < N ^ 4; rw [Valuation.map_sub_swap]; exact h31)
      (by show S.projectedUnitValuation (a 1 ^ 4 - a 0 ^ 4) = N ^ 4; rw [Valuation.map_sub_swap]; exact hPf)
    obtain ⟨-, rho_inv_mul_rho⟩ := (hI 2).2
      (by show S.projectedUnitValuation (a 2 ^ 4 - a 0 ^ 4) < N ^ 4; rw [Valuation.map_sub_swap]; exact hR)
      (by show S.projectedUnitValuation (a 2 ^ 4 - a 3 ^ 4) = N ^ 4; exact h23)
    obtain ⟨-, hBound2_2⟩ := (hI 3).2
      (by show S.projectedUnitValuation (a 3 ^ 4 - a 1 ^ 4) < N ^ 4; exact h31)
      (by show S.projectedUnitValuation (a 3 ^ 4 - a 2 ^ 4) = N ^ 4; rw [Valuation.map_sub_swap]; exact h23)
    rw [ext_scaled_coeff_val] at m0 m1 rho_inv_mul_rho hBound2_2
    have hm : ∀ k, S.projectedUnitValuation (m768693 D S.δ0 a k) < E * N ^ 3 := by
      intro k
      fin_cases k
      exacts [m0, m1, rho_inv_mul_rho, hBound2_2]
    have hPP13 : S.projectedUnitValuation (derivativeBracket D a 1 3) < E * N ^ 2 := q0
    have hPP02Le : S.projectedUnitValuation (derivativeBracket D a 0 2) < E * N ^ 2 := hFirstProduct
    apply ho.1
    refine ⟨(1, false), ?_⟩
    have hch : selectedColumn a (algebraMap K F z) (1, false) = a ∘ ![0, 2, 1, 3] := by
      funext i
      fin_cases i <;> rfl
    rw [hch]
    have hσ : ∀ x : Fin 4, (![0, 2, 1, 3] : Fin 4 → Fin 4) (![0, 2, 1, 3] x) = x := by decide
    obtain ⟨-, hep⟩ := ext_scaled_root_val D S.projectedUnitValuation a _ hσ
    refine ext_scaled_disc_val D S.projectedUnitValuation S.δ0 _ E N hPair hN (fun i => imported_bound_spec _) (hep.trans hDiff2).ge
      (by show S.projectedUnitValuation (a 0 ^ 8 - a 2 ^ 8) < N ^ 8; exact hMulLe33 0 2 hR) hPP02Le hPP13 ?_
    intro k
    rw [ext_scaled_eval_val]
    exact hm _
  exact ⟨hPf, hTenBound⟩

theorem mul_lt_mul_bound_left {x y X Y : Γ} (hx : x ≤ X) (hy : y < Y) (hX : X ≠ 0) :
    x * y < X * Y :=
  lt_of_le_of_lt (mul_le_mul' hx le_rfl) (mul_lt_mul_of_pos_left hy (zero_lt_iff.2 hX))

theorem val_c_mul_lt {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) (N : Γ)
    (h : ∀ i, w (c i) = N) : n746359 w c = N := by
  unfold n746359
  simp only [h]
  exact Finset.sup_const Finset.univ_nonempty N

theorem val_c_mul_le {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) (N : Γ)
    (h : ∀ i, w (c i) = N) (hN : N ≠ 0) : e721402 w c = 1 := by
  unfold e721402
  rw [val_c_mul_lt w c N h, h 0, h 1, max_self, div_self hN]

theorem ext_eval_lt_one {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (hN : n746359 w a ≠ 0) (i j : Fin 4) :
    w (derivativeBracket D a i j) ≤ f670928 D w a * n746359 w a ^ 2 := by
  unfold f670928
  rw [div_mul_cancel₀ _ (pow_ne_zero 2 hN)]
  exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D a q.1 q.2)) (Finset.mem_univ (i, j))

theorem ext_eval_le_one {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (Y : Γ) (hN : n746359 w a ≠ 0)
    (h : ∀ i j, w (derivativeBracket D a i j) ≤ Y * n746359 w a ^ 2) : f670928 D w a ≤ Y := by
  unfold f670928
  rw [div_le_iff₀ (zero_lt_iff.2 (pow_ne_zero 2 hN))]
  exact Finset.sup_le fun q _ => h q.1 q.2

theorem ext_eval_eq_one {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a c : Fin 4 → F) (hN : n746359 w a ≠ 0)
    (hc : ∀ i, ∃ j, c i = a j) (i j : Fin 4) :
    w (derivativeBracket D c i j) ≤ f670928 D w a * n746359 w a ^ 2 := by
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

theorem val_x_add_eq {F : Type} [Field F] (w : Valuation F Γ) (x u : F) (N : Γ)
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
    (hM : M ≠ 0) (n A C P R : F) (hP : w P = M) (hAction : w (R - P) < M) (hAStep : w A ≤ T)
    (h2 : w (n * R - P * A) < T * M) (h3 : w (n * P - R * C) < T * M) :
    w (n - A) < T ∧ w (n - C) < T := by
  have hMBound : (0 : Γ) < M := zero_lt_iff.2 hM
  have hR : w R = M := by
    have e : R = P + (R - P) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [hP]; exact hAction), hP]
  have hn : w n ≤ T := by
    have h1 : w (n * R) ≤ T * M := by
      have e : n * R = (n * R - P * A) + P * A := by ring
      rw [e]
      refine Valuation.map_add_le _ h2.le ?_
      rw [map_mul, hP, mul_comm M]
      exact mul_le_mul' hAStep le_rfl
    rw [map_mul, hR] at h1
    exact (mul_le_mul_iff_of_pos_right hMBound).1 h1
  have hOff2 : w (n * (R - P)) < T * M := by
    rw [map_mul]; exact mul_lt_mul_bound_left hn hAction hT
  constructor
  · have e : P * (n - A) = (n * R - P * A) - n * (R - P) := by ring
    have h : w (P * (n - A)) < T * M := by rw [e]; exact Valuation.map_sub_lt _ h2 hOff2
    rw [map_mul, hP, mul_comm T M] at h
    exact (mul_lt_mul_iff_of_pos_left hMBound).1 h
  · have e : R * (n - C) = (n * P - R * C) + n * (R - P) := by ring
    have h : w (R * (n - C)) < T * M := by rw [e]; exact Valuation.map_add_lt _ h3 hOff2
    rw [map_mul, hR, mul_comm T M] at h
    exact (mul_lt_mul_iff_of_pos_left hMBound).1 h
theorem val_delta_mul_lt {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (ζ : F)
    (h2 : w 2 < 1) (hPow20 : (2 : F) ≠ 0) (hA : IsApproximateDerivation2 2 w δ) (hz : ζ ^ 8 = -1) :
    w (4 * δ ζ - ζ) < 1 := by
  have hWeightAux4 : (0 : Γ) < w 2 := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hPow20)
  have hmul : ∀ g h, w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h) := by
    intro g h; simpa only [Nat.cast_ofNat] using hA.mul g h
  have hAdd2 : ∀ g h, w (δ (g + h) - δ g - δ h) ≤ w 2 * max (w g) (w h) := by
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
  have hBasicBound : w (δ 1) ≤ w 2 := by
    have h := hmul 1 1
    rwa [show δ (1 * 1) - 1 * δ 1 - 1 * δ 1 = -δ 1 by rw [mul_one]; ring, Valuation.map_neg,
      map_one, mul_one, mul_one] at h
  have e1 := hmul (1 + ζ ^ 4) (1 + ζ ^ 4)
  rw [hIotaEq5, hs] at e1
  have e2 := hAdd2 1 (ζ ^ 4)
  rw [map_one, hι, max_self, mul_one] at e2
  have e3 := hmul 2 (ζ ^ 4)
  rw [hι, mul_one] at e3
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
    have hEstimate13 : w (2 * (1 + ζ ^ 4) * δ 1) ≤ w 2 * w 2 := by
      rw [map_mul, map_mul]
      calc w 2 * w (1 + ζ ^ 4) * w (δ 1) ≤ w 2 * 1 * w 2 :=
            mul_le_mul' (mul_le_mul' le_rfl hs1) hBasicBound
        _ = w 2 * w 2 := by rw [mul_one]
    have zilber_pink_of_orthogonal_to_both : w (ζ ^ 4 * (δ 2 - 2)) ≤ w 2 * w 2 := by rw [map_mul, hι, one_mul]; exact hpr
    exact Valuation.map_add_le _ (Valuation.map_sub_le _ (Valuation.map_sub_le _
      (Valuation.map_sub_le _ e3 e1) t2) hEstimate13) zilber_pink_of_orthogonal_to_both
  have hdi : w (δ (ζ ^ 4) - 1) ≤ w 2 := by
    rw [map_mul, map_mul, hι, mul_one] at hb
    exact (mul_le_mul_iff_of_pos_left hWeightAux4).1 hb
  have f1 := hmul ζ ζ
  simp only [hζ, mul_one] at f1
  have f2 := hmul (ζ * ζ) (ζ * ζ)
  rw [show ζ * ζ * (ζ * ζ) = ζ ^ 4 by ring] at f2
  simp only [map_mul, hζ, mul_one] at f2
  have hOneLeInv : w (1 - ζ ^ 4) < 1 := by
    rw [show 1 - ζ ^ 4 = 2 - (1 + ζ ^ 4) by ring]
    exact Valuation.map_sub_lt _ h2 hs0
  have hRatioLe5 : ζ ^ 3 * (4 * δ ζ - ζ) = (δ (ζ ^ 4) - 1) -
      (δ (ζ ^ 4) - ζ * ζ * δ (ζ * ζ) - ζ * ζ * δ (ζ * ζ)) -
      2 * (ζ * ζ) * (δ (ζ * ζ) - ζ * δ ζ - ζ * δ ζ) + (1 - ζ ^ 4) := by ring
  have hb2 : w (ζ ^ 3 * (4 * δ ζ - ζ)) < 1 := by
    rw [hRatioLe5]
    have t1 : w (δ (ζ ^ 4) - 1) < 1 := lt_of_le_of_lt hdi h2
    have t2 : w (δ (ζ ^ 4) - ζ * ζ * δ (ζ * ζ) - ζ * ζ * δ (ζ * ζ)) < 1 :=
      lt_of_le_of_lt f2 h2
    have hEstimate13 : w (2 * (ζ * ζ) * (δ (ζ * ζ) - ζ * δ ζ - ζ * δ ζ)) < 1 := by
      simp only [map_mul, hζ, mul_one]
      exact mul_lt_one_of_nonneg_of_lt_one_left zero_le' h2 (le_of_lt (lt_of_le_of_lt f1 h2))
    exact Valuation.map_add_lt _ (Valuation.map_sub_lt _ (Valuation.map_sub_lt _ t1 t2) hEstimate13) hOneLeInv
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

theorem ext_poly_root_lt {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (ζ : F) (hD : ∀ x, D (ζ * x) = ζ * D x) :
    m768693 D δ ![a 0, ζ * a 3, a 2, ζ * a 1] 0 =
      ζ ^ 2 * (-(m768693 D δ (kleinFourPermute 0 a) 0) - kleinFourPermute 0 a 2 * derivativeBracket D (kleinFourPermute 0 a) 1 3) -
      ζ * (derivativeBracket D a 1 3 * (a 2 * (4 * δ ζ - ζ)) +
        derivativeBracket D a 1 2 * (4 * (δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ)) +
        derivativeBracket D a 2 3 * (4 * (δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ))) := by
  simp [m768693, deletedRowDerivativeMinor, Matrix.det_fin_three, Fin.succAbove, kleinFourPermute, swapPairs3, derivativeBracket, hD]
  ring

theorem ext_poly_root_le {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (ζ : F) (hD : ∀ x, D (ζ * x) = ζ * D x) :
    m768693 D δ ![a 0, ζ * a 3, a 2, ζ * a 1] 1 =
      ζ * (m768693 D δ (kleinFourPermute 3 a) 0 - kleinFourPermute 3 a 2 * derivativeBracket D (kleinFourPermute 3 a) 1 3) +
      derivativeBracket D a 0 2 * (a 1 * (4 * δ ζ - ζ) + 4 * (δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ)) := by
  simp [m768693, deletedRowDerivativeMinor, Matrix.det_fin_three, Fin.succAbove, kleinFourPermute, swapPairs3, derivativeBracket, hD]
  ring

theorem ext_poly_root_eq {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (ζ : F) (hD : ∀ x, D (ζ * x) = ζ * D x) :
    m768693 D δ ![a 0, ζ * a 3, a 2, ζ * a 1] 2 =
      ζ ^ 2 * (-(m768693 D δ (kleinFourPermute 2 a) 0) - kleinFourPermute 2 a 2 * derivativeBracket D (kleinFourPermute 2 a) 1 3) +
      ζ * (derivativeBracket D a 1 3 * (a 0 * (4 * δ ζ - ζ)) +
        derivativeBracket D a 1 0 * (4 * (δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ)) +
        derivativeBracket D a 0 3 * (4 * (δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ))) := by
  simp [m768693, deletedRowDerivativeMinor, Matrix.det_fin_three, Fin.succAbove, kleinFourPermute, swapPairs3, derivativeBracket, hD]
  ring

theorem ext_poly_root_ne {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (ζ : F) (hD : ∀ x, D (ζ * x) = ζ * D x) :
    m768693 D δ ![a 0, ζ * a 3, a 2, ζ * a 1] 3 =
      ζ * (m768693 D δ (kleinFourPermute 1 a) 0 - kleinFourPermute 1 a 2 * derivativeBracket D (kleinFourPermute 1 a) 1 3) -
      derivativeBracket D a 0 2 * (a 3 * (4 * δ ζ - ζ) + 4 * (δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ)) := by
  simp [m768693, deletedRowDerivativeMinor, Matrix.det_fin_three, Fin.succAbove, kleinFourPermute, swapPairs3, derivativeBracket, hD]
  ring

theorem step_poly_root_bound (hHeightEstimates : DyadicOcticApproximationBounds) (hCBound : Choice) (hCAux7 : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X)
    (ho : IsSelectionBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.projectedUnitValuation a ^ 4)
    (hO : ¬ ∀ i j, S.projectedUnitValuation (a i - a j) < n746359 S.projectedUnitValuation a)
    (hNondeg : ∀ i j, i ≠ j → max (S.projectedUnitValuation (a i)) (S.projectedUnitValuation (a j)) = n746359 S.projectedUnitValuation a)
    (hX : X = f670928 D S.projectedUnitValuation a ^ 2) (hjm : normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a ≤ f670928 D S.projectedUnitValuation a)
    (hUnit : ∀ k, chartBound5 D S.projectedUnitValuation S.δ0 (kleinFourPermute k a) ≤ S.projectedUnitValuation 2 * f670928 D S.projectedUnitValuation a ^ 2)
    (imported_bound_spec : ∀ i, S.projectedUnitValuation (a i) = n746359 S.projectedUnitValuation a)
    (hrAux8 : ∀ k, S.projectedUnitValuation (m768693 D S.δ0 (kleinFourPermute k a) 0 ^ 2 +
        (kleinFourPermute k a 2 * derivativeBracket D (kleinFourPermute k a) 1 3) * (kleinFourPermute k a 1 * derivativeBracket D (kleinFourPermute k a) 2 3)) <
          f670928 D S.projectedUnitValuation a ^ 2 * n746359 S.projectedUnitValuation a ^ 6 ∧
      S.projectedUnitValuation (m768693 D S.δ0 (kleinFourPermute k a) 0 * (kleinFourPermute k a 0 ^ 4 - kleinFourPermute k a 2 ^ 4) -
        (kleinFourPermute k a 0 ^ 4 - kleinFourPermute k a 1 ^ 4) * (kleinFourPermute k a 2 * derivativeBracket D (kleinFourPermute k a) 1 3)) <
          f670928 D S.projectedUnitValuation a * n746359 S.projectedUnitValuation a ^ 7)
    (hCube : ∀ k, S.projectedUnitValuation (m768693 D S.δ0 (kleinFourPermute k a) 0 * (kleinFourPermute k a 0 ^ 4 - kleinFourPermute k a 1 ^ 4) -
        (kleinFourPermute k a 0 ^ 4 - kleinFourPermute k a 2 ^ 4) * (kleinFourPermute k a 1 * derivativeBracket D (kleinFourPermute k a) 2 3)) <
          f670928 D S.projectedUnitValuation a * n746359 S.projectedUnitValuation a ^ 7) :
    S.projectedUnitValuation (a 1 ^ 4 - a 2 ^ 4) = n746359 S.projectedUnitValuation a ^ 4 := by
  set w := S.projectedUnitValuation with hw
  set δ := S.δ0 with hδ
  set ζ : F := algebraMap K F z with hZetaDef2
  set N := n746359 w a with hNSpec
  set E := f670928 D w a with hEEq
  have h2 : w 2 < 1 := by simpa only [Nat.cast_ofNat] using S.small
  have hPow20 : (2 : F) ≠ 0 := by
    have h : algebraMap K F 2 ≠ 0 := (map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  have hNonneg : IsApproximateDerivation2 2 w δ := S.alpha_grade_zero_projection
  have hZetaPowEight : ζ ^ 8 = -1 := by rw [hZetaDef2, ← map_pow, hz, map_neg, map_one]
  have hζ : w ζ = 1 := by
    have hMulLe33 : w ζ ^ 8 = 1 ^ 8 := by rw [← map_pow, hZetaPowEight, Valuation.map_neg, map_one, one_pow]
    exact pow_left_injective (by norm_num) hMulLe33
  have hDerivAlg : ∀ x, D (ζ * x) = ζ * D x := by
    intro x
    rw [Derivation.leibniz, hZetaDef2, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul]
  have hN : N ≠ 0 := by rw [← imported_bound_spec 0]; exact (Valuation.ne_zero_iff w).2 (hs.ne 0)
  have hLabelBound : ∀ i j, w (derivativeBracket D a i j) ≤ E * N ^ 2 := ext_eval_lt_one D w a hN
  have hE : E ≠ 0 := by
    intro h0
    have h := hLabelBound 0 1
    rw [h0, zero_mul] at h
    exact hs.exists_nondegenerate_index 0 1 (by decide) ((Valuation.zero_iff w).1 (le_antisymm h zero_le'))
  have hT : E * N ^ 3 ≠ 0 := mul_ne_zero hE (pow_ne_zero 3 hN)
  have hNCubeLe : E * N ^ 3 = N * (E * N ^ 2) := by rw [mul_left_comm, ← pow_succ']
  have hFourLeOne : w (a 1 ^ 4 - a 2 ^ 4) ≤ N ^ 4 :=
    Valuation.map_sub_le _ (le_of_eq (by rw [map_pow, imported_bound_spec 1]))
      (le_of_eq (by rw [map_pow, imported_bound_spec 2]))
  by_contra hNonzero
  have hlt : w (a 1 ^ 4 - a 2 ^ 4) < N ^ 4 := lt_of_le_of_ne hFourLeOne hNonzero
  obtain ⟨hPair2, hNondeg9⟩ := step_scaled_bound hHeightEstimates hCBound hCAux7 D S a z X hz hs ht ho hA hB hO hNondeg hX
    hjm hUnit imported_bound_spec hrAux8 hCube
  have hEightLower : (0 : Γ) < N ^ 8 := zero_lt_iff.2 (pow_ne_zero _ hN)
  have hsq : w ((a 1 ^ 4 - a 2 ^ 4) ^ 2) < N ^ 8 := by
    rw [map_pow, show N ^ 8 = (N ^ 4) ^ 2 by rw [← pow_mul]]
    exact pow_lt_pow_left₀ hlt zero_le' two_ne_zero
  have hSlotAdd : ∀ x y : F, w x = N → w y = N → w (2 * (x ^ 4 * y ^ 4)) < N ^ 8 := by
    intro x y hx hy
    rw [map_mul, map_mul, map_pow, map_pow, hx, hy, ← pow_add]
    calc w 2 * N ^ (4 + 4) < 1 * N ^ (4 + 4) := mul_lt_mul_of_pos_right h2 hEightLower
      _ = N ^ 8 := one_mul _
  have hSumBound33 : w (a 1 ^ 8 + a 2 ^ 8) < N ^ 8 := by
    rw [show a 1 ^ 8 + a 2 ^ 8 = (a 1 ^ 4 - a 2 ^ 4) ^ 2 + 2 * (a 1 ^ 4 * a 2 ^ 4) by ring]
    exact Valuation.map_add_lt _ hsq (hSlotAdd _ _ (imported_bound_spec 1) (imported_bound_spec 2))
  have hLt03 : w (a 0 ^ 4 - a 3 ^ 4) < N ^ 4 := by
    have e : (a 0 ^ 4 - a 3 ^ 4) ^ 2 =
        (a 1 ^ 4 - a 2 ^ 4) ^ 2 + 2 * (a 1 ^ 4 * a 2 ^ 4) - 2 * (a 0 ^ 4 * a 3 ^ 4) := by
      linear_combination hs.eq
    have h : w ((a 0 ^ 4 - a 3 ^ 4) ^ 2) < N ^ 8 := by
      rw [e]
      exact Valuation.map_sub_lt _ (Valuation.map_add_lt _ hsq (hSlotAdd _ _ (imported_bound_spec 1) (imported_bound_spec 2)))
        (hSlotAdd _ _ (imported_bound_spec 0) (imported_bound_spec 3))
    rw [map_pow, show N ^ 8 = (N ^ 4) ^ 2 by rw [← pow_mul]] at h
    exact lt_of_pow_lt_pow_left₀ 2 zero_le' h
  have h23 : w (a 2 ^ 4 - a 3 ^ 4) = N ^ 4 := by
    have hl : w (a 0 ^ 4 - a 3 ^ 4) < w (a 0 ^ 4 - a 2 ^ 4) := by rw [hNondeg9]; exact hLt03
    rw [show a 2 ^ 4 - a 3 ^ 4 = (a 0 ^ 4 - a 3 ^ 4) - (a 0 ^ 4 - a 2 ^ 4) by ring,
      w.map_sub_eq_of_lt_right hl, hNondeg9]
  have hPBound4 : ∀ levelStepCount : Fin 4, w (kleinFourPermute levelStepCount a 0 ^ 4 - kleinFourPermute levelStepCount a 1 ^ 4) = N ^ 4 := by
    intro levelStepCount
    fin_cases levelStepCount <;> simp [kleinFourPermute, swapPairs3] <;>
      first | exact hPair2 | exact h23 | (rw [Valuation.map_sub_swap]; exact hPair2) |
        (rw [Valuation.map_sub_swap]; exact h23)
  have hPermDiffBound : ∀ levelStepCount : Fin 4, w ((kleinFourPermute levelStepCount a 0 ^ 4 - kleinFourPermute levelStepCount a 2 ^ 4) -
      (kleinFourPermute levelStepCount a 0 ^ 4 - kleinFourPermute levelStepCount a 1 ^ 4)) < N ^ 4 := by
    intro levelStepCount
    rw [show ∀ x y t : F, (x - t) - (x - y) = y - t from fun x y t => by ring]
    fin_cases levelStepCount <;> simp [kleinFourPermute, swapPairs3] <;>
      first | exact hlt | exact hLt03 | (rw [Valuation.map_sub_swap]; exact hlt) |
        (rw [Valuation.map_sub_swap]; exact hLt03)
  have hkLe : ∀ levelStepCount i, w (kleinFourPermute levelStepCount a i) = N := by
    intro levelStepCount i
    obtain ⟨j, hj⟩ := quartic_coeff_swap_eq a levelStepCount i
    rw [hj]; exact imported_bound_spec j
  have hComboRelation : ∀ levelStepCount i j, w (derivativeBracket D (kleinFourPermute levelStepCount a) i j) ≤ E * N ^ 2 := fun levelStepCount =>
    ext_eval_eq_one D w a (kleinFourPermute levelStepCount a) hN (quartic_coeff_swap_eq a levelStepCount)
  have hPowEstimate : ∀ levelStepCount, w (kleinFourPermute levelStepCount a 2 * derivativeBracket D (kleinFourPermute levelStepCount a) 1 3) ≤ E * N ^ 3 := fun levelStepCount =>
    val_x_add_le w _ _ N E (hkLe levelStepCount 2) (hComboRelation levelStepCount 1 3)
  have hrel : ∀ levelStepCount, w (m768693 D δ (kleinFourPermute levelStepCount a) 0 - kleinFourPermute levelStepCount a 2 * derivativeBracket D (kleinFourPermute levelStepCount a) 1 3) <
      E * N ^ 3 ∧ w (m768693 D δ (kleinFourPermute levelStepCount a) 0 - kleinFourPermute levelStepCount a 1 * derivativeBracket D (kleinFourPermute levelStepCount a) 2 3) <
      E * N ^ 3 := by
    intro levelStepCount
    have hSeven : E * N ^ 7 = E * N ^ 3 * N ^ 4 := by rw [mul_assoc, ← pow_add]
    have h2' := (hrAux8 levelStepCount).2
    have hTLe := hCube levelStepCount
    rw [hSeven] at h2' hTLe
    exact val_T_pow_bound w (E * N ^ 3) (N ^ 4) hT (pow_ne_zero _ hN) _ _ _ _ _ (hPBound4 levelStepCount)
      (hPermDiffBound levelStepCount) (hPowEstimate levelStepCount) h2' hTLe
  have hCombo12Lt : w (derivativeBracket D a 1 2) < E * N ^ 2 := by
    obtain ⟨hCoeffAux16, hMapNe2⟩ := hrel 0
    have e : a 3 * derivativeBracket D a 1 2 =
        (m768693 D δ (kleinFourPermute 0 a) 0 - kleinFourPermute 0 a 1 * derivativeBracket D (kleinFourPermute 0 a) 2 3) -
        (m768693 D δ (kleinFourPermute 0 a) 0 - kleinFourPermute 0 a 2 * derivativeBracket D (kleinFourPermute 0 a) 1 3) := by
      simp only [kleinFourPermute, derivativeBracket, Matrix.cons_val_zero]; ring
    have h : w (a 3 * derivativeBracket D a 1 2) < E * N ^ 3 := by
      rw [e]; exact Valuation.map_sub_lt _ hMapNe2 hCoeffAux16
    rw [map_mul, imported_bound_spec 3, hNCubeLe] at h
    exact (mul_lt_mul_iff_of_pos_left (zero_lt_iff.2 hN)).1 h
  have hCombo03Lt : w (derivativeBracket D a 0 3) < E * N ^ 2 := by
    obtain ⟨hA1, hOneLe2⟩ := hrel 1
    have e : a 2 * derivativeBracket D a 0 3 =
        (m768693 D δ (kleinFourPermute 1 a) 0 - kleinFourPermute 1 a 1 * derivativeBracket D (kleinFourPermute 1 a) 2 3) -
        (m768693 D δ (kleinFourPermute 1 a) 0 - kleinFourPermute 1 a 2 * derivativeBracket D (kleinFourPermute 1 a) 1 3) := by
      simp [kleinFourPermute, derivativeBracket]; ring
    have h : w (a 2 * derivativeBracket D a 0 3) < E * N ^ 3 := by
      rw [e]; exact Valuation.map_sub_lt _ hOneLe2 hA1
    rw [map_mul, imported_bound_spec 2, hNCubeLe] at h
    exact (mul_lt_mul_iff_of_pos_left (zero_lt_iff.2 hN)).1 h
  have hu : w (4 * δ ζ - ζ) < 1 := val_delta_mul_lt w δ ζ h2 hPow20 hNonneg hZetaPowEight
  have hr1 : w (4 * (δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ)) < N := by
    rw [← imported_bound_spec 1]
    exact val_delta_mul_le w δ ζ (a 1) h2 hNonneg hζ (by rw [imported_bound_spec 1]; exact hN)
  have hThreeAux : w (4 * (δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ)) < N := by
    rw [← imported_bound_spec 3]
    exact val_delta_mul_le w δ ζ (a 3) h2 hNonneg hζ (by rw [imported_bound_spec 3]; exact hN)
  have hau : ∀ i, w (a i * (4 * δ ζ - ζ)) < N := fun i =>
    val_x_add_eq w _ _ N hN (imported_bound_spec i) hu
  have scaleChain : ∀ x y : F, w x ≤ E * N ^ 2 → w y < N → w (x * y) < E * N ^ 3 :=
    fun x y => val_x_add_lt w x y N E hE hN
  have hz2 : ∀ x : F, w (ζ ^ 2 * x) = w x := fun x => by rw [map_mul, map_pow, hζ, one_pow, one_mul]
  have hLt : ∀ x : F, w (ζ * x) = w x := fun x => by rw [map_mul, hζ, one_mul]
  have hm0 : w (m768693 D δ ![a 0, ζ * a 3, a 2, ζ * a 1] 0) < E * N ^ 3 := by
    rw [ext_poly_root_lt D δ a ζ hDerivAlg]
    refine Valuation.map_sub_lt _ ?_ ?_
    · rw [hz2]; exact val_nsmul_le w _ _ _ h2 hT (hrel 0).1 (hPowEstimate 0)
    · rw [hLt]
      exact Valuation.map_add_lt _ (Valuation.map_add_lt _ (scaleChain _ _ (hLabelBound 1 3) (hau 2))
        (scaleChain _ _ (hLabelBound 1 2) hThreeAux)) (scaleChain _ _ (hLabelBound 2 3) hr1)
  have hm1 : w (m768693 D δ ![a 0, ζ * a 3, a 2, ζ * a 1] 1) < E * N ^ 3 := by
    rw [ext_poly_root_le D δ a ζ hDerivAlg]
    refine Valuation.map_add_lt _ ?_ ?_
    · rw [hLt]; exact (hrel 3).1
    · exact scaleChain _ _ (hLabelBound 0 2) (Valuation.map_add_lt _ (hau 1) hr1)
  have hHalfBound : w (m768693 D δ ![a 0, ζ * a 3, a 2, ζ * a 1] 2) < E * N ^ 3 := by
    rw [ext_poly_root_eq D δ a ζ hDerivAlg]
    refine Valuation.map_add_lt _ ?_ ?_
    · rw [hz2]; exact val_nsmul_le w _ _ _ h2 hT (hrel 2).1 (hPowEstimate 2)
    · rw [hLt]
      exact Valuation.map_add_lt _ (Valuation.map_add_lt _ (scaleChain _ _ (hLabelBound 1 3) (hau 0))
        (scaleChain _ _ (hLabelBound 1 0) hThreeAux)) (scaleChain _ _ (hLabelBound 0 3) hr1)
  have hCubeLe : w (m768693 D δ ![a 0, ζ * a 3, a 2, ζ * a 1] 3) < E * N ^ 3 := by
    rw [ext_poly_root_ne D δ a ζ hDerivAlg]
    refine Valuation.map_sub_lt _ ?_ ?_
    · rw [hLt]; exact (hrel 1).1
    · exact scaleChain _ _ (hLabelBound 0 2) (Valuation.map_add_lt _ (hau 3) hThreeAux)
  apply ho.1
  refine ⟨(2, false), ?_⟩
  have hch : selectedColumn a ζ (2, false) = ![a 0, ζ * a 3, a 2, ζ * a 1] := rfl
  rw [hch]
  set b : Fin 4 → F := ![a 0, ζ * a 3, a 2, ζ * a 1] with hbDef
  have hbAux : ∀ i, w (b i) = N := by
    intro i
    fin_cases i <;> simp [hbDef, hLt, imported_bound_spec]
  have hScaleEq : n746359 w b = N := val_c_mul_lt w b N hbAux
  have hem : e721402 w b = 1 := val_c_mul_le w b N hbAux hN
  have hMaxSwap : ∀ i, w (swapPairs3 b i) = N := by
    intro i
    fin_cases i <;> simp [swapPairs3, hbAux]
  have hDAux3 : ∀ i, D ((![1, ζ, 1, ζ] : Fin 4 → F) i) = 0 := by
    intro i
    fin_cases i <;> simp [hZetaDef2]
  have hc1 : ∀ i, w ((![1, ζ, 1, ζ] : Fin 4 → F) i) = 1 := by
    intro i
    fin_cases i <;> simp [hζ]
  have hInvol4 : ∀ i, (![0, 3, 2, 1] : Fin 4 → Fin 4) ((![0, 3, 2, 1] : Fin 4 → Fin 4) i) = i := by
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
    rw [hbf, ext_coeff_swap_val D a _ _ hDAux3, map_mul, map_mul, hc1, hc1, one_mul, one_mul]
  have hComboLe : ∀ i j, w (derivativeBracket D b i j) ≤ f670928 D w b * N ^ 2 := by
    intro i j
    rw [← hScaleEq]
    exact ext_eval_lt_one D w b (by rw [hScaleEq]; exact hN) i j
  have hEstimateAux : E ≤ f670928 D w b := by
    refine ext_eval_le_one D w a (f670928 D w b) hN fun i j => ?_
    have h := hComboLe ((![0, 3, 2, 1] : Fin 4 → Fin 4) i) ((![0, 3, 2, 1] : Fin 4 → Fin 4) j)
    rwa [hwb, hInvol4, hInvol4] at h
  have hnn : o153732 D w b < f670928 D w b := by
    unfold o153732
    rw [hScaleEq, div_lt_iff₀ (zero_lt_iff.2 (pow_ne_zero 2 hN)), hwb, hwb]
    have h21 : w (derivativeBracket D a 2 1) = w (derivativeBracket D a 1 2) := by
      rw [show derivativeBracket D a 2 1 = -derivativeBracket D a 1 2 by unfold derivativeBracket; ring, Valuation.map_neg]
    refine max_lt ?_ ?_
    · exact lt_of_lt_of_le (show w (derivativeBracket D a 0 3) < E * N ^ 2 from hCombo03Lt) (mul_le_mul' hEstimateAux le_rfl)
    · refine lt_of_lt_of_le ?_ (mul_le_mul' hEstimateAux le_rfl)
      show w (derivativeBracket D a 2 1) < E * N ^ 2
      rw [h21]; exact hCombo12Lt
  have hDominance : normalizedCubicMinorSup D w δ b < f670928 D w b := by
    refine lt_of_lt_of_le ?_ hEstimateAux
    unfold normalizedCubicMinorSup
    rw [Finset.sup_lt_iff (lt_of_le_of_lt bot_le (zero_lt_iff.2 hE))]
    intro k _
    unfold normalizedCubicMinor
    rw [hScaleEq, div_lt_iff₀ (zero_lt_iff.2 (pow_ne_zero 3 hN))]
    fin_cases k
    · exact hm0
    · exact hm1
    · exact hHalfBound
    · exact hCubeLe
  unfold IsAdmissibleBlock
  rw [if_neg (by rw [hem]; exact lt_irrefl 1)]
  refine ⟨val_c_mul_le w (swapPairs3 b) N hMaxSwap hN, ?_, hnn, hDominance⟩
  unfold o097893
  rw [hScaleEq, div_lt_one₀ hEightLower]
  have hbe : octicDifference b = a 1 ^ 8 + a 2 ^ 8 := by
    show a 0 ^ 8 - (ζ * a 3) ^ 8 = a 1 ^ 8 + a 2 ^ 8
    rw [mul_pow, hZetaPowEight]
    linear_combination hs.eq
  rw [hbe]
  exact hSumBound33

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

theorem val_two_add_lt {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1)
    {X Q y : F} {M : Γ} (hM : M ≠ 0) (hQ : w Q = M ^ 4) (hy : w y ≤ M ^ 8)
    (hX : X - Q ^ 2 = 2 * y) : w X = M ^ 8 := by
  have hQBound : w (Q ^ 2) = M ^ 8 := by rw [map_pow, hQ, ← pow_mul]
  rw [← hQBound]
  apply Valuation.map_eq_of_sub_lt
  rw [hX, hQBound]
  exact val_two_add_le w h2 hy (pow_ne_zero _ hM)

theorem val_inv_le_of {F : Type} [Field F] (w : Valuation F Γ) {x y U V e : F}
    {M E : Γ} (hU : w U = M) (hV : w V = M) (hM : M ≠ 0)
    (hs : w (x * U - y * V) < E * M) (hx : w (x - e * V) < E) : w (y - e * U) < E := by
  have auxiliaryBlockCompatibility : V * (y - e * U) = U * (x - e * V) - (x * U - y * V) := by ring
  have h1 : w (U * (x - e * V)) < M * E := by
    rw [map_mul, hU]; exact mul_lt_mul_of_pos_left hx (zero_lt_iff.mpr hM)
  have h2 : w (V * (y - e * U)) < M * E := by
    rw [auxiliaryBlockCompatibility]; exact Valuation.map_sub_lt _ h1 (by rw [mul_comm M E]; exact hs)
  rw [map_mul, hV] at h2
  exact lt_of_mul_lt_mul_ne_zero (by simpa using h2) hM

theorem val_two_pow_le {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1)
    {x e U : F} {E : Γ} (hE : E ≠ 0) (he : w e * w U ≤ E) (hx : w (x - e * U) < E) :
    w (-x - e * U) < E := by
  have auxiliaryBlockCompatibility : -x - e * U = -(x - e * U) - 2 * (e * U) := by ring
  rw [auxiliaryBlockCompatibility]
  refine Valuation.map_sub_lt _ (by rw [Valuation.map_neg]; exact hx) ?_
  exact val_two_add_le w h2 (by rw [map_mul]; exact he) hE

theorem val_two_pow_lt {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1)
    {x y e uniformly_approximable_translates generalPosition_apply hCoordMem : F} {E : Γ} (hE : E ≠ 0) (he : w e * w generalPosition_apply ≤ E)
    (hx : w (x - e * (uniformly_approximable_translates + generalPosition_apply)) < E) (hy : w (y - e * (generalPosition_apply + hCoordMem)) < E) :
    w (x + y - e * (uniformly_approximable_translates + hCoordMem)) < E := by
  have auxiliaryBlockCompatibility : x + y - e * (uniformly_approximable_translates + hCoordMem) =
      (x - e * (uniformly_approximable_translates + generalPosition_apply)) + (y - e * (generalPosition_apply + hCoordMem)) + 2 * (e * generalPosition_apply) := by ring
  rw [auxiliaryBlockCompatibility]
  exact Valuation.map_add_lt _ (Valuation.map_add_lt _ hx hy)
    (val_two_add_le w h2 (by rw [map_mul]; exact he) hE)

theorem val_two_pow_eq {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1)
    (x0 x1 scaled_C_zero_add_beta_le_C_zero_aux cubic_constant_bound_le_n hPP13 hPP23Le n : F) {N E : Γ} (hN : N ≠ 0) (hE : E ≠ 0)
    (hx0 : w x0 = N) (hx1 : w x1 = N) (hx2 : w scaled_C_zero_add_beta_le_C_zero_aux = N) (hx3 : w cubic_constant_bound_le_n = N)
    (heq : x0 ^ 8 + cubic_constant_bound_le_n ^ 8 = x1 ^ 8 + scaled_C_zero_add_beta_le_C_zero_aux ^ 8)
    (hComboSwap13 : w hPP13 ≤ E * N ^ 2) (hPair23 : w hPP23Le ≤ E * N ^ 2)
    (h1 : w (n * (x0 ^ 4 - scaled_C_zero_add_beta_le_C_zero_aux ^ 4) - (x0 ^ 4 - x1 ^ 4) * (scaled_C_zero_add_beta_le_C_zero_aux * hPP13)) < E * N ^ 7)
    (h3 : w (n * (x0 ^ 4 - x1 ^ 4) - (x0 ^ 4 - scaled_C_zero_add_beta_le_C_zero_aux ^ 4) * (x1 * hPP23Le)) < E * N ^ 7) :
    w (hPP13 / (x1 * cubic_constant_bound_le_n) * (scaled_C_zero_add_beta_le_C_zero_aux ^ 8 + cubic_constant_bound_le_n ^ 8) - hPP23Le / (scaled_C_zero_add_beta_le_C_zero_aux * cubic_constant_bound_le_n) * (x1 ^ 8 + cubic_constant_bound_le_n ^ 8)) <
      E * N ^ 8 := by
  have hNonzero : ∀ {x : F}, w x = N → x ≠ 0 := fun hx h0 => hN (by rw [← hx, h0, map_zero])
  have h4 : ∀ {x : F}, w x = N → w (x ^ 4) = N ^ 4 := fun hx => by rw [map_pow, hx]
  have hMulLe33 : ∀ {x : F}, w x = N → w (x ^ 8) = N ^ 8 := fun hx => by rw [map_pow, hx]
  have hm : ∀ {x y : F}, w x = N → w y = N → w (x ^ 4 * y ^ 4) = N ^ 8 := fun hx hy => by
    rw [map_mul, h4 hx, h4 hy, ← pow_add]
  have hP : w (x0 ^ 4 - x1 ^ 4) ≤ N ^ 4 := Valuation.map_sub_le _ (h4 hx0).le (h4 hx1).le
  have hR : w (x0 ^ 4 - scaled_C_zero_add_beta_le_C_zero_aux ^ 4) ≤ N ^ 4 := Valuation.map_sub_le _ (h4 hx0).le (h4 hx2).le
  have hYBound : w (x0 ^ 4 * x1 ^ 4 + cubic_constant_bound_le_n ^ 8 - x1 ^ 8) ≤ N ^ 8 :=
    Valuation.map_sub_le _ (Valuation.map_add_le _ (hm hx0 hx1).le (hMulLe33 hx3).le) (hMulLe33 hx1).le
  have hYAux : w (x0 ^ 4 * scaled_C_zero_add_beta_le_C_zero_aux ^ 4 + cubic_constant_bound_le_n ^ 8 - scaled_C_zero_add_beta_le_C_zero_aux ^ 8) ≤ N ^ 8 :=
    Valuation.map_sub_le _ (Valuation.map_add_le _ (hm hx0 hx2).le (hMulLe33 hx3).le) (hMulLe33 hx2).le
  have hA : w (scaled_C_zero_add_beta_le_C_zero_aux * hPP13) ≤ E * N ^ 3 := by
    rw [map_mul, hx2]
    calc N * w hPP13 ≤ N * (E * N ^ 2) := mul_le_mul' (le_refl N) hComboSwap13
      _ = E * N ^ 3 := by rw [mul_left_comm, ← pow_succ']
  have hC : w (x1 * hPP23Le) ≤ E * N ^ 3 := by
    rw [map_mul, hx1]
    calc N * w hPP23Le ≤ N * (E * N ^ 2) := mul_le_mul' (le_refl N) hPair23
      _ = E * N ^ 3 := by rw [mul_left_comm, ← pow_succ']
  have hDataZ : w (scaled_C_zero_add_beta_le_C_zero_aux * hPP13 * (x0 ^ 4 * x1 ^ 4 + cubic_constant_bound_le_n ^ 8 - x1 ^ 8) -
      x1 * hPP23Le * (x0 ^ 4 * scaled_C_zero_add_beta_le_C_zero_aux ^ 4 + cubic_constant_bound_le_n ^ 8 - scaled_C_zero_add_beta_le_C_zero_aux ^ 8)) ≤ E * N ^ 11 := by
    have hPowEq : E * N ^ 3 * N ^ 8 = E * N ^ 11 := by rw [mul_assoc, ← pow_add]
    apply Valuation.map_sub_le
    · rw [map_mul, ← hPowEq]; exact mul_le_mul' hA hYBound
    · rw [map_mul, ← hPowEq]; exact mul_le_mul' hC hYAux
  have hPowEq : N ^ 4 * (E * N ^ 7) = E * N ^ 11 := by rw [mul_left_comm, ← pow_add]
  have hEBound2 : E * N ^ 11 ≠ 0 := mul_ne_zero hE (pow_ne_zero _ hN)
  have hX : w (scaled_C_zero_add_beta_le_C_zero_aux * hPP13 * (scaled_C_zero_add_beta_le_C_zero_aux ^ 8 + cubic_constant_bound_le_n ^ 8) - x1 * hPP23Le * (x1 ^ 8 + cubic_constant_bound_le_n ^ 8)) < E * N ^ 11 := by
    have auxiliaryBlockCompatibility : scaled_C_zero_add_beta_le_C_zero_aux * hPP13 * (scaled_C_zero_add_beta_le_C_zero_aux ^ 8 + cubic_constant_bound_le_n ^ 8) - x1 * hPP23Le * (x1 ^ 8 + cubic_constant_bound_le_n ^ 8) =
        -(x0 ^ 4 - x1 ^ 4) * (n * (x0 ^ 4 - scaled_C_zero_add_beta_le_C_zero_aux ^ 4) - (x0 ^ 4 - x1 ^ 4) * (scaled_C_zero_add_beta_le_C_zero_aux * hPP13)) +
        (x0 ^ 4 - scaled_C_zero_add_beta_le_C_zero_aux ^ 4) * (n * (x0 ^ 4 - x1 ^ 4) - (x0 ^ 4 - scaled_C_zero_add_beta_le_C_zero_aux ^ 4) * (x1 * hPP23Le)) +
        2 * (scaled_C_zero_add_beta_le_C_zero_aux * hPP13 * (x0 ^ 4 * x1 ^ 4 + cubic_constant_bound_le_n ^ 8 - x1 ^ 8) -
          x1 * hPP23Le * (x0 ^ 4 * scaled_C_zero_add_beta_le_C_zero_aux ^ 4 + cubic_constant_bound_le_n ^ 8 - scaled_C_zero_add_beta_le_C_zero_aux ^ 8)) := by
      linear_combination (x1 * hPP23Le - scaled_C_zero_add_beta_le_C_zero_aux * hPP13) * heq
    rw [auxiliaryBlockCompatibility]
    refine Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ ?_) (val_two_add_le w h2 hDataZ hEBound2)
    · rw [map_mul, Valuation.map_neg, ← hPowEq]
      exact mul_lt_mul_of_le_lt_ne hP h1 (pow_ne_zero _ hN)
    · rw [map_mul, ← hPowEq]
      exact mul_lt_mul_of_le_lt_ne hR h3 (pow_ne_zero _ hN)
  have hDivEq2 : (hPP13 / (x1 * cubic_constant_bound_le_n) * (scaled_C_zero_add_beta_le_C_zero_aux ^ 8 + cubic_constant_bound_le_n ^ 8) - hPP23Le / (scaled_C_zero_add_beta_le_C_zero_aux * cubic_constant_bound_le_n) * (x1 ^ 8 + cubic_constant_bound_le_n ^ 8)) *
      (x1 * scaled_C_zero_add_beta_le_C_zero_aux * cubic_constant_bound_le_n) = scaled_C_zero_add_beta_le_C_zero_aux * hPP13 * (scaled_C_zero_add_beta_le_C_zero_aux ^ 8 + cubic_constant_bound_le_n ^ 8) - x1 * hPP23Le * (x1 ^ 8 + cubic_constant_bound_le_n ^ 8) := by
    field_simp [hNonzero hx1, hNonzero hx2, hNonzero hx3]
  have hPowBound : w (x1 * scaled_C_zero_add_beta_le_C_zero_aux * cubic_constant_bound_le_n) = N ^ 3 := by
    rw [map_mul, map_mul, hx1, hx2, hx3, pow_three, mul_assoc]
  rw [← hDivEq2, map_mul, hPowBound] at hX
  apply lt_of_mul_lt_mul_ne_zero (a := N ^ 3) _ (pow_ne_zero _ hN)
  have e3 : N ^ 3 * (E * N ^ 8) = E * N ^ 11 := by rw [mul_left_comm, ← pow_add]
  rw [e3, mul_comm (N ^ 3)]
  exact hX

theorem step_two_pow_bound (hHeightEstimates : DyadicOcticApproximationBounds) (hCBound : Choice) (hCAux7 : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X)
    (ho : IsSelectionBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.projectedUnitValuation a ^ 4)
    (hO : ¬ ∀ i j, S.projectedUnitValuation (a i - a j) < n746359 S.projectedUnitValuation a)
    (hNondeg : ∀ i j, i ≠ j → max (S.projectedUnitValuation (a i)) (S.projectedUnitValuation (a j)) = n746359 S.projectedUnitValuation a)
    (hX : X = f670928 D S.projectedUnitValuation a ^ 2) (hjm : normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a ≤ f670928 D S.projectedUnitValuation a)
    (hUnit : ∀ k, chartBound5 D S.projectedUnitValuation S.δ0 (kleinFourPermute k a) ≤ S.projectedUnitValuation 2 * f670928 D S.projectedUnitValuation a ^ 2)
    (imported_bound_spec : ∀ i, S.projectedUnitValuation (a i) = n746359 S.projectedUnitValuation a)
    (hrAux8 : ∀ k, S.projectedUnitValuation (m768693 D S.δ0 (kleinFourPermute k a) 0 ^ 2 +
        (kleinFourPermute k a 2 * derivativeBracket D (kleinFourPermute k a) 1 3) * (kleinFourPermute k a 1 * derivativeBracket D (kleinFourPermute k a) 2 3)) <
          f670928 D S.projectedUnitValuation a ^ 2 * n746359 S.projectedUnitValuation a ^ 6 ∧
      S.projectedUnitValuation (m768693 D S.δ0 (kleinFourPermute k a) 0 * (kleinFourPermute k a 0 ^ 4 - kleinFourPermute k a 2 ^ 4) -
        (kleinFourPermute k a 0 ^ 4 - kleinFourPermute k a 1 ^ 4) * (kleinFourPermute k a 2 * derivativeBracket D (kleinFourPermute k a) 1 3)) <
          f670928 D S.projectedUnitValuation a * n746359 S.projectedUnitValuation a ^ 7)
    (hCube : ∀ k, S.projectedUnitValuation (m768693 D S.δ0 (kleinFourPermute k a) 0 * (kleinFourPermute k a 0 ^ 4 - kleinFourPermute k a 1 ^ 4) -
        (kleinFourPermute k a 0 ^ 4 - kleinFourPermute k a 2 ^ 4) * (kleinFourPermute k a 1 * derivativeBracket D (kleinFourPermute k a) 2 3)) <
          f670928 D S.projectedUnitValuation a * n746359 S.projectedUnitValuation a ^ 7)
    (h1 : S.projectedUnitValuation (a 0 ^ 4 - a 1 ^ 4) = n746359 S.projectedUnitValuation a ^ 4 ∧ S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) = n746359 S.projectedUnitValuation a ^ 4 ∧
      S.projectedUnitValuation (a 1 ^ 4 - a 2 ^ 4) = n746359 S.projectedUnitValuation a ^ 4) :
    ∃ e : F, S.projectedUnitValuation e * n746359 S.projectedUnitValuation a ^ 8 = f670928 D S.projectedUnitValuation a ∧ ∀ i j, i ≠ j → S.projectedUnitValuation (a i) = n746359 S.projectedUnitValuation a →
      S.projectedUnitValuation (a j) = n746359 S.projectedUnitValuation a → S.projectedUnitValuation (a i ^ 8 + a j ^ 8) = n746359 S.projectedUnitValuation a ^ 8 ∧
        S.projectedUnitValuation (derivativeBracket D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.projectedUnitValuation a := by
  have h2 : S.projectedUnitValuation 2 < 1 := by simpa using S.small
  set N := n746359 S.projectedUnitValuation a with hNBound2
  set E := f670928 D S.projectedUnitValuation a with hDiff2
  have hN : N ≠ 0 := by rw [← imported_bound_spec 0]; exact (Valuation.ne_zero_iff _).mpr (hs.ne 0)
  have hsup : E * N ^ 2 = Finset.univ.sup fun q : Fin 4 × Fin 4 => S.projectedUnitValuation (derivativeBracket D a q.1 q.2) := by
    have hEPrime : E = (Finset.univ.sup fun q : Fin 4 × Fin 4 => S.projectedUnitValuation (derivativeBracket D a q.1 q.2)) / N ^ 2 := rfl
    rw [hEPrime]; exact div_mul_cancel₀ _ (pow_ne_zero _ hN)
  have hLabelBound : ∀ i j, S.projectedUnitValuation (derivativeBracket D a i j) ≤ E * N ^ 2 := fun i j => by
    rw [hsup]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.projectedUnitValuation (derivativeBracket D a q.1 q.2))
      (Finset.mem_univ (i, j))
  have hE : E ≠ 0 := by
    intro h0
    have hPair2 := hLabelBound 0 1
    rw [h0, zero_mul] at hPair2
    exact hs.exists_nondegenerate_index 0 1 (by decide) ((Valuation.zero_iff _).mp (le_antisymm hPair2 zero_le'))
  have h4 : ∀ i, S.projectedUnitValuation (a i ^ 4) = N ^ 4 := fun i => by rw [map_pow, imported_bound_spec]
  have hMulLe33 : ∀ i, S.projectedUnitValuation (a i ^ 8) = N ^ 8 := fun i => by rw [map_pow, imported_bound_spec]
  have hm : ∀ i j, S.projectedUnitValuation (a i ^ 4 * a j ^ 4) = N ^ 8 := fun i j => by
    rw [map_mul, h4, h4, ← pow_add]
  have hB0EqB1 : S.projectedUnitValuation (a 0 ^ 8 + a 1 ^ 8) = N ^ 8 :=
    val_two_add_lt S.projectedUnitValuation h2 hN h1.1 (hm 0 1).le (by ring)
  have hB2EqB3 : S.projectedUnitValuation (a 2 ^ 8 + a 3 ^ 8) = N ^ 8 :=
    val_two_add_lt S.projectedUnitValuation h2 hN h1.1
      (Valuation.map_sub_le _ (Valuation.map_add_le _ (hm 0 1).le (hMulLe33 3).le) (hMulLe33 1).le)
      (by linear_combination (-1 : F) * hs.eq)
  have hSum02Eq : S.projectedUnitValuation (a 0 ^ 8 + a 2 ^ 8) = N ^ 8 :=
    val_two_add_lt S.projectedUnitValuation h2 hN h1.2.1 (hm 0 2).le (by ring)
  have hPairValEq : S.projectedUnitValuation (a 1 ^ 8 + a 3 ^ 8) = N ^ 8 :=
    val_two_add_lt S.projectedUnitValuation h2 hN h1.2.1
      (Valuation.map_sub_le _ (Valuation.map_add_le _ (hm 0 2).le (hMulLe33 3).le) (hMulLe33 2).le)
      (by linear_combination (-1 : F) * hs.eq)
  have hPowTwelve : S.projectedUnitValuation (a 1 ^ 8 + a 2 ^ 8) = N ^ 8 :=
    val_two_add_lt S.projectedUnitValuation h2 hN h1.2.2 (hm 1 2).le (by ring)
  have hSum03Eq : S.projectedUnitValuation (a 0 ^ 8 + a 3 ^ 8) = N ^ 8 :=
    val_two_add_lt S.projectedUnitValuation h2 hN h1.2.2 (hm 1 2).le (by linear_combination hs.eq)
  have hu : ∀ i j, i ≠ j → S.projectedUnitValuation (a i ^ 8 + a j ^ 8) = N ^ 8 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
        | exact absurd rfl hij
        | assumption
        | (rw [add_comm]; assumption)
  obtain ⟨L, hL⟩ : ∃ L : Fin 4 → Fin 4 → F, ∀ i j, L i j = derivativeBracket D a i j / (a i * a j) :=
    ⟨_, fun _ _ => rfl⟩
  have hLNeg : ∀ i j, L j i = -L i j := fun i j => by
    rw [hL, hL]; simp only [derivativeBracket]; field_simp [hs.ne i, hs.ne j]; ring
  have hAddRelation2 : ∀ i j k, L i j + L j k = L i k := fun i j k => by
    rw [hL, hL, hL]; simp only [derivativeBracket]; field_simp [hs.ne i, hs.ne j, hs.ne k]; ring
  have hSum13NeZero : a 1 ^ 8 + a 3 ^ 8 ≠ 0 :=
    (Valuation.ne_zero_iff _).mp (by rw [hPairValEq]; exact pow_ne_zero _ hN)
  obtain ⟨e, he⟩ : ∃ e : F, e = L 1 3 / (a 1 ^ 8 + a 3 ^ 8) := ⟨_, rfl⟩
  have hExpAux3 : e * (a 1 ^ 8 + a 3 ^ 8) = L 1 3 := by rw [he]; exact div_mul_cancel₀ _ hSum13NeZero
  have hL13Bound : S.projectedUnitValuation (L 1 3) ≤ E := by
    have hp : L 1 3 * (a 1 * a 3) = derivativeBracket D a 1 3 := by
      rw [hL]; exact div_mul_cancel₀ _ (mul_ne_zero (hs.ne 1) (hs.ne 3))
    have hw : S.projectedUnitValuation (L 1 3) * N ^ 2 ≤ E * N ^ 2 := by
      have hq : S.projectedUnitValuation (L 1 3) * N ^ 2 = S.projectedUnitValuation (derivativeBracket D a 1 3) := by
        rw [← hp, map_mul, map_mul, imported_bound_spec, imported_bound_spec, sq]
      rw [hq]; exact hLabelBound 1 3
    by_contra hlt
    rw [not_le] at hlt
    exact absurd hw (not_le.mpr (mul_lt_mul_of_pos_right hlt (zero_lt_iff.mpr (pow_ne_zero _ hN))))
  have hle : S.projectedUnitValuation e * N ^ 8 ≤ E := by rw [← hPairValEq, ← map_mul, hExpAux3]; exact hL13Bound
  have hEighthPowBound : ∀ i, S.projectedUnitValuation e * S.projectedUnitValuation (a i ^ 8) ≤ E := fun i => by rw [hMulLe33]; exact hle
  have hPairSumBound : ∀ i j, i ≠ j → S.projectedUnitValuation e * S.projectedUnitValuation (a i ^ 8 + a j ^ 8) ≤ E := fun i j hij => by
    rw [hu i j hij]; exact hle
  have hEightLower : N ^ 8 ≠ 0 := pow_ne_zero _ hN
  have hOrderComparison : S.projectedUnitValuation (L 1 3 - e * (a 1 ^ 8 + a 3 ^ 8)) < E := by
    rw [hExpAux3, sub_self, map_zero]; exact zero_lt_iff.mpr hE
  have c0 := val_two_pow_eq S.projectedUnitValuation h2 (a 0) (a 1) (a 2) (a 3) (derivativeBracket D a 1 3) (derivativeBracket D a 2 3)
    (m768693 D S.δ0 a 0) hN hE (imported_bound_spec 0) (imported_bound_spec 1) (imported_bound_spec 2) (imported_bound_spec 3) hs.eq (hLabelBound 1 3) (hLabelBound 2 3)
    (hrAux8 0).2 (hCube 0)
  rw [← hL, ← hL] at c0
  have hMax23 : S.projectedUnitValuation (L 2 3 - e * (a 2 ^ 8 + a 3 ^ 8)) < E :=
    val_inv_le_of S.projectedUnitValuation hB2EqB3 hPairValEq hEightLower c0 hOrderComparison
  have hBoundFrom01 : S.projectedUnitValuation (L 3 2 - e * (a 3 ^ 8 + a 2 ^ 8)) < E := by
    have := val_two_pow_le S.projectedUnitValuation h2 hE (hPairSumBound 2 3 (by decide)) hMax23
    rwa [← hLNeg, add_comm] at this
  have c1 := val_two_pow_eq S.projectedUnitValuation h2 (a 1) (a 0) (a 3) (a 2) (derivativeBracket D a 0 2) (derivativeBracket D a 3 2)
    (m768693 D S.δ0 (kleinFourPermute 1 a) 0) hN hE (imported_bound_spec 1) (imported_bound_spec 0) (imported_bound_spec 3) (imported_bound_spec 2)
    (by linear_combination (-1 : F) * hs.eq) (hLabelBound 0 2) (hLabelBound 3 2) (hrAux8 1).2 (hCube 1)
  rw [← hL, ← hL, Valuation.map_sub_swap] at c1
  have hChain2_2 : S.projectedUnitValuation (L 0 2 - e * (a 0 ^ 8 + a 2 ^ 8)) < E :=
    val_inv_le_of S.projectedUnitValuation hSum02Eq (by rw [add_comm]; exact hB2EqB3) hEightLower c1 hBoundFrom01
  have hChain1 : S.projectedUnitValuation (L 1 2 - e * (a 1 ^ 8 + a 2 ^ 8)) < E := by
    rw [← hAddRelation2 1 3 2]; exact val_two_pow_lt S.projectedUnitValuation h2 hE (hEighthPowBound 3) hOrderComparison hBoundFrom01
  have hBoundFrom03 : S.projectedUnitValuation (L 2 1 - e * (a 2 ^ 8 + a 1 ^ 8)) < E := by
    have := val_two_pow_le S.projectedUnitValuation h2 hE (hPairSumBound 1 2 (by decide)) hChain1
    rwa [← hLNeg, add_comm] at this
  have hChain3_2 : S.projectedUnitValuation (L 0 3 - e * (a 0 ^ 8 + a 3 ^ 8)) < E := by
    rw [← hAddRelation2 0 2 3]; exact val_two_pow_lt S.projectedUnitValuation h2 hE (hEighthPowBound 2) hChain2_2 hMax23
  have hTriZeroOne : S.projectedUnitValuation (L 0 1 - e * (a 0 ^ 8 + a 1 ^ 8)) < E := by
    rw [← hAddRelation2 0 2 1]; exact val_two_pow_lt S.projectedUnitValuation h2 hE (hEighthPowBound 2) hChain2_2 hBoundFrom03
  have t10 : S.projectedUnitValuation (L 1 0 - e * (a 1 ^ 8 + a 0 ^ 8)) < E := by
    have := val_two_pow_le S.projectedUnitValuation h2 hE (hPairSumBound 0 1 (by decide)) hTriZeroOne
    rwa [← hLNeg, add_comm] at this
  have hTwentyLe : S.projectedUnitValuation (L 2 0 - e * (a 2 ^ 8 + a 0 ^ 8)) < E := by
    have := val_two_pow_le S.projectedUnitValuation h2 hE (hPairSumBound 0 2 (by decide)) hChain2_2
    rwa [← hLNeg, add_comm] at this
  have hBound30 : S.projectedUnitValuation (L 3 0 - e * (a 3 ^ 8 + a 0 ^ 8)) < E := by
    have := val_two_pow_le S.projectedUnitValuation h2 hE (hPairSumBound 0 3 (by decide)) hChain3_2
    rwa [← hLNeg, add_comm] at this
  have hBoundFrom02 : S.projectedUnitValuation (L 3 1 - e * (a 3 ^ 8 + a 1 ^ 8)) < E := by
    have := val_two_pow_le S.projectedUnitValuation h2 hE (hPairSumBound 1 3 (by decide)) hOrderComparison
    rwa [← hLNeg, add_comm] at this
  have ht : ∀ i j, i ≠ j → S.projectedUnitValuation (L i j - e * (a i ^ 8 + a j ^ 8)) < E := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
        | exact absurd rfl hij
        | assumption
  have heEstimate : E ≤ S.projectedUnitValuation e * N ^ 8 := by
    by_contra hlt
    rw [not_le] at hlt
    have hlt' : ∀ q ∈ (Finset.univ : Finset (Fin 4 × Fin 4)),
        S.projectedUnitValuation (derivativeBracket D a q.1 q.2) < E * N ^ 2 := by
      intro q _
      by_cases hq : q.1 = q.2
      · rw [hq, derivativeBracket, sub_self, map_zero]
        exact zero_lt_iff.mpr (mul_ne_zero hE (pow_ne_zero _ hN))
      · have hLamDeg : S.projectedUnitValuation (L q.1 q.2) < E := by
          have auxiliaryBlockCompatibility : L q.1 q.2 = (L q.1 q.2 - e * (a q.1 ^ 8 + a q.2 ^ 8)) +
              e * (a q.1 ^ 8 + a q.2 ^ 8) := by ring
          rw [auxiliaryBlockCompatibility]
          refine Valuation.map_add_lt _ (ht _ _ hq) ?_
          rw [map_mul, hu _ _ hq]; exact hlt
        have hp : derivativeBracket D a q.1 q.2 = L q.1 q.2 * (a q.1 * a q.2) := by
          rw [hL]; exact (div_mul_cancel₀ _ (mul_ne_zero (hs.ne _) (hs.ne _))).symm
        rw [hp, map_mul, map_mul, imported_bound_spec, imported_bound_spec, ← sq]
        exact mul_lt_mul_of_pos_right hLamDeg (zero_lt_iff.mpr (pow_ne_zero _ hN))
    have := (Finset.sup_lt_iff (zero_lt_iff.mpr (mul_ne_zero hE (pow_ne_zero _ hN)))).mpr hlt'
    rw [← hsup] at this
    exact lt_irrefl _ this
  refine ⟨e, le_antisymm hle heEstimate, fun i j hij _ _ => ⟨hu i j hij, ?_⟩⟩
  rw [← hL]
  exact ht i j hij

theorem mul_lt_mul_bound_right {x y X Y : Γ} (hx : x < X) (hy : y ≤ Y) (hY : 0 < Y) :
    x * y < X * Y :=
  lt_of_le_of_lt (mul_le_mul_of_nonneg_left hy zero_le) (mul_lt_mul_of_pos_right hx hY)

theorem val_inv_lt_of {F : Type} [Field F] (w : Valuation F Γ) {x y x' y' z : F}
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

theorem val_N_inv_le {F : Type} [Field F] (w : Valuation F Γ) (N f670928 : Γ)
    (hN : 0 < N) (hep : 0 < f670928) (h2 : w 2 < 1)
    (c0 c1 c2 finiteness_branch_of_auxiliary_results hEpsMul3 hNonneg33 hComboTwoThree hPowLe14 IsGoodPlace2 DiagonalRestrictionFormulas m0 m1 rho_inv_mul_rho hBound2_2 : F)
    (hc0 : w c0 < N) (hc1 : w c1 = N) (hcBound3 : w c2 = N) (hc3 : w finiteness_branch_of_auxiliary_results = N)
    (hCombo12 : w hEpsMul3 ≤ f670928 * N ^ 2) (hCombo13Eq : w hNonneg33 ≤ f670928 * N ^ 2) (hBaseBound32 : w hComboTwoThree ≤ f670928 * N ^ 2)
    (hQLower : w hPowLe14 ≤ f670928 * N ^ 2) (hQBound : w IsGoodPlace2 ≤ f670928 * N ^ 2) (hPCubeBound : w DiagonalRestrictionFormulas ≤ f670928 * N ^ 2)
    (hMainAux : w hEpsMul3 < f670928 * N ^ 2 → w hNonneg33 < f670928 * N ^ 2 → w hComboTwoThree < f670928 * N ^ 2 →
      w hPowLe14 < f670928 * N ^ 2 → w IsGoodPlace2 < f670928 * N ^ 2 → w DiagonalRestrictionFormulas < f670928 * N ^ 2 → False)
    (hComparison19 : c1 * IsGoodPlace2 - c2 * hPowLe14 = c0 * hEpsMul3) (hThirteenBound : c1 * DiagonalRestrictionFormulas - finiteness_branch_of_auxiliary_results * hPowLe14 = c0 * hNonneg33)
    (hCombo23Scaled : c2 * DiagonalRestrictionFormulas - finiteness_branch_of_auxiliary_results * IsGoodPlace2 = c0 * hComboTwoThree)
    (hm0 : w m0 ≤ f670928 * N ^ 3) (hm1 : w m1 < f670928 * N ^ 3) (hHalfBound : w rho_inv_mul_rho < f670928 * N ^ 3)
    (hCubeLe : w (hBound2_2 ^ 2 + c1 * c2 * hPowLe14 * IsGoodPlace2) < f670928 ^ 2 * N ^ 6)
    (hFourthOfThree : w (c0 * m0) < f670928 * N ^ 4 → w (c1 * m1) < f670928 * N ^ 4 → w (c2 * rho_inv_mul_rho) < f670928 * N ^ 4 →
      w (finiteness_branch_of_auxiliary_results * hBound2_2) < f670928 * N ^ 4)
    (hLBound2 : w (c2 ^ 7 * hEpsMul3 + finiteness_branch_of_auxiliary_results ^ 7 * hNonneg33) < N ^ 7 * (f670928 * N ^ 2))
    (hL2 : w (c1 ^ 7 * hEpsMul3 + finiteness_branch_of_auxiliary_results ^ 7 * hComboTwoThree) < N ^ 7 * (f670928 * N ^ 2))
    (hU : w (c1 ^ 8 + c2 ^ 8 + finiteness_branch_of_auxiliary_results ^ 8) < N ^ 8) :
    ∃ e : F, w e * N ^ 8 = f670928 ∧
      w (hEpsMul3 / (c1 * c2) - e * (c1 ^ 8 + c2 ^ 8)) < f670928 ∧
      w (hNonneg33 / (c1 * finiteness_branch_of_auxiliary_results) - e * (c1 ^ 8 + finiteness_branch_of_auxiliary_results ^ 8)) < f670928 ∧
      w (hComboTwoThree / (c2 * finiteness_branch_of_auxiliary_results) - e * (c2 ^ 8 + finiteness_branch_of_auxiliary_results ^ 8)) < f670928 := by
  have hNBound : N ≠ 0 := ne_of_gt hN
  have hMaxAttained : w hEpsMul3 = f670928 * N ^ 2 ∨ w hNonneg33 = f670928 * N ^ 2 ∨ w hComboTwoThree = f670928 * N ^ 2 ∨
      w hPowLe14 = f670928 * N ^ 2 ∨ w IsGoodPlace2 = f670928 * N ^ 2 ∨ w DiagonalRestrictionFormulas = f670928 * N ^ 2 := by
    by_contra hn
    simp only [not_or] at hn
    exact hMainAux (lt_of_le_of_ne hCombo12 hn.1) (lt_of_le_of_ne hCombo13Eq hn.2.1)
      (lt_of_le_of_ne hBaseBound32 hn.2.2.1) (lt_of_le_of_ne hQLower hn.2.2.2.1)
      (lt_of_le_of_ne hQBound hn.2.2.2.2.1) (lt_of_le_of_ne hPCubeBound hn.2.2.2.2.2)
  have hENonneg : 0 < f670928 * N ^ 2 := mul_pos hep (pow_pos hN 2)
  have hAtomCount2 : ∀ P : F, w P ≤ f670928 * N ^ 2 → w (c0 * P) < N * (f670928 * N ^ 2) := fun P hP => by
    rw [map_mul]; exact mul_lt_mul_bound_right hc0 hP hENonneg
  have hEstimate12 : N * (f670928 * N ^ 3) = f670928 * N ^ 4 := by
    simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hNonvanishing9 : w hPowLe14 = f670928 * N ^ 2 → w IsGoodPlace2 = f670928 * N ^ 2 → False := by
    intro e1 e2
    have hT : w (c1 * c2 * hPowLe14 * IsGoodPlace2) = f670928 ^ 2 * N ^ 6 := by
      rw [map_mul, map_mul, map_mul, hc1, hcBound3, e1, e2]
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    have hCubeBound16 : f670928 * N ^ 3 ≤ w hBound2_2 := by
      by_contra hlt
      replace hlt := not_le.mp hlt
      have hsq : w (hBound2_2 ^ 2) < f670928 ^ 2 * N ^ 6 := by
        rw [map_pow]
        calc w hBound2_2 ^ 2 < (f670928 * N ^ 3) ^ 2 := pow_lt_pow_left₀ hlt zero_le two_ne_zero
          _ = f670928 ^ 2 * N ^ 6 := by rw [mul_pow, ← pow_mul]
      have e : c1 * c2 * hPowLe14 * IsGoodPlace2 = (hBound2_2 ^ 2 + c1 * c2 * hPowLe14 * IsGoodPlace2) - hBound2_2 ^ 2 := by ring
      have hh := Valuation.map_sub_lt w hCubeLe hsq
      rw [← e, hT] at hh
      exact lt_irrefl _ hh
    have h0 : w (c0 * m0) < f670928 * N ^ 4 := by
      rw [map_mul, ← hEstimate12]
      exact mul_lt_mul_bound_right hc0 hm0 (mul_pos hep (pow_pos hN 3))
    have h1 : w (c1 * m1) < f670928 * N ^ 4 := by
      rw [map_mul, hc1, ← hEstimate12]; exact mul_lt_mul_of_pos_left hm1 hN
    have h2' : w (c2 * rho_inv_mul_rho) < f670928 * N ^ 4 := by
      rw [map_mul, hcBound3, ← hEstimate12]; exact mul_lt_mul_of_pos_left hHalfBound hN
    have h3 := hFourthOfThree h0 h1 h2'
    rw [map_mul, hc3, ← hEstimate12] at h3
    exact absurd h3 (not_lt.mpr (mul_le_mul_of_nonneg_left hCubeBound16 zero_le))
  have hChain1 : w hPowLe14 = f670928 * N ^ 2 → w IsGoodPlace2 = f670928 * N ^ 2 :=
    val_inv_lt_of w hNBound hComparison19 hc1 hcBound3 (hAtomCount2 _ hCombo12)
  have hBoundFrom03 : w IsGoodPlace2 = f670928 * N ^ 2 → w hPowLe14 = f670928 * N ^ 2 :=
    val_inv_lt_of w hNBound (by linear_combination -hComparison19 : c2 * hPowLe14 - c1 * IsGoodPlace2 = -(c0 * hEpsMul3))
      hcBound3 hc1 (by rw [Valuation.map_neg]; exact hAtomCount2 _ hCombo12)
  have hBoundFrom02 : w DiagonalRestrictionFormulas = f670928 * N ^ 2 → w hPowLe14 = f670928 * N ^ 2 :=
    val_inv_lt_of w hNBound (by linear_combination -hThirteenBound : finiteness_branch_of_auxiliary_results * hPowLe14 - c1 * DiagonalRestrictionFormulas = -(c0 * hNonneg33))
      hc3 hc1 (by rw [Valuation.map_neg]; exact hAtomCount2 _ hCombo13Eq)
  have hBoundFrom01 : w DiagonalRestrictionFormulas = f670928 * N ^ 2 → w IsGoodPlace2 = f670928 * N ^ 2 :=
    val_inv_lt_of w hNBound (by linear_combination -hCombo23Scaled : finiteness_branch_of_auxiliary_results * IsGoodPlace2 - c2 * DiagonalRestrictionFormulas = -(c0 * hComboTwoThree))
      hc3 hcBound3 (by rw [Valuation.map_neg]; exact hAtomCount2 _ hBaseBound32)
  have hPowAux : N ^ 7 ≠ 0 := pow_ne_zero 7 hNBound
  have hFirstMax : w hEpsMul3 = f670928 * N ^ 2 := by
    rcases hMaxAttained with h | h | h | h | h | h
    · exact h
    · exact val_inv_lt_of w hPowAux (x' := finiteness_branch_of_auxiliary_results ^ 7) (y' := -hNonneg33)
        (by ring : c2 ^ 7 * hEpsMul3 - finiteness_branch_of_auxiliary_results ^ 7 * -hNonneg33 = c2 ^ 7 * hEpsMul3 + finiteness_branch_of_auxiliary_results ^ 7 * hNonneg33)
        (by rw [map_pow, hcBound3]) (by rw [map_pow, hc3]) hLBound2 (by rw [Valuation.map_neg, h])
    · exact val_inv_lt_of w hPowAux (x' := finiteness_branch_of_auxiliary_results ^ 7) (y' := -hComboTwoThree)
        (by ring : c1 ^ 7 * hEpsMul3 - finiteness_branch_of_auxiliary_results ^ 7 * -hComboTwoThree = c1 ^ 7 * hEpsMul3 + finiteness_branch_of_auxiliary_results ^ 7 * hComboTwoThree)
        (by rw [map_pow, hc1]) (by rw [map_pow, hc3]) hL2 (by rw [Valuation.map_neg, h])
    · exact (hNonvanishing9 h (hChain1 h)).elim
    · exact (hNonvanishing9 (hBoundFrom03 h) h).elim
    · exact (hNonvanishing9 (hBoundFrom02 h) (hBoundFrom01 h)).elim
  have hCOneNe : c1 ≠ 0 := fun h => hNBound (by rw [← hc1, h, map_zero])
  have hCTwoNe : c2 ≠ 0 := fun h => hNBound (by rw [← hcBound3, h, map_zero])
  have hcThreeNeZero : finiteness_branch_of_auxiliary_results ≠ 0 := fun h => hNBound (by rw [← hc3, h, map_zero])
  obtain ⟨e, he⟩ : ∃ e, e = hEpsMul3 / (c1 * c2 * finiteness_branch_of_auxiliary_results ^ 8) := ⟨_, rfl⟩
  have hP : hEpsMul3 = e * (c1 * c2 * finiteness_branch_of_auxiliary_results ^ 8) := by rw [he]; field_simp
  have hwe : w e * N ^ 8 = f670928 := by
    have hw : w e * (N ^ 8 * N ^ 2) = f670928 * N ^ 2 := by
      rw [he, map_div₀, map_mul, map_mul, map_pow, hc1, hcBound3, hc3, hFirstMax]
      rw [show N ^ 8 * N ^ 2 = N * N * N ^ 8 by simp only [pow_succ, pow_zero, one_mul]; ac_rfl]
      exact div_mul_cancel₀ _ (mul_ne_zero (mul_ne_zero hNBound hNBound) (pow_ne_zero 8 hNBound))
    rw [← mul_assoc] at hw
    exact mul_right_cancel₀ (pow_ne_zero 2 hNBound) hw
  have hValEPos : 0 < w e := by
    by_contra h
    have h0 : w e = 0 := le_antisymm (not_lt.mp h) zero_le
    rw [h0, zero_mul] at hwe
    exact hep.ne hwe
  have heU : w (e * (c1 ^ 8 + c2 ^ 8 + finiteness_branch_of_auxiliary_results ^ 8)) < f670928 := by
    rw [map_mul, ← hwe]; exact mul_lt_mul_of_pos_left hU hValEPos
  have hExpBound : w (2 * (e * finiteness_branch_of_auxiliary_results ^ 8)) < f670928 := by
    rw [map_mul, map_mul, map_pow, hc3, hwe]; exact mul_lt_of_lt_one_left hep h2
  have hR : ∀ (R c : F), w c = N → w R < N ^ 7 * (f670928 * N ^ 2) → w (R / (c * finiteness_branch_of_auxiliary_results ^ 8)) < f670928 := by
    intro R c hc hR'
    rw [map_div₀, map_mul, map_pow, hc, hc3, div_lt_iff₀ (mul_pos hN (pow_pos hN 8))]
    calc w R < N ^ 7 * (f670928 * N ^ 2) := hR'
      _ = f670928 * (N * N ^ 8) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  refine ⟨e, hwe, ?_, ?_, ?_⟩
  · rw [show hEpsMul3 / (c1 * c2) - e * (c1 ^ 8 + c2 ^ 8) =
        -(e * (c1 ^ 8 + c2 ^ 8 + finiteness_branch_of_auxiliary_results ^ 8)) + 2 * (e * finiteness_branch_of_auxiliary_results ^ 8) by rw [hP]; field_simp; ring]
    exact Valuation.map_add_lt _ (by rwa [Valuation.map_neg]) hExpBound
  · rw [show hNonneg33 / (c1 * finiteness_branch_of_auxiliary_results) - e * (c1 ^ 8 + finiteness_branch_of_auxiliary_results ^ 8) =
        -(e * (c1 ^ 8 + c2 ^ 8 + finiteness_branch_of_auxiliary_results ^ 8)) + (c2 ^ 7 * hEpsMul3 + finiteness_branch_of_auxiliary_results ^ 7 * hNonneg33) / (c1 * finiteness_branch_of_auxiliary_results ^ 8) by
        rw [hP]; field_simp; ring]
    exact Valuation.map_add_lt _ (by rwa [Valuation.map_neg]) (hR _ _ hc1 hLBound2)
  · rw [show hComboTwoThree / (c2 * finiteness_branch_of_auxiliary_results) - e * (c2 ^ 8 + finiteness_branch_of_auxiliary_results ^ 8) =
        -(e * (c1 ^ 8 + c2 ^ 8 + finiteness_branch_of_auxiliary_results ^ 8)) + (c1 ^ 7 * hEpsMul3 + finiteness_branch_of_auxiliary_results ^ 7 * hComboTwoThree) / (c2 * finiteness_branch_of_auxiliary_results ^ 8) by
        rw [hP]; field_simp; ring]
    exact Valuation.map_add_lt _ (by rwa [Valuation.map_neg]) (hR _ _ hcBound3 hL2)

theorem ext_norm_lt_one {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a : Fin 4 → F) (i j : Fin 4) : derivativeBracket D a j i = -derivativeBracket D a i j := by
  unfold derivativeBracket; ring

theorem ext_norm_le_one {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a : Fin 4 → F) (s j k : Fin 4) :
    a j * derivativeBracket D a s k - a k * derivativeBracket D a s j = a s * derivativeBracket D a j k := by
  unfold derivativeBracket; ring

theorem ext_norm_eq_one {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) :
    a 0 * m768693 D δ a 0 - a 1 * m768693 D δ a 1 + a 2 * m768693 D δ a 2 - a 3 * m768693 D δ a 3 = 0 := by
  simp [m768693, deletedRowDerivativeMinor, Matrix.det_fin_three, Fin.succAbove]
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
    have hInvPow8 : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ hInvPow8
    linear_combination h
  unfold derivativeBracket
  linear_combination a r * hMulLe33 - D (a r) * heq

theorem ext_norm_pow_eq {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (k : Fin 4) :
    m768693 D δ (kleinFourPermute k a) 0 ^ 2 = m768693 D δ a k ^ 2 := by
  fin_cases k <;> simp [m768693, deletedRowDerivativeMinor, kleinFourPermute, swapPairs3, Matrix.det_fin_three, Fin.succAbove] <;> ring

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

theorem val_a_lt_max {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (k : Fin 4) : n746359 w (kleinFourPermute k a) = n746359 w a := by
  unfold n746359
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
    (h2 : w 2 < 1) (hN : 0 < n746359 w a) (hep : 0 < f670928 D w a) (hk : w (a k) = n746359 w a)
    (h : chartBound5 D w δ (kleinFourPermute k a) ≤ w 2 * f670928 D w a ^ 2) :
    w (m768693 D δ (kleinFourPermute k a) 0 ^ 2 + kleinFourPermute k a 1 * kleinFourPermute k a 2 * derivativeBracket D (kleinFourPermute k a) 1 3 *
      derivativeBracket D (kleinFourPermute k a) 2 3) < f670928 D w a ^ 2 * n746359 w a ^ 6 := by
  have hNonneg6 : kleinFourPermute k a 0 = a k := by fin_cases k <;> simp [kleinFourPermute, swapPairs3]
  have hNBound : n746359 w a ≠ 0 := hN.ne'
  unfold chartBound5 at h
  rw [val_a_lt_max, if_pos (by rw [hNonneg6, hk])] at h
  unfold firstChartExpression at h
  rw [map_div₀, map_pow, hNonneg6, hk] at h
  have hSeven : n746359 w a * n746359 w a ^ 6 = n746359 w a ^ 7 := by
    simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  calc _ = w (m768693 D δ (kleinFourPermute k a) 0 ^ 2 + kleinFourPermute k a 1 * kleinFourPermute k a 2 * derivativeBracket D (kleinFourPermute k a) 1 3 *
          derivativeBracket D (kleinFourPermute k a) 2 3) / n746359 w a ^ 7 * n746359 w a ^ 7 :=
        (div_mul_cancel₀ _ (pow_ne_zero 7 hNBound)).symm
    _ = n746359 w a * (w (m768693 D δ (kleinFourPermute k a) 0 ^ 2 + kleinFourPermute k a 1 * kleinFourPermute k a 2 *
          derivativeBracket D (kleinFourPermute k a) 1 3 * derivativeBracket D (kleinFourPermute k a) 2 3) / n746359 w a ^ 7) * n746359 w a ^ 6 := by
        rw [← hSeven]; ac_rfl
    _ ≤ w 2 * f670928 D w a ^ 2 * n746359 w a ^ 6 := mul_le_mul_of_nonneg_right h zero_le
    _ < f670928 D w a ^ 2 * n746359 w a ^ 6 := by
      rw [mul_assoc]; exact mul_lt_of_lt_one_left (mul_pos (pow_pos hep 2) (pow_pos hN 6)) h2

theorem ext_max_val_lt {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (k : Fin 4)
    (N f670928 : Γ) (hN : 0 < N) (hep : 0 < f670928) (hle : ∀ i, w (a i) ≤ N)
    (hLabelBound : ∀ i j, w (derivativeBracket D a i j) ≤ f670928 * N ^ 2)
    (hUnit : w (m768693 D δ (kleinFourPermute k a) 0 ^ 2 + kleinFourPermute k a 1 * kleinFourPermute k a 2 * derivativeBracket D (kleinFourPermute k a) 1 3 *
      derivativeBracket D (kleinFourPermute k a) 2 3) < f670928 ^ 2 * N ^ 6)
    (hOff2 : w (kleinFourPermute k a 1) < N ∨ w (kleinFourPermute k a 2) < N) : w (m768693 D δ a k) < f670928 * N ^ 3 := by
  have hb : ∀ i, w (kleinFourPermute k a i) ≤ N := fun i => by
    obtain ⟨j, hj⟩ := exists_fin4_complement a k i
    rw [hj]; exact hle j
  have hp : ∀ i j, w (derivativeBracket D (kleinFourPermute k a) i j) ≤ f670928 * N ^ 2 := fun i j => by
    obtain ⟨i', hi⟩ := exists_fin4_complement a k i
    obtain ⟨j', hj⟩ := exists_fin4_complement a k j
    unfold derivativeBracket; rw [hi, hj]; exact hLabelBound i' j'
  have hE : 0 < f670928 * N ^ 2 := mul_pos hep (pow_pos hN 2)
  have h12 : w (kleinFourPermute k a 1 * kleinFourPermute k a 2) < N * N := by
    rw [map_mul]
    rcases hOff2 with h | h
    · exact mul_lt_mul_bound_right h (hb 2) hN
    · rw [mul_comm (w _)]; exact mul_lt_mul_bound_right h (hb 1) hN
  have hT : w (kleinFourPermute k a 1 * kleinFourPermute k a 2 * derivativeBracket D (kleinFourPermute k a) 1 3 * derivativeBracket D (kleinFourPermute k a) 2 3) <
      f670928 ^ 2 * N ^ 6 := by
    rw [map_mul, map_mul]
    calc _ < N * N * (f670928 * N ^ 2) * (f670928 * N ^ 2) :=
          mul_lt_mul_bound_right (mul_lt_mul_bound_right h12 (hp 1 3) hE) (hp 2 3) hE
      _ = f670928 ^ 2 * N ^ 6 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hsq : w (m768693 D δ a k ^ 2) < f670928 ^ 2 * N ^ 6 := by
    rw [← ext_norm_pow_eq D δ a k,
      show m768693 D δ (kleinFourPermute k a) 0 ^ 2 = (m768693 D δ (kleinFourPermute k a) 0 ^ 2 + kleinFourPermute k a 1 * kleinFourPermute k a 2 *
        derivativeBracket D (kleinFourPermute k a) 1 3 * derivativeBracket D (kleinFourPermute k a) 2 3) - kleinFourPermute k a 1 * kleinFourPermute k a 2 *
        derivativeBracket D (kleinFourPermute k a) 1 3 * derivativeBracket D (kleinFourPermute k a) 2 3 by ring]
    exact Valuation.map_sub_lt _ hUnit hT
  by_contra hc
  have h' := pow_le_pow_left₀ zero_le (not_lt.mp hc) 2
  rw [map_pow] at hsq
  rw [mul_pow, ← pow_mul] at h'
  exact absurd hsq (not_lt.mpr h')

theorem ext_max_val_eq {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (N f670928 : Γ) (hN : 0 < N)
    (hep : 0 < f670928) (h2 : w 2 < 1) (hle : ∀ i, w (a i) ≤ N)
    (hLabelBound : ∀ i j, w (derivativeBracket D a i j) ≤ f670928 * N ^ 2) (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (r s : Fin 4) (hs : w (a s) < N) (X : F)
    (hX : X = a 0 ^ 7 * derivativeBracket D a r 0 + a 1 ^ 7 * derivativeBracket D a r 1 + a 2 ^ 7 * derivativeBracket D a r 2 +
      a 3 ^ 7 * derivativeBracket D a r 3 - a s ^ 7 * derivativeBracket D a r s) : w X < N ^ 7 * (f670928 * N ^ 2) := by
  have hE : 0 < N ^ 7 * (f670928 * N ^ 2) := mul_pos (pow_pos hN 7) (mul_pos hep (pow_pos hN 2))
  have hPointwise : ∀ l, w (a l ^ 7 * derivativeBracket D a r l) ≤ N ^ 7 * (f670928 * N ^ 2) := fun l => by
    rw [map_mul, map_pow]
    exact mul_le_mul' (pow_le_pow_left₀ zero_le (hle l) 7) (hLabelBound r l)
  have hsum : w (a 0 ^ 7 * derivativeBracket D a r 0 + a 1 ^ 7 * derivativeBracket D a r 1 + a 2 ^ 7 * derivativeBracket D a r 2 +
      a 3 ^ 7 * derivativeBracket D a r 3) < N ^ 7 * (f670928 * N ^ 2) := by
    rw [show a 0 ^ 7 * derivativeBracket D a r 0 + a 1 ^ 7 * derivativeBracket D a r 1 + a 2 ^ 7 * derivativeBracket D a r 2 +
        a 3 ^ 7 * derivativeBracket D a r 3 = 2 * (a 1 ^ 7 * derivativeBracket D a r 1 + a 2 ^ 7 * derivativeBracket D a r 2) by
        linear_combination ext_norm_mul_eq D a heq r, map_mul]
    calc w 2 * w (a 1 ^ 7 * derivativeBracket D a r 1 + a 2 ^ 7 * derivativeBracket D a r 2) ≤
          w 2 * (N ^ 7 * (f670928 * N ^ 2)) :=
          mul_le_mul_of_nonneg_left (Valuation.map_add_le _ (hPointwise 1) (hPointwise 2)) zero_le
      _ < N ^ 7 * (f670928 * N ^ 2) := mul_lt_of_lt_one_left hE h2
  have hUpper : w (a s ^ 7 * derivativeBracket D a r s) < N ^ 7 * (f670928 * N ^ 2) := by
    rw [map_mul, map_pow]
    exact mul_lt_mul_bound_right (pow_lt_pow_left₀ hs zero_le (by norm_num)) (hLabelBound r s)
      (mul_pos hep (pow_pos hN 2))
  rw [hX]
  exact Valuation.map_sub_lt _ hsum hUpper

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
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (N f670928 : Γ) (hep : 0 < f670928)
    (h2 : w 2 < 1) (e : F) (hwe : w e * N ^ 8 = f670928) (i j k : Fin 4) (hk : w (a k) = N)
    (hU : w (a i ^ 8 + a j ^ 8 + a k ^ 8) < N ^ 8)
    (hT : w (derivativeBracket D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928) :
    (w (a i ^ 8 + a j ^ 8) = N ^ 8 ∧
      w (derivativeBracket D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928) ∧
    (w (a j ^ 8 + a i ^ 8) = N ^ 8 ∧
      w (derivativeBracket D a j i / (a j * a i) - e * (a j ^ 8 + a i ^ 8)) < f670928) := by
  have hPowEight : w (a k ^ 8) = N ^ 8 := by rw [map_pow, hk]
  have hij : w (a i ^ 8 + a j ^ 8) = N ^ 8 := by
    rw [show a i ^ 8 + a j ^ 8 = (a i ^ 8 + a j ^ 8 + a k ^ 8) - a k ^ 8 by ring,
      Valuation.map_sub_eq_of_lt_right _ (by rw [hPowEight]; exact hU), hPowEight]
  have hExpBound : w (2 * (e * (a i ^ 8 + a j ^ 8))) < f670928 := by
    rw [map_mul, map_mul, hij, hwe]; exact mul_lt_of_lt_one_left hep h2
  refine ⟨⟨hij, hT⟩, ⟨by rw [add_comm]; exact hij, ?_⟩⟩
  rw [show derivativeBracket D a j i / (a j * a i) - e * (a j ^ 8 + a i ^ 8) =
      -(derivativeBracket D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) + -(2 * (e * (a i ^ 8 + a j ^ 8))) by
      rw [ext_norm_lt_one]; ring]
  exact Valuation.map_add_lt _ (by rwa [Valuation.map_neg]) (by rwa [Valuation.map_neg])

theorem step_max_bound (hHeightEstimates : DyadicOcticApproximationBounds) (hCBound : Choice) (hCAux7 : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X)
    (ho : IsSelectionBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.projectedUnitValuation a ^ 4)
    (hO : ¬ ∀ i j, S.projectedUnitValuation (a i - a j) < n746359 S.projectedUnitValuation a)
    (hNondeg : ∀ i j, i ≠ j → max (S.projectedUnitValuation (a i)) (S.projectedUnitValuation (a j)) = n746359 S.projectedUnitValuation a)
    (hX : X = f670928 D S.projectedUnitValuation a ^ 2) (hjm : normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a ≤ f670928 D S.projectedUnitValuation a)
    (hUnit : ∀ k, chartBound5 D S.projectedUnitValuation S.δ0 (kleinFourPermute k a) ≤ S.projectedUnitValuation 2 * f670928 D S.projectedUnitValuation a ^ 2)
    (hk : ∃ k, S.projectedUnitValuation (a k) < n746359 S.projectedUnitValuation a)
    (h1 : S.projectedUnitValuation (a 0 ^ 4 - a 1 ^ 4) = n746359 S.projectedUnitValuation a ^ 4 ∧ S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) = n746359 S.projectedUnitValuation a ^ 4 ∧
      S.projectedUnitValuation (a 1 ^ 4 - a 2 ^ 4) = n746359 S.projectedUnitValuation a ^ 4) :
    ∃ e : F, S.projectedUnitValuation e * n746359 S.projectedUnitValuation a ^ 8 = f670928 D S.projectedUnitValuation a ∧ ∀ i j, i ≠ j → S.projectedUnitValuation (a i) = n746359 S.projectedUnitValuation a →
      S.projectedUnitValuation (a j) = n746359 S.projectedUnitValuation a → S.projectedUnitValuation (a i ^ 8 + a j ^ 8) = n746359 S.projectedUnitValuation a ^ 8 ∧
        S.projectedUnitValuation (derivativeBracket D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.projectedUnitValuation a := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h2 : S.projectedUnitValuation 2 < 1 := by simpa using S.small
  have hpos : ∀ x : F, x ≠ 0 → 0 < S.projectedUnitValuation x := fun x hx =>
    zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hx)
  have hle : ∀ i, S.projectedUnitValuation (a i) ≤ n746359 S.projectedUnitValuation a := fun i =>
    Finset.le_sup (f := fun i => S.projectedUnitValuation (a i)) (Finset.mem_univ i)
  have hN : 0 < n746359 S.projectedUnitValuation a := lt_of_lt_of_le (hpos _ (hs.ne 0)) (hle 0)
  obtain ⟨s, hOff2⟩ := hk
  have htop : ∀ i, i ≠ s → S.projectedUnitValuation (a i) = n746359 S.projectedUnitValuation a := fun i hi => by
    have h := hNondeg i s hi
    rcases le_total (S.projectedUnitValuation (a i)) (S.projectedUnitValuation (a s)) with h' | h'
    · rw [max_eq_right h'] at h
      exact absurd h (ne_of_lt hOff2)
    · rwa [max_eq_left h'] at h
  have hEEq : f670928 D S.projectedUnitValuation a * n746359 S.projectedUnitValuation a ^ 2 =
      Finset.univ.sup fun q : Fin 4 × Fin 4 => S.projectedUnitValuation (derivativeBracket D a q.1 q.2) := by
    unfold f670928
    exact div_mul_cancel₀ _ (pow_ne_zero 2 hN.ne')
  have hLabelBound : ∀ i j, S.projectedUnitValuation (derivativeBracket D a i j) ≤ f670928 D S.projectedUnitValuation a * n746359 S.projectedUnitValuation a ^ 2 := fun i j => by
    rw [hEEq]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.projectedUnitValuation (derivativeBracket D a q.1 q.2))
      (Finset.mem_univ (i, j))
  have hENonneg : 0 < f670928 D S.projectedUnitValuation a * n746359 S.projectedUnitValuation a ^ 2 :=
    lt_of_lt_of_le (hpos _ (hs.exists_nondegenerate_index 0 1 (by decide))) (hLabelBound 0 1)
  have hep : 0 < f670928 D S.projectedUnitValuation a := zero_lt_iff.mpr fun h => by
    rw [h, zero_mul] at hENonneg
    exact lt_irrefl _ hENonneg
  have hMainAux : (∀ i j, S.projectedUnitValuation (derivativeBracket D a i j) < f670928 D S.projectedUnitValuation a * n746359 S.projectedUnitValuation a ^ 2) → False := fun h => by
    obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun q : Fin 4 × Fin 4 => S.projectedUnitValuation (derivativeBracket D a q.1 q.2))
    have h' := h q.1 q.2
    rw [hEEq, hq] at h'
    exact lt_irrefl _ h'
  have hmi : ∀ k, S.projectedUnitValuation (m768693 D S.δ0 a k) ≤ f670928 D S.projectedUnitValuation a * n746359 S.projectedUnitValuation a ^ 3 := fun k => by
    have h := le_trans (Finset.le_sup (f := normalizedCubicMinor D S.projectedUnitValuation S.δ0 a) (Finset.mem_univ k)) hjm
    unfold normalizedCubicMinor at h
    exact (div_le_iff₀ (pow_pos hN 3)).mp h
  have hMaxBound6 := fun k hk => ext_max_val_le D S.projectedUnitValuation S.δ0 a k h2 hN hep hk (hUnit k)
  fin_cases s
  · have hs0 : S.projectedUnitValuation (a 0) < n746359 S.projectedUnitValuation a := hOff2
    obtain ⟨e, hwe, hLeftAux2, hTPowThirteen, hInvBound7⟩ := val_N_inv_le S.projectedUnitValuation (n746359 S.projectedUnitValuation a)
      (f670928 D S.projectedUnitValuation a) hN hep h2 (a 0) (a 1) (a 2) (a 3) (derivativeBracket D a 1 2)
      (derivativeBracket D a 1 3) (derivativeBracket D a 2 3) (derivativeBracket D a 0 1) (derivativeBracket D a 0 2)
      (derivativeBracket D a 0 3) (m768693 D S.δ0 a 0) (m768693 D S.δ0 a 1) (m768693 D S.δ0 a 2)
      (m768693 D S.δ0 a 3) hs0 (htop 1 (by decide)) (htop 2 (by decide))
      (htop 3 (by decide)) (hLabelBound _ _) (hLabelBound _ _) (hLabelBound _ _) (hLabelBound _ _) (hLabelBound _ _) (hLabelBound _ _)
      (fun h12 h13 h23 hqLower hTwoLe7 hq3 => hMainAux fun i j => by
        fin_cases i <;> fin_cases j <;>
          first
          | assumption
          | (rw [ext_norm_lt_one, Valuation.map_neg]; assumption)
          | (simp [derivativeBracket]; exact hENonneg))
      (ext_norm_le_one D a 0 1 2)
      (ext_norm_le_one D a 0 1 3)
      (ext_norm_le_one D a 0 2 3) (hmi 0)
      (ext_max_val_lt D S.projectedUnitValuation S.δ0 a 1 _ _ hN hep hle hLabelBound
        (hMaxBound6 1 (htop 1 (by decide))) (by simp [kleinFourPermute, swapPairs3, hs0]))
      (ext_max_val_lt D S.projectedUnitValuation S.δ0 a 2 _ _ hN hep hle hLabelBound
        (hMaxBound6 2 (htop 2 (by decide))) (by simp [kleinFourPermute, swapPairs3, hs0]))
      (by
        have h := hMaxBound6 3 (htop 3 (by decide))
        rw [ext_norm_pow_eq] at h
        convert h using 3
        simp [kleinFourPermute, swapPairs3, derivativeBracket]
        try ring)
      (fun h0 h1 h2' => val_y_le_max S.projectedUnitValuation (fun k => a k * m768693 D S.δ0 a k) _
        (ext_norm_eq_one D S.δ0 a) 3 (by
          intro j hj
          fin_cases j <;> first | exact absurd rfl hj | assumption))
      (ext_max_val_eq D S.projectedUnitValuation a _ _ hN hep h2 hle hLabelBound hs.eq 1 0 hs0 _
        (by unfold derivativeBracket; ring))
      (by
        have h := ext_max_val_eq D S.projectedUnitValuation a _ _ hN hep h2 hle hLabelBound hs.eq 2 0 hs0
          (a 3 ^ 7 * derivativeBracket D a 2 3 - a 1 ^ 7 * derivativeBracket D a 1 2) (by unfold derivativeBracket; ring)
        rw [add_comm]
        refine val_two_div_le S.projectedUnitValuation h2 h ?_
        rw [map_mul, map_pow, htop 1 (by decide)]
        exact mul_le_mul' le_rfl (hLabelBound _ _))
      (val_a_le_max S.projectedUnitValuation a _ hN h2 hle hs.eq 0 hs0 _ (by ring))
    have hSymSwap := ext_min_val_le D S.projectedUnitValuation a _ _ hep h2 e hwe 1 2 3
      (htop 3 (by decide)) (val_a_le_max S.projectedUnitValuation a _ hN h2 hle hs.eq 0 hs0 _
        (by ring)) hLeftAux2
    have hCombo31Lt := ext_min_val_le D S.projectedUnitValuation a _ _ hep h2 e hwe 1 3 2
      (htop 2 (by decide)) (val_a_le_max S.projectedUnitValuation a _ hN h2 hle hs.eq 0 hs0 _
        (by ring)) hTPowThirteen
    have hCombo23Lt := ext_min_val_le D S.projectedUnitValuation a _ _ hep h2 e hwe 2 3 1
      (htop 1 (by decide)) (val_a_le_max S.projectedUnitValuation a _ hN h2 hle hs.eq 0 hs0 _
        (by ring)) hInvBound7
    refine ⟨e, hwe, ?_⟩
    intro i j hij hi hj
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | exact absurd hi (ne_of_lt hs0)
      | exact absurd hj (ne_of_lt hs0)
      | exact hSymSwap.1
      | exact hSymSwap.2
      | exact hCombo31Lt.1
      | exact hCombo31Lt.2
      | exact hCombo23Lt.1
      | exact hCombo23Lt.2
  · have hs0 : S.projectedUnitValuation (a 1) < n746359 S.projectedUnitValuation a := hOff2
    obtain ⟨e, hwe, hLeftAux2, hTPowThirteen, hInvBound7⟩ := val_N_inv_le S.projectedUnitValuation (n746359 S.projectedUnitValuation a)
      (f670928 D S.projectedUnitValuation a) hN hep h2 (a 1) (a 0) (a 3) (a 2) (derivativeBracket D a 0 3)
      (derivativeBracket D a 0 2) (derivativeBracket D a 3 2) (derivativeBracket D a 1 0) (derivativeBracket D a 1 3)
      (derivativeBracket D a 1 2) (m768693 D S.δ0 a 1) (m768693 D S.δ0 a 0) (m768693 D S.δ0 a 3)
      (m768693 D S.δ0 a 2) hs0 (htop 0 (by decide)) (htop 3 (by decide))
      (htop 2 (by decide)) (hLabelBound _ _) (hLabelBound _ _) (hLabelBound _ _) (hLabelBound _ _) (hLabelBound _ _) (hLabelBound _ _)
      (fun h12 h13 h23 hqLower hTwoLe7 hq3 => hMainAux fun i j => by
        fin_cases i <;> fin_cases j <;>
          first
          | assumption
          | (rw [ext_norm_lt_one, Valuation.map_neg]; assumption)
          | (simp [derivativeBracket]; exact hENonneg))
      (ext_norm_le_one D a 1 0 3)
      (ext_norm_le_one D a 1 0 2)
      (ext_norm_le_one D a 1 3 2) (hmi 1)
      (ext_max_val_lt D S.projectedUnitValuation S.δ0 a 0 _ _ hN hep hle hLabelBound
        (hMaxBound6 0 (htop 0 (by decide))) (by simp [kleinFourPermute, swapPairs3, hs0]))
      (ext_max_val_lt D S.projectedUnitValuation S.δ0 a 3 _ _ hN hep hle hLabelBound
        (hMaxBound6 3 (htop 3 (by decide))) (by simp [kleinFourPermute, swapPairs3, hs0]))
      (by
        have h := hMaxBound6 2 (htop 2 (by decide))
        rw [ext_norm_pow_eq] at h
        convert h using 3
        simp [kleinFourPermute, swapPairs3, derivativeBracket]
        try ring)
      (fun h0 h1 h2' => val_y_le_max S.projectedUnitValuation (fun k => a k * m768693 D S.δ0 a k) _
        (ext_norm_eq_one D S.δ0 a) 2 (by
          intro j hj
          fin_cases j <;> first | exact absurd rfl hj | assumption))
      (ext_max_val_eq D S.projectedUnitValuation a _ _ hN hep h2 hle hLabelBound hs.eq 0 1 hs0 _
        (by unfold derivativeBracket; ring))
      (by
        have h := ext_max_val_eq D S.projectedUnitValuation a _ _ hN hep h2 hle hLabelBound hs.eq 3 1 hs0
          (a 2 ^ 7 * derivativeBracket D a 3 2 - a 0 ^ 7 * derivativeBracket D a 0 3) (by unfold derivativeBracket; ring)
        rw [add_comm]
        refine val_two_div_le S.projectedUnitValuation h2 h ?_
        rw [map_mul, map_pow, htop 0 (by decide)]
        exact mul_le_mul' le_rfl (hLabelBound _ _))
      (val_a_le_max S.projectedUnitValuation a _ hN h2 hle hs.eq 1 hs0 _ (by ring))
    have hSymSwap := ext_min_val_le D S.projectedUnitValuation a _ _ hep h2 e hwe 0 3 2
      (htop 2 (by decide)) (val_a_le_max S.projectedUnitValuation a _ hN h2 hle hs.eq 1 hs0 _
        (by ring)) hLeftAux2
    have hCombo31Lt := ext_min_val_le D S.projectedUnitValuation a _ _ hep h2 e hwe 0 2 3
      (htop 3 (by decide)) (val_a_le_max S.projectedUnitValuation a _ hN h2 hle hs.eq 1 hs0 _
        (by ring)) hTPowThirteen
    have hCombo23Lt := ext_min_val_le D S.projectedUnitValuation a _ _ hep h2 e hwe 3 2 0
      (htop 0 (by decide)) (val_a_le_max S.projectedUnitValuation a _ hN h2 hle hs.eq 1 hs0 _
        (by ring)) hInvBound7
    refine ⟨e, hwe, ?_⟩
    intro i j hij hi hj
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | exact absurd hi (ne_of_lt hs0)
      | exact absurd hj (ne_of_lt hs0)
      | exact hSymSwap.1
      | exact hSymSwap.2
      | exact hCombo31Lt.1
      | exact hCombo31Lt.2
      | exact hCombo23Lt.1
      | exact hCombo23Lt.2
  · have hs0 : S.projectedUnitValuation (a 2) < n746359 S.projectedUnitValuation a := hOff2
    obtain ⟨e, hwe, hLeftAux2, hTPowThirteen, hInvBound7⟩ := val_N_inv_le S.projectedUnitValuation (n746359 S.projectedUnitValuation a)
      (f670928 D S.projectedUnitValuation a) hN hep h2 (a 2) (a 0) (a 3) (a 1) (derivativeBracket D a 0 3)
      (derivativeBracket D a 0 1) (derivativeBracket D a 3 1) (derivativeBracket D a 2 0) (derivativeBracket D a 2 3)
      (derivativeBracket D a 2 1) (m768693 D S.δ0 a 2) (m768693 D S.δ0 a 0) (m768693 D S.δ0 a 3)
      (m768693 D S.δ0 a 1) hs0 (htop 0 (by decide)) (htop 3 (by decide))
      (htop 1 (by decide)) (hLabelBound _ _) (hLabelBound _ _) (hLabelBound _ _) (hLabelBound _ _) (hLabelBound _ _) (hLabelBound _ _)
      (fun h12 h13 h23 hqLower hTwoLe7 hq3 => hMainAux fun i j => by
        fin_cases i <;> fin_cases j <;>
          first
          | assumption
          | (rw [ext_norm_lt_one, Valuation.map_neg]; assumption)
          | (simp [derivativeBracket]; exact hENonneg))
      (ext_norm_le_one D a 2 0 3)
      (ext_norm_le_one D a 2 0 1)
      (ext_norm_le_one D a 2 3 1) (hmi 2)
      (ext_max_val_lt D S.projectedUnitValuation S.δ0 a 0 _ _ hN hep hle hLabelBound
        (hMaxBound6 0 (htop 0 (by decide))) (by simp [kleinFourPermute, swapPairs3, hs0]))
      (ext_max_val_lt D S.projectedUnitValuation S.δ0 a 3 _ _ hN hep hle hLabelBound
        (hMaxBound6 3 (htop 3 (by decide))) (by simp [kleinFourPermute, swapPairs3, hs0]))
      (by
        have h := hMaxBound6 1 (htop 1 (by decide))
        rw [ext_norm_pow_eq] at h
        convert h using 3
        simp [kleinFourPermute, swapPairs3, derivativeBracket]
        try ring)
      (fun h0 h1 h2' => val_y_le_max S.projectedUnitValuation (fun k => a k * m768693 D S.δ0 a k) _
        (ext_norm_eq_one D S.δ0 a) 1 (by
          intro j hj
          fin_cases j <;> first | exact absurd rfl hj | assumption))
      (ext_max_val_eq D S.projectedUnitValuation a _ _ hN hep h2 hle hLabelBound hs.eq 0 2 hs0 _
        (by unfold derivativeBracket; ring))
      (by
        have h := ext_max_val_eq D S.projectedUnitValuation a _ _ hN hep h2 hle hLabelBound hs.eq 3 2 hs0
          (a 1 ^ 7 * derivativeBracket D a 3 1 - a 0 ^ 7 * derivativeBracket D a 0 3) (by unfold derivativeBracket; ring)
        rw [add_comm]
        refine val_two_div_le S.projectedUnitValuation h2 h ?_
        rw [map_mul, map_pow, htop 0 (by decide)]
        exact mul_le_mul' le_rfl (hLabelBound _ _))
      (val_a_le_max S.projectedUnitValuation a _ hN h2 hle hs.eq 2 hs0 _ (by ring))
    have hSymSwap := ext_min_val_le D S.projectedUnitValuation a _ _ hep h2 e hwe 0 3 1
      (htop 1 (by decide)) (val_a_le_max S.projectedUnitValuation a _ hN h2 hle hs.eq 2 hs0 _
        (by ring)) hLeftAux2
    have hCombo31Lt := ext_min_val_le D S.projectedUnitValuation a _ _ hep h2 e hwe 0 1 3
      (htop 3 (by decide)) (val_a_le_max S.projectedUnitValuation a _ hN h2 hle hs.eq 2 hs0 _
        (by ring)) hTPowThirteen
    have hCombo23Lt := ext_min_val_le D S.projectedUnitValuation a _ _ hep h2 e hwe 3 1 0
      (htop 0 (by decide)) (val_a_le_max S.projectedUnitValuation a _ hN h2 hle hs.eq 2 hs0 _
        (by ring)) hInvBound7
    refine ⟨e, hwe, ?_⟩
    intro i j hij hi hj
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | exact absurd hi (ne_of_lt hs0)
      | exact absurd hj (ne_of_lt hs0)
      | exact hSymSwap.1
      | exact hSymSwap.2
      | exact hCombo31Lt.1
      | exact hCombo31Lt.2
      | exact hCombo23Lt.1
      | exact hCombo23Lt.2
  · have hs0 : S.projectedUnitValuation (a 3) < n746359 S.projectedUnitValuation a := hOff2
    obtain ⟨e, hwe, hLeftAux2, hTPowThirteen, hInvBound7⟩ := val_N_inv_le S.projectedUnitValuation (n746359 S.projectedUnitValuation a)
      (f670928 D S.projectedUnitValuation a) hN hep h2 (a 3) (a 1) (a 2) (a 0) (derivativeBracket D a 1 2)
      (derivativeBracket D a 1 0) (derivativeBracket D a 2 0) (derivativeBracket D a 3 1) (derivativeBracket D a 3 2)
      (derivativeBracket D a 3 0) (m768693 D S.δ0 a 3) (m768693 D S.δ0 a 1) (m768693 D S.δ0 a 2)
      (m768693 D S.δ0 a 0) hs0 (htop 1 (by decide)) (htop 2 (by decide))
      (htop 0 (by decide)) (hLabelBound _ _) (hLabelBound _ _) (hLabelBound _ _) (hLabelBound _ _) (hLabelBound _ _) (hLabelBound _ _)
      (fun h12 h13 h23 hqLower hTwoLe7 hq3 => hMainAux fun i j => by
        fin_cases i <;> fin_cases j <;>
          first
          | assumption
          | (rw [ext_norm_lt_one, Valuation.map_neg]; assumption)
          | (simp [derivativeBracket]; exact hENonneg))
      (ext_norm_le_one D a 3 1 2)
      (ext_norm_le_one D a 3 1 0)
      (ext_norm_le_one D a 3 2 0) (hmi 3)
      (ext_max_val_lt D S.projectedUnitValuation S.δ0 a 1 _ _ hN hep hle hLabelBound
        (hMaxBound6 1 (htop 1 (by decide))) (by simp [kleinFourPermute, swapPairs3, hs0]))
      (ext_max_val_lt D S.projectedUnitValuation S.δ0 a 2 _ _ hN hep hle hLabelBound
        (hMaxBound6 2 (htop 2 (by decide))) (by simp [kleinFourPermute, swapPairs3, hs0]))
      (by
        have h := hMaxBound6 0 (htop 0 (by decide))
        rw [ext_norm_pow_eq] at h
        convert h using 3
        simp [kleinFourPermute, swapPairs3, derivativeBracket]
        try ring)
      (fun h0 h1 h2' => val_y_le_max S.projectedUnitValuation (fun k => a k * m768693 D S.δ0 a k) _
        (ext_norm_eq_one D S.δ0 a) 0 (by
          intro j hj
          fin_cases j <;> first | exact absurd rfl hj | assumption))
      (ext_max_val_eq D S.projectedUnitValuation a _ _ hN hep h2 hle hLabelBound hs.eq 1 3 hs0 _
        (by unfold derivativeBracket; ring))
      (by
        have h := ext_max_val_eq D S.projectedUnitValuation a _ _ hN hep h2 hle hLabelBound hs.eq 2 3 hs0
          (a 0 ^ 7 * derivativeBracket D a 2 0 - a 1 ^ 7 * derivativeBracket D a 1 2) (by unfold derivativeBracket; ring)
        rw [add_comm]
        refine val_two_div_le S.projectedUnitValuation h2 h ?_
        rw [map_mul, map_pow, htop 1 (by decide)]
        exact mul_le_mul' le_rfl (hLabelBound _ _))
      (val_a_le_max S.projectedUnitValuation a _ hN h2 hle hs.eq 3 hs0 _ (by ring))
    have hSymSwap := ext_min_val_le D S.projectedUnitValuation a _ _ hep h2 e hwe 1 2 0
      (htop 0 (by decide)) (val_a_le_max S.projectedUnitValuation a _ hN h2 hle hs.eq 3 hs0 _
        (by ring)) hLeftAux2
    have hCombo31Lt := ext_min_val_le D S.projectedUnitValuation a _ _ hep h2 e hwe 1 0 2
      (htop 2 (by decide)) (val_a_le_max S.projectedUnitValuation a _ hN h2 hle hs.eq 3 hs0 _
        (by ring)) hTPowThirteen
    have hCombo23Lt := ext_min_val_le D S.projectedUnitValuation a _ _ hep h2 e hwe 2 0 1
      (htop 1 (by decide)) (val_a_le_max S.projectedUnitValuation a _ hN h2 hle hs.eq 3 hs0 _
        (by ring)) hInvBound7
    refine ⟨e, hwe, ?_⟩
    intro i j hij hi hj
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | exact absurd hi (ne_of_lt hs0)
      | exact absurd hj (ne_of_lt hs0)
      | exact hSymSwap.1
      | exact hSymSwap.2
      | exact hCombo31Lt.1
      | exact hCombo31Lt.2
      | exact hCombo23Lt.1
      | exact hCombo23Lt.2

theorem ne_of_dim_lt {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : size2 γ < size2 γ') :
    γ < γ' := by
  rw [eq_coe_of_add_dim_neg_valuation_order2 h, eq_coe_of_add_dim_neg_valuation_order2 h', WithZero.coe_lt_coe, Multiplicative.ofAdd_lt,
    Prod.Lex.toLex_lt_toLex]
  exact Or.inl hl

theorem charP_pow_val_eq {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem p K F D) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0)
    (hgh : S.projectedUnitValuation g < S.projectedUnitValuation h) : size2 (S.projectedUnitValuation g) < size2 (S.projectedUnitValuation h) := by
  have hg0 : S.projectedUnitValuation g ≠ 0 := by simpa using hg
  have hhNonneg2 : S.projectedUnitValuation h ≠ 0 := by simpa using hh
  rcases lt_trichotomy (size2 (S.projectedUnitValuation g)) (size2 (S.projectedUnitValuation h)) with hl | hl | hl
  · exact hl
  · exact absurd (eq_of_dim_eq_of_valuation_order_eq8 hg0 hhNonneg2 hl (by rw [S.real2, S.real2])) (ne_of_lt hgh)
  · exact absurd (ne_of_dim_lt hhNonneg2 hg0 hl) (not_lt_of_gt hgh)

theorem charP_pow_val_le {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem p K F D) {g g' : F} (h : S.projectedUnitValuation (g' - g) < S.projectedUnitValuation g)
    (d : S.Dir) : S.w d g' = S.w d g := by
  by_cases h0 : g' - g = 0
  · rw [sub_eq_zero.mp h0]
  have hg : g ≠ 0 := by
    rintro rfl
    rw [map_zero] at h
    exact not_lt_zero h
  have hl := charP_pow_val_eq S h0 hg h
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
    (by rw [S.size, S.size]; exact charP_pow_val_eq S hg hh hgh)

theorem ext_pow_val_eq {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) : S.w d 2 < 1 := by
  have hs : S.projectedUnitValuation 2 < S.projectedUnitValuation 1 := by
    have := S.small
    rw [map_one]
    exact_mod_cast this
  have := charP_pow_val_lt S hs d
  rwa [map_one] at this


theorem ext_pow_val_le {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (e : F)
    (he : S.projectedUnitValuation e * n746359 S.projectedUnitValuation a ^ 8 = f670928 D S.projectedUnitValuation a ∧ ∀ i j, i ≠ j → S.projectedUnitValuation (a i) = n746359 S.projectedUnitValuation a →
      S.projectedUnitValuation (a j) = n746359 S.projectedUnitValuation a → S.projectedUnitValuation (a i ^ 8 + a j ^ 8) = n746359 S.projectedUnitValuation a ^ 8 ∧
        S.projectedUnitValuation (derivativeBracket D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.projectedUnitValuation a)
    (i j : Fin 4) (hij : i ≠ j) (hi : S.projectedUnitValuation (a i) = n746359 S.projectedUnitValuation a) (hj : S.projectedUnitValuation (a j) = n746359 S.projectedUnitValuation a)
    (d : S.Dir) : S.w d (e * (a i ^ 8 + a j ^ 8)) = S.w d (derivativeBracket D a i j / (a i * a j)) := by
  obtain ⟨hu, hl⟩ := he.2 i j hij hi hj
  refine (charP_pow_val_le S ?_ d).symm
  rw [map_mul, hu, he.1]
  exact hl

theorem choice_pow_val_bound (hCBound : Choice) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a)
    (ht : Top S a (algebraMap K F z) X) (d : S.Dir) (q : Fin 3 × Bool)
    (hq : IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) q)) :
    primaryBoundSquared D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) q) ≤ X ^ 2 ∧
      secondaryBound D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) q) ≤ S.w d 2 * X := by
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h := (hCBound K F D (S.w d) (S.δ d) a _ (ext_pow_val_eq S d) (S.ap d) hz' hs q).2 hq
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
    (reduction_main2 : secondaryOrder X = 0) (h0 : 0 ≤ secondaryOrder γ) : γ ≤ X :=
  (le_iff_valuation_order_ge_of_dim_eq2 h hX hl).mpr (by omega)

theorem val_zeta_eq_of {F : Type} [Field F] (w : Valuation F Γ) {ζ : F}
    (hz : ζ ^ 8 = -1) : w ζ = 1 := by
  have h : w ζ ^ 8 = 1 := by rw [← map_pow, hz, Valuation.map_neg, map_one]
  exact (pow_eq_one_iff.mp h).resolve_right (by norm_num)

theorem prod_le_prod_perm {ι : Type} [Fintype ι] (f g : ι → Γ) (τ : ι ≃ ι)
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
    n746359 w b = n746359 w a ∧ f670928 D w b = f670928 D w a := by
  have hWitness : ∀ i, w (b i) = w (a (σ i)) := fun i => by rw [hb, map_mul, hc, one_mul]
  have hp : ∀ i j, w (derivativeBracket D b i j) = w (derivativeBracket D a (σ i) (σ j)) := by
    intro i j
    have e : derivativeBracket D b i j =
        algebraMap K F (c i) * algebraMap K F (c j) * derivativeBracket D a (σ i) (σ j) := by
      simp only [derivativeBracket, hb, Derivation.leibniz, Derivation.map_algebraMap, smul_eq_mul]
      ring
    rw [e, map_mul, map_mul, hc, hc, one_mul, one_mul]
  have hN : n746359 w b = n746359 w a := prod_le_prod_perm _ _ σ hWitness
  refine ⟨hN, ?_⟩
  unfold f670928
  rw [hN, prod_le_prod_perm (fun q : Fin 4 × Fin 4 => w (derivativeBracket D b q.1 q.2))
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
    n746359 w (selectedColumn a (algebraMap K F z) q) = n746359 w a ∧ f670928 D w (selectedColumn a (algebraMap K F z) q) = f670928 D w a := by
  obtain ⟨σ, c, hc, hb⟩ := ext_prod_val_le a z q
  have hu : w (algebraMap K F z) = 1 :=
    val_zeta_eq_of w (by rw [← map_pow, hz, map_neg, map_one])
  refine ext_prod_val_eq D w a _ σ c (fun i => ?_) hb
  rcases hc i with h | h <;> rw [h]
  · rw [map_one, map_one]
  · exact hu

theorem charP_prod_val_eq {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem p K F D) (a : Fin 4 → F) (i j : Fin 4) :
    S.projectedUnitValuation (a i ^ 4 * a j ^ 4) ≤ n746359 S.projectedUnitValuation a ^ 8 := by
  have hi : S.projectedUnitValuation (a i) ≤ n746359 S.projectedUnitValuation a :=
    Finset.le_sup (f := fun k => S.projectedUnitValuation (a k)) (Finset.mem_univ i)
  have hj : S.projectedUnitValuation (a j) ≤ n746359 S.projectedUnitValuation a :=
    Finset.le_sup (f := fun k => S.projectedUnitValuation (a k)) (Finset.mem_univ j)
  rw [map_mul, map_pow, map_pow, show 8 = 4 + 4 from rfl, pow_add]
  exact mul_le_mul' (pow_le_pow_left' hi 4) (pow_le_pow_left' hj 4)

theorem ext_sum_val_eq {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (x y c : F) (hN : n746359 S.projectedUnitValuation a ≠ 0)
    (hy : S.projectedUnitValuation y = n746359 S.projectedUnitValuation a ^ 8) (hc : S.projectedUnitValuation c ≤ n746359 S.projectedUnitValuation a ^ 8) (hxy : x - y = 2 * c)
    (d : S.Dir) : S.w d x = S.w d y := by
  refine charP_pow_val_le S ?_ d
  have h2 : S.projectedUnitValuation 2 < 1 := by
    have := S.small
    exact_mod_cast this
  have hpos : 0 < n746359 S.projectedUnitValuation a ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  rw [hxy, hy, map_mul]
  calc S.projectedUnitValuation 2 * S.projectedUnitValuation c ≤ S.projectedUnitValuation 2 * n746359 S.projectedUnitValuation a ^ 8 := mul_le_mul' le_rfl hc
    _ < n746359 S.projectedUnitValuation a ^ 8 := mul_lt_of_lt_one_left hpos h2

theorem ext_sum_val_lt {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hN : n746359 S.projectedUnitValuation a ≠ 0) (hP : S.projectedUnitValuation (a 0 ^ 4 - a 1 ^ 4) = n746359 S.projectedUnitValuation a ^ 4) (i j : Fin 4)
    (hij : i = 0 ∧ j = 1 ∨ i = 2 ∧ j = 3) (d : S.Dir) :
    S.w d (a i ^ 8 + a j ^ 8) = S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 := by
  have hy : S.projectedUnitValuation ((a 0 ^ 4 - a 1 ^ 4) ^ 2) = n746359 S.projectedUnitValuation a ^ 8 := by rw [map_pow, hP, ← pow_mul]
  rw [← map_pow]
  rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ext_sum_val_eq S a _ _ _ hN hy (charP_prod_val_eq S a 0 1) (by ring) d
  · exact ext_sum_val_eq S a _ _ (a 2 ^ 4 * a 2 ^ 4 - a 0 ^ 4 * a 0 ^ 4 + a 0 ^ 4 * a 1 ^ 4)
      hN hy (Valuation.map_add_le _ (Valuation.map_sub_le _ (charP_prod_val_eq S a 2 2)
        (charP_prod_val_eq S a 0 0)) (charP_prod_val_eq S a 0 1))
      (by linear_combination heq) d

theorem ext_sum_val_le_max {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hN : n746359 S.projectedUnitValuation a ≠ 0) (hR : S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) = n746359 S.projectedUnitValuation a ^ 4) (i j : Fin 4)
    (hij : i = 0 ∧ j = 2 ∨ i = 1 ∧ j = 3) (d : S.Dir) :
    S.w d (a i ^ 8 + a j ^ 8) = S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 := by
  have hy : S.projectedUnitValuation ((a 0 ^ 4 - a 2 ^ 4) ^ 2) = n746359 S.projectedUnitValuation a ^ 8 := by rw [map_pow, hR, ← pow_mul]
  rw [← map_pow]
  rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ext_sum_val_eq S a _ _ _ hN hy (charP_prod_val_eq S a 0 2) (by ring) d
  · exact ext_sum_val_eq S a _ _ (a 1 ^ 4 * a 1 ^ 4 - a 0 ^ 4 * a 0 ^ 4 + a 0 ^ 4 * a 2 ^ 4)
      hN hy (Valuation.map_add_le _ (Valuation.map_sub_le _ (charP_prod_val_eq S a 1 1)
        (charP_prod_val_eq S a 0 0)) (charP_prod_val_eq S a 0 2))
      (by linear_combination heq) d

theorem ext_sum_val_ne {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hN : n746359 S.projectedUnitValuation a ≠ 0) (hQ : S.projectedUnitValuation (a 1 ^ 4 - a 2 ^ 4) = n746359 S.projectedUnitValuation a ^ 4) (i j : Fin 4)
    (hij : i = 1 ∧ j = 2 ∨ i = 0 ∧ j = 3) (d : S.Dir) :
    S.w d (a i ^ 8 + a j ^ 8) = S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 := by
  have hy : S.projectedUnitValuation ((a 1 ^ 4 - a 2 ^ 4) ^ 2) = n746359 S.projectedUnitValuation a ^ 8 := by rw [map_pow, hQ, ← pow_mul]
  rw [← map_pow]
  rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ext_sum_val_eq S a _ _ _ hN hy (charP_prod_val_eq S a 1 2) (by ring) d
  · exact ext_sum_val_eq S a _ _ (a 1 ^ 4 * a 2 ^ 4) hN hy (charP_prod_val_eq S a 1 2)
      (by linear_combination heq) d

theorem val_e_lt_one {F : Type} [Field F] (w : Valuation F Γ)
    (e P R Q L1 L2 hCoordBounds hNeg hSq2 ScaledFormElimination : F) (h1 : w (e * hNeg) = w L1) (h2 : w (e * hSq2) = w L2)
    (h3 : w (e * ScaledFormElimination) = w hCoordBounds) (hStepLe2 : w hNeg = w P ^ 2) (hScaledSum4 : w hSq2 = w R ^ 2)
    (hJoint3 : w ScaledFormElimination = w Q ^ 2) :
    w (e ^ 2 * P ^ 2 * R * Q) ^ 2 = w L1 ^ 2 * w L2 * w hCoordBounds ∧
      w (e ^ 2 * P * R ^ 2 * Q) ^ 2 = w L1 * w L2 ^ 2 * w hCoordBounds := by
  rw [← h1, ← h2, ← h3]
  simp only [map_mul, hStepLe2, hScaledSum4, hJoint3, pow_succ, pow_zero, one_mul]
  constructor <;> ac_rfl

theorem ext_root_e_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hN : n746359 S.projectedUnitValuation a ≠ 0) (X : Γ)
    (h1 : S.projectedUnitValuation (a 0 ^ 4 - a 1 ^ 4) = n746359 S.projectedUnitValuation a ^ 4 ∧ S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) = n746359 S.projectedUnitValuation a ^ 4 ∧
      S.projectedUnitValuation (a 1 ^ 4 - a 2 ^ 4) = n746359 S.projectedUnitValuation a ^ 4)
    (e : F) (he : S.projectedUnitValuation e * n746359 S.projectedUnitValuation a ^ 8 = f670928 D S.projectedUnitValuation a ∧ ∀ i j, i ≠ j → S.projectedUnitValuation (a i) = n746359 S.projectedUnitValuation a →
      S.projectedUnitValuation (a j) = n746359 S.projectedUnitValuation a → S.projectedUnitValuation (a i ^ 8 + a j ^ 8) = n746359 S.projectedUnitValuation a ^ 8 ∧
        S.projectedUnitValuation (derivativeBracket D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.projectedUnitValuation a)
    (d : S.Dir) (i j k l m n : Fin 4) (hij : i = 0 ∧ j = 1 ∨ i = 2 ∧ j = 3)
    (hCeil : k = 0 ∧ l = 2 ∨ k = 1 ∧ l = 3) (hmn : m = 1 ∧ n = 2 ∨ m = 0 ∧ n = 3)
    (hi : S.projectedUnitValuation (a i) = n746359 S.projectedUnitValuation a) (hj : S.projectedUnitValuation (a j) = n746359 S.projectedUnitValuation a)
    (hk : S.projectedUnitValuation (a k) = n746359 S.projectedUnitValuation a) (hl : S.projectedUnitValuation (a l) = n746359 S.projectedUnitValuation a)
    (hm : S.projectedUnitValuation (a m) = n746359 S.projectedUnitValuation a) (hn : S.projectedUnitValuation (a n) = n746359 S.projectedUnitValuation a)
    (hG : S.w d (derivativeBracket D a i j / (a i * a j)) ^ 2 * S.w d (derivativeBracket D a k l / (a k * a l)) *
      S.w d (derivativeBracket D a m n / (a m * a n)) ≤ X ^ 2)
    (hG' : S.w d (derivativeBracket D a i j / (a i * a j)) * S.w d (derivativeBracket D a k l / (a k * a l)) ^ 2 *
      S.w d (derivativeBracket D a m n / (a m * a n)) ≤ X ^ 2) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hijNe : i ≠ j := by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hklNe : k ≠ l := by rcases hCeil with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hmnNe : m ≠ n := by rcases hmn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  obtain ⟨s1, s2⟩ := val_e_lt_one (S.w d) e _ _ _ _ _ _ _ _ _
    (ext_pow_val_le S a e he i j hijNe hi hj d)
    (ext_pow_val_le S a e he k l hklNe hk hl d)
    (ext_pow_val_le S a e he m n hmnNe hm hn d)
    (ext_sum_val_lt S a heq hN h1.1 i j hij d)
    (ext_sum_val_le_max S a heq hN h1.2.1 k l hCeil d)
    (ext_sum_val_ne S a heq hN h1.2.2 m n hmn d)
  exact ⟨(pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp (s1 ▸ hG),
    (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp (s2 ▸ hG')⟩

theorem val_a_mul_b_le {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (hNondeg : ∀ i j, i ≠ j → max (w (a i)) (w (a j)) = n746359 w a) :
    (∃ i j : Fin 4, (i = 0 ∧ j = 1 ∨ i = 2 ∧ j = 3) ∧ w (a i) = n746359 w a ∧ w (a j) = n746359 w a) ∧
    (∃ i j : Fin 4, (i = 0 ∧ j = 2 ∨ i = 1 ∧ j = 3) ∧ w (a i) = n746359 w a ∧ w (a j) = n746359 w a) ∧
    (∃ i j : Fin 4, (i = 1 ∧ j = 2 ∨ i = 0 ∧ j = 3) ∧ w (a i) = n746359 w a ∧ w (a j) = n746359 w a) := by
  have t : ∀ i j : Fin 4, i ≠ j → w (a i) = n746359 w a ∨ w (a j) = n746359 w a := fun i j h => by
    rcases max_choice (w (a i)) (w (a j)) with e | e <;> rw [hNondeg i j h] at e
    · exact Or.inl e.symm
    · exact Or.inr e.symm
  have hTriZeroOne := t 0 1 (by decide)
  have hChain2_2 := t 0 2 (by decide)
  have hChain3_2 := t 0 3 (by decide)
  have hChain1 := t 1 2 (by decide)
  have hOrderComparison := t 1 3 (by decide)
  have hMax23 := t 2 3 (by decide)
  refine ⟨?_, ?_, ?_⟩
  · by_cases h0 : w (a 0) = n746359 w a
    · by_cases h1 : w (a 1) = n746359 w a
      · exact ⟨0, 1, Or.inl ⟨rfl, rfl⟩, h0, h1⟩
      · exact ⟨2, 3, Or.inr ⟨rfl, rfl⟩, hChain1.resolve_left h1, hOrderComparison.resolve_left h1⟩
    · exact ⟨2, 3, Or.inr ⟨rfl, rfl⟩, hChain2_2.resolve_left h0, hChain3_2.resolve_left h0⟩
  · by_cases h0 : w (a 0) = n746359 w a
    · by_cases h2 : w (a 2) = n746359 w a
      · exact ⟨0, 2, Or.inl ⟨rfl, rfl⟩, h0, h2⟩
      · exact ⟨1, 3, Or.inr ⟨rfl, rfl⟩, hChain1.resolve_right h2, hMax23.resolve_left h2⟩
    · exact ⟨1, 3, Or.inr ⟨rfl, rfl⟩, hTriZeroOne.resolve_left h0, hChain3_2.resolve_left h0⟩
  · by_cases h1 : w (a 1) = n746359 w a
    · by_cases h2 : w (a 2) = n746359 w a
      · exact ⟨1, 2, Or.inl ⟨rfl, rfl⟩, h1, h2⟩
      · exact ⟨0, 3, Or.inr ⟨rfl, rfl⟩, hChain2_2.resolve_right h2, hMax23.resolve_left h2⟩
    · exact ⟨0, 3, Or.inr ⟨rfl, rfl⟩, hTriZeroOne.resolve_right h1, hOrderComparison.resolve_left h1⟩

namespace Estimates22

theorem gamma_estimate_chain {N m S p q ε X : Γ} (hN : N ≠ 0) (hm : m ≠ 0) (hp : p ≠ 0)
    (hNotDvd : p ≤ N ^ 4) (hε : ε * N ^ 8 * m * N ≤ S) (hq : q < p ^ 2 / N ^ 8)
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
    exact mul_le_mul' le_rfl (mul_le_mul' hNotDvd le_rfl)
  calc ε ^ 2 * p ^ 2 * N ^ 4 * N ^ 4 = ε ^ 2 * (p ^ 2 * N ^ 4) * N ^ 4 := by
        rw [mul_assoc (ε ^ 2)]
    _ ≤ ε ^ 2 * (p * (N ^ 4) ^ 2) * N ^ 4 := by gcongr
    _ = ε ^ 2 * p * (N ^ 4) ^ 2 * N ^ 4 := by simp only [mul_assoc]

theorem val_a_sub_b_le {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) :
    ∃ k, n746359 w a = w (a k) := by
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => w (a i)
  exact ⟨k, hk⟩

theorem val_a_sub_b_lt {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (ha : a 0 ≠ 0) : n746359 w a ≠ 0 := by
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
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (i j : Fin 4) (hPos13 : Γ)
    (hmax : max (S.projectedUnitValuation (a i)) (S.projectedUnitValuation (a j)) = hPos13) (d : S.Dir) :
    ∃ c, (c = i ∨ c = j) ∧ S.projectedUnitValuation (a c) = hPos13 ∧
      S.w d (a c) = max (S.w d (a i)) (S.w d (a j)) := by
  rcases lt_trichotomy (S.projectedUnitValuation (a i)) (S.projectedUnitValuation (a j)) with h | h | h
  · have hd := charP_pow_val_lt S h d
    exact ⟨j, Or.inr rfl, by rw [← hmax, max_eq_right h.le], (max_eq_right hd.le).symm⟩
  · have hi : S.projectedUnitValuation (a i) = hPos13 := by rw [← hmax, h, max_self]
    rcases le_total (S.w d (a i)) (S.w         d (a j)) with hd | hd
    · exact ⟨j, Or.inr rfl, by rw [←           h]; exact hi, (max_eq_right hd).symm⟩
    · exact ⟨i, Or.inl rfl, hi, (max_eq_left   hd).symm⟩
  · have hd := charP_pow_val_lt S h d
    exact ⟨i, Or.inl rfl, by rw [← hmax, max_eq_left h.le], (max_eq_left hd.le).symm⟩

theorem ext_mul_val_le {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (t : Fin 4) (d : S.Dir)
    (ht : S.w d (a t) = n746359 (S.w d) a) : S.projectedUnitValuation (a t) = n746359 S.projectedUnitValuation a := by
  obtain ⟨k, hk⟩ := val_a_sub_b_le S.projectedUnitValuation a
  refine le_antisymm (Finset.le_sup (f := fun i => S.projectedUnitValuation (a i)) (Finset.mem_univ t)) ?_
  rw [hk]
  by_contra h
  have hd := charP_pow_val_lt S (not_le.mp h) d
  rw [ht] at hd
  exact absurd (Finset.le_sup (f := fun i => S.w d (a i)) (Finset.mem_univ k)) (not_le.mpr hd)

theorem ext_mul_val_eq {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (hN : n746359 S.projectedUnitValuation a ≠ 0)
    (hP : S.projectedUnitValuation (a 0 ^ 4 - a 1 ^ 4) = n746359 S.projectedUnitValuation a ^ 4) (d : S.Dir) :
    S.w d (a 0 ^ 8 - a 1 ^ 8) = S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 := by
  have hy : S.projectedUnitValuation ((a 0 ^ 4 - a 1 ^ 4) ^ 2) = n746359 S.projectedUnitValuation a ^ 8 := by rw [map_pow, hP, ← pow_mul]
  have h1 : S.projectedUnitValuation (a 1) ≤ n746359 S.projectedUnitValuation a :=
    Finset.le_sup (f := fun k => S.projectedUnitValuation (a k)) (Finset.mem_univ 1)
  have hc : S.projectedUnitValuation (a 1 ^ 4 * (a 0 ^ 4 - a 1 ^ 4)) ≤ n746359 S.projectedUnitValuation a ^ 8 := by
    rw [map_mul, map_pow, hP, show 8 = 4 + 4 from rfl, pow_add]
    exact mul_le_mul' (pow_le_pow_left' h1 4) le_rfl
  rw [← map_pow]
  exact ext_sum_val_eq S a _ _ _ hN hy hc (by ring) d

theorem ext_mul_val_ne {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (hN : n746359 S.projectedUnitValuation a ≠ 0)
    (hP : S.projectedUnitValuation (a 0 ^ 4 - a 1 ^ 4) = n746359 S.projectedUnitValuation a ^ 4) (c : Fin 4) (d : S.Dir) :
    S.w d 4 * S.w d (a c) ^ 8 < S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 := by
  have h2 : S.projectedUnitValuation 2 < 1 := by
    have := S.small
    exact_mod_cast this
  have hc : S.projectedUnitValuation (a c) ≤ n746359 S.projectedUnitValuation a :=
    Finset.le_sup (f := fun k => S.projectedUnitValuation (a k)) (Finset.mem_univ c)
  have hpos : 0 < n746359 S.projectedUnitValuation a ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have h0 : S.projectedUnitValuation (4 * a c ^ 8) < S.projectedUnitValuation ((a 0 ^ 4 - a 1 ^ 4) ^ 2) := by
    rw [map_pow, hP, ← pow_mul, map_mul, map_pow, show (4 : F) = 2 * 2 by norm_num, map_mul]
    calc S.projectedUnitValuation 2 * S.projectedUnitValuation 2 * S.projectedUnitValuation (a c) ^ 8 ≤ S.projectedUnitValuation 2 * n746359 S.projectedUnitValuation a ^ 8 :=
          mul_le_mul' ((mul_le_mul' le_rfl h2.le).trans_eq (mul_one _)) (pow_le_pow_left' hc 8)
      _ < n746359 S.projectedUnitValuation a ^ 8 := mul_lt_of_lt_one_left hpos h2
  have hd := charP_pow_val_lt S h0 d
  rwa [map_mul, map_pow, map_pow] at hd

theorem ext_mul_val_ge {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a b : Fin 4 → F) (e : F) (X : Γ) (i j : Fin 4)
    (hN : n746359 w a ≠ 0) (hbAux : n746359 w b = n746359 w a) (hPermFrame : f670928 D w b = f670928 D w a)
    (hbe : w (octicDifference b) = w (a 0 ^ 4 - a 1 ^ 4) ^ 2) (hm0 : max (w (b 0)) (w (b 1)) ≠ 0)
    (hc : max (w (b 0)) (w (b 1)) * n746359 w a = w (a i) * w (a j))
    (hai : a i ≠ 0) (haj : a j ≠ 0)
    (hL : w (derivativeBracket D a i j / (a i * a j)) = w e * n746359 w a ^ 8)
    (hR : w (a 0 ^ 4 - a 2 ^ 4) = n746359 w a ^ 4) (hR' : w (a 1 ^ 4 - a 2 ^ 4) = n746359 w a ^ 4)
    (hP : a 0 ^ 4 - a 1 ^ 4 ≠ 0)
    (hq : w 4 * max (w (b 0)) (w (b 1)) ^ 8 < w (a 0 ^ 4 - a 1 ^ 4) ^ 2)
    (hDataZ : p531163 D w b ≤ X ^ 2) :
    w (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      w (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hp : w (a 0 ^ 4 - a 1 ^ 4) ≠ 0 := by simpa using hP
  have hNotDvd : w (a 0 ^ 4 - a 1 ^ 4) ≤ n746359 w a ^ 4 := by
    have h0 : w (a 0) ≤ n746359 w a := Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ 0)
    have h1 : w (a 1) ≤ n746359 w a := Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ 1)
    refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
    · rw [map_pow]; exact pow_le_pow_left' h0 4
    · rw [map_pow]; exact pow_le_pow_left' h1 4
  have hij : w (derivativeBracket D a i j) = w e * n746359 w a ^ 8 * (w (a i) * w (a j)) := by
    rw [map_div₀, map_mul, div_eq_iff (mul_ne_zero (by simpa using hai) (by simpa using haj))]
      at hL
    exact hL
  have hε : w e * n746359 w a ^ 8 * max (w (b 0)) (w (b 1)) * n746359 w a ≤
      Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D a q.1 q.2) := by
    rw [mul_assoc _ (max _ _), hc, ← hij]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D a q.1 q.2))
      (Finset.mem_univ (i, j))
  have hq' : w 4 * (max (w (b 0)) (w (b 1)) / n746359 w a) ^ 8 <
      w (a 0 ^ 4 - a 1 ^ 4) ^ 2 / n746359 w a ^ 8 := by
    rw [div_pow, ← mul_div_assoc]
    exact div_lt_div_of_pos_right hq (zero_lt_iff.mpr (pow_ne_zero _ hN))
  unfold p531163 o097893 e721402 at hDataZ
  rw [hPermFrame, hbAux, hbe] at hDataZ
  have h := gamma_estimate_chain hN hm0 hp hNotDvd hε hq' hDataZ
  simp only [map_mul, map_pow, hR, hR']
  exact h

theorem step_mul_bound (hHeightEstimates : DyadicOcticApproximationBounds) (hCBound : Choice) (hCAux7 : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X)
    (ho : IsSelectionBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.projectedUnitValuation a ^ 4)
    (hO : ¬ ∀ i j, S.projectedUnitValuation (a i - a j) < n746359 S.projectedUnitValuation a)
    (hNondeg : ∀ i j, i ≠ j → max (S.projectedUnitValuation (a i)) (S.projectedUnitValuation (a j)) = n746359 S.projectedUnitValuation a)
    (hX : X = f670928 D S.projectedUnitValuation a ^ 2) (hjm : normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a ≤ f670928 D S.projectedUnitValuation a)
    (hUnit : ∀ k, chartBound5 D S.projectedUnitValuation S.δ0 (kleinFourPermute k a) ≤ S.projectedUnitValuation 2 * f670928 D S.projectedUnitValuation a ^ 2)
    (h1 : S.projectedUnitValuation (a 0 ^ 4 - a 1 ^ 4) = n746359 S.projectedUnitValuation a ^ 4 ∧ S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) = n746359 S.projectedUnitValuation a ^ 4 ∧
      S.projectedUnitValuation (a 1 ^ 4 - a 2 ^ 4) = n746359 S.projectedUnitValuation a ^ 4)
    (e : F) (he : S.projectedUnitValuation e * n746359 S.projectedUnitValuation a ^ 8 = f670928 D S.projectedUnitValuation a ∧ ∀ i j, i ≠ j → S.projectedUnitValuation (a i) = n746359 S.projectedUnitValuation a →
      S.projectedUnitValuation (a j) = n746359 S.projectedUnitValuation a → S.projectedUnitValuation (a i ^ 8 + a j ^ 8) = n746359 S.projectedUnitValuation a ^ 8 ∧
        S.projectedUnitValuation (derivativeBracket D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.projectedUnitValuation a)
    (d : S.Dir)
    (s : Bool)
    (hr : IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (0, s)))
    (hc : e721402 (S.w d) (selectedColumn a (algebraMap K F z) (0, s)) < 1)
    (hDataZ : primaryBoundSquared D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (0, s)) ≤ X ^ 2)
    (hZAux9 : secondaryBound D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (0, s)) ≤ S.w d 2 * X) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  obtain ⟨hbAux, hPermFrame⟩ := ext_prod_val_lt D (S.w d) a z hz (0, s)
  have hN := val_a_sub_b_lt (S.w d) a (hs.ne 0)
  have hNBound := val_a_sub_b_lt S.projectedUnitValuation a (hs.ne 0)
  have hP0 : a 0 ^ 4 - a 1 ^ 4 ≠ 0 := by
    intro h
    have h' := h1.1
    rw [h, map_zero] at h'
    exact pow_ne_zero 4 hNBound h'.symm
  have hpos : p531163 D (S.w d) (selectedColumn a (algebraMap K F z) (0, s)) ≤ X ^ 2 :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hDataZ
  have hem : max (S.w d (selectedColumn a (algebraMap K F z) (0, s) 0))
      (S.w d (selectedColumn a (algebraMap K F z) (0, s) 1)) < n746359 (S.w d) a := by
    unfold e721402 at hc
    rw [hbAux, div_lt_one₀ (zero_lt_iff.mpr hN)] at hc
    exact hc
  have hOffNe := ext_mul_val_eq S a hNBound h1.1 d
  have hle : ∀ i, S.w d (a i) ≤ n746359 (S.w d) a := fun i =>
    Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ i)
  have hw0 : ∀ i, S.w d (a i) ≠ 0 := fun i => by simpa using hs.ne i
  obtain ⟨k, hk⟩ := val_a_sub_b_le (S.w d) a
  have hPowSplit : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
  cases s
  · have hb : selectedColumn a (algebraMap K F z) (0, false) = a := by simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates]
    rw [hb] at hem hpos hbAux hPermFrame
    have hx : S.w d (a 0) < n746359 (S.w d) a := (le_max_left _ _).trans_lt hem
    have hy : S.w d (a 1) < n746359 (S.w d) a := (le_max_right _ _).trans_lt hem
    have hex : S.w d (a 0) = n746359 (S.w d) a ∨ S.w d (a 1) = n746359 (S.w d) a ∨
        S.w d (a 2) = n746359 (S.w d) a ∨ S.w d (a 3) = n746359 (S.w d) a := by
      rcases hPowSplit with rfl | rfl | rfl | rfl
      · exact Or.inl hk.symm
      · exact Or.inr (Or.inl hk.symm)
      · exact Or.inr (Or.inr (Or.inl hk.symm))
      · exact Or.inr (Or.inr (Or.inr hk.symm))
    obtain ⟨h2, -⟩ := val_x_mul_y_lt (S.w d) (a 0)                      (a 1) (a 2) (a 3) _ hex (hle 2)
      (hle 3) hx hy (by linear_combination (-1 : F) * hs.eq)
    have hTwoPow3 := ext_mul_val_le S a 2 d h2
    obtain ⟨c, hContDiff2, hc0, hcd⟩ := ext_mul_val_lt                     S a 0 1 _ (hNondeg 0 1 (by decide)) d
    have hR : S.w d (a 0 ^ 4 - a 2 ^ 4) = n746359 (S.w d) a ^ 4 := by
      rw [Valuation.map_sub_eq_of_lt_right _ (by
        rw [map_pow, map_pow, h2]; exact pow_lt_pow_left₀ hx     zero_le (by norm_num)), map_pow, h2]
    have hR' : S.w d (a 1 ^ 4 - a 2 ^ 4) = n746359 (S.w d) a ^ 4 := by
      rw [Valuation.map_sub_eq_of_lt_right _ (by
        rw [map_pow, map_pow, h2]; exact pow_lt_pow_left₀ hy     zero_le (by norm_num)), map_pow, h2]
    have hcBound3 : c ≠ 2 := by rcases hContDiff2 with rfl | rfl <;> decide
    have hL : S.w d (derivativeBracket D a c 2 / (a c * a 2)) = S.w d e * n746359 (S.w d) a ^ 8 := by
      rw [← ext_pow_val_le S a e he c 2 hcBound3 hc0 hTwoPow3 d,          map_mul]
      rcases hContDiff2 with rfl | rfl
      · rw [ext_sum_val_le_max S a hs.eq hNBound h1.2.1 0 2 (Or.inl         ⟨rfl, rfl⟩) d, hR, ← pow_mul]
      · rw [ext_sum_val_ne S a hs.eq hNBound h1.2.2 1 2 (Or.inl         ⟨rfl, rfl⟩) d, hR', ← pow_mul]
    refine ext_mul_val_ge D (S.w d) a a e X c 2 hN                      hbAux hPermFrame hOffNe
      (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (hw0 0)) (le_max_left _ _)))
      (by rw [← hcd, h2]) (hs.ne c) (hs.ne 2) hL hR hR' hP0
      (by rw [← hcd]; exact ext_mul_val_ne S a hNBound                  h1.1 c d) hpos
  · have hb : selectedColumn a (algebraMap K F z) (0, true) = swapPairs3 a := by simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates]
    have hNonneg6 : swapPairs3 a 0 = a 2 := rfl
    have hb1 : swapPairs3 a 1 = a 3 := rfl
    rw [hb] at hem hpos hbAux hPermFrame
    rw [hNonneg6, hb1] at hem
    have hx : S.w d (a 2) < n746359 (S.w d) a := (le_max_left _ _).trans_lt hem
    have hy : S.w d (a 3) < n746359 (S.w d) a := (le_max_right _ _).trans_lt hem
    have hex : S.w d (a 2) = n746359 (S.w d) a ∨ S.w d (a 3) = n746359 (S.w d) a ∨
        S.w d (a 0) = n746359 (S.w d) a ∨ S.w d (a 1) = n746359 (S.w d) a := by
      rcases hPowSplit with rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inl hk.symm))
      · exact Or.inr (Or.inr (Or.inr hk.symm))
      · exact Or.inl hk.symm
      · exact Or.inr (Or.inl hk.symm)
    obtain ⟨h0, hFirst⟩ := val_x_mul_y_lt (S.w d) (a 2) (a                    3) (a 0) (a 1) _ hex (hle 0)
      (hle 1) hx hy (by linear_combination hs.eq)
    have hZeroBound5 := ext_mul_val_le S a 0 d h0
    obtain ⟨c, hContDiff2, hc0, hcd⟩ := ext_mul_val_lt S a 2                      3 _ (hNondeg 2 3 (by decide)) d
    have hR : S.w d (a 0 ^ 4 - a 2 ^ 4) = n746359 (S.w d) a ^ 4 := by
      rw [Valuation.map_sub_eq_of_lt_left _ (by
        rw [map_pow, map_pow, h0]; exact pow_lt_pow_left₀ hx zero_le    (by norm_num)), map_pow, h0]
    have hR' : S.w d (a 1 ^ 4 - a 2 ^ 4) = n746359 (S.w d) a ^ 4 := by
      rw [Valuation.map_sub_eq_of_lt_left _ (by
        rw [map_pow, map_pow, hFirst]; exact pow_lt_pow_left₀ hx zero_le (by norm_num)), map_pow,
        hFirst]
    have hcBound3 : (0 : Fin 4) ≠ c := by rcases hContDiff2 with rfl | rfl <;> decide
    have hL : S.w d (derivativeBracket D a 0 c / (a 0 * a c)) = S.w d e * n746359 (S.w d) a ^ 8 := by
      rw [← ext_pow_val_le S a e he 0 c hcBound3 hZeroBound5 hc0 d, map_mul]
      rcases hContDiff2 with rfl | rfl
      · rw [ext_sum_val_le_max S a hs.eq hNBound h1.2.1 0 2 (Or.inl                ⟨rfl, rfl⟩) d, hR, ← pow_mul]
      · rw [ext_sum_val_ne S a hs.eq hNBound h1.2.2 0 3 (Or.inr                ⟨rfl, rfl⟩) d, hR', ← pow_mul]
    have hbe : octicDifference (swapPairs3 a) = a 0 ^ 8 - a 1 ^ 8 := by
      unfold octicDifference
      rw [hNonneg6, hb1]
      linear_combination (-1 : F) * hs.eq
    refine ext_mul_val_ge D (S.w d) a (swapPairs3 a) e X 0                        c hN hbAux hPermFrame
      (by rw [hbe]; exact hOffNe)
      (by rw [hNonneg6]; exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (hw0 2)) (le_max_left _ _)))
      (by rw [hNonneg6, hb1, ← hcd, h0, mul_comm]) (hs.ne 0) (hs.ne c)   hL hR hR' hP0
      (by rw [hNonneg6, hb1, ← hcd]; exact ext_mul_val_ne S a                   hNBound h1.1 c d) hpos

theorem gamma_scaled_bound (ε N m r p q f670928 denomFactor hScaleLe4 X : Γ) (hN : N ≠ 0) (hm : m ≠ 0)
    (hr : r ≠ 0) (hep : ε * N ^ 8 * m * N ≤ f670928 * N ^ 2) (hnb : denomFactor * N ^ 8 = r ^ 2)
    (h4 : hScaleLe4 * m ^ 8 ≤ r ^ 2)
    (hDataZ : f670928 ^ 4 * denomFactor ^ 2 / ((m / N) ^ 4 * max denomFactor (hScaleLe4 * (m / N) ^ 8)) ≤ X ^ 2)
    (hp : p ≤ N ^ 4) (hq : q ≤ N ^ 4) (hrFourth : r ≤ N ^ 4) :
    ε ^ 2 * p ^ 2 * r * q ≤ X ∧ ε ^ 2 * p * r ^ 2 * q ≤ X := by
  have hEightLower : (0 : Γ) < N ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have hONe : denomFactor ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hnb
    exact hr ((pow_eq_zero_iff two_ne_zero).mp hnb.symm)
  have hMaxBound : max denomFactor (hScaleLe4 * (m / N) ^ 8) = denomFactor := by
    refine max_eq_left ?_
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ hEightLower, hnb]
    exact h4
  rw [hMaxBound] at hDataZ
  have ht : m / N ≠ 0 := div_ne_zero hm hN
  have hScaleEstimate13 : ε * N ^ 8 * (m / N) ≤ f670928 := by
    have hN2 : (0 : Γ) < N ^ 2 := zero_lt_iff.mpr (pow_ne_zero _ hN)
    rw [← mul_le_mul_iff_left₀ hN2]
    calc ε * N ^ 8 * (m / N) * N ^ 2 = ε * N ^ 8 * (m / N * N) * N := by
          rw [pow_two]; ac_rfl
      _ = ε * N ^ 8 * m * N := by rw [div_mul_cancel₀ _ hN]
      _ ≤ f670928 * N ^ 2 := hep
  generalize m / N = t at hDataZ hScaleEstimate13 ht
  have hden : (0 : Γ) < t ^ 4 * denomFactor := zero_lt_iff.mpr (mul_ne_zero (pow_ne_zero _ ht) hONe)
  have hG : (ε ^ 2 * N ^ 4 * (r * N ^ 4) * N ^ 4) ^ 2 ≤ X ^ 2 := by
    refine le_trans ?_ hDataZ
    rw [le_div_iff₀ hden]
    calc (ε ^ 2 * N ^ 4 * (r * N ^ 4) * N ^ 4) ^ 2 * (t ^ 4 * denomFactor)
        = ε ^ 4 * N ^ 24 * t ^ 4 * denomFactor * r ^ 2 := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ = (ε * N ^ 8 * t) ^ 4 * denomFactor ^ 2 := by
          rw [← hnb]; simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ f670928 ^ 4 * denomFactor ^ 2 := mul_le_mul' (pow_le_pow_left₀ zero_le hScaleEstimate13 4) le_rfl
  have hG' := (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp hG
  constructor
  · refine le_trans ?_ hG'
    calc ε ^ 2 * p ^ 2 * r * q ≤ ε ^ 2 * (N ^ 4) ^ 2 * r * N ^ 4 :=
          mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hp 2)) le_rfl) hq
      _ = ε ^ 2 * N ^ 4 * (r * N ^ 4) * N ^ 4 := by rw [pow_two (N ^ 4)]; ac_rfl
  · refine le_trans ?_ hG'
    exact mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hp)
      (by rw [pow_two]; exact mul_le_mul' le_rfl hrFourth)) hq

theorem ext_quot_val_le {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (hNondeg : ∀ i j, i ≠ j → max (S.projectedUnitValuation (a i)) (S.projectedUnitValuation (a j)) = n746359 S.projectedUnitValuation a) (d : S.Dir)
    (k l u v : Fin 4) (hku : k ≠ u) (hkv : k ≠ v) (hlu : l ≠ u) (hlv : l ≠ v) (hCeil : k ≠ l)
    (huv : u ≠ v) (imported_bound_spec : ∀ t, t = k ∨ t = l ∨ t = u ∨ t = v)
    (heq : a k ^ 8 - a l ^ 8 = a u ^ 8 - a v ^ 8)
    (hc : max (S.w d (a k)) (S.w d (a l)) < n746359 (S.w d) a) :
    ∃ i j, i ≠ j ∧ S.projectedUnitValuation (a i) = n746359 S.projectedUnitValuation a ∧ S.projectedUnitValuation (a j) = n746359 S.projectedUnitValuation a ∧
      S.w d (a j) = n746359 (S.w d) a ∧ S.w d (a i) < n746359 (S.w d) a ∧
      max (S.w d (a k)) (S.w d (a l)) = S.w d (a i) := by
  have hle : ∀ t, S.w d (a t) ≤ n746359 (S.w d) a := fun t =>
    Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ t)
  have hRankBound : ∀ t, S.projectedUnitValuation (a t) ≤ n746359 S.projectedUnitValuation a := fun t =>
    Finset.le_sup (f := fun k => S.projectedUnitValuation (a k)) (Finset.mem_univ t)
  have hk : S.w d (a k) < n746359 (S.w d) a := lt_of_le_of_lt (le_max_left _ _) hc
  have hl : S.w d (a l) < n746359 (S.w d) a := lt_of_le_of_lt (le_max_right _ _) hc
  have hMulLe33 : ∀ t, S.w d (a t) < n746359 (S.w d) a → S.w d (a t ^ 8) < n746359 (S.w d) a ^ 8 :=
    fun t h => by rw [map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
  have hK : S.w d (a u ^ 8 - a v ^ 8) < n746359 (S.w d) a ^ 8 :=
    heq ▸ lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (hMulLe33 k hk) (hMulLe33 l hl))
  have hK' : S.w d (a v ^ 8 - a u ^ 8) < n746359 (S.w d) a ^ 8 := by
    rw [Valuation.map_sub_swap]; exact hK
  have key : ∀ x y, S.w d (a x ^ 8 - a y ^ 8) < n746359 (S.w d) a ^ 8 →
      S.w d (a x) = n746359 (S.w d) a → S.w d (a y) = n746359 (S.w d) a := fun x y hxy hx => by
    by_contra hy
    have hy' := hMulLe33 y (lt_of_le_of_ne (hle y) hy)
    have e := Valuation.map_sub_eq_of_lt_left (S.w d)
      (show S.w d (a y ^ 8) < S.w d (a x ^ 8) by rw [map_pow (S.w d) (a x), hx]; exact hy')
    rw [e, map_pow, hx] at hxy
    exact lt_irrefl _ hxy
  obtain ⟨t, -, ht⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => S.w d (a i))
  have ht' : n746359 (S.w d) a = S.w d (a t) := ht
  have htop : S.w d (a u) = n746359 (S.w d) a ∧ S.w d (a v) = n746359 (S.w d) a := by
    rcases imported_bound_spec t with rfl | rfl | rfl | rfl
    · exact absurd ht'.symm (ne_of_lt hk)
    · exact absurd ht'.symm (ne_of_lt hl)
    · exact ⟨ht'.symm, key _ v hK ht'.symm⟩
    · exact ⟨key _ u hK' ht'.symm, ht'.symm⟩
  have top : ∀ x y, x ≠ y → S.w d (a y) ≤ S.w d (a x) → S.projectedUnitValuation (a x) = n746359 S.projectedUnitValuation a :=
    fun x y hxy h => by
    by_contra hx
    have hlt : S.projectedUnitValuation (a x) < n746359 S.projectedUnitValuation a := lt_of_le_of_ne (hRankBound x) hx
    have hy : S.projectedUnitValuation (a y) = n746359 S.projectedUnitValuation a := by
      rcases max_choice (S.projectedUnitValuation (a x)) (S.projectedUnitValuation (a y)) with e | e <;> rw [hNondeg x y hxy] at e
      · exact absurd e.symm (ne_of_lt hlt)
      · exact e.symm
    exact absurd h (not_le.mpr (charP_pow_val_lt S
      (show S.projectedUnitValuation (a x) < S.projectedUnitValuation (a y) by rw [hy]; exact hlt) d))
  obtain ⟨j, hUnitAux, hj0⟩ : ∃ j, (j = u ∨ j = v) ∧ S.projectedUnitValuation (a j) = n746359 S.projectedUnitValuation a := by
    rcases max_choice (S.projectedUnitValuation (a u)) (S.projectedUnitValuation (a v)) with e | e <;> rw [hNondeg u v huv] at e
    · exact ⟨u, Or.inl rfl, e.symm⟩
    · exact ⟨v, Or.inr rfl, e.symm⟩
  have hjBound2 : S.w d (a j) = n746359 (S.w d) a := by
    rcases hUnitAux with rfl | rfl
    exacts [htop.1, htop.2]
  rcases le_total (S.w d (a k)) (S.w d (a l)) with h | h
  · refine ⟨l, j, ?_, top l k (Ne.symm hCeil) h, hj0, hjBound2, hl, max_eq_right h⟩
    rcases hUnitAux with rfl | rfl
    exacts [hlu, hlv]
  · refine ⟨k, j, ?_, top k l hCeil h, hj0, hjBound2, hk, max_eq_left h⟩
    rcases hUnitAux with rfl | rfl
    exacts [hku, hkv]

theorem ext_quot_val_lt {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (hN : n746359 S.projectedUnitValuation a ≠ 0)
    (hR : S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) = n746359 S.projectedUnitValuation a ^ 4) (d : S.Dir) :
    S.w d (a 0 ^ 8 - a 2 ^ 8) = S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 := by
  have hy : S.projectedUnitValuation ((a 0 ^ 4 - a 2 ^ 4) ^ 2) = n746359 S.projectedUnitValuation a ^ 8 := by rw [map_pow, hR, ← pow_mul]
  rw [← map_pow]
  exact ext_sum_val_eq S a _ _ (a 0 ^ 4 * a 2 ^ 4 - a 2 ^ 4 * a 2 ^ 4) hN hy
    (Valuation.map_sub_le _ (charP_prod_val_eq S a 0 2) (charP_prod_val_eq S a 2 2))
    (by ring) d

theorem ext_quot_val_eq {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (hNonzero : ∀ i, a i ≠ 0) (e : F)
    (he : S.projectedUnitValuation e * n746359 S.projectedUnitValuation a ^ 8 = f670928 D S.projectedUnitValuation a ∧ ∀ i j, i ≠ j → S.projectedUnitValuation (a i) = n746359 S.projectedUnitValuation a →
      S.projectedUnitValuation (a j) = n746359 S.projectedUnitValuation a → S.projectedUnitValuation (a i ^ 8 + a j ^ 8) = n746359 S.projectedUnitValuation a ^ 8 ∧
        S.projectedUnitValuation (derivativeBracket D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.projectedUnitValuation a)
    (i j : Fin 4) (hij : i ≠ j) (hiBound3 : S.projectedUnitValuation (a i) = n746359 S.projectedUnitValuation a) (hj0 : S.projectedUnitValuation (a j) = n746359 S.projectedUnitValuation a)
    (d : S.Dir) (hjBound2 : S.w d (a j) = n746359 (S.w d) a) (auxiliaryBlockCompatibility : S.w d (a i) < n746359 (S.w d) a) :
    S.w d e * n746359 (S.w d) a ^ 8 * S.w d (a i) * n746359 (S.w d) a ≤
      f670928 D (S.w d) a * n746359 (S.w d) a ^ 2 := by
  have hl := ext_pow_val_le S a e he i j hij hiBound3 hj0 d
  have hs : S.w d (a i ^ 8 + a j ^ 8) = n746359 (S.w d) a ^ 8 := by
    rw [Valuation.map_add_eq_of_lt_right, map_pow, hjBound2]
    rw [map_pow, map_pow, hjBound2]
    exact pow_lt_pow_left₀ auxiliaryBlockCompatibility zero_le (by norm_num)
  have hN : n746359 (S.w d) a ≠ 0 := by rw [← hjBound2]; simpa using hNonzero j
  have hLabelBound : S.w d (derivativeBracket D a i j) =
      S.w d e * n746359 (S.w d) a ^ 8 * S.w d (a i) * n746359 (S.w d) a := by
    have hm : a i * a j ≠ 0 := mul_ne_zero (hNonzero i) (hNonzero j)
    rw [map_mul, hs] at hl
    rw [← div_mul_cancel₀ (derivativeBracket D a i j) hm, map_mul, ← hl, map_mul, hjBound2]
    simp only [mul_assoc]
  rw [← hLabelBound]
  unfold f670928
  rw [div_mul_cancel₀ _ (pow_ne_zero _ hN)]
  exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (derivativeBracket D a q.1 q.2))
    (Finset.mem_univ (i, j))


theorem step_quot_bound (hHeightEstimates : DyadicOcticApproximationBounds) (hCBound : Choice) (hCAux7 : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X)
    (ho : IsSelectionBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.projectedUnitValuation a ^ 4)
    (hO : ¬ ∀ i j, S.projectedUnitValuation (a i - a j) < n746359 S.projectedUnitValuation a)
    (hNondeg : ∀ i j, i ≠ j → max (S.projectedUnitValuation (a i)) (S.projectedUnitValuation (a j)) = n746359 S.projectedUnitValuation a)
    (hX : X = f670928 D S.projectedUnitValuation a ^ 2) (hjm : normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a ≤ f670928 D S.projectedUnitValuation a)
    (hUnit : ∀ k, chartBound5 D S.projectedUnitValuation S.δ0 (kleinFourPermute k a) ≤ S.projectedUnitValuation 2 * f670928 D S.projectedUnitValuation a ^ 2)
    (h1 : S.projectedUnitValuation (a 0 ^ 4 - a 1 ^ 4) = n746359 S.projectedUnitValuation a ^ 4 ∧ S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) = n746359 S.projectedUnitValuation a ^ 4 ∧
      S.projectedUnitValuation (a 1 ^ 4 - a 2 ^ 4) = n746359 S.projectedUnitValuation a ^ 4)
    (e : F) (he : S.projectedUnitValuation e * n746359 S.projectedUnitValuation a ^ 8 = f670928 D S.projectedUnitValuation a ∧ ∀ i j, i ≠ j → S.projectedUnitValuation (a i) = n746359 S.projectedUnitValuation a →
      S.projectedUnitValuation (a j) = n746359 S.projectedUnitValuation a → S.projectedUnitValuation (a i ^ 8 + a j ^ 8) = n746359 S.projectedUnitValuation a ^ 8 ∧
        S.projectedUnitValuation (derivativeBracket D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.projectedUnitValuation a)
    (d : S.Dir)
    (s : Bool)
    (hr : IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (1, s)))
    (hc : e721402 (S.w d) (selectedColumn a (algebraMap K F z) (1, s)) < 1)
    (hDataZ : primaryBoundSquared D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (1, s)) ≤ X ^ 2)
    (hZAux9 : secondaryBound D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (1, s)) ≤ S.w d 2 * X) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hNonzero := hs.ne
  obtain ⟨hNAux, hEstimateAux⟩ := ext_prod_val_lt D (S.w d) a z hz (1, s)
  have hNBound : n746359 S.projectedUnitValuation a ≠ 0 :=
    (lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hNonzero 0)))
      (Finset.le_sup (f := fun k => S.projectedUnitValuation (a k)) (Finset.mem_univ 0))).ne'
  have hle : ∀ t, S.w d (a t) ≤ n746359 (S.w d) a := fun t =>
    Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ t)
  have hNBound2 : n746359 (S.w d) a ≠ 0 :=
    (lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hNonzero 0))) (hle 0)).ne'
  have hRBound : a 0 ^ 4 - a 2 ^ 4 ≠ 0 := by
    intro h
    have h' := h1.2.1
    rw [h, map_zero] at h'
    exact hNBound ((pow_eq_zero_iff (by norm_num)).mp h'.symm)
  have hc' : max (S.w d (selectedColumn a (algebraMap K F z) (1, s) 0))
      (S.w d (selectedColumn a (algebraMap K F z) (1, s) 1)) < n746359 (S.w d) a := by
    have h' := hc
    unfold e721402 at h'
    rwa [hNAux, div_lt_one₀ (zero_lt_iff.mpr hNBound2)] at h'
  obtain ⟨i, j, hij, hiBound3, hj0, hjBound2, auxiliaryBlockCompatibility, hMaxBound, hbe⟩ : ∃ i j, i ≠ j ∧
      S.projectedUnitValuation (a i) = n746359 S.projectedUnitValuation a ∧ S.projectedUnitValuation (a j) = n746359 S.projectedUnitValuation a ∧
      S.w d (a j) = n746359 (S.w d) a ∧ S.w d (a i) < n746359 (S.w d) a ∧
      max (S.w d (selectedColumn a (algebraMap K F z) (1, s) 0))
        (S.w d (selectedColumn a (algebraMap K F z) (1, s) 1)) = S.w d (a i) ∧
      S.w d (octicDifference (selectedColumn a (algebraMap K F z) (1, s))) = S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 := by
    cases s
    · have e0 : selectedColumn a (algebraMap K F z) (1, false) 0 = a 0 := by simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates]
      have e1 : selectedColumn a (algebraMap K F z) (1, false) 1 = a 2 := by simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates]
      have hIdentity5 : octicDifference (selectedColumn a (algebraMap K F z) (1, false)) = a 0 ^ 8 - a 2 ^ 8 := by
        simp [octicDifference, selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates]
      rw [e0, e1] at hc' ⊢
      rw [hIdentity5, ext_quot_val_lt S a hNBound h1.2.1 d]
      obtain ⟨i, j, h⟩ := ext_quot_val_le S a hNondeg d 0                      2 1 3 (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)    (by decide)
        (by linear_combination hs.eq) hc'
      exact ⟨i, j, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, rfl⟩
    · have e0 : selectedColumn a (algebraMap K F z) (1, true) 0 = a 1 := by simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]
      have e1 : selectedColumn a (algebraMap K F z) (1, true) 1 = a 3 := by simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]
      have hIdentity5 : octicDifference (selectedColumn a (algebraMap K F z) (1, true)) = a 0 ^ 8 - a 2 ^ 8 := by
        simp only [octicDifference, selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, if_true]
        simp
        linear_combination (-1 : F) * hs.eq
      rw [e0, e1] at hc' ⊢
      rw [hIdentity5, ext_quot_val_lt S a hNBound h1.2.1 d]
      obtain ⟨i, j, h⟩ := ext_quot_val_le S a hNondeg d                       1 3 0 2 (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)   (by decide)
        (by linear_combination (-1 : F) * hs.eq) hc'
      exact ⟨i, j, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, rfl⟩
  have hZPow : p531163 D (S.w d) (selectedColumn a (algebraMap K F z) (1, s)) ≤ X ^ 2 :=
    le_trans (by unfold primaryBoundSquared; exact le_max_of_le_left (le_max_right _ _)) hDataZ
  unfold p531163 e721402 at hZPow
  rw [hEstimateAux, hNAux, hMaxBound] at hZPow
  have hnb : o097893 (S.w d) (selectedColumn a (algebraMap K F z) (1, s)) * n746359 (S.w d) a ^ 8 =
      S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 := by
    unfold o097893
    rw [hNAux, div_mul_cancel₀ _ (pow_ne_zero _ hNBound2), hbe]
  have h4 : S.w d 4 * S.w d (a i) ^ 8 ≤ S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 := by
    have h2 : S.projectedUnitValuation (2 : F) < 1 := by
      have := S.small
      exact_mod_cast this
    have hFour2 : S.projectedUnitValuation (4 : F) < 1 := by
      rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' h2.le) h2
    have hlt : S.projectedUnitValuation (4 * a i ^ 8) < S.projectedUnitValuation ((a 0 ^ 4 - a 2 ^ 4) ^ 2) := by
      rw [map_mul, map_pow, map_pow, hiBound3, h1.2.1, ← pow_mul]
      exact mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ hNBound)) hFour2
    have h' := charP_pow_val_lt S hlt d
    rw [map_mul, map_pow, map_pow] at h'
    exact h'.le
  have hFourLe2 : ∀ x y : Fin 4, S.w d (a x ^ 4 - a y ^ 4) ≤ n746359 (S.w d) a ^ 4 := fun x y =>
    Valuation.map_sub_le _ (by rw [map_pow]; exact pow_le_pow_left₀ zero_le (hle x) 4)
      (by rw [map_pow]; exact pow_le_pow_left₀ zero_le (hle y) 4)
  have hm0 : S.w d (a i) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hNonzero i)
  have hr0 : S.w d (a 0 ^ 4 - a 2 ^ 4) ≠ 0 := (Valuation.ne_zero_iff _).mpr hRBound
  have hKey5 := gamma_scaled_bound (S.w d e) (n746359 (S.w d) a) (S.w d (a i))
    (S.w d (a 0 ^ 4 - a 2 ^ 4)) (S.w d (a 0 ^ 4 - a 1 ^ 4)) (S.w d (a 1 ^ 4 - a 2 ^ 4))
    (f670928 D (S.w d) a) (o097893 (S.w d) (selectedColumn a (algebraMap K F z) (1, s))) (S.w d 4) X hNBound2 hm0 hr0
    (ext_quot_val_eq S a hNonzero e he i j hij hiBound3 hj0 d hjBound2 auxiliaryBlockCompatibility) hnb h4 hZPow
    (hFourLe2 0 1) (hFourLe2 1 2) (hFourLe2 0 2)
  simp only [map_mul, map_pow]
  exact hKey5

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
  have hOrderCond : S.projectedUnitValuation (a i) = N ∨ S.projectedUnitValuation (a j) = N := by
    rcases max_choice (S.projectedUnitValuation (a i)) (S.projectedUnitValuation (a j)) with e | e <;> rw [hij] at e
    · exact Or.inl e.symm
    · exact Or.inr e.symm
  rcases le_total (S.w d (a j)) (S.w d (a i)) with h | h
  · by_cases hx : S.projectedUnitValuation (a i) = N
    · exact ⟨i, Or.inl rfl, hx, (max_eq_left h).symm⟩
    · have hy := hOrderCond.resolve_left hx
      have hlt : S.projectedUnitValuation (a i) < S.projectedUnitValuation (a j) := by rw [hy]; exact lt_of_le_of_ne hi hx
      exact absurd h (not_le.mpr (charP_pow_val_lt S hlt d))
  · by_cases hy : S.projectedUnitValuation (a j) = N
    · exact ⟨j, Or.inr rfl, hy, (max_eq_right h).symm⟩
    · have hx := hOrderCond.resolve_right hy
      have hlt : S.projectedUnitValuation (a j) < S.projectedUnitValuation (a i) := by rw [hx]; exact lt_of_le_of_ne hj hy
      exact absurd h (not_le.mpr (charP_pow_val_lt S hlt d))

theorem ext_quot_ne_zero {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hNonzero : ∀ i, a i ≠ 0) (X : Γ)
    (hNondeg : ∀ i j, i ≠ j → max (S.projectedUnitValuation (a i)) (S.projectedUnitValuation (a j)) = n746359 S.projectedUnitValuation a)
    (hQ : S.projectedUnitValuation (a 1 ^ 4 - a 2 ^ 4) = n746359 S.projectedUnitValuation a ^ 4)
    (e : F) (he : S.projectedUnitValuation e * n746359 S.projectedUnitValuation a ^ 8 = f670928 D S.projectedUnitValuation a ∧ ∀ i j, i ≠ j → S.projectedUnitValuation (a i) = n746359 S.projectedUnitValuation a →
      S.projectedUnitValuation (a j) = n746359 S.projectedUnitValuation a → S.projectedUnitValuation (a i ^ 8 + a j ^ 8) = n746359 S.projectedUnitValuation a ^ 8 ∧
        S.projectedUnitValuation (derivativeBracket D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.projectedUnitValuation a)
    (d : S.Dir) (c1 c2 t1 t2 : Fin 4)
    (hidx : c1 = 0 ∧ c2 = 3 ∧ t1 = 1 ∧ t2 = 2 ∨ c1 = 2 ∧ c2 = 1 ∧ t1 = 0 ∧ t2 = 3)
    (hc : max (S.w d (a c1)) (S.w d (a c2)) < n746359 (S.w d) a)
    (hpos : f670928 D (S.w d) a ^ 4 * (S.w d (a 1 ^ 8 + a 2 ^ 8) / n746359 (S.w d) a ^ 8) ^ 2 /
      ((max (S.w d (a c1)) (S.w d (a c2)) / n746359 (S.w d) a) ^ 4 *
        max (S.w d (a 1 ^ 8 + a 2 ^ 8) / n746359 (S.w d) a ^ 8)
          (S.w d 4 * (max (S.w d (a c1)) (S.w d (a c2)) / n746359 (S.w d) a) ^ 8)) ≤ X ^ 2) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hNBound : n746359 S.projectedUnitValuation a ≠ 0 :=
    (lt_of_lt_of_le (zero_lt_iff.mpr (by simpa using hNonzero 0))
      (Finset.le_sup (f := fun k => S.projectedUnitValuation (a k)) (Finset.mem_univ 0))).ne'
  have hNBound2 : n746359 (S.w d) a ≠ 0 :=
    (lt_of_lt_of_le (zero_lt_iff.mpr (by simpa using hNonzero 0))
      (Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ 0))).ne'
  have hLeMax2 : ∀ i, S.w d (a i) ≤ n746359 (S.w d) a := fun i =>
    Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ i)
  have hc1 : S.w d (a c1) < n746359 (S.w d) a := lt_of_le_of_lt (le_max_left _ _) hc
  have hcBound3 : S.w d (a c2) < n746359 (S.w d) a := lt_of_le_of_lt (le_max_right _ _) hc
  obtain ⟨i0, -, hiBound3⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun k => S.w d (a k))
  have hPivotNeZero : n746359 (S.w d) a = S.w d (a i0) := hiBound3
  have imported_bound_spec : ∀ i, i = c1 ∨ i = c2 ∨ i = t1 ∨ i = t2 := by
    rcases hidx with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> intro i <;> fin_cases i <;>
      decide
  have hN' : S.w d (a t1) = n746359 (S.w d) a ∨ S.w d (a t2) = n746359 (S.w d) a := by
    rcases imported_bound_spec i0 with h | h | h | h <;> subst h
    · exact absurd hPivotNeZero.symm (ne_of_lt hc1)
    · exact absurd hPivotNeZero.symm (ne_of_lt hcBound3)
    · exact Or.inl hPivotNeZero.symm
    · exact Or.inr hPivotNeZero.symm
  have heq' : a c1 ^ 8 + a c2 ^ 8 = a t1 ^ 8 + a t2 ^ 8 := by
    rcases hidx with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact heq
    · linear_combination -heq
  obtain ⟨htLower, hSq⟩ := val_x_quot_le (S.w d) _ _ _ _ _ heq' hc1 hcBound3 (hLeMax2 t1)
    (hLeMax2 t2) hN'
  have hPR : S.w d (a 0 ^ 4 - a 1 ^ 4) = n746359 (S.w d) a ^ 4 ∧
      S.w d (a 0 ^ 4 - a 2 ^ 4) = n746359 (S.w d) a ^ 4 := by
    rcases hidx with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact ⟨(val_x_quot_lt _ _ _ _ hc1 htLower).1,
        (val_x_quot_lt _ _ _ _ hc1 hSq).1⟩
    · exact ⟨(val_x_quot_lt _ _ _ _ hcBound3 htLower).2,
        (val_x_quot_lt _ _ _ _ hc1 htLower).2⟩
  have hcPair : c1 ≠ c2 := by rcases hidx with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> decide
  have htPair : t1 ≠ t2 := by rcases hidx with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> decide
  obtain ⟨c, hExpFactor, hc0, hcd⟩ := charP_quot_val_eq S a c1 c2 _ (hNondeg c1 c2 hcPair) d
  obtain ⟨t, htm, hPos12, -⟩ := charP_quot_val_eq S a t1 t2 _ (hNondeg t1 t2 htPair) d
  have hct : c ≠ t := by
    rcases hidx with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
      rcases hExpFactor with rfl | rfl <;> rcases htm with rfl | rfl <;> decide
  have htd : S.w d (a t) = n746359 (S.w d) a := by rcases htm with rfl | rfl <;> assumption
  set M := max (S.w d (a c1)) (S.w d (a c2)) with hMDef
  set boxTensor := n746359 (S.w d) a with hMaxDef3
  have hM : M ≠ 0 := by rw [← hcd]; simpa using hNonzero c
  have hCoordCLt : S.w d (a c) < boxTensor := by rw [hcd]; exact hc
  have hMulLe33 : S.w d (a c ^ 8) < S.w d (a t ^ 8) := by
    rw [map_pow, map_pow, htd]; exact pow_lt_pow_left₀ hCoordCLt zero_le (by norm_num)
  have hsum : S.w d (a c ^ 8 + a t ^ 8) = boxTensor ^ 8 := by
    rw [Valuation.map_add_eq_of_lt_right _ hMulLe33, map_pow, htd]
  have hl := ext_pow_val_le S a e he c t hct hc0 hPos12 d
  rw [map_mul, hsum, map_div₀, map_mul, hcd, htd] at hl
  have hLabelBound : S.w d (derivativeBracket D a c t) = S.w d e * boxTensor ^ 8 * (M * boxTensor) := by
    rw [hl, div_mul_cancel₀ _ (mul_ne_zero hM hNBound2)]
  have hep : S.w d e * boxTensor ^ 7 * M ≤ f670928 D (S.w d) a := by
    have h' : S.w d e * boxTensor ^ 7 * M = S.w d (derivativeBracket D a c t) / boxTensor ^ 2 := by
      rw [hLabelBound]; field_simp
    rw [h']
    unfold f670928
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul'
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (derivativeBracket D a q.1 q.2))
        (Finset.mem_univ (c, t))) le_rfl
  have hnb := ext_sum_val_ne S a heq hNBound hQ 1 2 (Or.inl ⟨rfl, rfl⟩) d
  have hNeZeroQ : a 1 ^ 4 - a 2 ^ 4 ≠ 0 := by
    intro h0; rw [h0, map_zero] at hQ; exact pow_ne_zero 4 hNBound hQ.symm
  have hQAux : S.w d (a 1 ^ 4 - a 2 ^ 4) ≠ 0 := by simpa using hNeZeroQ
  have h4 : S.projectedUnitValuation (4 : F) < 1 := by
    have h2 : S.projectedUnitValuation (2 : F) < 1 := by have := S.small; exact_mod_cast this
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' h2.le) h2
  have hInvariant3 : S.projectedUnitValuation (4 * a c ^ 8) < S.projectedUnitValuation ((a 1 ^ 4 - a 2 ^ 4) ^ 2) := by
    rw [map_mul, map_pow, map_pow, hc0, hQ, ← pow_mul]
    exact mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ hNBound)) h4
  have hdir := charP_pow_val_lt S hInvariant3 d
  rw [map_mul, map_pow, map_pow, hcd] at hdir
  have hmax : max (S.w d (a 1 ^ 8 + a 2 ^ 8) / boxTensor ^ 8) (S.w d 4 * (M / boxTensor) ^ 8) =
      S.w d (a 1 ^ 8 + a 2 ^ 8) / boxTensor ^ 8 := by
    refine max_eq_left ?_
    rw [hnb, div_pow, ← mul_div_assoc, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul' hdir.le le_rfl
  rw [hmax, hnb] at hpos
  have auxiliaryBlockCompatibility : (S.w d e * boxTensor ^ 7 * M) ^ 4 * (S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 / boxTensor ^ 8) ^ 2 /
      ((M / boxTensor) ^ 4 * (S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 / boxTensor ^ 8)) =
      (S.w d e ^ 2 * (boxTensor ^ 4) ^ 2 * boxTensor ^ 4 * S.w d (a 1 ^ 4 - a 2 ^ 4)) ^ 2 := by
    field_simp
  have hle : (S.w d e ^ 2 * (boxTensor ^ 4) ^ 2 * boxTensor ^ 4 * S.w d (a 1 ^ 4 - a 2 ^ 4)) ^ 2 ≤ X ^ 2 := by
    rw [← auxiliaryBlockCompatibility]
    refine le_trans ?_ hpos
    rw [div_eq_mul_inv, div_eq_mul_inv (f670928 D (S.w d) a ^ 4 * _)]
    exact mul_le_mul' (mul_le_mul' (pow_le_pow_left' hep 4) le_rfl) le_rfl
  have hG := (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp hle
  have e1 : S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) =
      S.w d e ^ 2 * (boxTensor ^ 4) ^ 2 * boxTensor ^ 4 * S.w d (a 1 ^ 4 - a 2 ^ 4) := by
    simp only [map_mul, map_pow, hPR.1, hPR.2]
  have e2 : S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) =
      S.w d e ^ 2 * (boxTensor ^ 4) ^ 2 * boxTensor ^ 4 * S.w d (a 1 ^ 4 - a 2 ^ 4) := by
    simp only [map_mul, map_pow, hPR.1, hPR.2]; ac_rfl
  exact ⟨e1 ▸ hG, e2 ▸ hG⟩

theorem step_ne_zero (hHeightEstimates : DyadicOcticApproximationBounds) (hCBound : Choice) (hCAux7 : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X)
    (ho : IsSelectionBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.projectedUnitValuation a ^ 4)
    (hO : ¬ ∀ i j, S.projectedUnitValuation (a i - a j) < n746359 S.projectedUnitValuation a)
    (hNondeg : ∀ i j, i ≠ j → max (S.projectedUnitValuation (a i)) (S.projectedUnitValuation (a j)) = n746359 S.projectedUnitValuation a)
    (hX : X = f670928 D S.projectedUnitValuation a ^ 2) (hjm : normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a ≤ f670928 D S.projectedUnitValuation a)
    (hUnit : ∀ k, chartBound5 D S.projectedUnitValuation S.δ0 (kleinFourPermute k a) ≤ S.projectedUnitValuation 2 * f670928 D S.projectedUnitValuation a ^ 2)
    (h1 : S.projectedUnitValuation (a 0 ^ 4 - a 1 ^ 4) = n746359 S.projectedUnitValuation a ^ 4 ∧ S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) = n746359 S.projectedUnitValuation a ^ 4 ∧
      S.projectedUnitValuation (a 1 ^ 4 - a 2 ^ 4) = n746359 S.projectedUnitValuation a ^ 4)
    (e : F) (he : S.projectedUnitValuation e * n746359 S.projectedUnitValuation a ^ 8 = f670928 D S.projectedUnitValuation a ∧ ∀ i j, i ≠ j → S.projectedUnitValuation (a i) = n746359 S.projectedUnitValuation a →
      S.projectedUnitValuation (a j) = n746359 S.projectedUnitValuation a → S.projectedUnitValuation (a i ^ 8 + a j ^ 8) = n746359 S.projectedUnitValuation a ^ 8 ∧
        S.projectedUnitValuation (derivativeBracket D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.projectedUnitValuation a)
    (d : S.Dir)
    (s : Bool)
    (hr : IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (2, s)))
    (hc : e721402 (S.w d) (selectedColumn a (algebraMap K F z) (2, s)) < 1)
    (hDataZ : primaryBoundSquared D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (2, s)) ≤ X ^ 2)
    (hZAux9 : secondaryBound D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (2, s)) ≤ S.w d 2 * X) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hu : S.w d (algebraMap K F z) = 1 := val_zeta_eq_of _ hz'
  obtain ⟨hnA, hep⟩ := ext_prod_val_lt D (S.w d) a z hz (2, s)
  have hpos : p531163 D (S.w d) (selectedColumn a (algebraMap K F z) (2, s)) ≤ X ^ 2 :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hDataZ
  unfold p531163 at hpos
  rw [hep] at hpos
  have hNBound2 : n746359 (S.w d) a ≠ 0 :=
    (lt_of_lt_of_le (zero_lt_iff.mpr (by simpa using hs.ne 0))
      (Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ 0))).ne'
  cases s
  · have hNonneg6 : selectedColumn a (algebraMap K F z) (2, false) 0 = a 0 := by simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates]
    have hb1 : selectedColumn a (algebraMap K F z) (2, false) 1 = algebraMap     K F z * a 3 := by
      simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates]
    have hbe : a 0 ^ 8 - (algebraMap K F z * a 3) ^ 8 = a 1 ^ 8 +         a 2 ^ 8 := by
      rw [mul_pow, hz']; linear_combination hs.eq
    have hem : e721402 (S.w d) (selectedColumn a (algebraMap K F z) (2, false)) =
        max (S.w d (a 0)) (S.w d (a 3)) / n746359 (S.w d) a := by
      unfold e721402; rw [hNonneg6, hb1, map_mul, hu, one_mul, hnA]
    have hnb : o097893 (S.w d) (selectedColumn a (algebraMap K F z) (2, false)) =
        S.w d (a 1 ^ 8 + a 2 ^ 8) / n746359 (S.w d) a ^ 8 := by
      unfold o097893 octicDifference; rw [hNonneg6, hb1, hbe, hnA]
    rw [hem, hnb] at hpos
    rw [hem] at hc
    exact ext_quot_ne_zero S a hs.eq hs.ne X hNondeg h1.2.2                        e he d 0 3 1 2
      (Or.inl ⟨rfl, rfl, rfl, rfl⟩) ((div_lt_one₀ (zero_lt_iff.mpr        hNBound2)).mp hc) hpos
  · have hNonneg6 : selectedColumn a (algebraMap K F z) (2, true) 0 = a 2 := by simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]
    have hb1 : selectedColumn a (algebraMap K F z) (2, true) 1 = algebraMap     K F z * a 1 := by
      simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]
    have hbe : a 2 ^ 8 - (algebraMap K F z * a 1) ^ 8 = a 1 ^ 8          + a 2 ^ 8 := by
      rw [mul_pow, hz']; ring
    have hem : e721402 (S.w d) (selectedColumn a (algebraMap K F z) (2, true)) =
        max (S.w d (a 2)) (S.w d (a 1)) / n746359 (S.w d) a := by
      unfold e721402; rw [hNonneg6, hb1, map_mul, hu, one_mul, hnA]
    have hnb : o097893 (S.w d) (selectedColumn a (algebraMap K F z) (2, true)) =
        S.w d (a 1 ^ 8 + a 2 ^ 8) / n746359 (S.w d) a ^ 8 := by
      unfold o097893 octicDifference; rw [hNonneg6, hb1, hbe, hnA]
    rw [hem, hnb] at hpos
    rw [hem] at hc
    exact ext_quot_ne_zero S a hs.eq hs.ne X hNondeg h1.2.2                       e he d 2 1 0 3
      (Or.inr ⟨rfl, rfl, rfl, rfl⟩) ((div_lt_one₀ (zero_lt_iff.mpr       hNBound2)).mp hc) hpos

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
    (hN : n746359 w c ≠ 0) (h : ¬ e721402 w c < 1) : max (w (c 0)) (w (c 1)) = n746359 w c := by
  have h0 : w (c 0) ≤ n746359 w c := Finset.le_sup (f := fun k => w (c k)) (Finset.mem_univ 0)
  have h1 : w (c 1) ≤ n746359 w c := Finset.le_sup (f := fun k => w (c k)) (Finset.mem_univ 1)
  refine le_antisymm (max_le h0 h1) (not_lt.mp fun hlt => h ?_)
  unfold e721402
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
    (hNondeg : ∀ i j, i ≠ j → max (S.projectedUnitValuation (a i)) (S.projectedUnitValuation (a j)) = n746359 S.projectedUnitValuation a)
    (h1 : S.projectedUnitValuation (a 0 ^ 4 - a 1 ^ 4) = n746359 S.projectedUnitValuation a ^ 4 ∧ S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) = n746359 S.projectedUnitValuation a ^ 4 ∧
      S.projectedUnitValuation (a 1 ^ 4 - a 2 ^ 4) = n746359 S.projectedUnitValuation a ^ 4)
    (e : F) (he : S.projectedUnitValuation e * n746359 S.projectedUnitValuation a ^ 8 = f670928 D S.projectedUnitValuation a ∧ ∀ i j, i ≠ j → S.projectedUnitValuation (a i) = n746359 S.projectedUnitValuation a →
      S.projectedUnitValuation (a j) = n746359 S.projectedUnitValuation a → S.projectedUnitValuation (a i ^ 8 + a j ^ 8) = n746359 S.projectedUnitValuation a ^ 8 ∧
        S.projectedUnitValuation (derivativeBracket D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.projectedUnitValuation a)
    (d : S.Dir)
    (hcFirst : max (S.w d (a 0)) (S.w d (a 1)) = n746359 (S.w d) a)
    (hcSecond : max (S.w d (a 2)) (S.w d (a 3)) = n746359 (S.w d) a)
    (hbe : S.w d (a 0 ^ 8 - a 1 ^ 8) < n746359 (S.w d) a ^ 8)
    (hDataZ : primaryBoundSquared D (S.w d) δ b ≤ X ^ 2) (hEmbedding : e721402 (S.w d) b = 1)
    (hNormEq16 : o097893 (S.w d) b = S.w d (a 0 ^ 8 - a 1 ^ 8) / n746359 (S.w d) a ^ 8)
    (hOLe : o153732 D (S.w d) b =
      max (S.w d (derivativeBracket D a 0 1)) (S.w d (derivativeBracket D a 2 3)) / n746359 (S.w d) a ^ 2)
    (hMaxAux3 : f670928 D (S.w d) b = f670928 D (S.w d) a)
    (hoff : ¬ (S.w d (a 0 ^ 4 - a 1 ^ 4) < n746359 (S.w d) a ^ 4 ∧
      S.w d (a 0 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4 ∧
      S.w d (a 1 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hNBound : n746359 S.projectedUnitValuation a ≠ 0 := by
    have : S.projectedUnitValuation (a 0) ≤ n746359 S.projectedUnitValuation a :=
      Finset.le_sup (f := fun k => S.projectedUnitValuation (a k)) (Finset.mem_univ 0)
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (by simpa using hNonzero 0)) this)
  have hBNe5 : S.w d (a 2 ^ 8 - a 3 ^ 8) < n746359 (S.w d) a ^ 8 := by
    rw [show a 2 ^ 8 - a 3 ^ 8 = a 0 ^ 8 - a 1 ^ 8 by linear_combination -heq]
    exact hbe
  obtain ⟨hwPrime3, hWAuxSpec⟩ := val_x_ne_zero (S.w d) _ _ _ hcFirst hbe
  obtain ⟨hLocalBound8, hEstimate29⟩ := val_x_ne_zero (S.w d) _ _ _ hcSecond hBNe5
  have imported_bound_spec : ∀ i, S.w d (a i) = n746359 (S.w d) a := fun i => by fin_cases i <;> assumption
  have hN : n746359 (S.w d) a ≠ 0 := by rw [← hwPrime3]; simpa using hNonzero 0
  have hpBound : 0 < n746359 (S.w d) a := zero_lt_iff.mpr hN
  have hDimZero : size2 (1 : Γ) = 0 := by simp [size2]; rfl
  obtain ⟨⟨i0, hInvJNonneg, -, hiBound3, -⟩, -, -⟩ := val_a_mul_b_le S.projectedUnitValuation a hNondeg
  have hDimEq13 : size2 (n746359 (S.w d) a) = size2 (n746359 S.projectedUnitValuation a) := by rw [← imported_bound_spec i0, ← hiBound3, S.size]
  have hp0 : S.w d (a 0 ^ 4 - a 1 ^ 4) ≠ 0 := by simpa using hP0
  have hDimDiff01 : size2 (S.w d (a 0 ^ 4 - a 1 ^ 4)) = 4 * size2 (n746359 (S.w d) a) := by
    rw [S.size, h1.1, dim_pow_nsmul hNBound, hDimEq13]; norm_num
  have hPow20 : S.w d 2 ≠ 0 := by simpa using h2
  have hDimTwoNeg : size2 (S.w d 2) < 0 := by
    have hs : S.projectedUnitValuation 2 < S.projectedUnitValuation 1 := by
      have := S.small
      rw [map_one]
      exact_mod_cast this
    have := charP_pow_val_eq S h2 one_ne_zero hs
    rw [S.size]
    rwa [map_one, hDimZero] at this
  have hArith2 : S.w d (2 * a 1 ^ 4) < S.w d (a 0 ^ 4 - a 1 ^ 4) := by
    have hne2 : S.w d (2 * a 1 ^ 4) ≠ 0 := by
      rw [map_mul, map_pow]; exact mul_ne_zero hPow20 (pow_ne_zero 4 (by simpa using hNonzero 1))
    apply ne_of_dim_lt hne2 hp0
    rw [map_mul, map_pow, imported_bound_spec 1, (ord_mul2 hPow20 (pow_ne_zero 4 hN)).2,
      dim_pow_nsmul hN, hDimDiff01]
    push_cast
    linarith
  have hFormula5 : S.w d (a 0 ^ 8 - a 1 ^ 8) = S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 := by
    rw [show a 0 ^ 8 - a 1 ^ 8 = (a 0 ^ 4 - a 1 ^ 4) * ((a 0 ^ 4 - a 1 ^ 4) + 2 * a 1 ^ 4) by ring,
      map_mul, Valuation.map_add_eq_of_lt_left _ hArith2, sq]
  have hNotDvd : S.w d (a 0 ^ 4 - a 1 ^ 4) < n746359 (S.w d) a ^ 4 := by
    have : S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 < (n746359 (S.w d) a ^ 4) ^ 2 := by
      rw [← hFormula5, ← pow_mul]; exact hbe
    exact lt_of_pow_lt_pow_left₀ 2 zero_le this
  have hL : ∀ i j, S.w d (derivativeBracket D a i j / (a i * a j)) = S.w d (derivativeBracket D a i j) / n746359 (S.w d) a ^ 2 :=
    fun i j => by rw [map_div₀, map_mul, imported_bound_spec, imported_bound_spec, sq]
  have hN2 : 0 < n746359 (S.w d) a ^ 2 := zero_lt_iff.mpr (pow_ne_zero 2 hN)
  have hNormalizedComboLe : ∀ i j, S.w d (derivativeBracket D a i j / (a i * a j)) ≤ f670928 D (S.w d) a := fun i j => by
    rw [hL]
    exact (div_le_div_iff_of_pos_right hN2).mpr
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (derivativeBracket D a q.1 q.2))
        (Finset.mem_univ (i, j)))
  obtain ⟨⟨i, j, hij, hi, hj⟩, ⟨k, l, hCeil, hk, hl⟩, ⟨m, n, hmn, hm, hn⟩⟩ :=
    val_a_mul_b_le S.projectedUnitValuation a hNondeg
  have hijNe : i ≠ j := by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hklNe : k ≠ l := by rcases hCeil with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hmnNe : m ≠ n := by rcases hmn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have linearTerm := ext_pow_val_le S a e he i j hijNe hi hj d
  have lR := ext_pow_val_le S a e he k l hklNe hk hl d
  have hInclusionBound := ext_pow_val_le S a e he m n hmnNe hm hn d
  rw [map_mul, ext_sum_val_lt S a heq hNBound h1.1 i j hij d] at linearTerm
  rw [map_mul, ext_sum_val_le_max S a heq hNBound h1.2.1 k l hCeil d] at lR
  rw [map_mul, ext_sum_val_ne S a heq hNBound h1.2.2 m n hmn d] at hInclusionBound
  have hrFourth : S.w d (a 0 ^ 4 - a 2 ^ 4) ≤ n746359 (S.w d) a ^ 4 :=
    Valuation.map_sub_le _ (by rw [map_pow, imported_bound_spec]) (by rw [map_pow, imported_bound_spec])
  have hq4 : S.w d (a 1 ^ 4 - a 2 ^ 4) ≤ n746359 (S.w d) a ^ 4 :=
    Valuation.map_sub_le _ (by rw [map_pow, imported_bound_spec]) (by rw [map_pow, imported_bound_spec])
  have hProduct4 : (n746359 (S.w d) a ^ 4) ^ 2 = n746359 (S.w d) a ^ 8 := by rw [← pow_mul]
  have hEBound2 : S.w d e * n746359 (S.w d) a ^ 8 ≤ f670928 D (S.w d) a := by
    by_cases hr : S.w d (a 0 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4
    · have hq : S.w d (a 1 ^ 4 - a 2 ^ 4) = n746359 (S.w d) a ^ 4 :=
        le_antisymm hq4 (not_lt.mp fun hq => hoff ⟨hNotDvd, hr, hq⟩)
      rw [hq, hProduct4] at hInclusionBound
      rw [hInclusionBound]; exact hNormalizedComboLe m n
    · have hr' : S.w d (a 0 ^ 4 - a 2 ^ 4) = n746359 (S.w d) a ^ 4 := le_antisymm hrFourth (not_lt.mp hr)
      rw [hr', hProduct4] at lR
      rw [lR]; exact hNormalizedComboLe k l
  unfold primaryBoundSquared at hDataZ
  have hA := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hDataZ
  have hB := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hDataZ
  rw [hOLe, hMaxAux3] at hA
  unfold p531163 at hB
  rw [hMaxAux3, hEmbedding, hNormEq16, hFormula5] at hB
  simp only [one_pow, one_mul, mul_one] at hB
  have hEightLower : n746359 (S.w d) a ^ 8 ≠ 0 := pow_ne_zero 8 hN
  have hBoundC2 : S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 / n746359 (S.w d) a ^ 8 ≠ 0 :=
    div_ne_zero (pow_ne_zero 2 hp0) hEightLower
  have hCancelNormPow : S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 / n746359 (S.w d) a ^ 8 * n746359 (S.w d) a ^ 8 =
      S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 := div_mul_cancel₀ _ hEightLower
  have h4 : S.w d 4 < S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 / n746359 (S.w d) a ^ 8 := by
    have hEstimate12 : (4 : F) = 2 * 2 := by norm_num
    rw [hEstimate12, map_mul]
    apply ne_of_dim_lt (mul_ne_zero hPow20 hPow20) hBoundC2
    have hx := (ord_mul2 hBoundC2 hEightLower).2
    rw [hCancelNormPow, dim_pow_nsmul hp0, dim_pow_nsmul hN, hDimDiff01] at hx
    rw [(ord_mul2 hPow20 hPow20).2]
    push_cast at hx
    linarith
  rw [max_eq_left (le_of_lt h4), sq (S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 / n746359 (S.w d) a ^ 8),
    ← mul_assoc, mul_div_cancel_right₀ _ hBoundC2] at hB
  have hLBound2 : S.w d (derivativeBracket D a i j / (a i * a j)) ≤
      max (S.w d (derivativeBracket D a 0 1)) (S.w d (derivativeBracket D a 2 3)) / n746359 (S.w d) a ^ 2 := by
    rw [hL]
    refine (div_le_div_iff_of_pos_right hN2).mpr ?_
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hLiftBound8 : S.w d (derivativeBracket D a i j / (a i * a j)) ≤
      S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 / n746359 (S.w d) a ^ 8 * f670928 D (S.w d) a := by
    rw [← linearTerm]
    calc S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2
        = S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 / n746359 (S.w d) a ^ 8 * (S.w d e * n746359 (S.w d) a ^ 8) := by
          rw [mul_left_comm, hCancelNormPow]
      _ ≤ _ := mul_le_mul' le_rfl hEBound2
  refine ext_root_e_bound S a heq hNBound X h1 e he d i j k l m n hij hCeil hmn hi hj hk hl hm hn
    ?_ ?_
  · calc S.w d (derivativeBracket D a i j / (a i * a j)) ^ 2 * S.w d (derivativeBracket D a k l / (a k * a l)) *
          S.w d (derivativeBracket D a m n / (a m * a n))
        ≤ (max (S.w d (derivativeBracket D a 0 1)) (S.w d (derivativeBracket D a 2 3)) / n746359 (S.w d) a ^ 2) ^ 2 *
          f670928 D (S.w d) a * f670928 D (S.w d) a :=
          mul_le_mul' (mul_le_mul' (pow_le_pow_left' hLBound2 2) (hNormalizedComboLe k l)) (hNormalizedComboLe m n)
      _ = _ := by rw [mul_pow, sq (f670928 D (S.w d) a), mul_assoc]
      _ ≤ X ^ 2 := hA
  · calc S.w d (derivativeBracket D a i j / (a i * a j)) * S.w d (derivativeBracket D a k l / (a k * a l)) ^ 2 *
          S.w d (derivativeBracket D a m n / (a m * a n))
        ≤ S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 / n746359 (S.w d) a ^ 8 * f670928 D (S.w d) a *
          f670928 D (S.w d) a ^ 2 * f670928 D (S.w d) a :=
          mul_le_mul' (mul_le_mul' hLiftBound8 (pow_le_pow_left' (hNormalizedComboLe k l) 2)) (hNormalizedComboLe m n)
      _ = f670928 D (S.w d) a ^ 4 * (S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 / n746359 (S.w d) a ^ 8) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ X ^ 2 := hB


theorem step_unit_bound (hHeightEstimates : DyadicOcticApproximationBounds) (hCBound : Choice) (hCAux7 : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X)
    (ho : IsSelectionBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.projectedUnitValuation a ^ 4)
    (hO : ¬ ∀ i j, S.projectedUnitValuation (a i - a j) < n746359 S.projectedUnitValuation a)
    (hNondeg : ∀ i j, i ≠ j → max (S.projectedUnitValuation (a i)) (S.projectedUnitValuation (a j)) = n746359 S.projectedUnitValuation a)
    (hX : X = f670928 D S.projectedUnitValuation a ^ 2) (hjm : normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a ≤ f670928 D S.projectedUnitValuation a)
    (hUnit : ∀ k, chartBound5 D S.projectedUnitValuation S.δ0 (kleinFourPermute k a) ≤ S.projectedUnitValuation 2 * f670928 D S.projectedUnitValuation a ^ 2)
    (h1 : S.projectedUnitValuation (a 0 ^ 4 - a 1 ^ 4) = n746359 S.projectedUnitValuation a ^ 4 ∧ S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) = n746359 S.projectedUnitValuation a ^ 4 ∧
      S.projectedUnitValuation (a 1 ^ 4 - a 2 ^ 4) = n746359 S.projectedUnitValuation a ^ 4)
    (e : F) (he : S.projectedUnitValuation e * n746359 S.projectedUnitValuation a ^ 8 = f670928 D S.projectedUnitValuation a ∧ ∀ i j, i ≠ j → S.projectedUnitValuation (a i) = n746359 S.projectedUnitValuation a →
      S.projectedUnitValuation (a j) = n746359 S.projectedUnitValuation a → S.projectedUnitValuation (a i ^ 8 + a j ^ 8) = n746359 S.projectedUnitValuation a ^ 8 ∧
        S.projectedUnitValuation (derivativeBracket D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.projectedUnitValuation a)
    (d : S.Dir)
    (s : Bool)
    (hr : IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (0, s)))
    (hc : ¬ e721402 (S.w d) (selectedColumn a (algebraMap K F z) (0, s)) < 1)
    (hDataZ : primaryBoundSquared D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (0, s)) ≤ X ^ 2)
    (hZAux9 : secondaryBound D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (0, s)) ≤ S.w d 2 * X)
    (hoff : ¬ (S.w d (a 0 ^ 4 - a 1 ^ 4) < n746359 (S.w d) a ^ 4 ∧ S.w d (a 0 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4 ∧
      S.w d (a 1 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hb : selectedColumn a (algebraMap K F z) (0, s) = homogeneous_vanish_of_generic s a := by simp [selectedColumn, reorderCoordinates]
  rw [hb] at hr hc hDataZ
  have h2 : (2 : F) ≠ 0 := by
    have h := (map_ne_zero (algebraMap K F)).mpr (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at h
  have hP0 : a 0 ^ 4 - a 1 ^ 4 ≠ 0 := fun h =>
    hs.off.1 (by linear_combination (a 0 ^ 4 + a 1 ^ 4) * h)
  have haAux3 : n746359 (S.w d) a ≠ 0 := by
    have : S.w d (a 0) ≤ n746359 (S.w d) a :=
      Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ 0)
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (by simpa using hs.ne 0)) this)
  have hMaxSwap : selectedColumn a (algebraMap K F z) (0, true) = swapPairs3 a := by simp [selectedColumn, reorderCoordinates, homogeneous_vanish_of_generic]
  obtain ⟨hExchangeSize, hFEq8⟩ := ext_prod_val_lt D (S.w d) a z hz (0, true)
  rw [hMaxSwap] at hExchangeSize hFEq8
  have haLe : swapPairs3 (swapPairs3 a) = a := by funext i; fin_cases i <;> rfl
  have hd : a 2 ^ 8 - a 3 ^ 8 = a 0 ^ 8 - a 1 ^ 8 := by linear_combination -hs.eq
  unfold IsAdmissibleBlock at hr
  rw [if_neg hc] at hr
  obtain ⟨heProp, hnb, -, -⟩ := hr
  have hEightLower : 0 < n746359 (S.w d) a ^ 8 := zero_lt_iff.mpr (pow_ne_zero 8 haAux3)
  cases s
  · simp only [homogeneous_vanish_of_generic, Bool.false_eq_true, if_false] at heProp hnb hc hDataZ
    have hcFirst := val_c_ne_zero (S.w d) a haAux3 hc
    have hcSecond := val_c_ne_zero (S.w d) (swapPairs3 a) (hExchangeSize ▸ haAux3)
      (by rw [heProp]; exact lt_irrefl 1)
    rw [hExchangeSize] at hcSecond
    refine ext_unit_val_eq S a a (S.δ d) X hs.eq hs.ne hP0 h2 hNondeg h1 e he d hcFirst
      hcSecond ?_ hDataZ ?_ rfl rfl rfl hoff
    · unfold o097893 octicDifference at hnb
      exact (div_lt_one₀ hEightLower).mp hnb
    · unfold e721402
      rw [hcFirst, div_self haAux3]
  · simp only [homogeneous_vanish_of_generic, if_true] at heProp hnb hc hDataZ
    rw [haLe] at heProp
    have hcFirst := val_c_ne_zero (S.w d) a haAux3 (by rw [heProp]; exact lt_irrefl 1)
    have hcSecond := val_c_ne_zero (S.w d) (swapPairs3 a) (hExchangeSize ▸ haAux3) hc
    rw [hExchangeSize] at hcSecond
    refine ext_unit_val_eq S a (swapPairs3 a) (S.δ d) X hs.eq hs.ne hP0 h2 hNondeg h1 e he d
      hcFirst hcSecond ?_ hDataZ ?_ ?_ ?_ hFEq8 hoff
    · unfold o097893 octicDifference at hnb
      rw [hExchangeSize] at hnb
      rw [← hd]
      exact (div_lt_one₀ hEightLower).mp hnb
    · unfold e721402
      rw [hExchangeSize]
      exact (congrArg (· / n746359 (S.w d) a) hcSecond).trans (div_self haAux3)
    · unfold o097893 octicDifference
      rw [hExchangeSize, ← hd]
      rfl
    · unfold o153732
      rw [hExchangeSize, max_comm]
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
  · have hScale8 : w y = N := le_antisymm hy h
    exact ⟨key x y hx hScale8 hMulLe33, hScale8⟩

theorem ext_lift_val_le {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (hb : b 0 ≠ 0)
    (heq : b 0 ^ 8 - b 1 ^ 8 = b 2 ^ 8 - b 3 ^ 8) (hr : IsAdmissibleBlock D w δ b) (hc : ¬ e721402 w b < 1) :
    (∀ i, w (b i) = n746359 w b) ∧ w (b 0 ^ 8 - b 1 ^ 8) < n746359 w b ^ 8 := by
  have hle : ∀ i, w (b i) ≤ n746359 w b := fun i =>
    Finset.le_sup (f := fun k => w (b k)) (Finset.mem_univ i)
  have hN : n746359 w b ≠ 0 := by
    intro h
    have := hle 0
    rw [h, le_zero_iff] at this
    exact hb (by simpa using this)
  have hpos : 0 < n746359 w b := zero_lt_iff.mpr hN
  have hac : n746359 w (swapPairs3 b) = n746359 w b :=
    prod_le_prod_perm _ _ ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩
      fun i => by fin_cases i <;> rfl
  unfold IsAdmissibleBlock at hr
  simp only [hc, ↓reduceIte] at hr
  obtain ⟨h2, h3, -, -⟩ := hr
  unfold e721402 at hc h2
  unfold o097893 octicDifference at h3
  rw [div_lt_one₀ hpos, not_lt] at hc
  rw [hac, div_eq_one_iff_eq hN] at h2
  rw [div_lt_one₀ (pow_pos hpos 8)] at h3
  obtain ⟨e0, e1⟩ := val_N_pow_le w _ _ _ (hle 0) (hle 1) hc h3
  obtain ⟨e2, e3⟩ := val_N_pow_le w _ _ _ (hle 2) (hle 3) h2.ge
    (by rw [← heq]; exact h3)
  refine ⟨fun i => ?_, h3⟩
  fin_cases i
  exacts [e0, e1, e2, e3]

theorem ext_lift_val_lt {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (X : Γ)
    (ht : ∀ i, w (b i) = n746359 w b) (hN : n746359 w b ≠ 0) (h4 : w 4 < o097893 w b)
    (hDataZ : primaryBoundSquared D w δ b ≤ X ^ 2) :
    f670928 D w b ^ 4 * o097893 w b ≤ X ^ 2 ∧ o153732 D w b * f670928 D w b ≤ X := by
  have hem : e721402 w b = 1 := by
    unfold e721402
    rw [ht 0, ht 1, max_self, div_self hN]
  have hnb : o097893 w b ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h4)
  have hp : p531163 D w b = f670928 D w b ^ 4 * o097893 w b := by
    unfold p531163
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
    (htop : ∀ i, S.w d (a i) = n746359 (S.w d) a) (hNonzero : ∀ i, a i ≠ 0) :
    ∀ i, S.projectedUnitValuation (a i) = n746359 S.projectedUnitValuation a := by
  obtain ⟨m, -, hm⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun k => S.projectedUnitValuation (a k))
  intro i
  unfold n746359
  rw [hm]
  exact eq_of_dim_eq_of_valuation_order_eq8 (by simpa using hNonzero i) (by simpa using hNonzero m)
    (by rw [← S.size d, ← S.size d, htop, htop]) (by rw [S.real2, S.real2])

theorem ext_lift_ne_zero {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (hN : n746359 S.projectedUnitValuation a ≠ 0)
    (hR : S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) = n746359 S.projectedUnitValuation a ^ 4) (d : S.Dir) :
    S.w d (a 0 ^ 8 - a 2 ^ 8) = S.w d ((a 0 ^ 4 - a 2 ^ 4) ^ 2) := by
  refine ext_sum_val_eq S a _ _ ((a 0 ^ 4 - a 2 ^ 4) * a 2 ^ 4) hN
    (by rw [map_pow, hR, ← pow_mul]) ?_ (by ring) d
  have h2 : S.projectedUnitValuation (a 2) ≤ n746359 S.projectedUnitValuation a := Finset.le_sup (f := fun k => S.projectedUnitValuation (a k)) (Finset.mem_univ 2)
  rw [map_mul, hR, map_pow, show 8 = 4 + 4 from rfl, pow_add]
  exact mul_le_mul_right (pow_le_pow_left' h2 4) _

theorem ext_lift_root {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (hs : NondegenerateSolution D a) (X : Γ)
    (h1 : S.projectedUnitValuation (a 0 ^ 4 - a 1 ^ 4) = n746359 S.projectedUnitValuation a ^ 4 ∧ S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) = n746359 S.projectedUnitValuation a ^ 4 ∧
      S.projectedUnitValuation (a 1 ^ 4 - a 2 ^ 4) = n746359 S.projectedUnitValuation a ^ 4)
    (e : F) (he : S.projectedUnitValuation e * n746359 S.projectedUnitValuation a ^ 8 = f670928 D S.projectedUnitValuation a ∧ ∀ i j, i ≠ j → S.projectedUnitValuation (a i) = n746359 S.projectedUnitValuation a →
      S.projectedUnitValuation (a j) = n746359 S.projectedUnitValuation a → S.projectedUnitValuation (a i ^ 8 + a j ^ 8) = n746359 S.projectedUnitValuation a ^ 8 ∧
        S.projectedUnitValuation (derivativeBracket D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.projectedUnitValuation a)
    (d : S.Dir) (htop : ∀ i, S.w d (a i) = n746359 (S.w d) a) (hCenteredDist : ∀ i, S.projectedUnitValuation (a i) = n746359 S.projectedUnitValuation a)
    (hOff2 : S.w d (a 0 ^ 8 - a 2 ^ 8) < n746359 (S.w d) a ^ 8)
    (hB : f670928 D (S.w d) a ^ 4 * (S.w d (a 0 ^ 8 - a 2 ^ 8) / n746359 (S.w d) a ^ 8) ≤ X ^ 2)
    (hC : S.w d (derivativeBracket D a 0 2) / n746359 (S.w d) a ^ 2 * f670928 D (S.w d) a ≤ X)
    (hoff : ¬ (S.w d (a 0 ^ 4 - a 1 ^ 4) < n746359 (S.w d) a ^ 4 ∧
      S.w d (a 0 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4 ∧
        S.w d (a 1 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hNBound : n746359 S.projectedUnitValuation a ≠ 0 := by rw [← hCenteredDist 0]; simpa using hs.ne 0
  have hN : n746359 (S.w d) a ≠ 0 := by rw [← htop 0]; simpa using hs.ne 0
  have hM : n746359 (S.w d) a ^ 4 ≠ 0 := pow_ne_zero _ hN
  have hMPos : 0 < n746359 (S.w d) a ^ 4 := zero_lt_iff.mpr hM
  have hMulLe33 : n746359 (S.w d) a ^ 8 = n746359 (S.w d) a ^ 4 * n746359 (S.w d) a ^ 4 := by rw [← pow_add]
  have hRadius : S.w d (a 0 ^ 8 - a 2 ^ 8) = S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 := by
    rw [← map_pow]; exact ext_lift_ne_zero S a hNBound h1.2.1 d
  have hr : S.w d (a 0 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4 := by
    have := hOff2
    rw [hRadius, hMulLe33, ← pow_two] at this
    exact (pow_lt_pow_iff_left₀ zero_le zero_le two_ne_zero).mp this
  have hFourthPowBound4 : ∀ i j, S.w d (a i ^ 4 - a j ^ 4) ≤ n746359 (S.w d) a ^ 4 := fun i j => by
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_) <;> rw [map_pow, htop]
  have hPQ : S.w d (a 0 ^ 4 - a 1 ^ 4) = n746359 (S.w d) a ^ 4 ∧
      S.w d (a 1 ^ 4 - a 2 ^ 4) = n746359 (S.w d) a ^ 4 := by
    have hParam3 : a 0 ^ 4 - a 1 ^ 4 = (a 0 ^ 4 - a 2 ^ 4) - (a 1 ^ 4 - a 2 ^ 4) := by ring
    have ratIntegersEquivInt : a 1 ^ 4 - a 2 ^ 4 = (a 0 ^ 4 - a 2 ^ 4) - (a 0 ^ 4 - a 1 ^ 4) := by ring
    by_cases hp : S.w d (a 0 ^ 4 - a 1 ^ 4) < n746359 (S.w d) a ^ 4
    · have hq : ¬ S.w d (a 1 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4 := fun hq => hoff ⟨hp, hr, hq⟩
      have eq' : S.w d (a 1 ^ 4 - a 2 ^ 4) = n746359 (S.w d) a ^ 4 :=
        le_antisymm (hFourthPowBound4 1 2) (not_lt.mp hq)
      refine ⟨?_, eq'⟩
      rw [hParam3, Valuation.map_sub_eq_of_lt_right _ (by rw [eq']; exact hr), eq']
    · have eq' : S.w d (a 0 ^ 4 - a 1 ^ 4) = n746359 (S.w d) a ^ 4 :=
        le_antisymm (hFourthPowBound4 0 1) (not_lt.mp hp)
      refine ⟨eq', ?_⟩
      rw [ratIntegersEquivInt, Valuation.map_sub_eq_of_lt_right _ (by rw [eq']; exact hr), eq']
  have hq : ∀ i j, S.w d (derivativeBracket D a i j / (a i * a j)) = S.w d (derivativeBracket D a i j) / n746359 (S.w d) a ^ 2 :=
    fun i j => by rw [map_div₀, map_mul, htop, htop, pow_two]
  have hep : ∀ i j, S.w d (derivativeBracket D a i j) / n746359 (S.w d) a ^ 2 ≤ f670928 D (S.w d) a := fun i j => by
    unfold f670928
    exact div_le_div_of_nonneg_right (Finset.le_sup
      (f := fun q : Fin 4 × Fin 4 => S.w d (derivativeBracket D a q.1 q.2)) (Finset.mem_univ (i, j))) zero_le
  have hA : S.w d e * (n746359 (S.w d) a ^ 4 * n746359 (S.w d) a ^ 4) ≤ f670928 D (S.w d) a := by
    have l := ext_pow_val_le S a e he 0 1 (by decide) (hCenteredDist 0) (hCenteredDist 1) d
    have u := ext_sum_val_lt S a hs.eq hNBound h1.1 0 1 (Or.inl ⟨rfl, rfl⟩) d
    rw [map_mul, u, hPQ.1, hq, pow_two] at l
    rw [l]; exact hep 0 1
  have hCReal : S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 * f670928 D (S.w d) a ≤ X := by
    have l := ext_pow_val_le S a e he 0 2 (by decide) (hCenteredDist 0) (hCenteredDist 2) d
    have u := ext_sum_val_le_max S a hs.eq hNBound h1.2.1 0 2 (Or.inl ⟨rfl, rfl⟩) d
    rw [map_mul, u, hq] at l
    rw [l]; exact hC
  have hBLe2 : f670928 D (S.w d) a ^ 4 * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 ≤
      X ^ 2 * (n746359 (S.w d) a ^ 4 * n746359 (S.w d) a ^ 4) := by
    rw [hRadius, hMulLe33] at hB
    have := mul_le_mul_left hB (n746359 (S.w d) a ^ 4 * n746359 (S.w d) a ^ 4)
    rwa [mul_assoc, div_mul_cancel₀ _ (mul_ne_zero hM hM)] at this
  simp only [map_mul, map_pow, hPQ.1, hPQ.2]
  generalize S.w d e = E at hA hCReal hBLe2 ⊢
  generalize S.w d (a 0 ^ 4 - a 2 ^ 4) = r at hCReal hBLe2 ⊢
  generalize f670928 D (S.w d) a = p at hA hCReal hBLe2
  generalize n746359 (S.w d) a ^ 4 = M at hA hBLe2 hMPos hM ⊢
  constructor
  · have key : (E ^ 2 * M ^ 2 * r * M) ^ 2 * (M * M) = (E * (M * M)) ^ 4 * r ^ 2 := by
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    have h2 : (E ^ 2 * M ^ 2 * r * M) ^ 2 * (M * M) ≤ X ^ 2 * (M * M) := by
      rw [key]
      exact le_trans (mul_le_mul_left (pow_le_pow_left' hA 4) _) hBLe2
    have h3 := (le_div_iff₀ (mul_pos hMPos hMPos)).mpr h2
    rw [mul_div_cancel_right₀ _ (mul_ne_zero hM hM)] at h3
    exact (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h3
  · calc E ^ 2 * M * r ^ 2 * M = (E * (M * M)) * (E * r ^ 2) := by
          simp only [pow_two]; ac_rfl
      _ ≤ p * (E * r ^ 2) := mul_le_mul_left hA _
      _ = E * r ^ 2 * p := mul_comm _ _
      _ ≤ X := hCReal

theorem step_lift_bound (hHeightEstimates : DyadicOcticApproximationBounds) (hCBound : Choice) (hCAux7 : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X)
    (ho : IsSelectionBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.projectedUnitValuation a ^ 4)
    (hO : ¬ ∀ i j, S.projectedUnitValuation (a i - a j) < n746359 S.projectedUnitValuation a)
    (hNondeg : ∀ i j, i ≠ j → max (S.projectedUnitValuation (a i)) (S.projectedUnitValuation (a j)) = n746359 S.projectedUnitValuation a)
    (hX : X = f670928 D S.projectedUnitValuation a ^ 2) (hjm : normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a ≤ f670928 D S.projectedUnitValuation a)
    (hUnit : ∀ k, chartBound5 D S.projectedUnitValuation S.δ0 (kleinFourPermute k a) ≤ S.projectedUnitValuation 2 * f670928 D S.projectedUnitValuation a ^ 2)
    (h1 : S.projectedUnitValuation (a 0 ^ 4 - a 1 ^ 4) = n746359 S.projectedUnitValuation a ^ 4 ∧ S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) = n746359 S.projectedUnitValuation a ^ 4 ∧
      S.projectedUnitValuation (a 1 ^ 4 - a 2 ^ 4) = n746359 S.projectedUnitValuation a ^ 4)
    (e : F) (he : S.projectedUnitValuation e * n746359 S.projectedUnitValuation a ^ 8 = f670928 D S.projectedUnitValuation a ∧ ∀ i j, i ≠ j → S.projectedUnitValuation (a i) = n746359 S.projectedUnitValuation a →
      S.projectedUnitValuation (a j) = n746359 S.projectedUnitValuation a → S.projectedUnitValuation (a i ^ 8 + a j ^ 8) = n746359 S.projectedUnitValuation a ^ 8 ∧
        S.projectedUnitValuation (derivativeBracket D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.projectedUnitValuation a)
    (d : S.Dir)
    (s : Bool)
    (hr : IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (1, s)))
    (hc : ¬ e721402 (S.w d) (selectedColumn a (algebraMap K F z) (1, s)) < 1)
    (hDataZ : primaryBoundSquared D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (1, s)) ≤ X ^ 2)
    (hZAux9 : secondaryBound D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (1, s)) ≤ S.w d 2 * X)
    (hoff : ¬ (S.w d (a 0 ^ 4 - a 1 ^ 4) < n746359 (S.w d) a ^ 4 ∧ S.w d (a 0 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4 ∧
      S.w d (a 1 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  obtain ⟨hN, hE⟩ := ext_prod_val_lt D (S.w d) a z hz (1, s)
  generalize hb : selectedColumn a (algebraMap K F z) (1, s) = b at hr hc hDataZ hZAux9 hN hE
  have hbv : (b 0 = a 0 ∧ b 1 = a 2 ∧ b 2 = a 1 ∧ b 3 = a 3) ∨
      (b 0 = a 1 ∧ b 1 = a 3 ∧ b 2 = a 0 ∧ b 3 = a 2) := by
    rw [← hb]; cases s <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]
  have hAux : b 0 ^ 8 - b 1 ^ 8 = a 0 ^ 8 - a 2 ^ 8 := by
    rcases hbv with ⟨h0, hFirst, -, -⟩ | ⟨h0, hFirst, -, -⟩ <;> rw [h0, hFirst]
    linear_combination (-1 : F) * hs.eq
  have heq : b 0 ^ 8 - b 1 ^ 8 = b 2 ^ 8 - b 3 ^ 8 := by
    rcases hbv with ⟨h0, hFirst, h2, h3⟩ | ⟨h0, hFirst, h2, h3⟩ <;> rw [h0, hFirst, h2, h3]
    · linear_combination hs.eq
    · linear_combination (-1 : F) * hs.eq
  have hNonneg6 : b 0 ≠ 0 := by
    rcases hbv with ⟨h0, -⟩ | ⟨h0, -⟩ <;> rw [h0] <;> exact hs.ne _
  obtain ⟨imported_bound_spec, hOff2⟩ := ext_lift_val_le D (S.w d) (S.δ d) b hNonneg6 heq hr hc
  have htop : ∀ i, S.w d (a i) = n746359 (S.w d) a := by
    have e0 := imported_bound_spec 0
    have e1 := imported_bound_spec 1
    have e2 := imported_bound_spec 2
    have e3 := imported_bound_spec 3
    rw [hN] at e0 e1 e2 e3
    rcases hbv with ⟨h0, hFirst, h2, h3⟩ | ⟨h0, hFirst, h2, h3⟩ <;> rw [h0] at e0 <;> rw [hFirst] at e1 <;>
      rw [h2] at e2 <;> rw [h3] at e3 <;> intro i <;> fin_cases i
    exacts [e0, e2, e1, e3, e2, e0, e3, e1]
  have hCenteredDist := ext_lift_val_eq S a d htop hs.ne
  have hNBound : n746359 S.projectedUnitValuation a ≠ 0 := by rw [← hCenteredDist 0]; simpa using hs.ne 0
  have hNBound2 : n746359 (S.w d) a ≠ 0 := by rw [← htop 0]; simpa using hs.ne 0
  have h4 : S.w d 4 < o097893 (S.w d) b := by
    unfold o097893 octicDifference
    rw [hAux, hN, lt_div_iff₀ (pow_pos (zero_lt_iff.mpr hNBound2) 8)]
    have h2 : S.projectedUnitValuation 2 < 1 := by
      have := S.small
      exact_mod_cast this
    have hForty : S.projectedUnitValuation 4 < 1 := by
      rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
      calc S.projectedUnitValuation 2 * S.projectedUnitValuation 2 ≤ S.projectedUnitValuation 2 * 1 := mul_le_mul_right h2.le _
        _ = S.projectedUnitValuation 2 := mul_one _
        _ < 1 := h2
    have c : S.projectedUnitValuation (4 * a 0 ^ 8) < S.projectedUnitValuation ((a 0 ^ 4 - a 2 ^ 4) ^ 2) := by
      rw [map_mul, map_pow, map_pow, h1.2.1, hCenteredDist 0, ← pow_mul]
      exact mul_lt_of_lt_one_left (pow_pos (zero_lt_iff.mpr hNBound) 8) hForty
    have := charP_pow_val_lt S c d
    rw [map_mul, map_pow, htop 0, ← ext_lift_ne_zero S a hNBound h1.2.1 d] at this
    exact this
  obtain ⟨hOneLeZ, hZ2⟩ := ext_lift_val_lt D (S.w d) (S.δ d) b X imported_bound_spec
    (by rw [hN]; exact hNBound2) h4 hDataZ
  rw [hN] at hOff2
  rw [hAux] at hOff2
  refine ext_lift_root S a hs X h1 e he d htop hCenteredDist hOff2 ?_ ?_ hoff
  · unfold o097893 octicDifference at hOneLeZ
    rwa [hE, hAux, hN] at hOneLeZ
  · unfold o153732 at hZ2
    rw [hE, hN] at hZ2
    refine le_trans (mul_le_mul_left (div_le_div_of_nonneg_right ?_ zero_le) _) hZ2
    rcases hbv with ⟨h0, hFirst, h2, h3⟩ | ⟨h0, hFirst, h2, h3⟩
    · have ep' : derivativeBracket D b 0 1 = derivativeBracket D a 0 2 := by simp only [derivativeBracket, h0, hFirst]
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

theorem val_b_pow_le {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (N : Γ) (hN : n746359 w b = N) (hNBound : N ≠ 0) (h : ¬ e721402 w b < 1) :
    max (w (b 0)) (w (b 1)) = N := by
  have h0 : w (b 0) ≤ n746359 w b := Finset.le_sup (f := fun k => w (b k)) (Finset.mem_univ 0)
  have h1 : w (b 1) ≤ n746359 w b := Finset.le_sup (f := fun k => w (b k)) (Finset.mem_univ 1)
  rw [hN] at h0 h1
  refine le_antisymm (max_le h0 h1) (not_lt.mp fun hlt => h ?_)
  rw [e721402, hN]
  exact (div_lt_one₀ (zero_lt_iff.mpr hNBound)).mpr hlt

theorem val_a_pow_le {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (ha : a 0 ≠ 0) : n746359 w a ≠ 0 := by
  intro h0
  have h : w (a 0) ≤ n746359 w a := Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ 0)
  rw [h0] at h
  exact ha ((Valuation.zero_iff _).mp (le_antisymm h zero_le))

theorem gamma_A_M_bound (A M r f670928 X p q : Γ) (hM : M ≠ 0) (hp : p ≤ M) (hq : q ≤ M)
    (h1 : A * M ^ 2 ≤ f670928) (h2 : f670928 ^ 4 * (r ^ 2 / M ^ 2) ≤ X ^ 2) :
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

theorem step_gamma_bound (hHeightEstimates : DyadicOcticApproximationBounds) (hCBound : Choice) (hCAux7 : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X)
    (ho : IsSelectionBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.projectedUnitValuation a ^ 4)
    (hO : ¬ ∀ i j, S.projectedUnitValuation (a i - a j) < n746359 S.projectedUnitValuation a)
    (hNondeg : ∀ i j, i ≠ j → max (S.projectedUnitValuation (a i)) (S.projectedUnitValuation (a j)) = n746359 S.projectedUnitValuation a)
    (hX : X = f670928 D S.projectedUnitValuation a ^ 2) (hjm : normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a ≤ f670928 D S.projectedUnitValuation a)
    (hUnit : ∀ k, chartBound5 D S.projectedUnitValuation S.δ0 (kleinFourPermute k a) ≤ S.projectedUnitValuation 2 * f670928 D S.projectedUnitValuation a ^ 2)
    (h1 : S.projectedUnitValuation (a 0 ^ 4 - a 1 ^ 4) = n746359 S.projectedUnitValuation a ^ 4 ∧ S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) = n746359 S.projectedUnitValuation a ^ 4 ∧
      S.projectedUnitValuation (a 1 ^ 4 - a 2 ^ 4) = n746359 S.projectedUnitValuation a ^ 4)
    (e : F) (he : S.projectedUnitValuation e * n746359 S.projectedUnitValuation a ^ 8 = f670928 D S.projectedUnitValuation a ∧ ∀ i j, i ≠ j → S.projectedUnitValuation (a i) = n746359 S.projectedUnitValuation a →
      S.projectedUnitValuation (a j) = n746359 S.projectedUnitValuation a → S.projectedUnitValuation (a i ^ 8 + a j ^ 8) = n746359 S.projectedUnitValuation a ^ 8 ∧
        S.projectedUnitValuation (derivativeBracket D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.projectedUnitValuation a)
    (d : S.Dir)
    (s : Bool)
    (hr : IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (2, s)))
    (hc : ¬ e721402 (S.w d) (selectedColumn a (algebraMap K F z) (2, s)) < 1)
    (hDataZ : primaryBoundSquared D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (2, s)) ≤ X ^ 2)
    (hZAux9 : secondaryBound D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (2, s)) ≤ S.w d 2 * X)
    (hoff : ¬ (S.w d (a 0 ^ 4 - a 1 ^ 4) < n746359 (S.w d) a ^ 4 ∧ S.w d (a 0 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4 ∧
      S.w d (a 1 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hu : S.w d (algebraMap K F z) = 1 := val_zeta_eq_of (S.w d) hz'
  have heq := hs.eq
  have hNBound : n746359 S.projectedUnitValuation a ≠ 0 := val_a_pow_le S.projectedUnitValuation a (hs.ne 0)
  obtain ⟨hContN, hComponent⟩ := ext_prod_val_lt D (S.w d) a z hz (2, s)
  have hMulX : n746359 (S.w d) (swapPairs3 (selectedColumn a (algebraMap K F z) (2, s))) = n746359 (S.w d) a := by
    cases s
    · exact (ext_prod_val_lt D (S.w d) a z hz (2, true)).1
    · have e : swapPairs3 (selectedColumn a (algebraMap K F z) (2, true)) = selectedColumn a (algebraMap K F z) (2, false) := by
        funext i
        fin_cases i <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]
      rw [e]
      exact (ext_prod_val_lt D (S.w d) a z hz (2, false)).1
  obtain ⟨N, hNSpec⟩ : ∃ N, n746359 (S.w d) a = N := ⟨_, rfl⟩
  rw [hNSpec] at hContN hMulX hoff
  have hNBound2 : N ≠ 0 := hNSpec ▸ val_a_pow_le (S.w d) a (hs.ne 0)
  have hr' : e721402 (S.w d) (swapPairs3 (selectedColumn a (algebraMap K F z) (2, s))) = 1 ∧
      o097893 (S.w d) (selectedColumn a (algebraMap K F z) (2, s)) < 1 := by
    have h := hr
    unfold IsAdmissibleBlock at h
    rw [if_neg hc] at h
    exact ⟨h.1, h.2.1⟩
  have hm1 := val_b_pow_le (S.w d) _ N hContN hNBound2 hc
  have hem : e721402 (S.w d) (selectedColumn a (algebraMap K F z) (2, s)) = 1 := by
    rw [e721402, hContN, hm1, div_self hNBound2]
  have hHalfBound : max (S.w d (swapPairs3 (selectedColumn a (algebraMap K F z) (2, s)) 0))
      (S.w d (swapPairs3 (selectedColumn a (algebraMap K F z) (2, s)) 1)) = N := by
    have h := hr'.1
    rw [e721402, hMulX, div_eq_one_iff_eq hNBound2] at h
    exact h
  have hRecover : max (S.w d (a 0)) (S.w d (a 3)) = N ∧ max (S.w d (a 1)) (S.w d (a 2)) = N ∧
      octicDifference (selectedColumn a (algebraMap K F z) (2, s)) = a 1 ^ 8 + a 2 ^ 8 := by
    cases s
    · have e0 : selectedColumn a (algebraMap K F z) (2, false) 0 = a 0 := by simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates]
      have e1 : selectedColumn a (algebraMap K F z) (2, false) 1 = algebraMap K F z * a 3 := by
        simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates]
      have e2 : swapPairs3 (selectedColumn a (algebraMap K F z) (2, false)) 0 = a 2 := by
        simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]
      have e3 : swapPairs3 (selectedColumn a (algebraMap K F z) (2, false)) 1 = algebraMap K F z * a 1 := by
        simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]
      rw [e0, e1, map_mul, hu, one_mul] at hm1
      rw [e2, e3, map_mul, hu, one_mul] at hHalfBound
      refine ⟨hm1, by rw [max_comm]; exact hHalfBound, ?_⟩
      rw [octicDifference, e0, e1]
      linear_combination heq - a 3 ^ 8 * hz'
    · have e0 : selectedColumn a (algebraMap K F z) (2, true) 0 = a 2 := by simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]
      have e1 : selectedColumn a (algebraMap K F z) (2, true) 1 = algebraMap K F z * a 1 := by
        simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]
      have e2 : swapPairs3 (selectedColumn a (algebraMap K F z) (2, true)) 0 = a 0 := by
        simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]
      have e3 : swapPairs3 (selectedColumn a (algebraMap K F z) (2, true)) 1 = algebraMap K F z * a 3 := by
        simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]
      rw [e0, e1, map_mul, hu, one_mul] at hm1
      rw [e2, e3, map_mul, hu, one_mul] at hHalfBound
      refine ⟨hHalfBound, by rw [max_comm]; exact hm1, ?_⟩
      rw [octicDifference, e0, e1]
      linear_combination (-a 1 ^ 8) * hz'
  obtain ⟨hA, hB, hbe⟩ := hRecover
  have hQAux : S.w d (a 1 ^ 8 + a 2 ^ 8) = S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 :=
    ext_sum_val_ne S a heq hNBound h1.2.2 1 2 (Or.inl ⟨rfl, rfl⟩) d
  have hUnitRatioEq : o097893 (S.w d) (selectedColumn a (algebraMap K F z) (2, s)) =
      S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 / N ^ 8 := by
    rw [o097893, hContN, hbe, hQAux]
  have hnb : S.w d (a 1 ^ 8 + a 2 ^ 8) < N ^ 8 := by
    have h := hr'.2
    rw [hUnitRatioEq, div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero _ hNBound2)), ← hQAux] at h
    exact h
  obtain ⟨hDerivAux9, hTwoPow⟩ := val_x_pow_le (S.w d) (a 1) (a 2) N hB hnb
  obtain ⟨h0d, hThree2⟩ :=
    val_x_pow_le (S.w d) (a 0) (a 3) N hA (by rw [heq]; exact hnb)
  have imported_bound_spec : ∀ i, S.w d (a i) = N := by
    intro i
    fin_cases i
    exacts [h0d, hDerivAux9, hTwoPow, hThree2]
  have h4 : ∀ i, S.w d (a i ^ 4) = N ^ 4 := fun i => by rw [map_pow, imported_bound_spec i]
  have hRs : S.w d (a 1 ^ 4 - a 2 ^ 4) < N ^ 4 := by
    have h := hnb
    rw [hQAux, show N ^ 8 = (N ^ 4) ^ 2 by rw [← pow_mul]] at h
    exact (pow_lt_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h
  have hPBound3 : S.w d (a 0 ^ 4 - a 1 ^ 4) ≤ N ^ 4 :=
    (Valuation.map_sub _ _ _).trans (max_le (h4 0).le (h4 1).le)
  have hRBound3 : S.w d (a 0 ^ 4 - a 2 ^ 4) ≤ N ^ 4 :=
    (Valuation.map_sub _ _ _).trans (max_le (h4 0).le (h4 2).le)
  have hNatDegEq : S.w d (a 0 ^ 4 - a 1 ^ 4) = N ^ 4 := by
    by_contra hNonzero
    have hPl : S.w d (a 0 ^ 4 - a 1 ^ 4) < N ^ 4 := lt_of_le_of_ne hPBound3 hNonzero
    have hRAux : S.w d (a 0 ^ 4 - a 2 ^ 4) = N ^ 4 :=
      le_antisymm hRBound3 (not_lt.mp fun hRadius2 => hoff ⟨hPl, hRadius2, hRs⟩)
    have e : a 0 ^ 4 - a 1 ^ 4 = (a 0 ^ 4 - a 2 ^ 4) + -(a 1 ^ 4 - a 2 ^ 4) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_neg, hRAux]; exact hRs), hRAux]
      at hNonzero
    exact hNonzero rfl
  obtain ⟨⟨i, j, hij, hiBound3, hj0⟩, -, -⟩ := val_a_mul_b_le S.projectedUnitValuation a hNondeg
  have hijNe : i ≠ j := by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hE : S.w d e * (N ^ 4) ^ 2 ≤ f670928 D (S.w d) a := by
    have h := ext_pow_val_le S a e he i j hijNe hiBound3 hj0 d
    rw [map_mul, ext_sum_val_lt S a heq hNBound h1.1 i j hij d, hNatDegEq, map_div₀, map_mul,
      imported_bound_spec i, imported_bound_spec j] at h
    rw [h, f670928, hNSpec, ← pow_two]
    exact div_le_div_of_nonneg_right
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (derivativeBracket D a q.1 q.2))
        (Finset.mem_univ (i, j))) zero_le
  have hTwoPow3 : S.projectedUnitValuation 2 < 1 := by
    have := S.small
    exact_mod_cast this
  have hFour5 : S.projectedUnitValuation 4 < 1 := by
    have e : (4 : F) = 2 * 2 := by norm_num
    rw [e, map_mul]
    calc S.projectedUnitValuation 2 * S.projectedUnitValuation 2 ≤ S.projectedUnitValuation 2 * 1 := mul_le_mul_right hTwoPow3.le _
      _ < 1 := by rw [mul_one]; exact hTwoPow3
  have hAuxBound15 : S.projectedUnitValuation (4 * a 0 ^ 8) < S.projectedUnitValuation ((a 1 ^ 4 - a 2 ^ 4) ^ 2) := by
    have ha : S.projectedUnitValuation (a 0) ≤ n746359 S.projectedUnitValuation a := Finset.le_sup (f := fun k => S.projectedUnitValuation (a k)) (Finset.mem_univ 0)
    rw [map_mul, map_pow, map_pow, h1.2.2, ← pow_mul]
    calc S.projectedUnitValuation 4 * S.projectedUnitValuation (a 0) ^ 8 ≤ S.projectedUnitValuation 4 * n746359 S.projectedUnitValuation a ^ (4 * 2) :=
          mul_le_mul_right (pow_le_pow_left' ha _) _
      _ < n746359 S.projectedUnitValuation a ^ (4 * 2) := mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ hNBound)) hFour5
  have hlt := charP_pow_val_lt S hAuxBound15 d
  rw [map_mul, map_pow, map_pow, h0d] at hlt
  have hr0 : S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 ≠ 0 := (lt_of_le_of_lt zero_le hlt).ne'
  have hFourLeOne : S.w d 4 ≤ S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 / N ^ 8 :=
    (le_div_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hNBound2))).mpr hlt.le
  have hONe : S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 / N ^ 8 ≠ 0 := div_ne_zero hr0 (pow_ne_zero _ hNBound2)
  have hZ2 : p531163 D (S.w d) (selectedColumn a (algebraMap K F z) (2, s)) ≤ X ^ 2 := by
    have h := hDataZ
    unfold primaryBoundSquared at h
    exact le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h
  rw [p531163, hem, hComponent, hUnitRatioEq, one_pow, one_pow, mul_one, one_mul, max_eq_left hFourLeOne,
    pow_two (S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 / N ^ 8), ← mul_assoc,
    mul_div_cancel_right₀ _ hONe, show N ^ 8 = (N ^ 4) ^ 2 by rw [← pow_mul]] at hZ2
  have hF := gamma_A_M_bound (S.w d e) (N ^ 4) (S.w d (a 1 ^ 4 - a 2 ^ 4))
    (f670928 D (S.w d) a) X _ _ (pow_ne_zero _ hNBound2) hPBound3 hRBound3 hE hZ2
  simp only [map_mul, map_pow]
  exact hF

theorem val_a_pow_lt {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hP : w (a 0 ^ 4 - a 1 ^ 4) < n746359 w a ^ 4) (hR : w (a 0 ^ 4 - a 2 ^ 4) < n746359 w a ^ 4) :
    ∀ i, w (a i) = n746359 w a := by
  have hle : ∀ i, w (a i) ≤ n746359 w a := fun i =>
    Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ i)
  have unmatchedRankBits : ∀ (n : ℕ) (x : F), n ≠ 0 → w (x ^ n) = n746359 w a ^ n → w x = n746359 w a := by
    intro n x hn h
    rw [map_pow] at h
    exact le_antisymm (le_of_pow_le_pow_left₀ hn zero_le h.le)
      (le_of_pow_le_pow_left₀ hn zero_le h.ge)
  have tr : ∀ x y : F, w (y ^ 4 - x ^ 4) < n746359 w a ^ 4 → w x = n746359 w a → w y = n746359 w a := by
    intro x y h hx
    apply unmatchedRankBits 4 y (by norm_num)
    have hxBound : w (x ^ 4) = n746359 w a ^ 4 := by rw [map_pow, hx]
    rw [Valuation.map_eq_of_sub_lt w (by rw [hxBound]; exact h), hxBound]
  have swapLabel : ∀ x y : F, w (x - y) = w (y - x) := fun x y => by
    rw [← Valuation.map_neg, neg_sub]
  have hP' : w (a 1 ^ 4 - a 0 ^ 4) < n746359 w a ^ 4 := by rw [swapLabel]; exact hP
  have hR' : w (a 2 ^ 4 - a 0 ^ 4) < n746359 w a ^ 4 := by rw [swapLabel]; exact hR
  have h0 : w (a 0) = n746359 w a := by
    by_contra h0
    have h1 : w (a 1) ≠ n746359 w a := fun h => h0 (tr _ _ hP h)
    have h2 : w (a 2) ≠ n746359 w a := fun h => h0 (tr _ _ hR h)
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun k => w (a k))
    have hk' : n746359 w a = w (a k) := hk
    have lt : ∀ i, w (a i) ≠ n746359 w a → w (a i ^ 8) < n746359 w a ^ 8 := fun i hi => by
      rw [map_pow]
      exact pow_lt_pow_left₀ (lt_of_le_of_ne (hle i) hi) zero_le (by norm_num)
    fin_cases k
    · exact h0 hk'.symm
    · exact h1 hk'.symm
    · exact h2 hk'.symm
    · have e3 : a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8 - a 0 ^ 8 := by rw [← heq]; ring
      have h3 : w (a 3 ^ 8) = n746359 w a ^ 8 := by rw [map_pow]; exact congrArg (· ^ 8) hk'.symm
      have : w (a 3 ^ 8) < n746359 w a ^ 8 := by
        rw [e3]
        exact lt_of_le_of_lt (Valuation.map_sub _ _ _)
          (max_lt (lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (lt 1 h1) (lt 2 h2)))
            (lt 0 h0))
      exact absurd h3 (ne_of_lt this)
  have h1 : w (a 1) = n746359 w a := tr _ _ hP' h0
  have h2 : w (a 2) = n746359 w a := tr _ _ hR' h0
  have hN : n746359 w a ≠ 0 := by
    intro h
    rw [h] at hP
    simp at hP
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · show w (a 3) = n746359 w a
    apply unmatchedRankBits 8 _ (by norm_num)
    have hPowLePow : w (a 2 ^ 8) = n746359 w a ^ 8 := by rw [map_pow, h2]
    have hS : w (a 0 ^ 4 + a 1 ^ 4) ≤ n746359 w a ^ 4 := by
      refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_) <;> rw [map_pow]
      · exact pow_le_pow_left' (hle 0) 4
      · exact pow_le_pow_left' (hle 1) 4
    have e3 : a 3 ^ 8 - a 2 ^ 8 = -((a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 + a 1 ^ 4)) := by
      linear_combination heq
    have hlt : w (a 3 ^ 8 - a 2 ^ 8) < w (a 2 ^ 8) := by
      rw [e3, Valuation.map_neg, map_mul, hPowLePow, show 8 = 4 + 4 from rfl, pow_add]
      calc w (a 0 ^ 4 - a 1 ^ 4) * w (a 0 ^ 4 + a 1 ^ 4)
          ≤ w (a 0 ^ 4 - a 1 ^ 4) * n746359 w a ^ 4 := mul_le_mul' le_rfl hS
        _ < n746359 w a ^ 4 * n746359 w a ^ 4 :=
          mul_lt_mul_of_pos_right hP (zero_lt_iff.mpr (pow_ne_zero _ hN))
    rw [Valuation.map_eq_of_sub_lt w hlt, hPowLePow]

theorem ext_root_pow_le {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (hNonzero : ∀ i, a i ≠ 0) (d : S.Dir)
    (h : ∀ i, S.w d (a i) = n746359 (S.w d) a) : ∀ i, S.projectedUnitValuation (a i) = n746359 S.projectedUnitValuation a := by
  have e : ∀ i, S.projectedUnitValuation (a i) = S.projectedUnitValuation (a 0) := fun i =>
    eq_of_dim_eq_of_valuation_order_eq8 (by simpa using hNonzero i) (by simpa using hNonzero 0)
      (by rw [← S.size d, ← S.size d, h, h]) (by rw [S.real2, S.real2])
  intro i
  rw [e i]
  unfold n746359
  exact le_antisymm (Finset.le_sup (f := fun k => S.projectedUnitValuation (a k)) (Finset.mem_univ 0))
    (Finset.sup_le fun k _ => (e k).le)

theorem ext_root_pow_lt {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (e Y : F) (d : S.Dir) (i j : Fin 4)
    (hNonzero : ∀ i, a i ≠ 0) (htop : ∀ i, S.w d (a i) = n746359 (S.w d) a)
    (hl : S.w d (e * (a i ^ 8 + a j ^ 8)) = S.w d (derivativeBracket D a i j / (a i * a j)))
    (hu : S.w d (a i ^ 8 + a j ^ 8) = S.w d Y ^ 2) :
    S.w d (derivativeBracket D a i j) = S.w d e * S.w d Y ^ 2 * n746359 (S.w d) a ^ 2 := by
  have e1 : derivativeBracket D a i j = derivativeBracket D a i j / (a i * a j) * (a i * a j) := by
    rw [div_mul_cancel₀ _ (mul_ne_zero (hNonzero i) (hNonzero j))]
  rw [e1, map_mul, ← hl]
  simp only [map_mul, htop, hu, sq, mul_assoc]

theorem ext_root_pow_eq {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1)
    (X : Γ) (hs : NondegenerateSolution D a) (hNBound : n746359 S.projectedUnitValuation a ≠ 0)
    (h1 : S.projectedUnitValuation (a 0 ^ 4 - a 1 ^ 4) = n746359 S.projectedUnitValuation a ^ 4 ∧ S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) = n746359 S.projectedUnitValuation a ^ 4 ∧
      S.projectedUnitValuation (a 1 ^ 4 - a 2 ^ 4) = n746359 S.projectedUnitValuation a ^ 4)
    (e : F) (he : S.projectedUnitValuation e * n746359 S.projectedUnitValuation a ^ 8 = f670928 D S.projectedUnitValuation a ∧ ∀ i j, i ≠ j → S.projectedUnitValuation (a i) = n746359 S.projectedUnitValuation a →
      S.projectedUnitValuation (a j) = n746359 S.projectedUnitValuation a → S.projectedUnitValuation (a i ^ 8 + a j ^ 8) = n746359 S.projectedUnitValuation a ^ 8 ∧
        S.projectedUnitValuation (derivativeBracket D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.projectedUnitValuation a)
    (d : S.Dir) (s : Bool) (imported_bound_spec : ∀ i, S.projectedUnitValuation (a i) = n746359 S.projectedUnitValuation a)
    (htop : ∀ i, S.w d (a i) = n746359 (S.w d) a)
    (hnx : o153732 D (S.w d) (selectedColumn a (algebraMap K F z) (0, s)) *
      f670928 D (S.w d) (selectedColumn a (algebraMap K F z) (0, s)) ≤ X) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hNonzero := hs.ne
  have heq := hs.eq
  have hN : n746359 (S.w d) a ≠ 0 := by rw [← htop 0]; simpa using hNonzero 0
  have hM : 0 < n746359 (S.w d) a ^ 2 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have hExtProdLt := ext_prod_val_lt D (S.w d) a z hz (0, s)
  rw [hExtProdLt.2] at hnx
  have hRoot01Lt := ext_root_pow_lt S a e _ d 0 1 hNonzero htop
    (ext_pow_val_le S a e he 0 1 (by decide) (imported_bound_spec 0) (imported_bound_spec 1) d)
    (ext_sum_val_lt S a heq hNBound h1.1 0 1 (Or.inl ⟨rfl, rfl⟩) d)
  have hRoot02Lt := ext_root_pow_lt S a e _ d 0 2 hNonzero htop
    (ext_pow_val_le S a e he 0 2 (by decide) (imported_bound_spec 0) (imported_bound_spec 2) d)
    (ext_sum_val_le_max S a heq hNBound h1.2.1 0 2 (Or.inl ⟨rfl, rfl⟩) d)
  have valuation_twelve_mul := ext_root_pow_lt S a e _ d 1 2 hNonzero htop
    (ext_pow_val_le S a e he 1 2 (by decide) (imported_bound_spec 1) (imported_bound_spec 2) d)
    (ext_sum_val_ne S a heq hNBound h1.2.2 1 2 (Or.inl ⟨rfl, rfl⟩) d)
  have hep : ∀ q : Fin 4 × Fin 4,
      S.w d (derivativeBracket D a q.1 q.2) ≤ f670928 D (S.w d) a * n746359 (S.w d) a ^ 2 := by
    intro q
    unfold f670928
    rw [div_mul_cancel₀ _ (pow_ne_zero _ hN)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (derivativeBracket D a q.1 q.2)) (Finset.mem_univ q)
  have hnn : S.w d (derivativeBracket D a 0 1) ≤
      o153732 D (S.w d) (selectedColumn a (algebraMap K F z) (0, s)) * n746359 (S.w d) a ^ 2 := by
    unfold o153732
    rw [hExtProdLt.1, div_mul_cancel₀ _ (pow_ne_zero _ hN)]
    cases s <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, derivativeBracket]
  have hA := le_of_mul_le_mul_right (hRoot01Lt ▸ hnn) hM
  have hB := le_of_mul_le_mul_right (hRoot02Lt ▸ hep (0, 2)) hM
  have hC := le_of_mul_le_mul_right (valuation_twelve_mul ▸ hep (1, 2)) hM
  apply le_of_pow_le_pow_left₀ two_ne_zero zero_le
  calc S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ^ 2
      = (S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2) ^ 2 *
          ((S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2) *
            (S.w d e * S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2)) := by
        simp only [map_mul, pow_succ, pow_zero, one_mul]
        ac_rfl
    _ ≤ o153732 D (S.w d) (selectedColumn a (algebraMap K F z) (0, s)) ^ 2 * (f670928 D (S.w d) a * f670928 D (S.w d) a) :=
        mul_le_mul' (pow_le_pow_left' hA 2) (mul_le_mul' hB hC)
    _ = (o153732 D (S.w d) (selectedColumn a (algebraMap K F z) (0, s)) * f670928 D (S.w d) a) ^ 2 := by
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
  have hBNe5 : octicDifference b = ((b 2 / b 3) ^ 8 - 1) * b 3 ^ 8 := by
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
  rw [hg, hD, hBNe5]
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
    m768693 D δ b 0 = b 3 ^ 3 * (4 * (δ (b 2 / b 3) * D (b 1 / b 3) - δ (b 1 / b 3) * D (b 2 / b 3))) +
      4 * b 3 ^ 2 * (D (b 1 / b 3) * (δ (b 2) - (b 2 / b 3 * δ (b 3) + b 3 * δ (b 2 / b 3))) -
        D (b 2 / b 3) * (δ (b 1) - (b 1 / b 3 * δ (b 3) + b 3 * δ (b 1 / b 3)))) := by
  have hq : ∀ x, D (x / b 3) = (b 3 * D x - x * D (b 3)) / b 3 ^ 2 := fun x => by
    rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    field_simp
  unfold m768693 deletedRowDerivativeMinor
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Function.comp_apply, hq]
  have e3 : (Fin.succ (2 : Fin 3) : Fin 4) = 3 := rfl
  simp only [Fin.succAbove_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, e3,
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
    (hRest : w r < w ((b 2 / b 3) ^ 7 * m768693 D δ b 0 / b 3 ^ 3)) :
    w (weightedSymbol D δ b) * N ^ 3 = w (lam D b) * w (m768693 D δ b 0) := by
  have hNBound : N ≠ 0 := by rw [← hN 3]; simpa using h3
  have hB : w (b 2 / b 3) = 1 := by rw [map_div₀, hN, hN, div_self hNBound]
  have h31 : w (b 3 / b 1) = 1 := by rw [map_div₀, hN, hN, div_self hNBound]
  have key : (((b 2 / b 3) ^ 4 - 1) + (δ ((b 2 / b 3) ^ 8 - 1) / 2 -
      4 * (b 2 / b 3) ^ 7 * δ (b 2 / b 3) - ((b 2 / b 3) ^ 4 - 1))) * D (b 1 / b 3) +
      (b 2 / b 3) ^ 7 * (4 * (δ (b 2 / b 3) * D (b 1 / b 3) - δ (b 1 / b 3) * D (b 2 / b 3))) =
      (b 2 / b 3) ^ 7 * m768693 D δ b 0 / b 3 ^ 3 + r := by
    rw [hr, ext_root_pow_ne D δ b h3]
    field_simp
    ring
  have eA : b 3 ^ 5 * lam D b / b 1 ^ 5 = (b 3 / b 1) ^ 5 * lam D b := by
    field_simp
  have hBezout3 : (b 2 / b 3) ^ 7 * m768693 D δ b 0 / b 3 ^ 3 * b 3 ^ 3 = (b 2 / b 3) ^ 7 * m768693 D δ b 0 := by
    field_simp
  rw [charZero_root_pow_ne D δ b heq h1 h3 hbe, key, eA, map_mul, map_mul, map_pow, h31,
    one_pow, one_mul, Valuation.map_add_eq_of_lt_left _ hRest, mul_assoc, ← hN 3, ← map_pow,
    ← map_mul, hBezout3, map_mul, map_pow, hB, one_pow, one_mul]

theorem ext_deriv_root_val {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a : Fin 4 → F) (i j : Fin 4) : derivativeBracket D a i j = - derivativeBracket D a j i := by
  unfold derivativeBracket
  ring

theorem ext_deriv_root_lt {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (hs : NondegenerateSolution D a)
    (hNBound : n746359 S.projectedUnitValuation a ≠ 0)
    (h1 : S.projectedUnitValuation (a 0 ^ 4 - a 1 ^ 4) = n746359 S.projectedUnitValuation a ^ 4 ∧ S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) = n746359 S.projectedUnitValuation a ^ 4 ∧
      S.projectedUnitValuation (a 1 ^ 4 - a 2 ^ 4) = n746359 S.projectedUnitValuation a ^ 4)
    (e : F) (he : S.projectedUnitValuation e * n746359 S.projectedUnitValuation a ^ 8 = f670928 D S.projectedUnitValuation a ∧ ∀ i j, i ≠ j → S.projectedUnitValuation (a i) = n746359 S.projectedUnitValuation a →
      S.projectedUnitValuation (a j) = n746359 S.projectedUnitValuation a → S.projectedUnitValuation (a i ^ 8 + a j ^ 8) = n746359 S.projectedUnitValuation a ^ 8 ∧
        S.projectedUnitValuation (derivativeBracket D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.projectedUnitValuation a)
    (d : S.Dir) (imported_bound_spec : ∀ i, S.projectedUnitValuation (a i) = n746359 S.projectedUnitValuation a)
    (htop : ∀ i, S.w d (a i) = n746359 (S.w d) a) (q : Fin 4 × Fin 4) :
    S.w d (derivativeBracket D a q.1 q.2) ≤ S.w d e * max (max (S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2)
      (S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2)) (S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2) * n746359 (S.w d) a ^ 2 := by
  have hNonzero := hs.ne
  have heq := hs.eq
  have hRoot01Lt := ext_root_pow_lt S a e _ d 0 1 hNonzero htop
    (ext_pow_val_le S a e he 0 1 (by decide) (imported_bound_spec 0) (imported_bound_spec 1) d)
    (ext_sum_val_lt S a heq hNBound h1.1 0 1 (Or.inl ⟨rfl, rfl⟩) d)
  have hRoot23Lt := ext_root_pow_lt S a e _ d 2 3 hNonzero htop
    (ext_pow_val_le S a e he 2 3 (by decide) (imported_bound_spec 2) (imported_bound_spec 3) d)
    (ext_sum_val_lt S a heq hNBound h1.1 2 3 (Or.inr ⟨rfl, rfl⟩) d)
  have hRoot02Lt := ext_root_pow_lt S a e _ d 0 2 hNonzero htop
    (ext_pow_val_le S a e he 0 2 (by decide) (imported_bound_spec 0) (imported_bound_spec 2) d)
    (ext_sum_val_le_max S a heq hNBound h1.2.1 0 2 (Or.inl ⟨rfl, rfl⟩) d)
  have hRoot13Lt := ext_root_pow_lt S a e _ d 1 3 hNonzero htop
    (ext_pow_val_le S a e he 1 3 (by decide) (imported_bound_spec 1) (imported_bound_spec 3) d)
    (ext_sum_val_le_max S a heq hNBound h1.2.1 1 3 (Or.inr ⟨rfl, rfl⟩) d)
  have valuation_twelve_mul := ext_root_pow_lt S a e _ d 1 2 hNonzero htop
    (ext_pow_val_le S a e he 1 2 (by decide) (imported_bound_spec 1) (imported_bound_spec 2) d)
    (ext_sum_val_ne S a heq hNBound h1.2.2 1 2 (Or.inl ⟨rfl, rfl⟩) d)
  have hRoot03Lt := ext_root_pow_lt S a e _ d 0 3 hNonzero htop
    (ext_pow_val_le S a e he 0 3 (by decide) (imported_bound_spec 0) (imported_bound_spec 3) d)
    (ext_sum_val_ne S a heq hNBound h1.2.2 0 3 (Or.inr ⟨rfl, rfl⟩) d)
  have swapLabel : ∀ i j, S.w d (derivativeBracket D a i j) = S.w d (derivativeBracket D a j i) := fun i j => by
    rw [ext_deriv_root_val D a i j, Valuation.map_neg]
  have modifiedWeights : S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 * n746359 (S.w d) a ^ 2 ≤ S.w d e *
      max (max (S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2) (S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2))
        (S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2) * n746359 (S.w d) a ^ 2 :=
    mul_le_mul' (mul_le_mul' le_rfl (le_trans (le_max_left _ _) (le_max_left _ _))) le_rfl
  have hRAuxiliary : S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 * n746359 (S.w d) a ^ 2 ≤ S.w d e *
      max (max (S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2) (S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2))
        (S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2) * n746359 (S.w d) a ^ 2 :=
    mul_le_mul' (mul_le_mul' le_rfl (le_trans (le_max_right _ _) (le_max_left _ _))) le_rfl
  have bQ : S.w d e * S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 * n746359 (S.w d) a ^ 2 ≤ S.w d e *
      max (max (S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2) (S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2))
        (S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2) * n746359 (S.w d) a ^ 2 :=
    mul_le_mul' (mul_le_mul' le_rfl (le_max_right _ _)) le_rfl
  obtain ⟨i, j⟩ := q
  fin_cases i <;> fin_cases j
  all_goals first
    | (show S.w d (derivativeBracket D a 0 0) ≤ _; simp [derivativeBracket])
    | (show S.w d (derivativeBracket D a 0 1) ≤ _; rw [hRoot01Lt]; exact modifiedWeights)
    | (show S.w d (derivativeBracket D a 0 2) ≤ _; rw [hRoot02Lt]; exact hRAuxiliary)
    | (show S.w d (derivativeBracket D a 0 3) ≤ _; rw [hRoot03Lt]; exact bQ)
    | (show S.w d (derivativeBracket D a 1 0) ≤ _; rw [swapLabel, hRoot01Lt]; exact modifiedWeights)
    | (show S.w d (derivativeBracket D a 1 1) ≤ _; simp [derivativeBracket])
    | (show S.w d (derivativeBracket D a 1 2) ≤ _; rw [valuation_twelve_mul]; exact bQ)
    | (show S.w d (derivativeBracket D a 1 3) ≤ _; rw [hRoot13Lt]; exact hRAuxiliary)
    | (show S.w d (derivativeBracket D a 2 0) ≤ _; rw [swapLabel, hRoot02Lt]; exact hRAuxiliary)
    | (show S.w d (derivativeBracket D a 2 1) ≤ _; rw [swapLabel, valuation_twelve_mul]; exact bQ)
    | (show S.w d (derivativeBracket D a 2 2) ≤ _; simp [derivativeBracket])
    | (show S.w d (derivativeBracket D a 2 3) ≤ _; rw [hRoot23Lt]; exact modifiedWeights)
    | (show S.w d (derivativeBracket D a 3 0) ≤ _; rw [swapLabel, hRoot03Lt]; exact bQ)
    | (show S.w d (derivativeBracket D a 3 1) ≤ _; rw [swapLabel, hRoot13Lt]; exact hRAuxiliary)
    | (show S.w d (derivativeBracket D a 3 2) ≤ _; rw [swapLabel, hRoot23Lt]; exact modifiedWeights)
    | (show S.w d (derivativeBracket D a 3 3) ≤ _; simp [derivativeBracket])

theorem charZero_deriv_root_val {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1)
    (hs : NondegenerateSolution D a) (hNBound : n746359 S.projectedUnitValuation a ≠ 0)
    (h1 : S.projectedUnitValuation (a 0 ^ 4 - a 1 ^ 4) = n746359 S.projectedUnitValuation a ^ 4 ∧ S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) = n746359 S.projectedUnitValuation a ^ 4 ∧
      S.projectedUnitValuation (a 1 ^ 4 - a 2 ^ 4) = n746359 S.projectedUnitValuation a ^ 4)
    (e : F) (he : S.projectedUnitValuation e * n746359 S.projectedUnitValuation a ^ 8 = f670928 D S.projectedUnitValuation a ∧ ∀ i j, i ≠ j → S.projectedUnitValuation (a i) = n746359 S.projectedUnitValuation a →
      S.projectedUnitValuation (a j) = n746359 S.projectedUnitValuation a → S.projectedUnitValuation (a i ^ 8 + a j ^ 8) = n746359 S.projectedUnitValuation a ^ 8 ∧
        S.projectedUnitValuation (derivativeBracket D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.projectedUnitValuation a)
    (d : S.Dir) (s : Bool) (imported_bound_spec : ∀ i, S.projectedUnitValuation (a i) = n746359 S.projectedUnitValuation a)
    (htop : ∀ i, S.w d (a i) = n746359 (S.w d) a) (b : Fin 4 → F)
    (hb : b = selectedColumn a (algebraMap K F z) (0, s))
    (hnn : o153732 D (S.w d) b < f670928 D (S.w d) b)
    (hmi : S.w d (m768693 D (S.δ d) b 0) =
      S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 - a 2 ^ 4) * n746359 (S.w d) a ^ 3)
    (hRest : S.w d ((((b 2 / b 3) ^ 4 - 1) + (S.δ d ((b 2 / b 3) ^ 8 - 1) / 2 -
        4 * (b 2 / b 3) ^ 7 * S.δ d (b 2 / b 3) - ((b 2 / b 3) ^ 4 - 1))) * D (b 1 / b 3) -
        (b 2 / b 3) ^ 7 * (4 * b 3 ^ 2 *
          (D (b 1 / b 3) * (S.δ d (b 2) -
            (b 2 / b 3 * S.δ d (b 3) + b 3 * S.δ d (b 2 / b 3))) -
            D (b 2 / b 3) * (S.δ d (b 1) -
              (b 1 / b 3 * S.δ d (b 3) + b 3 * S.δ d (b 1 / b 3))))) / b 3 ^ 3) <
      S.w d ((b 2 / b 3) ^ 7 * m768693 D (S.δ d) b 0 / b 3 ^ 3)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤
      S.w d (weightedSymbol D (S.δ d) b) := by
  have hNonzero := hs.ne
  have heq := hs.eq
  have hN : n746359 (S.w d) a ≠ 0 := by rw [← htop 0]; simpa using hNonzero 0
  have hM : 0 < n746359 (S.w d) a ^ 2 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have hExtProdLt := ext_prod_val_lt D (S.w d) a z hz (0, s)
  rw [← hb] at hExtProdLt
  have hOcticEq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8 := by
    rw [hb]
    cases s
    · simpa [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates] using heq
    · simp only [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, if_true]
      simp
      linear_combination (-1 : F) * heq
  have hbAux : ∀ i, S.w d (b i) = n746359 (S.w d) a := by
    intro i
    rw [hb]
    cases s <;> fin_cases i <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, htop]
  have hNonneg6 : ∀ i, b i ≠ 0 := by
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
  have hA := charZero_deriv_root_ne D (S.δ d) (S.w d) b (n746359 (S.w d) a) hOcticEq (hNonneg6 1) (hNonneg6 3)
    hbe hbAux _ rfl hRest
  have hRoot01Lt := ext_root_pow_lt S a e _ d 0 1 hNonzero htop
    (ext_pow_val_le S a e he 0 1 (by decide) (imported_bound_spec 0) (imported_bound_spec 1) d)
    (ext_sum_val_lt S a heq hNBound h1.1 0 1 (Or.inl ⟨rfl, rfl⟩) d)
  have hRoot13Lt := ext_root_pow_lt S a e _ d 1 3 hNonzero htop
    (ext_pow_val_le S a e he 1 3 (by decide) (imported_bound_spec 1) (imported_bound_spec 3) d)
    (ext_sum_val_le_max S a heq hNBound h1.2.1 1 3 (Or.inr ⟨rfl, rfl⟩) d)
  have hLamBound : S.w d (lam D b) = S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 := by
    have e1 : S.w d (lam D b) * (S.w d (b 1) * S.w d (b 3)) = S.w d (derivativeBracket D a 1 3) := by
      rw [← map_mul, ← map_mul]
      unfold lam
      rw [div_mul_cancel₀ _ (mul_ne_zero (hNonneg6 1) (hNonneg6 3)), hb]
      cases s
      · simp only [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates]
        simp only [Bool.false_eq_true, if_false, Matrix.cons_val_zero]
        rw [ext_deriv_root_val, Valuation.map_neg]
      · simp only [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, if_true]
        simp [derivativeBracket]
    rw [hbAux, hbAux, ← sq, hRoot13Lt] at e1
    exact mul_right_cancel₀ (pow_ne_zero _ hN) e1
  have hSymbolBound : S.w d (weightedSymbol D (S.δ d) b) =
      S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 *
        (S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 - a 2 ^ 4)) := by
    rw [hLamBound, hmi] at hA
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
    have hep : f670928 D (S.w d) a * n746359 (S.w d) a ^ 2 ≤
        S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 * n746359 (S.w d) a ^ 2 := by
      unfold f670928
      rw [div_mul_cancel₀ _ (pow_ne_zero _ hN)]
      refine Finset.sup_le fun q _ => ?_
      have := ext_deriv_root_lt S a hs hNBound h1 e he d imported_bound_spec htop q
      rwa [hmax] at this
    have hProductEstimate5 : S.w d (derivativeBracket D a 0 1) ≤ o153732 D (S.w d) b * n746359 (S.w d) a ^ 2 := by
      unfold o153732
      rw [hExtProdLt.1, div_mul_cancel₀ _ (pow_ne_zero _ hN), hb]
      cases s <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, derivativeBracket]
    rw [hRoot01Lt] at hProductEstimate5
    rw [hExtProdLt.2] at hnn
    have := lt_of_le_of_lt (le_of_mul_le_mul_right (le_trans hep hProductEstimate5) hM) hnn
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

theorem height_lift_bound (hHeightEstimates : DyadicOcticApproximationBounds) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (d : S.Dir)
    (b : Fin 4 → F) (T : F) (N : Γ) (hbAux : ∀ i, S.w d (b i) = N) (hNonneg6 : ∀ i, b i ≠ 0)
    (hMainBound : S.w d ((b 2 / b 3) ^ 7 * m768693 D (S.δ d) b 0 / b 3 ^ 3) = S.w d T)
    (hDEstimate : S.w d (2 * D (b 1 / b 3)) < S.w d T) (hHeightSum : S.w d (2 * D (b 2 / b 3)) < S.w d T)
    (hQ : S.w d (((b 2 / b 3) ^ 4 - 1) * D (b 1 / b 3)) < S.w d T)
    (hBSq : S.w d ((b 2 / b 3) ^ 4 - 1) < 1) :
    S.w d ((((b 2 / b 3) ^ 4 - 1) + (S.δ d ((b 2 / b 3) ^ 8 - 1) / 2 -
        4 * (b 2 / b 3) ^ 7 * S.δ d (b 2 / b 3) - ((b 2 / b 3) ^ 4 - 1))) * D (b 1 / b 3) -
        (b 2 / b 3) ^ 7 * (4 * b 3 ^ 2 *
          (D (b 1 / b 3) * (S.δ d (b 2) -
            (b 2 / b 3 * S.δ d (b 3) + b 3 * S.δ d (b 2 / b 3))) -
            D (b 2 / b 3) * (S.δ d (b 1) -
              (b 1 / b 3 * S.δ d (b 3) + b 3 * S.δ d (b 1 / b 3))))) / b 3 ^ 3) <
      S.w d ((b 2 / b 3) ^ 7 * m768693 D (S.δ d) b 0 / b 3 ^ 3) := by
  rw [hMainBound]
  set w := S.w d with hw
  set δ := S.δ d with hδ
  have hNBound : N ≠ 0 := by rw [← hbAux 0]; simpa using hNonneg6 0
  have hpBound : 0 < N := zero_lt_iff.mpr hNBound
  have hB : w (b 2 / b 3) = 1 := by rw [map_div₀, hbAux, hbAux, div_self hNBound]
  have hh : w (b 1 / b 3) = 1 := by rw [map_div₀, hbAux, hbAux, div_self hNBound]
  have h2 : w 2 < 1 := ext_pow_val_eq S d
  have hTwoLe2 : w 2 ≤ 1 := h2.le
  have h4 : w 4 ≤ w 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mul_le_of_le_one_left' hTwoLe2
  have hB1 : w (b 2 / b 3 - 1) < 1 := by
    have e : (b 2 / b 3 - 1) ^ 4 = ((b 2 / b 3) ^ 4 - 1) +
        2 * (-2 * (b 2 / b 3) ^ 3 + 3 * (b 2 / b 3) ^ 2 - 2 * (b 2 / b 3) + 1) := by ring
    have hc : w (-2 * (b 2 / b 3) ^ 3 + 3 * (b 2 / b 3) ^ 2 - 2 * (b 2 / b 3) + 1) ≤ 1 := by
      have hi : ∀ n : ℕ, w (2 * (b 2 / b 3) ^ n) ≤ 1 := fun n => by
        rw [map_mul, map_pow, hB, one_pow, mul_one]
        exact hTwoLe2
      have hj : ∀ n : ℕ, w ((b 2 / b 3) ^ n) ≤ 1 := fun n => by
        rw [map_pow, hB, one_pow]
      have e' : -2 * (b 2 / b 3) ^ 3 + 3 * (b 2 / b 3) ^ 2 - 2 * (b 2 / b 3) + 1 =
          -(2 * (b 2 / b 3) ^ 3) + (2 * (b 2 / b 3) ^ 2 + (b 2 / b 3) ^ 2) -
            2 * (b 2 / b 3) ^ 1 + (b 2 / b 3) ^ 0 := by ring
      rw [e']
      exact Valuation.map_add_le w (Valuation.map_sub_le w (Valuation.map_add_le w
        (by rw [Valuation.map_neg]; exact hi 3) (Valuation.map_add_le w (hi 2) (hj 2))) (hi 1))
        (hj 0)
    have hFour2 : w ((b 2 / b 3 - 1) ^ 4) < 1 := by
      rw [e]
      refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hBSq ?_)
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' hc) h2
    rw [map_pow] at hFour2
    exact (pow_lt_one_iff_of_nonneg zero_le (by norm_num)).mp hFour2
  have hIntegralEstimate3 := (hHeightEstimates K F w δ h2 (S.ap d)).2 (b 2 / b 3) hB1
  have hEBound := val_delta_add_le w δ (S.ap d) (b 1) (b 3) (hNonneg6 3)
  have hTwoLeE := val_delta_add_le w δ (S.ap d) (b 2) (b 3) (hNonneg6 3)
  rw [hh, hbAux 3, one_mul] at hEBound
  rw [hB, hbAux 3, one_mul] at hTwoLeE
  have hDerivRatioOne : w 2 * w (D (b 1 / b 3)) < w T := by rw [← map_mul]; exact hDEstimate
  have hDerivRatioTwo : w 2 * w (D (b 2 / b 3)) < w T := by rw [← map_mul]; exact hHeightSum
  have hε : w ((δ ((b 2 / b 3) ^ 8 - 1) / 2 - 4 * (b 2 / b 3) ^ 7 * δ (b 2 / b 3) -
      ((b 2 / b 3) ^ 4 - 1)) * D (b 1 / b 3)) < w T := by
    rw [map_mul]
    refine lt_of_le_of_lt (mul_le_mul' hIntegralEstimate3 le_rfl) ?_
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
        exact lt_of_le_of_lt (mul_le_mul' h4 le_rfl) hDerivRatioOne
    · rw [max_eq_left hm, map_mul]
      have hp : w ((b 2 / b 3) ^ 2 - 1) ≤ 1 := by
        refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_)
        · rw [map_pow, hB, one_pow]
        · rw [map_one]
      refine lt_of_le_of_lt ?_ hDerivRatioOne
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
    rw [e, map_div₀, map_mul, map_mul, map_pow, hB, one_pow, one_mul, hbAux 3]
    rw [div_lt_iff₀ hpBound]
    refine lt_of_le_of_lt (mul_le_mul' le_rfl (Valuation.map_sub _ _ _)) ?_
    have k1_2 : w (D (b 1 / b 3) * (δ (b 2) - (b 2 / b 3 * δ (b 3) + b 3 * δ (b 2 / b 3)))) ≤
        w 2 * w (D (b 1 / b 3)) * N := by
      rw [map_mul, mul_comm (w 2), mul_assoc]
      exact mul_le_mul' le_rfl hTwoLeE
    have k2 : w (D (b 2 / b 3) * (δ (b 1) - (b 1 / b 3 * δ (b 3) + b 3 * δ (b 1 / b 3)))) ≤
        w 2 * w (D (b 2 / b 3)) * N := by
      rw [map_mul, mul_comm (w 2), mul_assoc]
      exact mul_le_mul' le_rfl hEBound
    have hFourLeOne : w 4 ≤ 1 := le_trans h4 hTwoLe2
    rcases le_total (w (D (b 1 / b 3) * (δ (b 2) - (b 2 / b 3 * δ (b 3) + b 3 * δ (b 2 / b 3)))))
      (w (D (b 2 / b 3) * (δ (b 1) - (b 1 / b 3 * δ (b 3) + b 3 * δ (b 1 / b 3))))) with hm | hm
    · rw [max_eq_right hm]
      calc w 4 * w (D (b 2 / b 3) * (δ (b 1) - (b 1 / b 3 * δ (b 3) + b 3 * δ (b 1 / b 3))))
          ≤ w (D (b 2 / b 3) * (δ (b 1) - (b 1 / b 3 * δ (b 3) + b 3 * δ (b 1 / b 3)))) :=
            mul_le_of_le_one_left' hFourLeOne
        _ ≤ w 2 * w (D (b 2 / b 3)) * N := k2
        _ < w T * N := mul_lt_mul_of_pos_right hDerivRatioTwo hpBound
    · rw [max_eq_left hm]
      calc w 4 * w (D (b 1 / b 3) * (δ (b 2) - (b 2 / b 3 * δ (b 3) + b 3 * δ (b 2 / b 3))))
          ≤ w (D (b 1 / b 3) * (δ (b 2) - (b 2 / b 3 * δ (b 3) + b 3 * δ (b 2 / b 3)))) :=
            mul_le_of_le_one_left' hFourLeOne
        _ ≤ w 2 * w (D (b 1 / b 3)) * N := k1_2
        _ < w T * N := mul_lt_mul_of_pos_right hDerivRatioOne hpBound
  have hLocalEstimate17 : w ((((b 2 / b 3) ^ 4 - 1) + (δ ((b 2 / b 3) ^ 8 - 1) / 2 -
      4 * (b 2 / b 3) ^ 7 * δ (b 2 / b 3) - ((b 2 / b 3) ^ 4 - 1))) * D (b 1 / b 3)) < w T := by
    rw [add_mul]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hQ hε)
  exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hLocalEstimate17 hL)

theorem ext_height_val_le {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hNBound : n746359 S.projectedUnitValuation a ≠ 0)
    (hP : S.projectedUnitValuation (a 0 ^ 4 - a 1 ^ 4) = n746359 S.projectedUnitValuation a ^ 4) (imported_bound_spec : ∀ i, S.projectedUnitValuation (a i) = n746359 S.projectedUnitValuation a)
    (d : S.Dir) :
    S.w d (a 2 ^ 4 - a 3 ^ 4) ≤ S.w d (a 0 ^ 4 - a 1 ^ 4) := by
  have hTwoPow3 : S.projectedUnitValuation 2 < 1 := by
    have := S.small
    exact_mod_cast this
  have hAtomCount2 : ∀ i, S.w d (2 * a i ^ 4) < S.w d (a 0 ^ 4 - a 1 ^ 4) := fun i => by
    refine charP_pow_val_lt S ?_ d
    rw [map_mul, map_pow, imported_bound_spec, hP]
    exact mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ hNBound)) hTwoPow3
  have hs1 : S.w d (a 0 ^ 4 + a 1 ^ 4) = S.w d (a 0 ^ 4 - a 1 ^ 4) := by
    rw [show a 0 ^ 4 + a 1 ^ 4 = (a 0 ^ 4 - a 1 ^ 4) + 2 * a 1 ^ 4 by ring,
      Valuation.map_add_eq_of_lt_left _ (hAtomCount2 1)]
  by_contra hlt
  rw [not_le] at hlt
  have hAuxBound2 : S.w d (a 2 ^ 4 + a 3 ^ 4) = S.w d (a 2 ^ 4 - a 3 ^ 4) := by
    rw [show a 2 ^ 4 + a 3 ^ 4 = (a 2 ^ 4 - a 3 ^ 4) + 2 * a 3 ^ 4 by ring,
      Valuation.map_add_eq_of_lt_left _ (lt_trans (hAtomCount2 3) hlt)]
  have prod : S.w d (a 2 ^ 4 - a 3 ^ 4) * S.w d (a 2 ^ 4 + a 3 ^ 4) =
      S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 + a 1 ^ 4) := by
    rw [← map_mul, ← map_mul]
    congr 1
    linear_combination (-1 : F) * heq
  rw [hs1, hAuxBound2, ← sq, ← sq] at prod
  exact absurd prod (ne_of_gt (pow_lt_pow_left₀ hlt zero_le (by norm_num)))

theorem height_eval_bound (hHeightEstimates : DyadicOcticApproximationBounds) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1)
    (hs : NondegenerateSolution D a) (hNBound : n746359 S.projectedUnitValuation a ≠ 0) (hT0 : f670928 D S.projectedUnitValuation a ≠ 0)
    (h1 : S.projectedUnitValuation (a 0 ^ 4 - a 1 ^ 4) = n746359 S.projectedUnitValuation a ^ 4 ∧ S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) = n746359 S.projectedUnitValuation a ^ 4 ∧
      S.projectedUnitValuation (a 1 ^ 4 - a 2 ^ 4) = n746359 S.projectedUnitValuation a ^ 4)
    (e : F) (he : S.projectedUnitValuation e * n746359 S.projectedUnitValuation a ^ 8 = f670928 D S.projectedUnitValuation a ∧ ∀ i j, i ≠ j → S.projectedUnitValuation (a i) = n746359 S.projectedUnitValuation a →
      S.projectedUnitValuation (a j) = n746359 S.projectedUnitValuation a → S.projectedUnitValuation (a i ^ 8 + a j ^ 8) = n746359 S.projectedUnitValuation a ^ 8 ∧
        S.projectedUnitValuation (derivativeBracket D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.projectedUnitValuation a)
    (d : S.Dir) (s : Bool) (imported_bound_spec : ∀ i, S.projectedUnitValuation (a i) = n746359 S.projectedUnitValuation a)
    (htop : ∀ i, S.w d (a i) = n746359 (S.w d) a)
    (hon : S.w d (a 0 ^ 4 - a 1 ^ 4) < n746359 (S.w d) a ^ 4 ∧
      S.w d (a 0 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4) (b : Fin 4 → F)
    (hb : b = selectedColumn a (algebraMap K F z) (0, s))
    (hnn : o153732 D (S.w d) b < f670928 D (S.w d) b)
    (hmi : S.w d (m768693 D (S.δ d) b 0) =
      S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 - a 2 ^ 4) * n746359 (S.w d) a ^ 3)
    (hQb : S.w d (b 2 ^ 4 - b 3 ^ 4) ≤ S.w d (a 0 ^ 4 - a 1 ^ 4)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤
      S.w d (weightedSymbol D (S.δ d) b) := by
  have hNonzero := hs.ne
  have heq := hs.eq
  have hN : n746359 (S.w d) a ≠ 0 := by rw [← htop 0]; simpa using hNonzero 0
  have hNFourth : 0 < n746359 (S.w d) a ^ 4 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have hbAux : ∀ i, S.w d (b i) = n746359 (S.w d) a := by
    intro i
    rw [hb]
    cases s <;> fin_cases i <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, htop]
  have hNormNe5 : ∀ i, S.projectedUnitValuation (b i) = n746359 S.projectedUnitValuation a := by
    intro i
    rw [hb]
    cases s <;> fin_cases i <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, imported_bound_spec]
  have hNonneg6 : ∀ i, b i ≠ 0 := by
    intro i
    rw [hb]
    cases s <;> fin_cases i <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, hNonzero]
  have hTwoPow3 : S.projectedUnitValuation 2 < 1 := by
    have := S.small
    exact_mod_cast this
  have hProdEstimate := ext_prod_val_lt D S.projectedUnitValuation a z hz (0, s)
  rw [← hb] at hProdEstimate
  have he0 : e ≠ 0 := by
    rintro rfl
    apply hT0
    rw [← he.1, map_zero, zero_mul]
  have hP0 : a 0 ^ 4 - a 1 ^ 4 ≠ 0 := fun h => pow_ne_zero 4 hNBound (by rw [← h1.1, h, map_zero])
  have hRBound : a 0 ^ 4 - a 2 ^ 4 ≠ 0 := fun h => pow_ne_zero 4 hNBound (by rw [← h1.2.1, h, map_zero])
  have hT : S.projectedUnitValuation (e * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4)) = f670928 D S.projectedUnitValuation a := by
    rw [map_mul, map_mul, h1.1, h1.2.1, ← he.1, mul_assoc, ← pow_add]
  have hDerivAux2 : ∀ i, D (b i / b 3) = derivativeBracket D b 3 i / b 3 ^ 2 := fun i => by
    rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    unfold derivativeBracket
    field_simp
  have hDAux2 : ∀ i, S.w d (2 * D (b i / b 3)) <
      S.w d (e * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4)) := fun i => by
    refine charP_pow_val_lt S ?_ d
    rw [hT, map_mul, hDerivAux2, map_div₀, map_pow, hNormNe5]
    have hle : S.projectedUnitValuation (derivativeBracket D b 3 i) / n746359 S.projectedUnitValuation a ^ 2 ≤ f670928 D S.projectedUnitValuation a := by
      rw [div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hNBound)), ← hProdEstimate.2, ← hProdEstimate.1]
      unfold f670928
      rw [div_mul_cancel₀ _ (pow_ne_zero _ (by rw [hProdEstimate.1]; exact hNBound))]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.projectedUnitValuation (derivativeBracket D b q.1 q.2))
        (Finset.mem_univ (3, i))
    calc S.projectedUnitValuation 2 * (S.projectedUnitValuation (derivativeBracket D b 3 i) / n746359 S.projectedUnitValuation a ^ 2) ≤ S.projectedUnitValuation 2 * f670928 D S.projectedUnitValuation a :=
          mul_le_mul' le_rfl hle
      _ < f670928 D S.projectedUnitValuation a := mul_lt_of_lt_one_left (zero_lt_iff.mpr hT0) hTwoPow3
  have hDEstimate : S.w d (D (b 1 / b 3)) = S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 := by
    have hRoot13Lt := ext_root_pow_lt S a e _ d 1 3 hNonzero htop
      (ext_pow_val_le S a e he 1 3 (by decide) (imported_bound_spec 1) (imported_bound_spec 3) d)
      (ext_sum_val_le_max S a hs.eq hNBound h1.2.1 1 3 (Or.inr ⟨rfl, rfl⟩) d)
    have e1 : S.w d (derivativeBracket D b 3 1) = S.w d (derivativeBracket D a 1 3) := by
      rw [hb]
      cases s
      · simp only [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates]
        simp only [Bool.false_eq_true, if_false, Matrix.cons_val_zero]
        rw [ext_deriv_root_val, Valuation.map_neg]
      · simp only [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, if_true]
        simp [derivativeBracket]
    rw [hDerivAux2, map_div₀, map_pow, hbAux, e1, hRoot13Lt, mul_div_assoc, div_self (pow_ne_zero _ hN),
      mul_one]
  have hRatioFourthDiff : S.w d ((b 2 / b 3) ^ 4 - 1) * n746359 (S.w d) a ^ 4 = S.w d (b 2 ^ 4 - b 3 ^ 4) := by
    rw [← hbAux 3, ← map_pow, ← map_mul]
    congr 1
    have h3 := hNonneg6 3
    field_simp
  have hpos : 0 < S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 - a 2 ^ 4) := by
    simp only [← map_mul]
    exact zero_lt_iff.mpr (by simpa using mul_ne_zero (mul_ne_zero he0 hP0) hRBound)
  have hQ : S.w d (((b 2 / b 3) ^ 4 - 1) * D (b 1 / b 3)) <
      S.w d (e * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4)) := by
    rw [map_mul, hDEstimate, ← mul_lt_mul_iff_of_pos_right hNFourth]
    calc S.w d ((b 2 / b 3) ^ 4 - 1) * (S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2) *
          n746359 (S.w d) a ^ 4
        = S.w d (b 2 ^ 4 - b 3 ^ 4) * (S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2) := by
          rw [← hRatioFourthDiff]; simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ S.w d (a 0 ^ 4 - a 1 ^ 4) * (S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2) :=
          mul_le_mul' hQb le_rfl
      _ = (S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 - a 2 ^ 4)) *
            S.w d (a 0 ^ 4 - a 2 ^ 4) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ < (S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 - a 2 ^ 4)) *
            n746359 (S.w d) a ^ 4 := mul_lt_mul_of_pos_left hon.2 hpos
      _ = S.w d (e * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4)) * n746359 (S.w d) a ^ 4 := by
          simp only [map_mul]
  have hBSq : S.w d ((b 2 / b 3) ^ 4 - 1) < 1 := by
    rw [← mul_lt_mul_iff_of_pos_right hNFourth, hRatioFourthDiff, one_mul]
    exact lt_of_le_of_lt hQb hon.1
  have hMainBound : S.w d ((b 2 / b 3) ^ 7 * m768693 D (S.δ d) b 0 / b 3 ^ 3) =
      S.w d (e * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4)) := by
    have hB : S.w d (b 2 / b 3) = 1 := by rw [map_div₀, hbAux, hbAux, div_self hN]
    rw [map_div₀, map_mul, map_pow, hB, one_pow, one_mul, hmi, map_pow, hbAux 3, mul_div_assoc,
      div_self (pow_ne_zero _ hN), mul_one]
    simp only [map_mul]
  exact charZero_deriv_root_val D S a z hz hs hNBound h1 e he d s imported_bound_spec htop b hb hnn hmi
    (height_lift_bound hHeightEstimates D S d b _ _ hbAux hNonneg6 hMainBound (hDAux2 1) (hDAux2 2) hQ hBSq)

theorem ext_height_val_lt {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ δ' : F → F) (φ : F) (c : Fin 4 → F) :
    m768693 D δ' c 0 - m768693 D δ c 0 = 4 * ((δ' (c 1) - δ (c 1) - φ * D (c 1)) * derivativeBracket D c 2 3 -
      (δ' (c 2) - δ (c 2) - φ * D (c 2)) * derivativeBracket D c 1 3 +
      (δ' (c 3) - δ (c 3) - φ * D (c 3)) * derivativeBracket D c 1 2) := by
  have e3 : (Fin.succ (2 : Fin 3) : Fin 4) = 3 := rfl
  unfold m768693 deletedRowDerivativeMinor derivativeBracket
  rw [Matrix.det_fin_three, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Function.comp_apply]
  simp only [Fin.succAbove_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, e3,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  ring

theorem ext_height_val_eq {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (c : Fin 4 → F) (e g : F) (hPos13 hSwapSel : Γ)
    (hNBound : hPos13 ≠ 0) (hPos10 : hSwapSel ≠ 0) (hLeading : ∀ i, S.projectedUnitValuation (c i) = hPos13) (hc0 : ∀ i, c i ≠ 0)
    (hP : S.projectedUnitValuation (c 0 ^ 4 - c 1 ^ 4) = hPos13 ^ 4) (hR : S.projectedUnitValuation (c 0 ^ 4 - c 2 ^ 4) = hPos13 ^ 4)
    (hLabelBound : ∀ i j, S.projectedUnitValuation (derivativeBracket D c i j) ≤ hSwapSel * hPos13 ^ 2)
    (he0 : S.projectedUnitValuation e * hPos13 ^ 8 = hSwapSel)
    (hStrictBound8 : S.projectedUnitValuation (derivativeBracket D c 1 3 / (c 1 * c 3) - e * (c 1 ^ 8 + c 3 ^ 8)) < hSwapSel)
    (hTowerMono : S.projectedUnitValuation (m768693 D S.δ0 c 0 * (c 0 ^ 4 - c 2 ^ 4) - (c 0 ^ 4 - c 1 ^ 4) * (c 2 * derivativeBracket D c 1 3)) <
      hSwapSel * hPos13 ^ 7)
    (hg : c 1 ^ 8 + c 3 ^ 8 - (c 0 ^ 4 - c 2 ^ 4) ^ 2 = 2 * g) (hgEq2 : S.projectedUnitValuation g ≤ hPos13 ^ 8)
    (d : S.Dir) :
    S.w d (m768693 D (S.δ d) c 0 * (c 0 ^ 4 - c 2 ^ 4)) =
      S.w d (e * (c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) ^ 2 * (c 1 * c 2 * c 3)) := by
  have hTwoPow3 : S.projectedUnitValuation 2 < 1 := by
    have := S.small
    exact_mod_cast this
  have hpos : 0 < hSwapSel * hPos13 ^ 7 := zero_lt_iff.mpr (mul_ne_zero hPos10 (pow_ne_zero _ hNBound))
  have hNPos12 : 0 < hPos13 := zero_lt_iff.mpr hNBound
  obtain ⟨φ, hφ⟩ := S.compat d
  have hη : ∀ i, S.projectedUnitValuation (S.δ d (c i) - S.δ0 (c i) - φ * D (c i)) ≤ S.projectedUnitValuation 2 * hPos13 := fun i => by
    rw [← hLeading i]; exact hφ (c i)
  have htLower : S.projectedUnitValuation ((m768693 D (S.δ d) c 0 - m768693 D S.δ0 c 0) * (c 0 ^ 4 - c 2 ^ 4)) < hSwapSel * hPos13 ^ 7 := by
    rw [ext_height_val_lt, map_mul, map_mul, hR]
    have hPointwise : ∀ i j k, S.projectedUnitValuation ((S.δ d (c i) - S.δ0 (c i) - φ * D (c i)) * derivativeBracket D c j k) ≤
        S.projectedUnitValuation 2 * hPos13 * (hSwapSel * hPos13 ^ 2) := fun i j k => by
      rw [map_mul]; exact mul_le_mul' (hη i) (hLabelBound j k)
    have hsum := Valuation.map_add_le S.projectedUnitValuation (Valuation.map_sub_le S.projectedUnitValuation (hPointwise 1 2 3) (hPointwise 2 1 3))
      (hPointwise 3 1 2)
    have h4 : S.projectedUnitValuation 4 ≤ 1 := by
      rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
      exact mul_le_one' hTwoPow3.le hTwoPow3.le
    calc S.projectedUnitValuation 4 * S.projectedUnitValuation ((S.δ d (c 1) - S.δ0 (c 1) - φ * D (c 1)) * derivativeBracket D c 2 3 -
          (S.δ d (c 2) - S.δ0 (c 2) - φ * D (c 2)) * derivativeBracket D c 1 3 +
          (S.δ d (c 3) - S.δ0 (c 3) - φ * D (c 3)) * derivativeBracket D c 1 2) * hPos13 ^ 4
        ≤ 1 * (S.projectedUnitValuation 2 * hPos13 * (hSwapSel * hPos13 ^ 2)) * hPos13 ^ 4 := mul_le_mul' (mul_le_mul' h4 hsum) le_rfl
      _ = S.projectedUnitValuation 2 * (hSwapSel * hPos13 ^ 7) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ < hSwapSel * hPos13 ^ 7 := mul_lt_of_lt_one_left hpos hTwoPow3
  have hCube2 : S.projectedUnitValuation ((c 0 ^ 4 - c 1 ^ 4) * c 2 * (c 1 * c 3) *
      (derivativeBracket D c 1 3 / (c 1 * c 3) - e * (c 1 ^ 8 + c 3 ^ 8))) < hSwapSel * hPos13 ^ 7 := by
    rw [map_mul, map_mul, map_mul, map_mul, hP, hLeading, hLeading, hLeading]
    calc hPos13 ^ 4 * hPos13 * (hPos13 * hPos13) * S.projectedUnitValuation (derivativeBracket D c 1 3 / (c 1 * c 3) - e * (c 1 ^ 8 + c 3 ^ 8))
        < hPos13 ^ 4 * hPos13 * (hPos13 * hPos13) * hSwapSel :=
          mul_lt_mul_of_pos_left hStrictBound8 (by
            exact zero_lt_iff.mpr (by simp [hNBound]))
      _ = hSwapSel * hPos13 ^ 7 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hFourLe4 : S.projectedUnitValuation ((c 0 ^ 4 - c 1 ^ 4) * (c 1 * c 2 * c 3) * e * (2 * g)) < hSwapSel * hPos13 ^ 7 := by
    rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, hP, hLeading, hLeading, hLeading]
    calc hPos13 ^ 4 * (hPos13 * hPos13 * hPos13) * S.projectedUnitValuation e * (S.projectedUnitValuation 2 * S.projectedUnitValuation g)
        ≤ hPos13 ^ 4 * (hPos13 * hPos13 * hPos13) * S.projectedUnitValuation e * (S.projectedUnitValuation 2 * hPos13 ^ 8) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl hgEq2)
      _ = S.projectedUnitValuation 2 * ((S.projectedUnitValuation e * hPos13 ^ 8) * hPos13 ^ 7) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ < hSwapSel * hPos13 ^ 7 := by rw [he0]; exact mul_lt_of_lt_one_left hpos hTwoPow3
  have hsplit : m768693 D (S.δ d) c 0 * (c 0 ^ 4 - c 2 ^ 4) -
      e * (c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) ^ 2 * (c 1 * c 2 * c 3) =
      (m768693 D (S.δ d) c 0 - m768693 D S.δ0 c 0) * (c 0 ^ 4 - c 2 ^ 4) +
      (m768693 D S.δ0 c 0 * (c 0 ^ 4 - c 2 ^ 4) - (c 0 ^ 4 - c 1 ^ 4) * (c 2 * derivativeBracket D c 1 3)) +
      (c 0 ^ 4 - c 1 ^ 4) * c 2 * (c 1 * c 3) *
        (derivativeBracket D c 1 3 / (c 1 * c 3) - e * (c 1 ^ 8 + c 3 ^ 8)) +
      (c 0 ^ 4 - c 1 ^ 4) * (c 1 * c 2 * c 3) * e * (2 * g) := by
    rw [← hg]
    have h1 := hc0 1
    have h3 := hc0 3
    field_simp
    ring
  have hT : S.projectedUnitValuation (e * (c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) ^ 2 * (c 1 * c 2 * c 3)) =
      hSwapSel * hPos13 ^ 7 := by
    rw [map_mul, map_mul, map_mul, map_pow, hP, hR, map_mul, map_mul, hLeading, hLeading, hLeading, ← he0]
    simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  refine charP_pow_val_le S ?_ d
  rw [hsplit, hT]
  exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (lt_of_le_of_lt (Valuation.map_add _ _ _)
    (max_lt (lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt htLower hTowerMono)) hCube2)) hFourLe4)

theorem ext_height_root_le {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hNBound : n746359 S.projectedUnitValuation a ≠ 0)
    (hP : S.projectedUnitValuation (a 0 ^ 4 - a 1 ^ 4) = n746359 S.projectedUnitValuation a ^ 4) (imported_bound_spec : ∀ i, S.projectedUnitValuation (a i) = n746359 S.projectedUnitValuation a)
    (d : S.Dir) :
    S.w d (a 2 ^ 4 - a 3 ^ 4) = S.w d (a 0 ^ 4 - a 1 ^ 4) := by
  refine le_antisymm (ext_height_val_le S a heq hNBound hP imported_bound_spec d) ?_
  have hTwoPow3 : S.projectedUnitValuation 2 < 1 := by
    have := S.small
    exact_mod_cast this
  have hAtomCount2 : ∀ i, S.w d (2 * a i ^ 4) < S.w d (a 0 ^ 4 - a 1 ^ 4) := fun i => by
    refine charP_pow_val_lt S ?_ d
    rw [map_mul, map_pow, imported_bound_spec, hP]
    exact mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ hNBound)) hTwoPow3
  have hs1 : S.w d (a 0 ^ 4 + a 1 ^ 4) = S.w d (a 0 ^ 4 - a 1 ^ 4) := by
    rw [show a 0 ^ 4 + a 1 ^ 4 = (a 0 ^ 4 - a 1 ^ 4) + 2 * a 1 ^ 4 by ring,
      Valuation.map_add_eq_of_lt_left _ (hAtomCount2 1)]
  by_contra hlt
  rw [not_le] at hlt
  have hAuxBound2 : S.w d (a 2 ^ 4 + a 3 ^ 4) < S.w d (a 0 ^ 4 - a 1 ^ 4) := by
    rw [show a 2 ^ 4 + a 3 ^ 4 = (a 2 ^ 4 - a 3 ^ 4) + 2 * a 3 ^ 4 by ring]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hlt (hAtomCount2 3))
  have prod : S.w d (a 2 ^ 4 - a 3 ^ 4) * S.w d (a 2 ^ 4 + a 3 ^ 4) =
      S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 + a 1 ^ 4) := by
    rw [← map_mul, ← map_mul]
    congr 1
    linear_combination (-1 : F) * heq
  rw [hs1] at prod
  exact absurd prod (ne_of_lt (Decidable.mul_lt_mul'' hlt hAuxBound2 zero_le zero_le))

theorem ext_height_root_lt {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hNBound : n746359 S.projectedUnitValuation a ≠ 0)
    (hP : S.projectedUnitValuation (a 0 ^ 4 - a 1 ^ 4) = n746359 S.projectedUnitValuation a ^ 4) (imported_bound_spec : ∀ i, S.projectedUnitValuation (a i) = n746359 S.projectedUnitValuation a) :
    S.projectedUnitValuation (a 2 ^ 4 - a 3 ^ 4) = n746359 S.projectedUnitValuation a ^ 4 := by
  have hTwoPow3 : S.projectedUnitValuation 2 < 1 := by
    have := S.small
    exact_mod_cast this
  have hle : ∀ x y : Fin 4, ∀ t : F, t = 1 ∨ t = -1 →
      S.projectedUnitValuation (a x ^ 4 + t * a y ^ 4) ≤ n746359 S.projectedUnitValuation a ^ 4 :=
    fun x y t ht => by
      refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
      · rw [map_pow, imported_bound_spec]
      · rcases ht with rfl | rfl <;> simp [imported_bound_spec]
  have hs1 : S.projectedUnitValuation (a 0 ^ 4 + a 1 ^ 4) = n746359 S.projectedUnitValuation a ^ 4 := by
    rw [show a 0 ^ 4 + a 1 ^ 4 = (a 0 ^ 4 - a 1 ^ 4) + 2 * a 1 ^ 4 by ring,
      Valuation.map_add_eq_of_lt_left _ (by
        rw [map_mul, map_pow, imported_bound_spec, hP]
        exact mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ hNBound)) hTwoPow3), hP]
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
  have : S.projectedUnitValuation (a 2 ^ 4 - a 3 ^ 4) * S.projectedUnitValuation (a 2 ^ 4 + a 3 ^ 4) < n746359 S.projectedUnitValuation a ^ 4 * n746359 S.projectedUnitValuation a ^ 4 :=
    lt_of_le_of_lt (mul_le_mul' le_rfl hS)
      (mul_lt_mul_of_pos_right hlt (zero_lt_iff.mpr (pow_ne_zero _ hNBound)))
  exact absurd prod (ne_of_lt this)

theorem step_height_root (hHeightEstimates : DyadicOcticApproximationBounds) (hCBound : Choice) (hCAux7 : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X)
    (ho : IsSelectionBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.projectedUnitValuation a ^ 4)
    (hO : ¬ ∀ i j, S.projectedUnitValuation (a i - a j) < n746359 S.projectedUnitValuation a)
    (hNondeg : ∀ i j, i ≠ j → max (S.projectedUnitValuation (a i)) (S.projectedUnitValuation (a j)) = n746359 S.projectedUnitValuation a)
    (hX : X = f670928 D S.projectedUnitValuation a ^ 2) (hjm : normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a ≤ f670928 D S.projectedUnitValuation a)
    (hUnit : ∀ k, chartBound5 D S.projectedUnitValuation S.δ0 (kleinFourPermute k a) ≤ S.projectedUnitValuation 2 * f670928 D S.projectedUnitValuation a ^ 2)
    (h1 : S.projectedUnitValuation (a 0 ^ 4 - a 1 ^ 4) = n746359 S.projectedUnitValuation a ^ 4 ∧ S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) = n746359 S.projectedUnitValuation a ^ 4 ∧
      S.projectedUnitValuation (a 1 ^ 4 - a 2 ^ 4) = n746359 S.projectedUnitValuation a ^ 4)
    (e : F) (he : S.projectedUnitValuation e * n746359 S.projectedUnitValuation a ^ 8 = f670928 D S.projectedUnitValuation a ∧ ∀ i j, i ≠ j → S.projectedUnitValuation (a i) = n746359 S.projectedUnitValuation a →
      S.projectedUnitValuation (a j) = n746359 S.projectedUnitValuation a → S.projectedUnitValuation (a i ^ 8 + a j ^ 8) = n746359 S.projectedUnitValuation a ^ 8 ∧
        S.projectedUnitValuation (derivativeBracket D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.projectedUnitValuation a)
    (d : S.Dir)
    (s : Bool)
    (hr : IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (0, s)))
    (hc : ¬ e721402 (S.w d) (selectedColumn a (algebraMap K F z) (0, s)) < 1)
    (hDataZ : primaryBoundSquared D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (0, s)) ≤ X ^ 2)
    (hZAux9 : secondaryBound D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (0, s)) ≤ S.w d 2 * X)
    (hon : S.w d (a 0 ^ 4 - a 1 ^ 4) < n746359 (S.w d) a ^ 4 ∧ S.w d (a 0 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4 ∧
      S.w d (a 1 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hNonzero := hs.ne
  have htop := val_a_pow_lt (S.w d) a hs.eq hon.1 hon.2.1
  have imported_bound_spec := ext_root_pow_le S a hNonzero d htop
  have hNBound : n746359 S.projectedUnitValuation a ≠ 0 := by rw [← imported_bound_spec 0]; simpa using hNonzero 0
  have hem : 1 ≤ e721402 (S.w d) (selectedColumn a (algebraMap K F z) (0, s)) := not_lt.mp hc
  have hR := hr
  unfold IsAdmissibleBlock at hR
  rw [if_neg hc] at hR
  have hnb : o097893 (S.w d) (selectedColumn a (algebraMap K F z) (0, s)) <
      e721402 (S.w d) (selectedColumn a (algebraMap K F z) (0, s)) ^ 8 :=
    lt_of_lt_of_le hR.2.1 (one_le_pow₀ hem)
  have hZ' := hDataZ
  unfold primaryBoundSquared at hZ'
  rw [if_pos hnb] at hZ'
  have hnx : o153732 D (S.w d) (selectedColumn a (algebraMap K F z) (0, s)) *
      f670928 D (S.w d) (selectedColumn a (algebraMap K F z) (0, s)) ≤ X :=
    le_of_pow_le_pow_left₀ two_ne_zero zero_le
      (le_trans (by rw [mul_pow]; exact le_trans (le_max_left _ _) (le_max_left _ _)) hZ')
  have hSymbolBound : S.w d (weightedSymbol D (S.δ d) (selectedColumn a (algebraMap K F z) (0, s))) ≤ X :=
    le_of_pow_le_pow_left₀ two_ne_zero zero_le (le_trans (le_max_right _ _) hZ')
  refine ⟨ext_root_pow_eq S a z hz X hs hNBound h1 e he d s imported_bound_spec htop hnx, ?_⟩
  have hT0 : f670928 D S.projectedUnitValuation a ≠ 0 := fun h => ht.1.1 (by rw [hX, h]; exact zero_pow two_ne_zero)
  refine le_trans (height_eval_bound hHeightEstimates D S a z hz hs hNBound hT0 h1 e he d s imported_bound_spec htop
    ⟨hon.1, hon.2.1⟩ _ rfl hR.2.2.1 ?_ ?_) hSymbolBound
  · have hTowerMono := Construction13.step_sq_bound hHeightEstimates hCBound hCAux7 D S a z X hz hs ht ho hA hB hO
      hNondeg hX hjm hUnit imported_bound_spec
    have hN : n746359 (S.w d) a ≠ 0 := by rw [← htop 0]; simpa using hNonzero 0
    have hProdEstimate := ext_prod_val_lt D S.projectedUnitValuation a z hz (0, s)
    have hLabelBound : ∀ i j, S.projectedUnitValuation (derivativeBracket D (selectedColumn a (algebraMap K F z) (0, s)) i j) ≤
        f670928 D S.projectedUnitValuation a * n746359 S.projectedUnitValuation a ^ 2 := fun i j => by
      rw [← hProdEstimate.2, ← hProdEstimate.1]
      unfold f670928
      rw [div_mul_cancel₀ _ (pow_ne_zero _ (by rw [hProdEstimate.1]; exact hNBound))]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 =>
        S.projectedUnitValuation (derivativeBracket D (selectedColumn a (algebraMap K F z) (0, s)) q.1 q.2)) (Finset.mem_univ (i, j))
    have hPos10 : f670928 D S.projectedUnitValuation a ≠ 0 := fun h => ht.1.1 (by rw [hX, h]; exact zero_pow two_ne_zero)
    have hgEq2 : S.projectedUnitValuation (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) ≤ n746359 S.projectedUnitValuation a ^ 8 := by
      refine le_trans (Valuation.map_add _ _ _) (max_le (le_trans (Valuation.map_sub _ _ _)
        (max_le ?_ ?_)) ?_)
      · rw [map_pow, imported_bound_spec]
      · rw [map_pow, imported_bound_spec]
      · rw [map_mul, map_pow, map_pow, imported_bound_spec, imported_bound_spec, ← pow_add]
    have hRAux : S.w d (a 0 ^ 4 - a 2 ^ 4) ≠ 0 := by
      intro h0
      have hAtZero : a 0 ^ 4 - a 2 ^ 4 = 0 := by simpa using h0
      apply pow_ne_zero 4 hNBound
      rw [← h1.2.1, hAtZero, map_zero]
    cases s
    · have hk : kleinFourPermute 0 a = selectedColumn a (algebraMap K F z) (0, false) := by
        funext i; fin_cases i <;> simp [kleinFourPermute, selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates]
      have hm := ext_height_val_eq S (selectedColumn a (algebraMap K F z) (0, false)) e
        (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) (n746359 S.projectedUnitValuation a) (f670928 D S.projectedUnitValuation a) hNBound hPos10
        (fun i => by fin_cases i <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, imported_bound_spec])
        (fun i => by fin_cases i <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, hNonzero])
        (by simpa [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates] using h1.1) (by simpa [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates] using h1.2.1) hLabelBound he.1
        (by simpa [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates] using (he.2 1 3 (by decide) (imported_bound_spec 1) (imported_bound_spec 3)).2)
        (by rw [← hk]; exact ((hTowerMono 0).2))
        (by simp only [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates]; simp; linear_combination hs.eq) hgEq2 d
      have e0 : selectedColumn a (algebraMap K F z) (0, false) 0 = a 0 := by simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates]
      have e1 : selectedColumn a (algebraMap K F z) (0, false) 1 = a 1 := by simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates]
      have e2 : selectedColumn a (algebraMap K F z) (0, false) 2 = a 2 := by simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates]
      have e3 : selectedColumn a (algebraMap K F z) (0, false) 3 = a 3 := by simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates]
      rw [e0, e1, e2, e3] at hm
      rw [map_mul, map_mul, map_mul, map_mul, map_pow, map_mul, map_mul, htop, htop, htop] at hm
      apply mul_right_cancel₀ hRAux
      rw [hm]
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · have hk : kleinFourPermute 2 a = selectedColumn a (algebraMap K F z) (0, true) := by
        funext i; fin_cases i <;> simp [kleinFourPermute, selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]
      have hm := ext_height_val_eq S (selectedColumn a (algebraMap K F z) (0, true)) e
        (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) (n746359 S.projectedUnitValuation a) (f670928 D S.projectedUnitValuation a) hNBound hPos10
        (fun i => by fin_cases i <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, imported_bound_spec])
        (fun i => by fin_cases i <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, hNonzero])
        (by simpa [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3] using
          ext_height_root_lt S a hs.eq hNBound h1.1 imported_bound_spec)
        (by
          have : S.projectedUnitValuation (a 2 ^ 4 - a 0 ^ 4) = n746359 S.projectedUnitValuation a ^ 4 := by
            rw [← Valuation.map_neg, neg_sub]; exact h1.2.1
          simpa [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3] using this) hLabelBound he.1
        (by simpa [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, derivativeBracket] using (he.2 3 1 (by decide) (imported_bound_spec 3) (imported_bound_spec 1)).2)
        (by rw [← hk]; exact ((hTowerMono 2).2))
        (by simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]; linear_combination hs.eq) hgEq2 d
      have hNatDegEq := ext_height_root_le S a hs.eq hNBound h1.1 imported_bound_spec d
      have hNumEq : S.w d (a 2 ^ 4 - a 0 ^ 4) = S.w d (a 0 ^ 4 - a 2 ^ 4) := by
        rw [← Valuation.map_neg, neg_sub]
      have e0 : selectedColumn a (algebraMap K F z) (0, true) 0 = a 2 := by simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]
      have e1 : selectedColumn a (algebraMap K F z) (0, true) 1 = a 3 := by simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]
      have e2 : selectedColumn a (algebraMap K F z) (0, true) 2 = a 0 := by simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]
      have e3 : selectedColumn a (algebraMap K F z) (0, true) 3 = a 1 := by simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]
      rw [e0, e1, e2, e3] at hm
      rw [map_mul, map_mul, map_mul, map_mul, map_pow, map_mul, map_mul, htop, htop, htop, hNatDegEq,
        hNumEq] at hm
      apply mul_right_cancel₀ hRAux
      rw [hm]
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  · cases s
    · exact ext_height_val_le S a hs.eq hNBound h1.1 imported_bound_spec d
    · simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]

theorem val_a_add_le {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hon : w (a 0 ^ 4 - a 1 ^ 4) < n746359 w a ^ 4 ∧ w (a 0 ^ 4 - a 2 ^ 4) < n746359 w a ^ 4 ∧
      w (a 1 ^ 4 - a 2 ^ 4) < n746359 w a ^ 4) :
    ∀ i, w (a i) = n746359 w a := by
  have hle : ∀ i, w (a i) ≤ n746359 w a := fun i =>
    Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ i)
  have h4 : ∀ i, w (a i) ^ 4 = n746359 w a ^ 4 → w (a i) = n746359 w a := fun i h =>
    le_antisymm (hle i) ((pow_le_pow_iff_left₀ zero_le zero_le (by norm_num : 4 ≠ 0)).mp h.ge)
  have hp : ∀ i j, w (a i ^ 4 - a j ^ 4) < n746359 w a ^ 4 → w (a i) = n746359 w a →
      w (a j) = n746359 w a := by
    intro i j hd hi
    apply h4
    have hDegAux3 : w (a i ^ 4) = n746359 w a ^ 4 := by rw [map_pow, hi]
    have e : a j ^ 4 = a i ^ 4 - (a i ^ 4 - a j ^ 4) := by ring
    rw [← map_pow, e, Valuation.map_sub_eq_of_lt_left _ (by rw [hDegAux3]; exact hd), hDegAux3]
  have hSwap : ∀ i j, w (a i ^ 4 - a j ^ 4) < n746359 w a ^ 4 → w (a j ^ 4 - a i ^ 4) < n746359 w a ^ 4 :=
    fun i j h => by rwa [Valuation.map_sub_swap]
  have hEighthDiffLt : ∀ i, w (a i) < n746359 w a → w (a i ^ 8) < n746359 w a ^ 8 := fun i h => by
    rw [map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
  obtain ⟨hPair2, hNondeg9, h12⟩ := hon
  have h0 : w (a 0) = n746359 w a := by
    by_contra h0
    have relativeMass := lt_of_le_of_ne (hle 0) h0
    have l1 := lt_of_le_of_ne (hle 1) fun h => h0 (hp 1 0 (hSwap 0 1 hPair2) h)
    have routing_lower_bound := lt_of_le_of_ne (hle 2) fun h => h0 (hp 2 0 (hSwap 0 2 hNondeg9) h)
    have routing_index_count_le_two_pow_T : w (a 3) < n746359 w a := by
      refine lt_of_le_of_ne (hle 3) fun h3 => ?_
      have e : a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8 - a 0 ^ 8 := by linear_combination heq
      have hlt : w (a 1 ^ 8 + a 2 ^ 8 - a 0 ^ 8) < n746359 w a ^ 8 :=
        lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (lt_of_le_of_lt (Valuation.map_add _ _ _)
          (max_lt (hEighthDiffLt 1 l1) (hEighthDiffLt 2 routing_lower_bound))) (hEighthDiffLt 0 relativeMass))
      rw [← e, map_pow, h3] at hlt
      exact lt_irrefl _ hlt
    obtain ⟨t, -, ht⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun k => w (a k))
    have ht' : n746359 w a = w (a t) := ht
    have imported_bound_spec : ∀ t, w (a t) < n746359 w a := by intro t; fin_cases t <;> assumption
    have hlt := imported_bound_spec t
    rw [← ht'] at hlt
    exact lt_irrefl _ hlt
  have h1 := hp 0 1 hPair2 h0
  have h2 := hp 0 2 hNondeg9 h0
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · have hpos : 0 < n746359 w a ^ 4 := lt_of_le_of_lt zero_le hPair2
    have hP : w ((a 1 ^ 4 - a 0 ^ 4) * (a 1 ^ 4 + a 0 ^ 4)) < n746359 w a ^ 8 := by
      have hy : w (a 1 ^ 4 + a 0 ^ 4) ≤ n746359 w a ^ 4 :=
        le_trans (Valuation.map_add _ _ _)
          (max_le (by rw [map_pow]; exact pow_le_pow_left' (hle 1) 4)
          (by rw [map_pow]; exact pow_le_pow_left' (hle 0) 4))
      rw [map_mul, show 8 = 4 + 4 from rfl, pow_add]
      calc w (a 1 ^ 4 - a 0 ^ 4) * w (a 1 ^ 4 + a 0 ^ 4)
          ≤ w (a 1 ^ 4 - a 0 ^ 4) * n746359 w a ^ 4 := mul_le_mul' le_rfl hy
        _ < n746359 w a ^ 4 * n746359 w a ^ 4 := mul_lt_mul_of_pos_right (hSwap 0 1 hPair2) hpos
    have hPowLePow : w (a 2 ^ 8) = n746359 w a ^ 8 := by rw [map_pow, h2]
    have e : a 3 ^ 8 = a 2 ^ 8 + (a 1 ^ 4 - a 0 ^ 4) * (a 1 ^ 4 + a 0 ^ 4) := by
      linear_combination heq
    have hThreeEight : w (a 3) ^ 8 = n746359 w a ^ 8 := by
      rw [← map_pow, e, Valuation.map_add_eq_of_lt_left _ (by rw [hPowLePow]; exact hP), hPowLePow]
    exact le_antisymm (hle 3)
      ((pow_le_pow_iff_left₀ zero_le zero_le (by norm_num : 8 ≠ 0)).mp hThreeEight.ge)

theorem ext_add_val_le {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1)
    (s : Bool) :
    o153732 D w (selectedColumn a (algebraMap K F z) (1, s)) =
      max (w (derivativeBracket D a 0 2)) (w (derivativeBracket D a 1 3)) / n746359 w a ^ 2 := by
  have hA := (ext_prod_val_lt D w a z hz (1, s)).1
  unfold o153732
  rw [hA]
  cases s
  · rfl
  · exact congrArg (· / n746359 w a ^ 2) (max_comm _ _)

theorem ext_add_val_lt {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (d : S.Dir)
    (htop : ∀ i, S.w d (a i) = n746359 (S.w d) a) : ∀ i, S.projectedUnitValuation (a i) = n746359 S.projectedUnitValuation a := by
  obtain ⟨t, -, ht⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k => S.projectedUnitValuation (a k))
  intro i
  have hle : S.projectedUnitValuation (a i) ≤ n746359 S.projectedUnitValuation a := Finset.le_sup (f := fun k => S.projectedUnitValuation (a k)) (Finset.mem_univ i)
  refine le_antisymm hle (not_lt.mp fun hlt => ?_)
  have ht' : n746359 S.projectedUnitValuation a = S.projectedUnitValuation (a t) := ht
  rw [ht'] at hlt
  have h := charP_pow_val_lt S hlt d
  rw [htop i, htop t] at h
  exact lt_irrefl _ h

theorem ext_add_val_eq {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ) (d : S.Dir)
    (s : Bool) (hr : IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (1, s)))
    (hc : ¬ e721402 (S.w d) (selectedColumn a (algebraMap K F z) (1, s)) < 1)
    (hDataZ : primaryBoundSquared D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (1, s)) ≤ X ^ 2) :
    S.w d (weightedSymbol D (S.δ d) (selectedColumn a (algebraMap K F z) (1, s))) ≤ X := by
  unfold IsAdmissibleBlock at hr
  rw [if_neg hc] at hr
  have hnb : o097893 (S.w d) (selectedColumn a (algebraMap K F z) (1, s)) <
      e721402 (S.w d) (selectedColumn a (algebraMap K F z) (1, s)) ^ 8 :=
    lt_of_lt_of_le hr.2.1 (one_le_pow_of_one_le' (not_lt.mp hc) 8)
  have h2 : S.w d (weightedSymbol D (S.δ d) (selectedColumn a (algebraMap K F z) (1, s))) ^ 2 ≤ X ^ 2 := by
    refine le_trans ?_ hDataZ
    unfold primaryBoundSquared
    rw [if_pos hnb]
    exact le_max_right _ _
  exact (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h2

theorem ext_add_val_ne {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hN : n746359 S.projectedUnitValuation a ≠ 0)
    (hNondeg : ∀ i j, i ≠ j → max (S.projectedUnitValuation (a i)) (S.projectedUnitValuation (a j)) = n746359 S.projectedUnitValuation a)
    (h1 : S.projectedUnitValuation (a 0 ^ 4 - a 1 ^ 4) = n746359 S.projectedUnitValuation a ^ 4 ∧ S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) = n746359 S.projectedUnitValuation a ^ 4 ∧
      S.projectedUnitValuation (a 1 ^ 4 - a 2 ^ 4) = n746359 S.projectedUnitValuation a ^ 4)
    (e : F) (he : S.projectedUnitValuation e * n746359 S.projectedUnitValuation a ^ 8 = f670928 D S.projectedUnitValuation a ∧ ∀ i j, i ≠ j → S.projectedUnitValuation (a i) = n746359 S.projectedUnitValuation a →
      S.projectedUnitValuation (a j) = n746359 S.projectedUnitValuation a → S.projectedUnitValuation (a i ^ 8 + a j ^ 8) = n746359 S.projectedUnitValuation a ^ 8 ∧
        S.projectedUnitValuation (derivativeBracket D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.projectedUnitValuation a)
    (d : S.Dir) (s : Bool)
    (hDataZ : primaryBoundSquared D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (1, s)) ≤ X ^ 2)
    (hon : S.w d (a 0 ^ 4 - a 1 ^ 4) < n746359 (S.w d) a ^ 4 ∧
      S.w d (a 0 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4 ∧ S.w d (a 1 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4)
    (interpolation_rel_tendsto_zero : S.w d (a 0 ^ 4 - a 2 ^ 4) < S.w d (a 0 ^ 4 - a 1 ^ 4) →
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  obtain ⟨⟨i, j, hij, hi, hj⟩, ⟨k, l, hCeil, hk, hl⟩, ⟨m, n, hmn, hm, hn⟩⟩ :=
    val_a_mul_b_le S.projectedUnitValuation a hNondeg
  have hijNe : i ≠ j := by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hklNe : k ≠ l := by rcases hCeil with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hmnNe : m ≠ n := by rcases hmn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have htop := val_a_add_le (S.w d) a heq hon
  have hL : ∀ u v, S.w d (derivativeBracket D a u v / (a u * a v)) = S.w d (derivativeBracket D a u v) * (n746359 (S.w d) a ^ 2)⁻¹ :=
    fun u v => by rw [map_div₀, map_mul, htop u, htop v, sq, div_eq_mul_inv]
  have hMain3 : ∀ u v, S.w d (derivativeBracket D a u v / (a u * a v)) ≤ f670928 D (S.w d) a := fun u v => by
    rw [hL, f670928, div_eq_mul_inv]
    exact mul_le_mul' (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (derivativeBracket D a q.1 q.2))
      (Finset.mem_univ (u, v))) le_rfl
  set hNormHeight2 := o153732 D (S.w d) (selectedColumn a (algebraMap K F z) (1, s)) with hnc
  have hUpper13 : S.w d (derivativeBracket D a k l / (a k * a l)) ≤ hNormHeight2 := by
    rw [hL, hnc, ext_add_val_le D (S.w d) a z hz s, div_eq_mul_inv]
    refine mul_le_mul' ?_ le_rfl
    rcases hCeil with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hZ' : (hNormHeight2 * f670928 D (S.w d) a) ^ 2 ≤ X ^ 2 := by
    refine le_trans ?_ hDataZ
    rw [← (ext_prod_val_lt D (S.w d) a z hz (1, s)).2]
    unfold primaryBoundSquared
    exact le_max_of_le_left (le_max_left _ _)
  obtain ⟨s1, s2⟩ := val_e_lt_one (S.w d) e _ _ _ _ _ _ _ _ _
    (ext_pow_val_le S a e he i j hijNe hi hj d)
    (ext_pow_val_le S a e he k l hklNe hk hl d)
    (ext_pow_val_le S a e he m n hmnNe hm hn d)
    (ext_sum_val_lt S a heq hN h1.1 i j hij d)
    (ext_sum_val_le_max S a heq hN h1.2.1 k l hCeil d)
    (ext_sum_val_ne S a heq hN h1.2.2 m n hmn d)
  have sq_le : ∀ γ : Γ, γ ^ 2 ≤ X ^ 2 → γ ≤ X := fun γ h =>
    (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h
  refine ⟨?_, ?_⟩
  · by_cases hc : S.w d (a 0 ^ 4 - a 2 ^ 4) < S.w d (a 0 ^ 4 - a 1 ^ 4)
    · exact interpolation_rel_tendsto_zero hc
    · replace hc := not_lt.mp hc
      have hA : S.w d (derivativeBracket D a i j / (a i * a j)) ≤ S.w d (derivativeBracket D a k l / (a k * a l)) := by
        rw [← ext_pow_val_le S a e he i j hijNe hi hj d,
          ← ext_pow_val_le S a e he k l hklNe hk hl d, map_mul, map_mul,
          ext_sum_val_lt S a heq hN h1.1 i j hij d,
          ext_sum_val_le_max S a heq hN h1.2.1 k l hCeil d]
        exact mul_le_mul' le_rfl (pow_le_pow_left' hc 2)
      apply sq_le
      rw [s1]
      calc S.w d (derivativeBracket D a i j / (a i * a j)) ^ 2 * S.w d (derivativeBracket D a k l / (a k * a l)) *
            S.w d (derivativeBracket D a m n / (a m * a n))
          ≤ f670928 D (S.w d) a * hNormHeight2 * hNormHeight2 * f670928 D (S.w d) a := by
            rw [sq]
            exact mul_le_mul' (mul_le_mul' (mul_le_mul' (hMain3 i j) (hA.trans hUpper13)) hUpper13) (hMain3 m n)
        _ = (hNormHeight2 * f670928 D (S.w d) a) ^ 2 := by rw [sq]; ac_rfl
        _ ≤ X ^ 2 := hZ'
  · apply sq_le
    rw [s2]
    calc S.w d (derivativeBracket D a i j / (a i * a j)) * S.w d (derivativeBracket D a k l / (a k * a l)) ^ 2 *
          S.w d (derivativeBracket D a m n / (a m * a n))
        ≤ f670928 D (S.w d) a * (hNormHeight2 * hNormHeight2) * f670928 D (S.w d) a := by
          rw [sq]
          exact mul_le_mul' (mul_le_mul' (hMain3 i j) (mul_le_mul' hUpper13 hUpper13)) (hMain3 m n)
      _ = (hNormHeight2 * f670928 D (S.w d) a) ^ 2 := by rw [sq]; ac_rfl
      _ ≤ X ^ 2 := hZ'


theorem val_delta_add_lt {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hA : IsApproximateDerivation2 2 w δ) (h2 : w 2 ≤ 1) (h : F) :
    w (δ (h ^ 8) - 8 * h ^ 7 * δ h) ≤ w 2 * w h ^ 8 := by
  have m1 := hA.mul h h
  have rho_inv_mul_rho := hA.mul (h ^ 2) (h ^ 2)
  have hBound2_2 := hA.mul (h ^ 4) (h ^ 4)
  have a1 : h ^ 4 * h ^ 4 = h ^ 8 := by ring
  have a2 : h ^ 2 * h ^ 2 = h ^ 4 := by ring
  have a3 : h * h = h ^ 2 := by ring
  rw [a1] at hBound2_2
  rw [a2] at rho_inv_mul_rho
  rw [a3] at m1
  simp only [Nat.cast_ofNat] at m1 rho_inv_mul_rho hBound2_2
  have e : δ (h ^ 8) - 8 * h ^ 7 * δ h = (δ (h ^ 8) - h ^ 4 * δ (h ^ 4) - h ^ 4 * δ (h ^ 4)) +
      2 * h ^ 4 * (δ (h ^ 4) - h ^ 2 * δ (h ^ 2) - h ^ 2 * δ (h ^ 2)) +
      2 * 2 * h ^ 6 * (δ (h ^ 2) - h * δ h - h * δ h) := by ring
  have h4 : w (2 * 2 : F) ≤ 1 := by rw [map_mul]; exact mul_le_one' h2 h2
  rw [e]
  refine Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_
  · refine hBound2_2.trans (le_of_eq ?_)
    simp only [map_pow, ← pow_add]
  · rw [map_mul, map_mul, map_pow]
    calc w 2 * w h ^ 4 * w (δ (h ^ 4) - h ^ 2 * δ (h ^ 2) - h ^ 2 * δ (h ^ 2))
        ≤ 1 * w h ^ 4 * (w 2 * (w (h ^ 2) * w (h ^ 2))) := mul_le_mul' (mul_le_mul' h2 le_rfl) rho_inv_mul_rho
      _ = w 2 * w h ^ 8 := by
          simp only [map_pow, one_mul, ← pow_add]
          rw [mul_comm]; simp only [mul_assoc, ← pow_add]
  · rw [map_mul, map_mul, map_pow]
    calc w (2 * 2 : F) * w h ^ 6 * w (δ (h ^ 2) - h * δ h - h * δ h)
        ≤ 1 * w h ^ 6 * (w 2 * (w h * w h)) := mul_le_mul' (mul_le_mul' h4 le_rfl) m1
      _ = w 2 * w h ^ 8 := by
          rw [one_mul, ← sq, mul_comm, mul_assoc, ← pow_add]

theorem eval_mem_adjoin_combine {F : Type} [Field F]
    (hEvalMemAdjoin deltaRatio DerivationBasis denomPoly deltaE deltaHPow deltaProduct2 errSum deltaDenom h B E e1 e2 ρ : F) (hh : h ≠ 0) (hB : B ≠ 0) (hE : E ≠ 0)
    (h2 : (2 : F) ≠ 0) (r1 : deltaProduct2 = h ^ 8 * deltaE + E * deltaHPow + e1) (r2 : deltaHPow = 8 * h ^ 7 * deltaRatio + e2)
    (hImageEq2 : deltaE = 2 * (4 * B ^ 7 * hEvalMemAdjoin + (B ^ 4 - 1) + ρ)) (evalFour : errSum = 8 * B ^ 7 * DerivationBasis)
    (hRAux2 : deltaDenom = h ^ 8 * errSum + E * (8 * h ^ 7 * denomPoly)) :
    h ^ 4 * E * (denomPoly / h) * ((deltaProduct2 * denomPoly - deltaRatio * deltaDenom) / (h ^ 8 * E * h)) / 2 =
      h ^ 4 * (denomPoly / h) * (B ^ 8 * (4 * ((hEvalMemAdjoin * denomPoly - deltaRatio * DerivationBasis) / (B * h))) +
        ((B ^ 4 - 1) * (denomPoly / h) + ρ * (denomPoly / h) + (E * e2 + e1) * (denomPoly / h) / (2 * h ^ 8))) := by
  subst r1 r2 hImageEq2 evalFour hRAux2
  field_simp
  ring

theorem ext_adjoin_val_le {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : IsApproximateDerivation2 2 w δ) (h2 : w 2 < 1)
    (hTwoNe2 : (2 : F) ≠ 0)
    (hrel : ∀ B : F, w (B - 1) < 1 → w (δ (B ^ 8 - 1) / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) ≤
      max (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1))))
    (b : Fin 4 → F) (hb1 : b 1 ≠ 0) (hBBound : b 3 ≠ 0) (hw : w (b 1) = w (b 3))
    (c : F) (hEightLe : c ^ 8 = 1) (hB : w (c * (b 0 / b 1) - 1) < 1)
    (hE : (c * (b 0 / b 1)) ^ 8 - 1 ≠ 0)
    (k1_2 : w (((c * (b 0 / b 1)) ^ 4 - 1) * lam D b) <
      w (4 * symbol D δ (c * (b 0 / b 1)) (b 1 / b 3)))
    (k2 : w (2 * lam D b) < w (4 * symbol D δ (c * (b 0 / b 1)) (b 1 / b 3)))
    (hLower8 : w (((c * (b 0 / b 1)) ^ 8 - 1) * lam D b) <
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
  have hCoeffBound : octicDifference b / (2 * b 1 ^ 4 * b 3 ^ 4) =
      (b 1 / b 3) ^ 4 * ((c * (b 0 / b 1)) ^ 8 - 1) / 2 := by
    unfold octicDifference
    rw [mul_pow, hEightLe, one_mul]
    field_simp
  have hHtBound : w (b 1 / b 3) = 1 := by
    rw [map_div₀, hw, div_self (by simpa using hBBound)]
  have hhNonneg2 : b 1 / b 3 ≠ 0 := div_ne_zero hb1 hBBound
  have hElim2 : weightedSymbol D δ b = octicDifference b / (2 * b 1 ^ 4 * b 3 ^ 4) * lam D b *
      symbol D δ (octicDifference b / b 3 ^ 8) (b 1 / b 3) := by
    unfold weightedSymbol; ring
  rw [hElim2, hCoeffBound, hbe, hL]
  rw [hL] at k1_2 k2 hLower8
  generalize c * (b 0 / b 1) = B at *
  generalize b 1 / b 3 = h at *
  have hwB : w B = 1 := by
    have e : B = 1 + (B - 1) := by ring
    rw [e]; exact Valuation.map_one_add_of_lt _ hB
  have hB0 : B ≠ 0 := by intro h0; rw [h0, map_zero] at hwB; exact zero_ne_one hwB
  set E := B ^ 8 - 1 with hEEq
  set L := D h / h with hLDef
  set J := 4 * symbol D δ B h with hJDef2
  have hρ := hrel B hB
  have he1 := hA.mul (h ^ 8) E
  have hESq := val_delta_add_lt w δ hA h2.le h
  simp only [Nat.cast_ofNat] at he1
  have auxiliaryBlockCompatibility := eval_mem_adjoin_combine (δ B) (δ h) (D B) (D h) (δ E) (δ (h ^ 8)) (δ (h ^ 8 * E))
    (D E) (D (h ^ 8 * E)) h B E (δ (h ^ 8 * E) - h ^ 8 * δ E - E * δ (h ^ 8))
    (δ (h ^ 8) - 8 * h ^ 7 * δ h) (δ E / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) hhNonneg2 hB0 hE hTwoNe2
    (by ring) (by ring) (by field_simp; ring)
    (by rw [hEEq, map_sub, Derivation.leibniz_pow, Derivation.map_one_eq_zero, sub_zero]
        simp only [nsmul_eq_mul, smul_eq_mul]; push_cast; ring)
    (by rw [Derivation.leibniz, Derivation.leibniz_pow]
        simp only [nsmul_eq_mul, smul_eq_mul]; push_cast; ring)
  have hMainBound : h ^ 4 * E / 2 * L * symbol D δ (h ^ 8 * E) h =
      h ^ 4 * L * (B ^ 8 * J + (((B ^ 4 - 1) * L + (δ E / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) * L) +
        (E * (δ (h ^ 8) - 8 * h ^ 7 * δ h) + (δ (h ^ 8 * E) - h ^ 8 * δ E - E * δ (h ^ 8))) * L /
          (2 * h ^ 8))) := by
    rw [hLDef, hJDef2]; unfold symbol
    rw [← auxiliaryBlockCompatibility]; ring
  rw [hMainBound]
  have hWeightAux4 : w 2 ≠ 0 := by simpa using hTwoNe2
  have hJNonneg : w J ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le k2)
  have hRatioPowEight : w (B ^ 8 * J) = w J := by rw [map_mul, map_pow, hwB, one_pow, one_mul]
  have t2 : w ((δ E / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) * L) < w J := by
    rw [map_mul]
    refine lt_of_le_of_lt (mul_le_mul' hρ le_rfl) ?_
    have hTwoLe : w (B ^ 2 - 1) ≤ 1 :=
      Valuation.map_sub_le _ (by rw [map_pow, hwB, one_pow]) (by rw [map_one])
    have a1 : w (2 * (B ^ 2 - 1)) * w L < w J := by
      refine lt_of_le_of_lt ?_ k2
      rw [map_mul, map_mul]
      exact mul_le_mul' (by simpa using mul_le_mul' (le_refl (w 2)) hTwoLe) le_rfl
    have a2 : w 4 * w L < w J := by
      refine lt_of_le_of_lt ?_ k2
      rw [map_mul, show (4 : F) = 2 * 2 by norm_num, map_mul]
      exact mul_le_mul' (by simpa using mul_le_mul' (le_refl (w 2)) h2.le) le_rfl
    have a3 : w (B ^ 8 - 1) * w L < w J := by rw [← map_mul]; exact hLower8
    rcases max_choice (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1))) with hm | hm <;> rw [hm]
    · exact a1
    · rcases max_choice (w 4) (w (B ^ 8 - 1)) with hm' | hm' <;> rw [hm']
      · exact a2
      · exact a3
  have hEstimate13 : w ((E * (δ (h ^ 8) - 8 * h ^ 7 * δ h) + (δ (h ^ 8 * E) - h ^ 8 * δ E - E * δ (h ^ 8))) *
      L / (2 * h ^ 8)) < w J := by
    have e : (E * (δ (h ^ 8) - 8 * h ^ 7 * δ h) + (δ (h ^ 8 * E) - h ^ 8 * δ E - E * δ (h ^ 8))) *
        L / (2 * h ^ 8) = ((E * (δ (h ^ 8) - 8 * h ^ 7 * δ h) +
          (δ (h ^ 8 * E) - h ^ 8 * δ E - E * δ (h ^ 8))) / 2) * L * (h ^ 8)⁻¹ := by
      field_simp
    rw [e, map_mul, map_mul, map_inv₀, map_pow, hHtBound, one_pow, inv_one, mul_one]
    refine lt_of_le_of_lt (mul_le_mul' ?_ le_rfl) (show w E * w L < w J by rw [← map_mul]; exact hLower8)
    have H : w (E * (δ (h ^ 8) - 8 * h ^ 7 * δ h) + (δ (h ^ 8 * E) - h ^ 8 * δ E - E * δ (h ^ 8)))
        ≤ w 2 * w E := by
      refine Valuation.map_add_le _ ?_ ?_
      · rw [map_mul]
        calc w E * w (δ (h ^ 8) - 8 * h ^ 7 * δ h) ≤ w E * (w 2 * w h ^ 8) := mul_le_mul' le_rfl hESq
          _ = w 2 * w E := by rw [hHtBound, one_pow, mul_one, mul_comm]
      · refine he1.trans (le_of_eq ?_)
        rw [map_pow, hHtBound, one_pow, one_mul]
    have e2 : (E * (δ (h ^ 8) - 8 * h ^ 7 * δ h) + (δ (h ^ 8 * E) - h ^ 8 * δ E - E * δ (h ^ 8))) =
        2 * ((E * (δ (h ^ 8) - 8 * h ^ 7 * δ h) +
          (δ (h ^ 8 * E) - h ^ 8 * δ E - E * δ (h ^ 8))) / 2) := by
      field_simp
    rw [e2, map_mul] at H
    have := mul_le_mul' (le_refl (w 2)⁻¹) H
    rwa [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hWeightAux4, one_mul, one_mul] at this
  have hRest : w (((B ^ 4 - 1) * L + (δ E / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) * L) +
      (E * (δ (h ^ 8) - 8 * h ^ 7 * δ h) + (δ (h ^ 8 * E) - h ^ 8 * δ E - E * δ (h ^ 8))) * L /
        (2 * h ^ 8)) < w (B ^ 8 * J) := by
    rw [hRatioPowEight]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (lt_of_le_of_lt (Valuation.map_add _ _ _)
      (max_lt k1_2 t2)) hEstimate13)
  rw [map_mul, map_mul, Valuation.map_add_eq_of_lt_left _ hRest, hRatioPowEight, map_pow, hHtBound, one_pow,
    one_mul]

theorem val_delta_sub_le {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hA : IsApproximateDerivation2 2 w δ) (h2 : w 2 ≤ 1) (c : F) (hcFour : c ^ 4 = 1) : w (4 * δ c) ≤ w 2 := by
  have hwc : w c = 1 := by
    have h : w c ^ 4 = 1 := by rw [← map_pow, hcFour, map_one]
    exact (pow_eq_one_iff.mp h).resolve_right (by norm_num)
  have m1 := hA.mul c c
  have rho_inv_mul_rho := hA.mul (c ^ 2) (c ^ 2)
  have m0 := hA.mul 1 1
  simp only [Nat.cast_ofNat, map_one, mul_one, one_mul] at m1 rho_inv_mul_rho m0
  rw [show c * c = c ^ 2 by ring] at m1
  rw [show c ^ 2 * c ^ 2 = c ^ 4 by ring, hcFour] at rho_inv_mul_rho
  have e : 4 * δ c = c⁻¹ ^ 3 * (-(δ 1 - δ 1 - δ 1) - (δ 1 - c ^ 2 * δ (c ^ 2) - c ^ 2 * δ (c ^ 2)) -
      2 * c ^ 2 * (δ (c ^ 2) - c * δ c - c * δ c)) := by
    have hc0 : c ≠ 0 := by rintro rfl; norm_num at hcFour
    field_simp
    ring
  rw [e, map_mul, map_pow, map_inv₀, hwc, inv_one, one_pow, one_mul]
  refine Valuation.map_sub_le _ (Valuation.map_sub_le _ ?_ ?_) ?_
  · rw [Valuation.map_neg]; exact m0
  · refine rho_inv_mul_rho.trans (le_of_eq ?_)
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
    (x y t c Q : F) (hx : x ≠ 0) (hy : y ≠ 0) (ht : t ≠ 0) (hcFour : c ^ 4 = 1) (hDAux2 : D c = 0)
    (Λ : Γ) (hΛ : Λ ≠ 0) (l1 : w (D x / x - D y / y) ≤ Λ) (routing_lower_bound : w (D y / y - D t / t) ≤ Λ)
    (hn : w (4 * (x * (D t * δ y - δ t * D y) - D x * (t * δ y - δ t * y) +
      δ x * (t * D y - D t * y)) - Q * (x * y * t)) < Λ * w (x * y * t)) :
    w (4 * symbol D δ' (c * (x / y)) (y / t) - Q) < Λ := by
  have hc : c ≠ 0 := by rintro rfl; norm_num at hcFour
  have hwc : w c = 1 := by
    have h : w c ^ 4 = 1 := by rw [← map_pow, hcFour, map_one]
    exact (pow_eq_one_iff.mp h).resolve_right (by norm_num)
  have hDA : D (x / y) = (y * D x - x * D y) / y ^ 2 := by
    rw [Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp
  have hDEstimate : D (y / t) = (t * D y - y * D t) / t ^ 2 := by
    rw [Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp
  have hDerivScaledRatio : D (c * (x / y)) = c * ((y * D x - x * D y) / y ^ 2) := by
    rw [Derivation.leibniz, hDAux2, hDA]; simp only [smul_eq_mul, mul_zero, add_zero]
  have dehomogenize11 : ((t * D y - y * D t) / t ^ 2) / (y / t) = D y / y - D t / t := by field_simp
  have dA : ((y * D x - x * D y) / y ^ 2) / (x / y) = D x / x - D y / y := by field_simp
  have h2' := h2.le
  have hTwoMulLt : w 2 * Λ < Λ := mul_lt_of_lt_one_left (zero_lt_iff.mpr hΛ) h2
  have hφ1 := hφ (c * (x / y))
  rw [hDerivScaledRatio] at hφ1
  have hφ2 := hφ (y / t)
  rw [hDEstimate] at hφ2
  have hBound2_2 := hA.mul c (x / y)
  have hMul2 := hA.mul (x / y) y
  rw [div_mul_cancel₀ x hy] at hMul2
  have hStep := hA.mul (y / t) t
  rw [div_mul_cancel₀ y ht] at hStep
  simp only [Nat.cast_ofNat] at hBound2_2 hMul2 hStep
  unfold symbol
  rw [hDEstimate, hDerivScaledRatio, field_delta_identity x y t c (δ x) (δ y) (δ t) (δ c) (δ (x / y)) (δ (y / t))
    (δ (c * (x / y))) (δ' (c * (x / y))) (δ' (y / t)) φ (D x) (D y) (D t) Q hx hy ht hc, dehomogenize11, dA]
  have hValTriple : x * y * t ≠ 0 := mul_ne_zero (mul_ne_zero hx hy) ht
  have t0 : w ((4 * (x * (D t * δ y - δ t * D y) - D x * (t * δ y - δ t * y) +
      δ x * (t * D y - D t * y)) - Q * (x * y * t)) / (x * y * t)) < Λ := by
    have hw0 : w (x * y * t) ≠ 0 := by simpa using hValTriple
    rw [map_div₀, div_eq_mul_inv]
    calc _ < Λ * w (x * y * t) * (w (x * y * t))⁻¹ :=
          mul_lt_mul_of_pos_right hn (zero_lt_iff.mpr (inv_ne_zero hw0))
      _ = Λ := by rw [mul_assoc, mul_inv_cancel₀ hw0, mul_one]
  have t1 := val_eps_lt_one w _ _ _ Λ h2' (mul_ne_zero hc (div_ne_zero hx hy)) hφ1 routing_lower_bound
  have t2 := val_eps_lt_one w _ _ _ Λ h2' (div_ne_zero hy ht) hφ2 l1
  have hEstimate13 := val_eps_lt_one w _ _ _ Λ h2' (mul_ne_zero hc (div_ne_zero hx hy))
    (hBound2_2.trans (le_of_eq (by rw [map_mul]))) routing_lower_bound
  have all_statements_of_orthogonal_to_both := val_eps_lt_one w _ _ (D y / y - D t / t) Λ h2' hx
    (hMul2.trans (le_of_eq (by rw [← map_mul, div_mul_cancel₀ x hy]))) routing_lower_bound
  have both_finiteness_of_orthogonality := val_eps_lt_one w _ _ (D x / x - D y / y) Λ h2' hy
    (hStep.trans (le_of_eq (by rw [← map_mul, div_mul_cancel₀ y ht]))) l1
  have zilber_pink_of_orthogonal_to_both : w (4 * δ c / c * (D y / y - D t / t)) ≤ w 2 * Λ := by
    rw [map_mul, map_div₀, hwc, div_one]
    exact mul_le_mul' (val_delta_sub_le w δ hA h2' c hcFour) routing_lower_bound
  have L := fun {u v : F} (hu : w u < Λ) (hWitness : w v < Λ) =>
    (⟨lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hu hWitness),
      lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hu hWitness)⟩ : w (u + v) < Λ ∧ w (u - v) < Λ)
  exact (L (L (L (L (L (L t0 (t1.trans_lt hTwoMulLt)).1 (t2.trans_lt hTwoMulLt)).2 (hEstimate13.trans_lt hTwoMulLt)).1
    (zilber_pink_of_orthogonal_to_both.trans_lt hTwoMulLt)).1 (all_statements_of_orthogonal_to_both.trans_lt hTwoMulLt)).2 (both_finiteness_of_orthogonality.trans_lt hTwoMulLt)).1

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

theorem height_eps_bound (hHeightEstimates : DyadicOcticApproximationBounds) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D)
    (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1) (b : Fin 4 → F) (hNonneg6 : b 0 ≠ 0) (hb1 : b 1 ≠ 0)
    (hBBound : b 3 ≠ 0) (Q : F) (hQ : S.projectedUnitValuation Q = f670928 D S.projectedUnitValuation a) (hep : f670928 D S.projectedUnitValuation a ≠ 0)
    (hn : S.projectedUnitValuation (4 * (b 0 * (D (b 3) * S.δ0 (b 1) - S.δ0 (b 3) * D (b 1)) -
      D (b 0) * (b 3 * S.δ0 (b 1) - S.δ0 (b 3) * b 1) + S.δ0 (b 0) * (b 3 * D (b 1) -
        D (b 3) * b 1)) - Q * (b 0 * b 1 * b 3)) < f670928 D S.projectedUnitValuation a * S.projectedUnitValuation (b 0 * b 1 * b 3))
    (l1 : S.projectedUnitValuation (D (b 0) / b 0 - D (b 1) / b 1) ≤ f670928 D S.projectedUnitValuation a)
    (routing_lower_bound : S.projectedUnitValuation (D (b 1) / b 1 - D (b 3) / b 3) ≤ f670928 D S.projectedUnitValuation a)
    (hLBound : S.projectedUnitValuation (lam D b) ≤ f670928 D S.projectedUnitValuation a) (d : S.Dir) (hw : S.w d (b 1) = S.w d (b 3))
    (hAFour : S.w d ((b 0 / b 1) ^ 4 - 1) < 1) (hE : (b 0 / b 1) ^ 8 - 1 ≠ 0)
    (hkBound5 : S.w d ((b 0 / b 1) ^ 4 - 1) * S.w d (lam D b) < S.w d Q) :
    S.w d (weightedSymbol D (S.δ d) b) = S.w d (lam D b) * S.w d Q := by
  have hTwoNe2 : (2 : F) ≠ 0 := by
    have := (algebraMap K F).injective.ne (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat, map_zero] at this
  have hs0 : S.projectedUnitValuation 2 < 1 := by have := S.small; exact_mod_cast this
  obtain ⟨φ, hφ⟩ := S.compat d
  simp only [Nat.cast_ofNat] at hφ
  obtain ⟨κ, hFourthPower3, hB⟩ := ext_eps_val_le (S.w d) z hz (b 0 / b 1) hAFour
  set c := algebraMap K F κ with hcEq
  have hcFour : c ^ 4 = 1 := by rw [hcEq, ← map_pow, hFourthPower3, map_one]
  have hEightLe : c ^ 8 = 1 := by rw [show 8 = 4 * 2 from rfl, pow_mul, hcFour, one_pow]
  have hDAux2 : D c = 0 := Derivation.map_algebraMap D κ
  have alpha_grade_zero_projection := S.alpha_grade_zero_projection
  have hJNonneg := ext_eps_val_lt D S.projectedUnitValuation S.δ0 (S.δ d) alpha_grade_zero_projection φ hφ hs0 (b 0) (b 1) (b 3) c Q
    hNonneg6 hb1 hBBound hcFour hDAux2 (f670928 D S.projectedUnitValuation a) hep l1 routing_lower_bound hn
  set J := 4 * symbol D (S.δ d) (c * (b 0 / b 1)) (b 1 / b 3) with hJDef2
  have hWitness2 : S.projectedUnitValuation J = f670928 D S.projectedUnitValuation a := by
    rw [← hQ]; exact Valuation.map_eq_of_sub_lt _ (by rw [hQ]; exact hJNonneg)
  have hJAux2 : S.w d J = S.w d Q := charP_pow_val_le S (by rw [hQ]; exact hJNonneg) d
  have hwB : S.w d (c * (b 0 / b 1)) = 1 := by
    have e : c * (b 0 / b 1) = 1 + (c * (b 0 / b 1) - 1) := by ring
    rw [e]; exact Valuation.map_one_add_of_lt _ hB
  have hBSq : (c * (b 0 / b 1)) ^ 4 - 1 = (b 0 / b 1) ^ 4 - 1 := by rw [mul_pow, hcFour, one_mul]
  have k1_2 : S.w d (((c * (b 0 / b 1)) ^ 4 - 1) * lam D b) < S.w d J := by
    rw [hBSq, map_mul, hJAux2]; exact hkBound5
  have k2 : S.w d (2 * lam D b) < S.w d J := by
    refine charP_pow_val_lt S ?_ d
    rw [hWitness2, map_mul]
    calc S.projectedUnitValuation 2 * S.projectedUnitValuation (lam D b) ≤ S.projectedUnitValuation 2 * f670928 D S.projectedUnitValuation a := mul_le_mul' le_rfl hLBound
      _ < f670928 D S.projectedUnitValuation a := mul_lt_of_lt_one_left (zero_lt_iff.mpr hep) hs0
  have hLower8 : S.w d (((c * (b 0 / b 1)) ^ 8 - 1) * lam D b) < S.w d J := by
    refine lt_of_le_of_lt ?_ k1_2
    have e : (c * (b 0 / b 1)) ^ 8 - 1 =
        ((c * (b 0 / b 1)) ^ 4 - 1) * ((c * (b 0 / b 1)) ^ 4 + 1) := by
      ring
    have hPowFortyOne : S.w d ((c * (b 0 / b 1)) ^ 4 + 1) ≤ 1 :=
      Valuation.map_add_le _ (by rw [map_pow, hwB, one_pow]) (by rw [map_one])
    rw [e, map_mul, map_mul, map_mul]
    calc S.w d ((c * (b 0 / b 1)) ^ 4 - 1) * S.w d ((c * (b 0 / b 1)) ^ 4 + 1) * S.w d (lam D b)
        ≤ S.w d ((c * (b 0 / b 1)) ^ 4 - 1) * 1 * S.w d (lam D b) :=
          mul_le_mul' (mul_le_mul' le_rfl hPowFortyOne) le_rfl
      _ = _ := by rw [mul_one]
  have hEPrime : (c * (b 0 / b 1)) ^ 8 - 1 ≠ 0 := by rw [mul_pow, hEightLe, one_mul]; exact hE
  have hrel := (hHeightEstimates K F (S.w d) (S.δ d) (ext_pow_val_eq S d) (S.ap d)).2
  rw [ext_adjoin_val_le D (S.w d) (S.δ d) (S.ap d) (ext_pow_val_eq S d) hTwoNe2 hrel b
    hb1 hBBound hw c hEightLe hB hEPrime k1_2 k2 hLower8, hJAux2]

theorem ext_eps_root_lt {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) :
    m768693 D δ (kleinFourPermute 1 a) 0 = 4 * (a 0 * (D (a 3) * δ (a 2) - δ (a 3) * D (a 2)) -
      D (a 0) * (a 3 * δ (a 2) - δ (a 3) * a 2) + δ (a 0) * (a 3 * D (a 2) - D (a 3) * a 2)) := by
  unfold m768693 deletedRowDerivativeMinor kleinFourPermute
  congr 1
  simp [Matrix.det_fin_three, Fin.succAbove] <;> ring

theorem ext_eps_root_le {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) :
    m768693 D δ (kleinFourPermute 0 a) 0 = 4 * (a 1 * (D (a 2) * δ (a 3) - δ (a 2) * D (a 3)) -
      D (a 1) * (a 2 * δ (a 3) - δ (a 2) * a 3) + δ (a 1) * (a 2 * D (a 3) - D (a 2) * a 3)) := by
  unfold m768693 deletedRowDerivativeMinor kleinFourPermute
  congr 1
  simp [Matrix.det_fin_three, Fin.succAbove] <;> ring

theorem gamma_rpeN_bound (r p e N : Γ) (hr : r ≠ 0) (he : e ≠ 0) (hp : p ≠ 0)
    (hN : N ≠ 0) (h : p < N ^ 4) : r / N ^ 4 * (e * p ^ 2) < p * e * r := by
  have hNFourth : N ^ 4 ≠ 0 := pow_ne_zero _ hN
  have e1 : r / N ^ 4 * (e * p ^ 2) = p * e * r * (p * (N ^ 4)⁻¹) := by
    rw [div_eq_mul_inv, sq]; ac_rfl
  have hlt : p * (N ^ 4)⁻¹ < 1 := by
    calc p * (N ^ 4)⁻¹ < N ^ 4 * (N ^ 4)⁻¹ :=
          mul_lt_mul_of_pos_right h (zero_lt_iff.mpr (inv_ne_zero hNFourth))
      _ = 1 := mul_inv_cancel₀ hNFourth
  rw [e1]
  exact mul_lt_of_lt_one_right (zero_lt_iff.mpr (mul_ne_zero (mul_ne_zero hp he) hr)) hlt

theorem val_N_mul_le {F : Type} [Field F] (w : Valuation F Γ) (N f670928 : Γ)
    (n R P e m u s x y t : F) (hN : N ≠ 0) (h2 : w 2 < 1) (hR : w R = N ^ 4) (hP : w P = N ^ 4)
    (he : w e * N ^ 8 = f670928) (hep : f670928 ≠ 0) (hx : w x = N) (hy : w y = N) (ht : w t = N)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hTowerMono : w (n * R - P * (t * m)) < f670928 * N ^ 7) (hm : w (m / (x * y) - e * u) < f670928)
    (hu : u - R ^ 2 = 2 * s) (hs : w s ≤ N ^ 8) :
    w (n - P * e * R * (x * y * t)) < f670928 * w (x * y * t) := by
  have hRBound : R ≠ 0 := by intro h0; rw [h0, map_zero] at hR; exact pow_ne_zero 4 hN hR.symm
  have hValTriple : w (x * y * t) = N ^ 3 := by
    rw [map_mul, map_mul, hx, hy, ht]; simp only [pow_succ, pow_zero, one_mul]
  have key : n - P * e * R * (x * y * t) = ((n * R - P * (t * m)) +
      P * t * (x * y) * (m / (x * y) - e * u) + P * (x * y * t) * e * (2 * s)) / R := by
    rw [← hu]; field_simp; ring
  have hScalePowPos : 0 < f670928 * N ^ 7 := zero_lt_iff.mpr (mul_ne_zero hep (pow_ne_zero _ hN))
  have b2 : w (P * t * (x * y) * (m / (x * y) - e * u)) < f670928 * N ^ 7 := by
    rw [map_mul, map_mul, map_mul, map_mul, hP, ht, hx, hy]
    calc N ^ 4 * N * (N * N) * w (m / (x * y) - e * u) = N ^ 7 * w (m / (x * y) - e * u) := by
          simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      _ < N ^ 7 * f670928 := mul_lt_mul_of_pos_left hm (zero_lt_iff.mpr (pow_ne_zero _ hN))
      _ = f670928 * N ^ 7 := mul_comm _ _
  have first_index_card_le_two_pow_T : w (P * (x * y * t) * e * (2 * s)) < f670928 * N ^ 7 := by
    rw [map_mul, map_mul, map_mul, hP, hValTriple, map_mul]
    calc N ^ 4 * N ^ 3 * w e * (w 2 * w s) ≤ N ^ 4 * N ^ 3 * w e * (w 2 * N ^ 8) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl hs)
      _ = w 2 * (f670928 * N ^ 7) := by
          rw [← he]; simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ < f670928 * N ^ 7 := mul_lt_of_lt_one_left hScalePowPos h2
  have hsum : w ((n * R - P * (t * m)) + P * t * (x * y) * (m / (x * y) - e * u) +
      P * (x * y * t) * e * (2 * s)) < f670928 * N ^ 7 :=
    lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (lt_of_le_of_lt (Valuation.map_add _ _ _)
      (max_lt hTowerMono b2)) first_index_card_le_two_pow_T)
  rw [key, map_div₀, hR, hValTriple, div_eq_mul_inv]
  have hNFourth : N ^ 4 ≠ 0 := pow_ne_zero _ hN
  calc _ < f670928 * N ^ 7 * (N ^ 4)⁻¹ :=
        mul_lt_mul_of_pos_right hsum (zero_lt_iff.mpr (inv_ne_zero hNFourth))
    _ = f670928 * N ^ 3 := by
      rw [show N ^ 7 = N ^ 3 * N ^ 4 by rw [← pow_add], ← mul_assoc, mul_assoc _ (N ^ 4),
        mul_inv_cancel₀ hNFourth, mul_one]

theorem val_a_mul_le {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) (N : Γ)
    (hN : N ≠ 0) (h2 : w 2 < 1) (hle : ∀ i, w (a i) ≤ N)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hR : w (a 0 ^ 4 - a 2 ^ 4) = N ^ 4) :
    w ((a 1 ^ 4 - a 3 ^ 4) - (a 0 ^ 4 - a 2 ^ 4)) < N ^ 4 := by
  set x := (a 1 ^ 4 - a 3 ^ 4) - (a 0 ^ 4 - a 2 ^ 4) with hxDef
  have h4 : ∀ i j, w (a i ^ 4 * a j ^ 4) ≤ N ^ 8 := fun i j => by
    rw [map_mul, map_pow, map_pow, show 8 = 4 + 4 from rfl, pow_add]
    exact mul_le_mul' (pow_le_pow_left' (hle i) 4) (pow_le_pow_left' (hle j) 4)
  have hxLe : w x ≤ N ^ 4 := by
    have hFour2 : ∀ i, w (a i ^ 4) ≤ N ^ 4 := fun i => by
      rw [map_pow]; exact pow_le_pow_left' (hle i) 4
    exact Valuation.map_sub_le _ (Valuation.map_sub_le _ (hFour2 1) (hFour2 3))
      (Valuation.map_sub_le _ (hFour2 0) (hFour2 2))
  refine lt_of_le_of_ne hxLe fun hx => ?_
  have e : x ^ 2 + 2 * ((a 0 ^ 4 - a 2 ^ 4) * x) =
      2 * (a 0 ^ 4 * a 2 ^ 4 - a 1 ^ 4 * a 3 ^ 4 - (a 0 ^ 4 * a 0 ^ 4 - a 1 ^ 4 * a 1 ^ 4)) := by
    rw [hxDef]; linear_combination heq
  have hEightLower : (0 : Γ) < N ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have hUpper : w (2 * ((a 0 ^ 4 - a 2 ^ 4) * x)) < N ^ 8 := by
    rw [map_mul, map_mul, hR, hx, ← pow_add]; exact mul_lt_of_lt_one_left hEightLower h2
  have hPowLe : w (x ^ 2) = N ^ 8 := by rw [map_pow, hx, ← pow_mul]
  have hlhs : w (x ^ 2 + 2 * ((a 0 ^ 4 - a 2 ^ 4) * x)) = N ^ 8 := by
    rw [Valuation.map_add_eq_of_lt_left _ (by rw [hPowLe]; exact hUpper), hPowLe]
  have hrhs : w (2 * (a 0 ^ 4 * a 2 ^ 4 - a 1 ^ 4 * a 3 ^ 4 -
      (a 0 ^ 4 * a 0 ^ 4 - a 1 ^ 4 * a 1 ^ 4))) < N ^ 8 := by
    rw [map_mul]
    refine lt_of_le_of_lt (mul_le_mul' le_rfl (Valuation.map_sub_le _
      (Valuation.map_sub_le _ (h4 0 2) (h4 1 3)) (Valuation.map_sub_le _ (h4 0 0) (h4 1 1)))) ?_
    exact mul_lt_of_lt_one_left hEightLower h2
  rw [e] at hlhs
  exact absurd hlhs (ne_of_lt hrhs)

theorem height_mul_bound (hHeightEstimates : DyadicOcticApproximationBounds) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a)
    (h1 : S.projectedUnitValuation (a 0 ^ 4 - a 1 ^ 4) = n746359 S.projectedUnitValuation a ^ 4 ∧ S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) = n746359 S.projectedUnitValuation a ^ 4 ∧
      S.projectedUnitValuation (a 1 ^ 4 - a 2 ^ 4) = n746359 S.projectedUnitValuation a ^ 4)
    (e : F) (he : S.projectedUnitValuation e * n746359 S.projectedUnitValuation a ^ 8 = f670928 D S.projectedUnitValuation a ∧ ∀ i j, i ≠ j → S.projectedUnitValuation (a i) = n746359 S.projectedUnitValuation a →
      S.projectedUnitValuation (a j) = n746359 S.projectedUnitValuation a → S.projectedUnitValuation (a i ^ 8 + a j ^ 8) = n746359 S.projectedUnitValuation a ^ 8 ∧
        S.projectedUnitValuation (derivativeBracket D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.projectedUnitValuation a)
    (hTowerMono : ∀ k, S.projectedUnitValuation (m768693 D S.δ0 (kleinFourPermute k a) 0 ^ 2 +
      (kleinFourPermute k a 2 * derivativeBracket D (kleinFourPermute k a) 1 3) * (kleinFourPermute k a 1 * derivativeBracket D (kleinFourPermute k a) 2 3)) <
        f670928 D S.projectedUnitValuation a ^ 2 * n746359 S.projectedUnitValuation a ^ 6 ∧
    S.projectedUnitValuation (m768693 D S.δ0 (kleinFourPermute k a) 0 * (kleinFourPermute k a 0 ^ 4 - kleinFourPermute k a 2 ^ 4) -
      (kleinFourPermute k a 0 ^ 4 - kleinFourPermute k a 1 ^ 4) * (kleinFourPermute k a 2 * derivativeBracket D (kleinFourPermute k a) 1 3)) <
        f670928 D S.projectedUnitValuation a * n746359 S.projectedUnitValuation a ^ 7)
    (d : S.Dir) (s : Bool)
    (hr : IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (1, s)))
    (hc : ¬ e721402 (S.w d) (selectedColumn a (algebraMap K F z) (1, s)) < 1)
    (hDataZ : primaryBoundSquared D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (1, s)) ≤ X ^ 2)
    (hon : S.w d (a 0 ^ 4 - a 1 ^ 4) < n746359 (S.w d) a ^ 4 ∧
      S.w d (a 0 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4 ∧ S.w d (a 1 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4)
    (hPR : S.w d (a 0 ^ 4 - a 2 ^ 4) < S.w d (a 0 ^ 4 - a 1 ^ 4)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hN : n746359 S.projectedUnitValuation a ≠ 0 := by
    intro h0
    have h := Finset.le_sup (f := fun k => S.projectedUnitValuation (a k)) (Finset.mem_univ 0)
    change S.projectedUnitValuation (a 0) ≤ n746359 S.projectedUnitValuation a at h
    rw [h0] at h
    exact hs.ne 0 ((Valuation.zero_iff _).mp (le_antisymm h zero_le))
  have htd := val_a_add_le (S.w d) a hs.eq hon
  have imported_bound_spec := ext_add_val_lt S a d htd
  have hNBound2 : n746359 (S.w d) a ≠ 0 := by rw [← htd 0]; simpa using hs.ne 0
  have hTwoRelation : S.projectedUnitValuation 2 < 1 := by have := S.small; exact_mod_cast this
  have hle : ∀ i, S.projectedUnitValuation (a i) ≤ n746359 S.projectedUnitValuation a := fun i => le_of_eq (imported_bound_spec i)
  have aeval_le_pow_bound : ∀ i j, S.projectedUnitValuation (derivativeBracket D a i j) ≤ f670928 D S.projectedUnitValuation a * n746359 S.projectedUnitValuation a ^ 2 := fun i j => by
    unfold f670928
    rw [div_mul_cancel₀ _ (pow_ne_zero _ hN)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.projectedUnitValuation (derivativeBracket D a q.1 q.2))
      (Finset.mem_univ (i, j))
  have hep : f670928 D S.projectedUnitValuation a ≠ 0 := by
    intro h0
    have := aeval_le_pow_bound 0 1
    rw [h0, zero_mul] at this
    exact hs.exists_nondegenerate_index 0 1 (by decide) ((Valuation.zero_iff _).mp (le_antisymm this zero_le))
  have he0 : e ≠ 0 := by
    intro h0; rw [h0, map_zero, zero_mul] at he; exact hep he.1.symm
  have hN2 : S.projectedUnitValuation (a 0) * S.projectedUnitValuation (a 0) = n746359 S.projectedUnitValuation a ^ 2 := by rw [imported_bound_spec 0, sq]
  have pdiv : ∀ i j k l, S.projectedUnitValuation (derivativeBracket D a i j / (a k * a l)) ≤ f670928 D S.projectedUnitValuation a := fun i j k l => by
    rw [map_div₀, map_mul, imported_bound_spec k, imported_bound_spec l, ← sq, div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hN))]
    exact aeval_le_pow_bound i j
  have dl : ∀ i j, S.projectedUnitValuation (D (a i) / a i - D (a j) / a j) ≤ f670928 D S.projectedUnitValuation a := fun i j => by
    have e1 : D (a i) / a i - D (a j) / a j = derivativeBracket D a j i / (a j * a i) := by
      unfold derivativeBracket; field_simp [hs.ne i, hs.ne j]
    rw [e1]; exact pdiv j i j i
  have hValAMul := val_a_mul_le S.projectedUnitValuation a (n746359 S.projectedUnitValuation a) hN hTwoRelation hle hs.eq h1.2.1
  have hDiff13Eq02 : S.w d (a 1 ^ 4 - a 3 ^ 4) = S.w d (a 0 ^ 4 - a 2 ^ 4) :=
    charP_pow_val_le S (by rw [h1.2.1]; exact hValAMul) d
  have hDiff13Max : S.projectedUnitValuation (a 1 ^ 4 - a 3 ^ 4) = n746359 S.projectedUnitValuation a ^ 4 := by
    rw [← h1.2.1]; exact Valuation.map_eq_of_sub_lt _ (by rw [h1.2.1]; exact hValAMul)
  have hDiff12Eq01 : S.w d (a 1 ^ 4 - a 2 ^ 4) = S.w d (a 0 ^ 4 - a 1 ^ 4) := by
    have e' : a 1 ^ 4 - a 2 ^ 4 = (a 0 ^ 4 - a 2 ^ 4) - (a 0 ^ 4 - a 1 ^ 4) := by ring
    rw [e', Valuation.map_sub_eq_of_lt_right _ hPR]
  have hLamBound : S.w d (derivativeBracket D a 2 3 / (a 2 * a 3)) =
      S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 := by
    rw [← ext_pow_val_le S a e he 2 3 (by decide) (imported_bound_spec 2) (imported_bound_spec 3) d, map_mul,
      ext_sum_val_lt S a hs.eq hN h1.1 2 3 (Or.inr ⟨rfl, rfl⟩) d]
  have hP0 : S.w d (a 0 ^ 4 - a 1 ^ 4) ≠ 0 := by
    have : a 0 ^ 4 - a 1 ^ 4 ≠ 0 := by
      intro h; apply hs.off.1; linear_combination (a 0 ^ 4 + a 1 ^ 4) * h
    simpa using this
  have hRBound : S.w d (a 0 ^ 4 - a 2 ^ 4) ≠ 0 := by
    have : a 0 ^ 4 - a 2 ^ 4 ≠ 0 := by
      intro h; apply hs.off.2.1; linear_combination (a 0 ^ 4 + a 2 ^ 4) * h
    simpa using this
  have hed : S.w d e ≠ 0 := by simpa using he0
  have hReverseEq : S.projectedUnitValuation (a 1 ^ 4 - a 0 ^ 4) = n746359 S.projectedUnitValuation a ^ 4 := by rw [Valuation.map_sub_swap, h1.1]
  have hGeneralAux3 : ∀ u v : F, S.projectedUnitValuation u = n746359 S.projectedUnitValuation a ^ 4 → S.projectedUnitValuation v = n746359 S.projectedUnitValuation a ^ 4 →
      S.projectedUnitValuation (u * e * v) = f670928 D S.projectedUnitValuation a := fun u v hu hWitness => by
    rw [map_mul, map_mul, hu, hWitness, ← he.1, mul_comm (n746359 S.projectedUnitValuation a ^ 4), mul_assoc, ← pow_add]
  have hE := ext_add_val_eq S a z X d s hr hc hDataZ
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
    have hKPow : S.projectedUnitValuation (m768693 D S.δ0 (kleinFourPermute 1 a) 0 * (a 1 ^ 4 - a 3 ^ 4) -
        (a 1 ^ 4 - a 0 ^ 4) * (a 3 * derivativeBracket D a 0 2)) < f670928 D S.projectedUnitValuation a * n746359 S.projectedUnitValuation a ^ 7 := (hTowerMono 1).2
    rw [ext_eps_root_lt] at hKPow
    have hn := val_N_mul_le S.projectedUnitValuation (n746359 S.projectedUnitValuation a) (f670928 D S.projectedUnitValuation a) _ (a 1 ^ 4 - a 3 ^ 4)
      (a 1 ^ 4 - a 0 ^ 4) e (derivativeBracket D a 0 2) (a 0 ^ 8 + a 2 ^ 8)
      (a 2 ^ 4 * a 2 ^ 4 - a 3 ^ 4 * a 3 ^ 4 + a 1 ^ 4 * a 3 ^ 4) (a 0) (a 2) (a 3) hN hTwoRelation hDiff13Max
      hReverseEq he.1 hep (imported_bound_spec 0) (imported_bound_spec 2) (imported_bound_spec 3) (hs.ne 0) (hs.ne 2) hKPow
      (he.2 0 2 (by decide) (imported_bound_spec 0) (imported_bound_spec 2)).2 (by linear_combination hs.eq)
      (Valuation.map_add_le _ (Valuation.map_sub_le _ (charP_prod_val_eq S a 2 2)
        (charP_prod_val_eq S a 3 3)) (charP_prod_val_eq S a 1 3))
    have hLamCoeffAux : lam D ![a 0, a 2, a 1, a 3] = -(derivativeBracket D a 2 3 / (a 2 * a 3)) := by
      unfold lam derivativeBracket; simp; ring
    have hAFour : S.w d ((a 0 / a 2) ^ 4 - 1) = S.w d (a 0 ^ 4 - a 2 ^ 4) / n746359 (S.w d) a ^ 4 := by
      have e1 : (a 0 / a 2) ^ 4 - 1 = (a 0 ^ 4 - a 2 ^ 4) / a 2 ^ 4 := by
        field_simp [hs.ne 2]
      rw [e1, map_div₀, map_pow, htd 2]
    have hL4 := height_eps_bound hHeightEstimates D S a z hz ![a 0, a 2, a 1, a 3] (hs.ne 0) (hs.ne 2)
      (hs.ne 3) ((a 1 ^ 4 - a 0 ^ 4) * e * (a 1 ^ 4 - a 3 ^ 4)) (hGeneralAux3 _ _ hReverseEq hDiff13Max) hep hn
      (dl 0 2) (dl 2 3) (by rw [hLamCoeffAux, Valuation.map_neg]; exact pdiv 2 3 2 3) d
      (show S.w d (a 2) = S.w d (a 3) by rw [htd 2, htd 3])
      (show S.w d ((a 0 / a 2) ^ 4 - 1) < 1 by
        rw [hAFour, div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero _ hNBound2))]; exact hon.2.1)
      (show (a 0 / a 2) ^ 8 - 1 ≠ 0 by
        have e1 : (a 0 / a 2) ^ 8 - 1 = (a 0 ^ 8 - a 2 ^ 8) / a 2 ^ 8 := by field_simp [hs.ne 2]
        rw [e1]; exact div_ne_zero (sub_ne_zero.mpr hs.off.2.1) (pow_ne_zero _ (hs.ne 2)))
      (show S.w d ((a 0 / a 2) ^ 4 - 1) * S.w d (lam D ![a 0, a 2, a 1, a 3]) <
          S.w d ((a 1 ^ 4 - a 0 ^ 4) * e * (a 1 ^ 4 - a 3 ^ 4)) by
        rw [hAFour, hLamCoeffAux, Valuation.map_neg, hLamBound, map_mul, map_mul,
          Valuation.map_sub_swap _ (a 1 ^ 4) (a 0 ^ 4), hDiff13Eq02]
        exact gamma_rpeN_bound _ _ _ _ hRBound hed hP0 hNBound2 hon.1)
    rw [hL4, hLamCoeffAux, Valuation.map_neg, hLamBound, map_mul, map_mul,
      Valuation.map_sub_swap _ (a 1 ^ 4) (a 0 ^ 4), hDiff13Eq02] at hE
    exact hE
  | true =>
    have hch : selectedColumn a (algebraMap K F z) (1, true) = ![a 1, a 3, a 0, a 2] := by
      ext i; fin_cases i <;> rfl
    rw [hch] at hE
    have hCastNonneg2 : S.projectedUnitValuation (m768693 D S.δ0 (kleinFourPermute 0 a) 0 * (a 0 ^ 4 - a 2 ^ 4) -
        (a 0 ^ 4 - a 1 ^ 4) * (a 2 * derivativeBracket D a 1 3)) < f670928 D S.projectedUnitValuation a * n746359 S.projectedUnitValuation a ^ 7 := (hTowerMono 0).2
    rw [ext_eps_root_le] at hCastNonneg2
    have hn := val_N_mul_le S.projectedUnitValuation (n746359 S.projectedUnitValuation a) (f670928 D S.projectedUnitValuation a) _ (a 0 ^ 4 - a 2 ^ 4)
      (a 0 ^ 4 - a 1 ^ 4) e (derivativeBracket D a 1 3) (a 1 ^ 8 + a 3 ^ 8)
      (a 1 ^ 4 * a 1 ^ 4 - a 0 ^ 4 * a 0 ^ 4 + a 0 ^ 4 * a 2 ^ 4) (a 1) (a 3) (a 2) hN hTwoRelation h1.2.1
      h1.1 he.1 hep (imported_bound_spec 1) (imported_bound_spec 3) (imported_bound_spec 2) (hs.ne 1) (hs.ne 3) hCastNonneg2
      (he.2 1 3 (by decide) (imported_bound_spec 1) (imported_bound_spec 3)).2 (by linear_combination hs.eq)
      (Valuation.map_add_le _ (Valuation.map_sub_le _ (charP_prod_val_eq S a 1 1)
        (charP_prod_val_eq S a 0 0)) (charP_prod_val_eq S a 0 2))
    have hLamCoeffAux : lam D ![a 1, a 3, a 0, a 2] = derivativeBracket D a 2 3 / (a 2 * a 3) := by
      unfold lam derivativeBracket; simp; ring
    have hAFour : S.w d ((a 1 / a 3) ^ 4 - 1) = S.w d (a 0 ^ 4 - a 2 ^ 4) / n746359 (S.w d) a ^ 4 := by
      have e1 : (a 1 / a 3) ^ 4 - 1 = (a 1 ^ 4 - a 3 ^ 4) / a 3 ^ 4 := by
        field_simp [hs.ne 3]
      rw [e1, map_div₀, map_pow, htd 3, hDiff13Eq02]
    have hL4 := height_eps_bound hHeightEstimates D S a z hz ![a 1, a 3, a 0, a 2] (hs.ne 1) (hs.ne 3)
      (hs.ne 2) ((a 0 ^ 4 - a 1 ^ 4) * e * (a 0 ^ 4 - a 2 ^ 4)) (hGeneralAux3 _ _ h1.1 h1.2.1) hep hn
      (dl 1 3) (dl 3 2) (by rw [hLamCoeffAux]; exact pdiv 2 3 2 3) d
      (show S.w d (a 3) = S.w d (a 2) by rw [htd 3, htd 2])
      (show S.w d ((a 1 / a 3) ^ 4 - 1) < 1 by
        rw [hAFour, div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero _ hNBound2))]; exact hon.2.1)
      (show (a 1 / a 3) ^ 8 - 1 ≠ 0 by
        have e1 : (a 1 / a 3) ^ 8 - 1 = (a 0 ^ 8 - a 2 ^ 8) / a 3 ^ 8 := by
          rw [div_pow, div_sub_one (pow_ne_zero _ (hs.ne 3))]
          congr 1; linear_combination (-1 : F) * hs.eq
        rw [e1]; exact div_ne_zero (sub_ne_zero.mpr hs.off.2.1) (pow_ne_zero _ (hs.ne 3)))
      (show S.w d ((a 1 / a 3) ^ 4 - 1) * S.w d (lam D ![a 1, a 3, a 0, a 2]) <
          S.w d ((a 0 ^ 4 - a 1 ^ 4) * e * (a 0 ^ 4 - a 2 ^ 4)) by
        rw [hAFour, hLamCoeffAux, hLamBound, map_mul, map_mul]
        exact gamma_rpeN_bound _ _ _ _ hRBound hed hP0 hNBound2 hon.1)
    rw [hL4, hLamCoeffAux, hLamBound, map_mul, map_mul] at hE
    exact hE


theorem step_height_mul (hHeightEstimates : DyadicOcticApproximationBounds) (hCBound : Choice) (hCAux7 : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X)
    (ho : IsSelectionBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.projectedUnitValuation a ^ 4)
    (hO : ¬ ∀ i j, S.projectedUnitValuation (a i - a j) < n746359 S.projectedUnitValuation a)
    (hNondeg : ∀ i j, i ≠ j → max (S.projectedUnitValuation (a i)) (S.projectedUnitValuation (a j)) = n746359 S.projectedUnitValuation a)
    (hX : X = f670928 D S.projectedUnitValuation a ^ 2) (hjm : normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a ≤ f670928 D S.projectedUnitValuation a)
    (hUnit : ∀ k, chartBound5 D S.projectedUnitValuation S.δ0 (kleinFourPermute k a) ≤ S.projectedUnitValuation 2 * f670928 D S.projectedUnitValuation a ^ 2)
    (h1 : S.projectedUnitValuation (a 0 ^ 4 - a 1 ^ 4) = n746359 S.projectedUnitValuation a ^ 4 ∧ S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) = n746359 S.projectedUnitValuation a ^ 4 ∧
      S.projectedUnitValuation (a 1 ^ 4 - a 2 ^ 4) = n746359 S.projectedUnitValuation a ^ 4)
    (e : F) (he : S.projectedUnitValuation e * n746359 S.projectedUnitValuation a ^ 8 = f670928 D S.projectedUnitValuation a ∧ ∀ i j, i ≠ j → S.projectedUnitValuation (a i) = n746359 S.projectedUnitValuation a →
      S.projectedUnitValuation (a j) = n746359 S.projectedUnitValuation a → S.projectedUnitValuation (a i ^ 8 + a j ^ 8) = n746359 S.projectedUnitValuation a ^ 8 ∧
        S.projectedUnitValuation (derivativeBracket D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.projectedUnitValuation a)
    (d : S.Dir)
    (s : Bool)
    (hr : IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (1, s)))
    (hc : ¬ e721402 (S.w d) (selectedColumn a (algebraMap K F z) (1, s)) < 1)
    (hDataZ : primaryBoundSquared D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (1, s)) ≤ X ^ 2)
    (hZAux9 : secondaryBound D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (1, s)) ≤ S.w d 2 * X)
    (hon : S.w d (a 0 ^ 4 - a 1 ^ 4) < n746359 (S.w d) a ^ 4 ∧ S.w d (a 0 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4 ∧
      S.w d (a 1 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hN : n746359 S.projectedUnitValuation a ≠ 0 := by
    intro h0
    have h := Finset.le_sup (f := fun k => S.projectedUnitValuation (a k)) (Finset.mem_univ 0)
    change S.projectedUnitValuation (a 0) ≤ n746359 S.projectedUnitValuation a at h
    rw [h0] at h
    exact hs.ne 0 ((Valuation.zero_iff _).mp (le_antisymm h zero_le))
  exact ext_add_val_ne S a z X hz hs.eq hN hNondeg h1 e he d s hDataZ hon
    (fun hPR => height_mul_bound hHeightEstimates D S a z X hz hs h1 e he
      (step_sq_bound hHeightEstimates hCBound hCAux7 D S a z X hz hs ht ho hA hB hO hNondeg hX hjm hUnit
        (ext_add_val_lt S a d (val_a_add_le (S.w d) a hs.eq hon)))
      d s hr hc hDataZ hon hPR)

theorem val_a_mul_lt {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hon : w (a 0 ^ 4 - a 1 ^ 4) < n746359 w a ^ 4 ∧ w (a 0 ^ 4 - a 2 ^ 4) < n746359 w a ^ 4 ∧
      w (a 1 ^ 4 - a 2 ^ 4) < n746359 w a ^ 4) :
    ∀ i, w (a i) = n746359 w a := by
  have hle : ∀ i, w (a i) ≤ n746359 w a := fun i =>
    Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ i)
  have hlt : ∀ i (n : ℕ), n ≠ 0 → w (a i) ≠ n746359 w a → w (a i ^ n) < n746359 w a ^ n :=
    fun i n hn h => by
      rw [map_pow]
      refine not_le.mp fun hc => h (le_antisymm (hle i) ?_)
      exact (pow_le_pow_iff_left₀ zero_le zero_le hn).mp hc
  have hd : ∀ i j, w (a i) = n746359 w a → w (a j) ≠ n746359 w a →
      w (a i ^ 4 - a j ^ 4) = n746359 w a ^ 4 := fun i j hi hj => by
    have hji : w (a j ^ 4) < w (a i ^ 4) := by
      rw [map_pow w (a i), hi]; exact hlt j 4 (by norm_num) hj
    rw [Valuation.map_sub_eq_of_lt_left _ hji, map_pow, hi]
  have hd' : ∀ i j, w (a i) = n746359 w a → w (a j) ≠ n746359 w a →
      w (a j ^ 4 - a i ^ 4) = n746359 w a ^ 4 := fun i j hi hj => by
    rw [Valuation.map_sub_swap]; exact hd i j hi hj
  obtain ⟨hPair2, hNondeg9, h12⟩ := hon
  have c0 : w (a 0) = n746359 w a → w (a 1) = n746359 w a ∧ w (a 2) = n746359 w a := fun h0 =>
    ⟨by_contra fun hc => by rw [hd 0 1 h0 hc] at hPair2; exact lt_irrefl _ hPair2,
      by_contra fun hc => by rw [hd 0 2 h0 hc] at hNondeg9; exact lt_irrefl _ hNondeg9⟩
  have c1 : w (a 1) = n746359 w a → w (a 0) = n746359 w a := fun h1 =>
    by_contra fun hc => by rw [hd' 1 0 h1 hc] at hPair2; exact lt_irrefl _ hPair2
  have c2 : w (a 2) = n746359 w a → w (a 0) = n746359 w a := fun h2 =>
    by_contra fun hc => by rw [hd' 2 0 h2 hc] at hNondeg9; exact lt_irrefl _ hNondeg9
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k => w (a k))
  have hk' : w (a k) = n746359 w a := hk.symm
  have hN : n746359 w a ≠ 0 := by
    intro h0
    have h4 := hPair2
    rw [h0, zero_pow (by norm_num)] at h4
    exact not_lt_zero h4
  by_cases h0 : w (a 0) = n746359 w a
  · obtain ⟨h1, h2⟩ := c0 h0
    have h3 : w (a 3) = n746359 w a := by
      by_contra hc
      have e : a 3 ^ 8 = a 2 ^ 8 - (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 + a 1 ^ 4) := by
        linear_combination heq
      have hS : w (a 0 ^ 4 + a 1 ^ 4) ≤ n746359 w a ^ 4 :=
        Valuation.map_add_le _ (by rw [map_pow, h0]) (by rw [map_pow, h1])
      have hpos : 0 < n746359 w a ^ 4 := zero_lt_iff.mpr (pow_ne_zero _ hN)
      have hUpper : w ((a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 + a 1 ^ 4)) < w (a 2 ^ 8) := by
        rw [map_mul, map_pow, h2, show n746359 w a ^ 8 = n746359 w a ^ 4 * n746359 w a ^ 4 by rw [← pow_add]]
        calc w (a 0 ^ 4 - a 1 ^ 4) * w (a 0 ^ 4 + a 1 ^ 4)
            ≤ w (a 0 ^ 4 - a 1 ^ 4) * n746359 w a ^ 4 := mul_le_mul' le_rfl hS
          _ < n746359 w a ^ 4 * n746359 w a ^ 4 := mul_lt_mul_of_pos_right hPair2 hpos
      have hMulLe33 := hlt 3 8 (by norm_num) hc
      rw [e, Valuation.map_sub_eq_of_lt_left _ hUpper, map_pow, h2] at hMulLe33
      exact lt_irrefl _ hMulLe33
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  · exfalso
    have n1 : w (a 1) ≠ n746359 w a := fun h => h0 (c1 h)
    have hFirstBound4 : w (a 2) ≠ n746359 w a := fun h => h0 (c2 h)
    have h3 : w (a 3) = n746359 w a := by
      fin_cases k
      · exact absurd hk' h0
      · exact absurd hk' n1
      · exact absurd hk' hFirstBound4
      · exact hk'
    have hPowZeroLtThree : w (a 0 ^ 8) < w (a 3 ^ 8) := by
      rw [map_pow w (a 3), h3]; exact hlt 0 8 (by norm_num) h0
    have hl : w (a 0 ^ 8 + a 3 ^ 8) = n746359 w a ^ 8 := by
      rw [Valuation.map_add_eq_of_lt_right _ hPowZeroLtThree, map_pow, h3]
    have hr : w (a 1 ^ 8 + a 2 ^ 8) < n746359 w a ^ 8 :=
      Valuation.map_add_lt _ (hlt 1 8 (by norm_num) n1) (hlt 2 8 (by norm_num) hFirstBound4)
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

theorem ext_min_val_lt {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1)
    (s : Bool) :
    o153732 D w (selectedColumn a (algebraMap K F z) (2, s)) =
      max (w (derivativeBracket D a 0 3)) (w (derivativeBracket D a 1 2)) / n746359 w a ^ 2 := by
  have hu : w (algebraMap K F z) = 1 :=
    val_zeta_eq_of w (by rw [← map_pow, hz, map_neg, map_one])
  have h21 : w (derivativeBracket D a 2 1) = w (derivativeBracket D a 1 2) := by
    rw [show derivativeBracket D a 2 1 = -derivativeBracket D a 1 2 by simp only [derivativeBracket]; ring, Valuation.map_neg]
  unfold o153732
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

theorem choice_min_bound (hCBound : Choice) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a)
    (ht : Top S a (algebraMap K F z) X)
    (hNondeg : ∀ i j, i ≠ j → max (S.projectedUnitValuation (a i)) (S.projectedUnitValuation (a j)) = n746359 S.projectedUnitValuation a)
    (h1 : S.projectedUnitValuation (a 0 ^ 4 - a 1 ^ 4) = n746359 S.projectedUnitValuation a ^ 4 ∧ S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) = n746359 S.projectedUnitValuation a ^ 4 ∧
      S.projectedUnitValuation (a 1 ^ 4 - a 2 ^ 4) = n746359 S.projectedUnitValuation a ^ 4)
    (e : F) (he : S.projectedUnitValuation e * n746359 S.projectedUnitValuation a ^ 8 = f670928 D S.projectedUnitValuation a ∧ ∀ i j, i ≠ j → S.projectedUnitValuation (a i) = n746359 S.projectedUnitValuation a →
      S.projectedUnitValuation (a j) = n746359 S.projectedUnitValuation a → S.projectedUnitValuation (a i ^ 8 + a j ^ 8) = n746359 S.projectedUnitValuation a ^ 8 ∧
        S.projectedUnitValuation (derivativeBracket D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.projectedUnitValuation a)
    (d : S.Dir) (s : Bool)
    (hr : IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (2, s)))
    (hon : S.w d (a 0 ^ 4 - a 1 ^ 4) < n746359 (S.w d) a ^ 4 ∧
      S.w d (a 0 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4 ∧ S.w d (a 1 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4)
    (hq : min (S.w d (a 0 ^ 4 - a 1 ^ 4)) (S.w d (a 0 ^ 4 - a 2 ^ 4)) ≤
      S.w d (a 1 ^ 4 - a 2 ^ 4)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hN : n746359 S.projectedUnitValuation a ≠ 0 := by
    intro h0
    have h' : S.projectedUnitValuation (a 0) ≤ 0 := by
      rw [← h0]; exact Finset.le_sup (f := fun k => S.projectedUnitValuation (a k)) (Finset.mem_univ 0)
    exact hs.ne 0 ((Valuation.zero_iff _).mp (le_antisymm h' zero_le))
  have htop := val_a_mul_lt (S.w d) a hs.eq hon
  obtain ⟨⟨i, j, hij, hi, hj⟩, ⟨k, l, hCeil, hk, hl⟩, ⟨m, n, hmn, hm, hn⟩⟩ :=
    val_a_mul_b_le S.projectedUnitValuation a hNondeg
  have hijNe : i ≠ j := by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hklNe : k ≠ l := by rcases hCeil with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hmnNe : m ≠ n := by rcases hmn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hL : ∀ x y, x ≠ y → S.projectedUnitValuation (a x) = n746359 S.projectedUnitValuation a → S.projectedUnitValuation (a y) = n746359 S.projectedUnitValuation a →
      S.w d (derivativeBracket D a x y) / n746359 (S.w d) a ^ 2 = S.w d e * S.w d (a x ^ 8 + a y ^ 8) := by
    intro x y hxy hx hy
    rw [← map_mul, ext_pow_val_le S a e he x y hxy hx hy d, map_div₀, map_mul, htop x,
      htop y, sq]
  have im_le_normSq : S.w d e * S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 ≤
      o153732 D (S.w d) (selectedColumn a (algebraMap K F z) (2, s)) := by
    rw [ext_min_val_lt D (S.w d) a z hz s,
      ← ext_sum_val_ne S a hs.eq hN h1.2.2 m n hmn d, ← hL m n hmnNe hm hn,
      div_eq_mul_inv, div_eq_mul_inv]
    refine mul_le_mul' ?_ le_rfl
    rcases hmn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact le_max_right _ _
    · exact le_max_left _ _
  have hMaxPairAux : ∀ x y, x ≠ y → S.projectedUnitValuation (a x) = n746359 S.projectedUnitValuation a → S.projectedUnitValuation (a y) = n746359 S.projectedUnitValuation a →
      S.w d e * S.w d (a x ^ 8 + a y ^ 8) ≤ f670928 D (S.w d) (selectedColumn a (algebraMap K F z) (2, s)) := by
    intro x y hxy hx hy
    rw [(ext_prod_val_lt D (S.w d) a z hz (2, s)).2, ← hL x y hxy hx hy]
    unfold f670928
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul' (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (derivativeBracket D a q.1 q.2))
      (Finset.mem_univ (x, y))) le_rfl
  have hP : S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 ≤
      f670928 D (S.w d) (selectedColumn a (algebraMap K F z) (2, s)) := by
    rw [← ext_sum_val_lt S a hs.eq hN h1.1 i j hij d]; exact hMaxPairAux i j hijNe hi hj
  have hR : S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 ≤
      f670928 D (S.w d) (selectedColumn a (algebraMap K F z) (2, s)) := by
    rw [← ext_sum_val_le_max S a hs.eq hN h1.2.1 k l hCeil d]; exact hMaxPairAux k l hklNe hk hl
  have hDataZ := (choice_pow_val_bound hCBound D S a z X hz hs ht d (2, s) hr).1
  have hNonzero : o153732 D (S.w d) (selectedColumn a (algebraMap K F z) (2, s)) *
      f670928 D (S.w d) (selectedColumn a (algebraMap K F z) (2, s)) ≤ X := by
    refine (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp (le_trans ?_ hDataZ)
    unfold primaryBoundSquared
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  obtain ⟨g1, g2⟩ := gamma_min_bound _ _ _ _ _ _ X hq im_le_normSq hP hR hNonzero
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

theorem choice_root_min_lt (hCBound : Choice) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a)
    (ht : Top S a (algebraMap K F z) X)
    (hNondeg : ∀ i j, i ≠ j → max (S.projectedUnitValuation (a i)) (S.projectedUnitValuation (a j)) = n746359 S.projectedUnitValuation a)
    (h1 : S.projectedUnitValuation (a 0 ^ 4 - a 1 ^ 4) = n746359 S.projectedUnitValuation a ^ 4 ∧ S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) = n746359 S.projectedUnitValuation a ^ 4 ∧
      S.projectedUnitValuation (a 1 ^ 4 - a 2 ^ 4) = n746359 S.projectedUnitValuation a ^ 4)
    (e : F) (he : S.projectedUnitValuation e * n746359 S.projectedUnitValuation a ^ 8 = f670928 D S.projectedUnitValuation a ∧ ∀ i j, i ≠ j → S.projectedUnitValuation (a i) = n746359 S.projectedUnitValuation a →
      S.projectedUnitValuation (a j) = n746359 S.projectedUnitValuation a → S.projectedUnitValuation (a i ^ 8 + a j ^ 8) = n746359 S.projectedUnitValuation a ^ 8 ∧
        S.projectedUnitValuation (derivativeBracket D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.projectedUnitValuation a)
    (d : S.Dir) (s : Bool)
    (hr : IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (2, s)))
    (hon : S.w d (a 0 ^ 4 - a 1 ^ 4) < n746359 (S.w d) a ^ 4 ∧
      S.w d (a 0 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4 ∧ S.w d (a 1 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4)
    (hH : ¬ min (S.w d (a 0 ^ 4 - a 1 ^ 4)) (S.w d (a 0 ^ 4 - a 2 ^ 4)) ≤
      S.w d (a 1 ^ 4 - a 2 ^ 4) →
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  by_cases hq : min (S.w d (a 0 ^ 4 - a 1 ^ 4)) (S.w d (a 0 ^ 4 - a 2 ^ 4)) ≤
      S.w d (a 1 ^ 4 - a 2 ^ 4)
  · exact choice_min_bound hCBound D S a z X hz hs ht hNondeg h1 e he d s hr hon hq
  · exact val_a_min_le (S.w d) a e X hq (hH hq)

theorem choice_root_min_le (hCBound : Choice) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a)
    (ht : Top S a (algebraMap K F z) X) (d : S.Dir) (s : Bool)
    (hr : IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (2, s)))
    (hc : ¬ e721402 (S.w d) (selectedColumn a (algebraMap K F z) (2, s)) < 1) :
    S.w d (weightedSymbol D (S.δ d) (selectedColumn a (algebraMap K F z) (2, s))) ≤ X := by
  have hDataZ := (choice_pow_val_bound hCBound D S a z X hz hs ht d (2, s) hr).1
  have hR := hr
  unfold IsAdmissibleBlock at hR
  rw [if_neg hc] at hR
  have hnb : o097893 (S.w d) (selectedColumn a (algebraMap K F z) (2, s)) <
      e721402 (S.w d) (selectedColumn a (algebraMap K F z) (2, s)) ^ 8 :=
    lt_of_lt_of_le hR.2.1 (one_le_pow_of_one_le' (not_lt.mp hc) 8)
  refine (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp (le_trans ?_ hDataZ)
  unfold primaryBoundSquared
  rw [if_pos hnb]
  exact le_max_right _ _

theorem ext_min_root_le {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) : IsApproximateDerivation2 2 S.projectedUnitValuation (S.δ d) := by
  obtain ⟨φ, hφ⟩ := S.compat d
  have A := S.alpha_grade_zero_projection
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
  have hLt : w ζ = 1 := by
    have hMulLe33 : w ζ ^ 8 = 1 := by rw [← map_pow, hζ, Valuation.map_neg, map_one]
    rcases lt_trichotomy (w ζ) 1 with h | h | h
    · exact absurd hMulLe33 (ne_of_lt (pow_lt_one₀ zero_le h (by norm_num)))
    · exact h
    · exact absurd hMulLe33 (ne_of_gt (one_lt_pow₀ h (by norm_num)))
  have hx2 : w (x ^ 2 - 1) < 1 :=
    val_t_lt_one w (x ^ 2) h2 (by rw [map_pow, hx1, one_pow])
      (by rw [← pow_mul]; exact hx)
  have hxx : w (x - 1) < 1 := val_t_lt_one w x h2 (le_of_eq hx1) hx2
  have hZetaPowEight : w (ζ ^ 8 - 1) < 1 := by
    rw [hζ, show (-1 : F) - 1 = -2 by ring, Valuation.map_neg]; exact h2
  have hzAux9 : w (ζ ^ 4 - 1) < 1 :=
    val_t_lt_one w (ζ ^ 4) h2 (by rw [map_pow, hLt, one_pow])
      (by rw [← pow_mul]; exact hZetaPowEight)
  have hz2 : w (ζ ^ 2 - 1) < 1 :=
    val_t_lt_one w (ζ ^ 2) h2 (by rw [map_pow, hLt, one_pow])
      (by rw [← pow_mul]; exact hzAux9)
  have hzAux : w (ζ - 1) < 1 := val_t_lt_one w ζ h2 (le_of_eq hLt) hz2
  have e : ζ * x - 1 = ζ * (x - 1) + (ζ - 1) := by ring
  rw [e]
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ hzAux)
  rw [map_mul, hLt, one_mul]
  exact hxx

theorem ext_zeta_sub_lt {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (B h L g : F) (h2 : (2 : F) ≠ 0) (hh : h ≠ 0) (hg0 : g ≠ 0)
    (hKey : D g = 8 * B ^ 7 * D B) (hL : D h = L * h) :
    g * L * symbol D δ g h / 2 = L * (L * (B ^ 4 - 1) +
      L * (δ g / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) + 4 * B ^ 8 * symbol D δ B h) := by
  unfold symbol
  rw [hKey, hL]
  field_simp
  ring

theorem ext_zeta_sub_le {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1)
    (hDerivAlg : D ζ = 0) (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hNonzero : ∀ i, a i ≠ 0)
    (hbe : a 0 ^ 8 + a 3 ^ 8 ≠ 0) (htwo : (2 : F) ≠ 0) :
    weightedSymbol D δ (selectedColumn a ζ (2, false)) = (a 1 / a 3) ^ 4 * ((derivativeBracket D a 1 3 / (a 1 * a 3)) *
      ((derivativeBracket D a 1 3 / (a 1 * a 3)) * ((ζ * a 2 / a 1) ^ 4 - 1) +
        (derivativeBracket D a 1 3 / (a 1 * a 3)) * (δ ((ζ * a 2 / a 1) ^ 8 - 1) / 2 -
          4 * (ζ * a 2 / a 1) ^ 7 * δ (ζ * a 2 / a 1) - ((ζ * a 2 / a 1) ^ 4 - 1)) +
        4 * (ζ * a 2 / a 1) ^ 8 * symbol D δ (ζ * a 2 / a 1) (a 3 / a 1))) := by
  have hZeta : ζ ≠ 0 := by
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
    refine div_ne_zero ?_ (pow_ne_zero _ (mul_ne_zero hZeta h1))
    rw [mul_pow, hζ]
    intro hc0; apply hbe; linear_combination hc0
  have hB : ζ * a 2 / a 1 ≠ 0 := div_ne_zero (mul_ne_zero hZeta h2) h1
  have hKey : D ((ζ * a 2 / a 1) ^ 8 - 1) =
      8 * (ζ * a 2 / a 1) ^ 7 * D (ζ * a 2 / a 1) := by
    rw [map_sub, Derivation.leibniz_pow, Derivation.map_one_eq_zero]
    simp only [nsmul_eq_mul, smul_eq_mul, sub_zero]
    push_cast
    ring
  have hL : D (a 3 / a 1) = (derivativeBracket D a 1 3 / (a 1 * a 3)) * (a 3 / a 1) := by
    rw [Derivation.leibniz_div]
    simp only [derivativeBracket, smul_eq_mul]
    field_simp
  have hs := ext_zeta_sub_lt D δ (ζ * a 2 / a 1) (a 3 / a 1)
    (derivativeBracket D a 1 3 / (a 1 * a 3)) _ htwo (div_ne_zero h3 h1) hg0 hKey hL
  rw [← hs, hc]
  simp only [weightedSymbol, octicDifference, lam, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_three, Matrix.tail_cons]
  rw [hg, hh]
  have hLabelBound : derivativeBracket D ![a 0, ζ * a 3, a 2, ζ * a 1] 3 1 = ζ ^ 2 * derivativeBracket D a 1 3 := by
    simp [derivativeBracket, Derivation.leibniz, hDerivAlg]
    ring
  rw [hLabelBound]
  generalize symbol D δ ((ζ * a 2 / a 1) ^ 8 - 1) (a 3 / a 1) = S
  field_simp
  rw [hζ]
  linear_combination (derivativeBracket D a 1 3 * S) * heq

theorem height_zeta_bound (hHeightEstimates : DyadicOcticApproximationBounds) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : IsApproximateDerivation2 2 w δ) (ζ : F) (hζ : ζ ^ 8 = -1) : w (4 * δ ζ - ζ ^ 5) ≤ w 2 := by
  have htwo : (2 : F) ≠ 0 := by
    have e : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
    rw [e]
    exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
  have hLt : w ζ = 1 := by
    have hMulLe33 : w ζ ^ 8 = 1 := by rw [← map_pow, hζ, Valuation.map_neg, map_one]
    rcases lt_trichotomy (w ζ) 1 with h | h | h
    · exact absurd hMulLe33 (ne_of_lt (pow_lt_one₀ zero_le h (by norm_num)))
    · exact h
    · exact absurd hMulLe33 (ne_of_gt (one_lt_pow₀ h (by norm_num)))
  have hN : n746359 w ![1, 0, 0, ζ] = 1 := by
    unfold n746359
    refine le_antisymm (Finset.sup_le fun i _ => ?_) ?_
    · fin_cases i <;> simp [hLt]
    · have := Finset.le_sup (f := fun i => w (![1, 0, 0, ζ] i)) (Finset.mem_univ 0)
      simpa using this
  obtain ⟨hA, -⟩ := hHeightEstimates K F w δ h2 hap
  have hT := hA ![1, 0, 0, ζ] (by simp [hζ])
  simp only [hN, one_pow, mul_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons] at hT
  have hBasicBound : w (δ 1) ≤ w 2 := by
    have m := hap.mul 1 1
    simp only [mul_one, one_mul, map_one] at m
    rw [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at m
    push_cast at m
    exact m
  have hFourth4 : w 4 ≤ 1 := by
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
  · rw [map_mul, Valuation.map_neg, hLt, one_mul]
    exact hT
  · rw [map_mul, map_mul, hLt, mul_one]
    calc w 4 * w (δ 1) ≤ 1 * w 2 := mul_le_mul' hFourth4 hBasicBound
      _ = w 2 := one_mul _

theorem val_unit_eq_one {F : Type} [Field F] (w : Valuation F Γ) (u v : F)
    (h2 : w 2 < 1) (h : w (u ^ 2 - v ^ 2) < w v ^ 2) : w (u - v) < w v := by
  by_contra hc
  have hc' : w v ≤ w (u - v) := not_lt.mp hc
  have hNz2 : w v ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at h
    exact not_lt_zero h
  have hpos : 0 < w (u - v) := lt_of_lt_of_le (zero_lt_iff.mpr hNz2) hc'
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

theorem ext_unit_val_le {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a b : Fin 4 → F) :
    deletedRowDerivativeMinor D a b 0 = b 1 * derivativeBracket D a 2 3 - b 2 * derivativeBracket D a 1 3 + b 3 * derivativeBracket D a 1 2 := by
  unfold deletedRowDerivativeMinor derivativeBracket
  rw [Matrix.det_fin_three]
  simp [Fin.succAbove]
  ring

theorem ext_unit_val_lt {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (h1 : a 1 ≠ 0) (h2 : a 2 ≠ 0)
    (h3 : a 3 ≠ 0) :
    symbol D δ (a 2 / a 1) (a 3 / a 1) + deletedRowDerivativeMinor D a (δ ∘ a) 0 / (a 1 * a 2 * a 3) =
      ((δ (a 3) - a 3 / a 1 * δ (a 1) - a 1 * δ (a 3 / a 1)) * derivativeBracket D a 1 2 -
        (δ (a 2) - a 2 / a 1 * δ (a 1) - a 1 * δ (a 2 / a 1)) * derivativeBracket D a 1 3) /
        (a 1 * a 2 * a 3) := by
  rw [ext_unit_val_le]
  unfold symbol
  simp only [Function.comp, derivativeBracket]
  rw [Derivation.leibniz_div, Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp
  ring

theorem ext_unit_mul_val {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (a : Fin 4 → F) (N T : Γ)
    (hN : ∀ i, S.projectedUnitValuation (a i) = N) (hNBound : N ≠ 0) (hT0 : T ≠ 0)
    (hLabelBound : ∀ i j, S.projectedUnitValuation (derivativeBracket D a i j) ≤ T * N ^ 2) :
    S.projectedUnitValuation (4 * symbol D (S.δ d) (a 2 / a 1) (a 3 / a 1) +
      m768693 D S.δ0 a 0 / (a 1 * a 2 * a 3)) < T := by
  have c2 : ((2 : ℕ) : F) = 2 := by norm_num
  have ha : ∀ i, a i ≠ 0 := fun i h0 => hNBound (by rw [← hN i, h0, map_zero])
  have h1 := ha 1
  have h2 := ha 2
  have h3 := ha 3
  obtain ⟨φ, hφ⟩ := S.compat d
  have A := ext_min_root_le S d
  have key : 4 * symbol D (S.δ d) (a 2 / a 1) (a 3 / a 1) + m768693 D S.δ0 a 0 / (a 1 * a 2 * a 3) =
      4 * (((S.δ d (a 3) - a 3 / a 1 * S.δ d (a 1) - a 1 * S.δ d (a 3 / a 1)) * derivativeBracket D a 1 2 -
        (S.δ d (a 2) - a 2 / a 1 * S.δ d (a 1) - a 1 * S.δ d (a 2 / a 1)) * derivativeBracket D a 1 3) -
        ((S.δ d (a 1) - S.δ0 (a 1) - φ * D (a 1)) * derivativeBracket D a 2 3 -
          (S.δ d (a 2) - S.δ0 (a 2) - φ * D (a 2)) * derivativeBracket D a 1 3 +
          (S.δ d (a 3) - S.δ0 (a 3) - φ * D (a 3)) * derivativeBracket D a 1 2)) / (a 1 * a 2 * a 3) := by
    have hs := ext_unit_val_lt D (S.δ d) a h1 h2 h3
    rw [ext_unit_val_le] at hs
    have e1 := eq_sub_of_add_eq hs
    unfold m768693
    rw [ext_unit_val_le, e1]
    simp only [Function.comp, derivativeBracket]
    field_simp
    ring
  have hWeightAux4 : S.projectedUnitValuation 2 < 1 := by
    have := S.small
    rwa [c2] at this
  have hq : ∀ i, S.projectedUnitValuation (a i / a 1) = 1 := fun i => by rw [map_div₀, hN, hN, div_self hNBound]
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
    exact mul_le_mul' hu (hLabelBound i j)
  have hB := Valuation.map_sub_le _
    (Valuation.map_sub_le _ (hp _ 1 2 (hex 3)) (hp _ 1 3 (hex 2)))
    (Valuation.map_add_le _ (Valuation.map_sub_le _ (hp _ 2 3 (hE 1)) (hp _ 1 3 (hE 2)))
      (hp _ 1 2 (hE 3)))
  have h4 : S.projectedUnitValuation 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mul_le_one' hWeightAux4.le hWeightAux4.le
  have hNCubeLe : N * N * N ≠ 0 := mul_ne_zero (mul_ne_zero hNBound hNBound) hNBound
  rw [key, map_div₀, map_mul, map_mul, map_mul, hN 1, hN 2, hN 3]
  calc _ ≤ 1 * (S.projectedUnitValuation 2 * N * (T * N ^ 2)) / (N * N * N) := by
        rw [div_eq_mul_inv _ (N * N * N), div_eq_mul_inv _ (N * N * N)]
        exact mul_le_mul' (mul_le_mul' h4 hB) le_rfl
    _ = S.projectedUnitValuation 2 * T := by
        rw [one_mul, div_eq_mul_inv, show S.projectedUnitValuation 2 * N * (T * N ^ 2) = S.projectedUnitValuation 2 * T * (N * N * N) by
          simp only [pow_two]; ac_rfl, mul_inv_cancel_right₀ hNCubeLe]
    _ < T := mul_lt_of_lt_one_left (zero_lt_iff.mpr hT0) hWeightAux4

theorem ext_unit_pow_val {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (a : Fin 4 → F) (e : F) (N T : Γ)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hN : ∀ i, S.projectedUnitValuation (a i) = N) (hNBound : N ≠ 0) (hT : S.projectedUnitValuation e * N ^ 8 = T) (hT0 : T ≠ 0)
    (hLabelBound : ∀ i j, S.projectedUnitValuation (derivativeBracket D a i j) ≤ T * N ^ 2)
    (h13 : S.projectedUnitValuation (derivativeBracket D a 1 3 / (a 1 * a 3) - e * (a 1 ^ 8 + a 3 ^ 8)) < T)
    (h23 : S.projectedUnitValuation (derivativeBracket D a 2 3 / (a 2 * a 3) - e * (a 2 ^ 8 + a 3 ^ 8)) < T)
    (hm : S.projectedUnitValuation (m768693 D S.δ0 a 0) ≤ T * N ^ 3)
    (hUnit : S.projectedUnitValuation (m768693 D S.δ0 a 0 ^ 2 + a 1 * a 2 * derivativeBracket D a 1 3 * derivativeBracket D a 2 3) ≤
      S.projectedUnitValuation 2 * T ^ 2 * N ^ 6) :
    S.projectedUnitValuation ((derivativeBracket D a 1 3 / (a 1 * a 3) + 4 * symbol D (S.δ d) (a 2 / a 1) (a 3 / a 1)) ^ 2 -
      (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ^ 2) < T ^ 2 := by
  have h2 : S.projectedUnitValuation 2 < 1 := by
    have := S.small
    exact_mod_cast this
  have hpos : 0 < T := zero_lt_iff.mpr hT0
  have hpBound : 0 < N := zero_lt_iff.mpr hNBound
  have hNonzero : ∀ i, a i ≠ 0 := fun i h0 => hNBound (by rw [← hN i, h0, map_zero])
  have hs := ext_unit_mul_val S d a N T hN hNBound hT0 hLabelBound
  have hsub : ∀ x y : F, ∀ g : Γ, S.projectedUnitValuation x < g → S.projectedUnitValuation y < g → S.projectedUnitValuation (x - y) < g :=
    fun x y g hx hy => by
      rw [sub_eq_add_neg]; exact Valuation.map_add_lt _ hx (by rwa [Valuation.map_neg])
  have hml : ∀ x y : F, S.projectedUnitValuation x ≤ T → S.projectedUnitValuation y < T → S.projectedUnitValuation (x * y) < T ^ 2 := fun x y hx hy => by
    rw [map_mul, sq]
    calc S.projectedUnitValuation x * S.projectedUnitValuation y ≤ T * S.projectedUnitValuation y := mul_le_mul' hx le_rfl
      _ < T * T := mul_lt_mul_of_pos_left hy hpos
  have hOneLe3 : ∀ x y : F, S.projectedUnitValuation x < T → S.projectedUnitValuation y ≤ T → S.projectedUnitValuation (x * y) < T ^ 2 := fun x y hx hy => by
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
  have hNCubeLe : S.projectedUnitValuation (a 1 * a 2 * a 3) = N ^ 3 := by
    rw [map_mul, map_mul, hN, hN, hN, pow_succ, pow_two]
  have hMBound : S.projectedUnitValuation (m768693 D S.δ0 a 0 / (a 1 * a 2 * a 3)) ≤ T := by
    rw [map_div₀, hNCubeLe]
    exact (div_le_iff₀ (pow_pos hpBound 3)).mpr hm
  have hn : S.projectedUnitValuation ((m768693 D S.δ0 a 0 / (a 1 * a 2 * a 3)) ^ 2 +
      derivativeBracket D a 1 3 / (a 1 * a 3) * (derivativeBracket D a 2 3 / (a 2 * a 3))) ≤ S.projectedUnitValuation 2 * T ^ 2 := by
    have e1 : (m768693 D S.δ0 a 0 / (a 1 * a 2 * a 3)) ^ 2 +
        derivativeBracket D a 1 3 / (a 1 * a 3) * (derivativeBracket D a 2 3 / (a 2 * a 3)) =
        (m768693 D S.δ0 a 0 ^ 2 + a 1 * a 2 * derivativeBracket D a 1 3 * derivativeBracket D a 2 3) / (a 1 * a 2 * a 3) ^ 2 := by
      have := hNonzero 1; have := hNonzero 2; have := hNonzero 3
      field_simp
    rw [e1, map_div₀, map_pow, hNCubeLe, ← pow_mul]
    exact (div_le_iff₀ (pow_pos hpBound _)).mpr hUnit
  have h4 : ∀ i j, S.projectedUnitValuation (a i ^ 4 - a j ^ 4) ≤ N ^ 4 := fun i j =>
    Valuation.map_sub_le _ (le_of_eq (hp i 4)) (le_of_eq (hp j 4))
  have hFourLe2 : ∀ i j, S.projectedUnitValuation (a i ^ 4 * a j ^ 4) ≤ N ^ 8 := fun i j => by
    rw [map_mul, hp, hp, ← pow_add]
  have hc1 : S.projectedUnitValuation (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) ≤ N ^ 8 :=
    Valuation.map_add_le _ (Valuation.map_sub_le _ (le_of_eq (hp 1 8)) (le_of_eq (hp 0 8)))
      (hFourLe2 0 2)
  have hcBound3 : S.projectedUnitValuation (a 1 ^ 4 * a 2 ^ 4 - a 2 ^ 8) ≤ N ^ 8 :=
    Valuation.map_sub_le _ (hFourLe2 1 2) (le_of_eq (hp 2 8))
  have hsq : ∀ i j, S.projectedUnitValuation ((a i ^ 4 - a j ^ 4) ^ 2) ≤ N ^ 8 := fun i j => by
    rw [map_pow, show (8 : ℕ) = 4 * 2 from rfl, pow_mul]
    exact pow_le_pow_left' (h4 i j) 2
  have h21 : S.projectedUnitValuation 2 ≤ 1 := le_of_lt h2
  have hc : S.projectedUnitValuation ((a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4) ^ 2 +
      (a 1 ^ 4 * a 2 ^ 4 - a 2 ^ 8) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 +
      2 * (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) * (a 1 ^ 4 * a 2 ^ 4 - a 2 ^ 8)) ≤ N ^ 16 := by
    have hSixteenEq : N ^ 16 = N ^ 8 * N ^ 8 := by rw [← pow_add]
    refine Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_
    · rw [map_mul, hSixteenEq]; exact mul_le_mul' hc1 (hsq 1 2)
    · rw [map_mul, hSixteenEq]; exact mul_le_mul' hcBound3 (hsq 0 2)
    · rw [map_mul, map_mul, hSixteenEq]
      calc S.projectedUnitValuation 2 * S.projectedUnitValuation (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) *
            S.projectedUnitValuation (a 1 ^ 4 * a 2 ^ 4 - a 2 ^ 8) ≤ 1 * N ^ 8 * N ^ 8 :=
            mul_le_mul' (mul_le_mul' h21 hc1) hcBound3
        _ = N ^ 8 * N ^ 8 := by rw [one_mul]
  set L := derivativeBracket D a 1 3 / (a 1 * a 3) with hLDef
  set l23 := derivativeBracket D a 2 3 / (a 2 * a 3) with hl23Def
  set M0 := m768693 D S.δ0 a 0 / (a 1 * a 2 * a 3) with hMZeroDef3
  set hyPolar := 4 * symbol D (S.δ d) (a 2 / a 1) (a 3 / a 1) with hsy
  set c : F := (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4) ^ 2 +
      (a 1 ^ 4 * a 2 ^ 4 - a 2 ^ 8) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 +
      2 * (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) * (a 1 ^ 4 * a 2 ^ 4 - a 2 ^ 8) with hcEq
  have key : (L + hyPolar) ^ 2 - (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ^ 2 =
      e ^ 2 * (2 * c) + e * (a 1 ^ 8 + a 3 ^ 8) * ((L - e * (a 1 ^ 8 + a 3 ^ 8)) -
        (l23 - e * (a 2 ^ 8 + a 3 ^ 8))) +
      (L - e * (a 1 ^ 8 + a 3 ^ 8)) * (L - l23) + (M0 ^ 2 + L * l23) + (-(2 * L * M0)) +
      (hyPolar + M0) * (2 * (L - M0) + (hyPolar + M0)) := by
    rw [hcEq]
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
  · exact hOneLe3 _ _ h13 (Valuation.map_sub_le _ hL hL23Le)
  · exact lt_of_le_of_lt hn (mul_lt_of_lt_one_left (pow_pos hpos 2) h2)
  · rw [Valuation.map_neg, map_mul, map_mul, sq]
    calc S.projectedUnitValuation 2 * S.projectedUnitValuation L * S.projectedUnitValuation M0 ≤ S.projectedUnitValuation 2 * T * T := mul_le_mul' (mul_le_mul' le_rfl hL) hMBound
      _ = S.projectedUnitValuation 2 * (T * T) := mul_assoc _ _ _
      _ < T * T := mul_lt_of_lt_one_left (mul_pos hpos hpos) h2
  · refine hOneLe3 _ _ hs (Valuation.map_add_le _ ?_ (le_of_lt hs))
    rw [map_mul]
    calc S.projectedUnitValuation 2 * S.projectedUnitValuation (L - M0) ≤ 1 * T := mul_le_mul' h21 (Valuation.map_sub_le _ hL hMBound)
      _ = T := one_mul _

theorem ext_unit_root_val {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hζ : ζ ≠ 0) (hDerivAlg : D ζ = 0)
    (h1 : a 1 ≠ 0) (h2 : a 2 ≠ 0) (h3 : a 3 ≠ 0) :
    symbol D δ (ζ * a 2 / a 1) (a 3 / a 1) - symbol D δ (a 2 / a 1) (a 3 / a 1) =
      (δ (ζ * a 2 / a 1) / (ζ * a 2 / a 1) - δ (a 2 / a 1) / (a 2 / a 1)) *
        (derivativeBracket D a 1 3 / (a 1 * a 3)) := by
  unfold symbol
  have hB : D (ζ * a 2 / a 1) = ζ * D (a 2 / a 1) := by
    rw [mul_div_assoc, Derivation.leibniz, hDerivAlg, smul_eq_mul, smul_eq_mul]
    ring
  have hh : D (a 3 / a 1) = derivativeBracket D a 1 3 / (a 1 * a 3) * (a 3 / a 1) := by
    rw [Derivation.leibniz_div]
    simp only [derivativeBracket, smul_eq_mul]
    field_simp
  rw [hB, hh]
  field_simp
  ring

theorem height_unit_bound (hHeightEstimates : DyadicOcticApproximationBounds) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir)
    (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1) (e : F) (N T boxTensor : Γ)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hNonzero : ∀ i, a i ≠ 0)
    (hbe : a 0 ^ 8 + a 3 ^ 8 ≠ 0)
    (hN : ∀ i, S.projectedUnitValuation (a i) = N) (hNBound : N ≠ 0) (hT : S.projectedUnitValuation e * N ^ 8 = T) (hT0 : T ≠ 0)
    (hLabelBound : ∀ i j, S.projectedUnitValuation (derivativeBracket D a i j) ≤ T * N ^ 2)
    (h13 : S.projectedUnitValuation (derivativeBracket D a 1 3 / (a 1 * a 3) - e * (a 1 ^ 8 + a 3 ^ 8)) < T)
    (hu2 : S.projectedUnitValuation ((derivativeBracket D a 1 3 / (a 1 * a 3) + 4 * symbol D (S.δ d) (a 2 / a 1) (a 3 / a 1)) ^ 2 -
      (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ^ 2) < T ^ 2)
    (hR : S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) = N ^ 4) (hQ : S.projectedUnitValuation (a 1 ^ 4 - a 2 ^ 4) = N ^ 4)
    (hd : ∀ i, S.w d (a i) = boxTensor) (hRAux : S.w d (a 0 ^ 4 - a 2 ^ 4) < boxTensor ^ 4)
    (hQAux : S.w d (a 1 ^ 4 - a 2 ^ 4) < boxTensor ^ 4) :
    S.w d (weightedSymbol D (S.δ d) (selectedColumn a (algebraMap K F z) (2, false))) =
      S.w d (e ^ 2 * (a 0 ^ 4 - a 2 ^ 4) ^ 3 * (a 1 ^ 4 - a 2 ^ 4)) := by
  have hz8 : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hDerivAlg : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have htwo : (2 : F) ≠ 0 := by
    have e2 : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
    rw [e2]
    exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
  rw [ext_zeta_sub_le D (S.δ d) a _ hz8 hDerivAlg heq hNonzero hbe htwo]
  generalize algebraMap K F z = ζ at hz8 hDerivAlg ⊢
  have hZeta : ζ ≠ 0 := by
    intro h0
    rw [h0] at hz8
    norm_num at hz8
  have h0 := hNonzero 0
  have h1 := hNonzero 1
  have h2 := hNonzero 2
  have h3 := hNonzero 3
  have hTwoPow : S.w d 2 < 1 := ext_pow_val_eq S d
  have hPow20 : S.projectedUnitValuation 2 < 1 := by
    have := S.small
    exact_mod_cast this
  have hCardLog : S.w d 4 ≤ S.w d 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mul_le_of_le_one_left' (le_of_lt hTwoPow)
  have hExtZetaUnit : S.w d ζ = 1 := val_zeta_eq_of (S.w d) hz8
  have hBaseZetaUnit : S.projectedUnitValuation ζ = 1 := val_zeta_eq_of S.projectedUnitValuation hz8
  have hNPos11 : boxTensor ≠ 0 := by
    rw [← hd 1]
    exact (Valuation.ne_zero_iff _).mpr h1
  have hzAux9 : S.projectedUnitValuation (ζ ^ 4 - 1) < 1 := by
    have hZetaPowEight : S.projectedUnitValuation ((ζ ^ 4) ^ 2 - 1) < 1 := by
      rw [← pow_mul, hz8, show (-1 : F) - 1 = -2 by ring, Valuation.map_neg]
      exact hPow20
    exact val_t_lt_one S.projectedUnitValuation (ζ ^ 4) hPow20 (by rw [map_pow, hBaseZetaUnit, one_pow]) hZetaPowEight
  have hTPos : (0 : Γ) < T := zero_lt_iff.mpr hT0
  have he0 : e ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_mul] at hT
    exact hT0 hT.symm
  have hRBound : a 0 ^ 4 - a 2 ^ 4 ≠ 0 := by
    intro h
    rw [h, map_zero] at hR
    exact pow_ne_zero 4 hNBound hR.symm
  have hQNonneg : a 1 ^ 4 - a 2 ^ 4 ≠ 0 := by
    intro h
    rw [h, map_zero] at hQ
    exact pow_ne_zero 4 hNBound hQ.symm
  have hNz2 : S.projectedUnitValuation (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) = T := by
    rw [map_mul, map_mul, hR, hQ, ← hT, mul_assoc, ← pow_add]
  have hvPos : (0 : Γ) < S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) :=
    zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (mul_ne_zero (mul_ne_zero he0 hRBound) hQNonneg))
  have hu : S.w d (derivativeBracket D a 1 3 / (a 1 * a 3) + 4 * symbol D (S.δ d) (a 2 / a 1) (a 3 / a 1)) =
      S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := by
    refine charP_pow_val_le S ?_ d
    refine val_unit_eq_one S.projectedUnitValuation _ _ hPow20 ?_
    rw [hNz2]
    exact hu2
  have hPowerUpper2 : S.projectedUnitValuation (a 1 ^ 8 + a 3 ^ 8) ≤ N ^ 8 :=
    Valuation.map_add_le _ (le_of_eq (by rw [map_pow, hN])) (le_of_eq (by rw [map_pow, hN]))
  have hLBound : S.projectedUnitValuation (derivativeBracket D a 1 3 / (a 1 * a 3)) ≤ T := by
    have e1 : derivativeBracket D a 1 3 / (a 1 * a 3) = (derivativeBracket D a 1 3 / (a 1 * a 3) - e * (a 1 ^ 8 + a 3 ^ 8)) +
        e * (a 1 ^ 8 + a 3 ^ 8) := by ring
    rw [e1]
    refine Valuation.map_add_le _ (le_of_lt h13) ?_
    rw [map_mul, ← hT]
    exact mul_le_mul' le_rfl hPowerUpper2
  have hvProp : S.w d (derivativeBracket D a 1 3 / (a 1 * a 3)) = S.w d (e * (a 0 ^ 4 - a 2 ^ 4) ^ 2) := by
    refine charP_pow_val_le S ?_ d
    have hSqBound : S.projectedUnitValuation (e * (a 0 ^ 4 - a 2 ^ 4) ^ 2) = T := by
      rw [map_mul, map_pow, hR, ← pow_mul, ← hT]
    rw [hSqBound]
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
      _ < T := by rw [hT]; exact mul_lt_of_lt_one_left hTPos hPow20
  have hTwoLogLe : S.w d (2 * (derivativeBracket D a 1 3 / (a 1 * a 3))) <
      S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := by
    refine charP_pow_val_lt S ?_ d
    rw [hNz2, map_mul]
    calc S.projectedUnitValuation 2 * S.projectedUnitValuation (derivativeBracket D a 1 3 / (a 1 * a 3)) ≤ S.projectedUnitValuation 2 * T := mul_le_mul' le_rfl hLBound
      _ < T := mul_lt_of_lt_one_left hTPos hPow20
  have hLAux9 : S.w d ((ζ ^ 4 - 1) * (derivativeBracket D a 1 3 / (a 1 * a 3))) <
      S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := by
    refine charP_pow_val_lt S ?_ d
    rw [hNz2, map_mul]
    calc S.projectedUnitValuation (ζ ^ 4 - 1) * S.projectedUnitValuation (derivativeBracket D a 1 3 / (a 1 * a 3)) ≤ S.projectedUnitValuation (ζ ^ 4 - 1) * T :=
          mul_le_mul' le_rfl hLBound
      _ < T := mul_lt_of_lt_one_left hTPos hzAux9
  have hOff2 : ∀ g : F, S.w d g < boxTensor ^ 4 → S.w d (g / a 1 ^ 4) < 1 := fun g hg => by
    rw [map_div₀, map_pow, hd 1]
    exact (div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero 4 hNPos11))).mpr hg
  have hRs := hOff2 _ hRAux
  have hQs := hOff2 _ hQAux
  have hMatVec : S.w d (ζ * a 2 / a 1) = 1 := by
    rw [map_div₀, map_mul, hExtZetaUnit, hd, hd, one_mul, div_self hNPos11]
  have hFactorEq13 : ∀ t : F, S.w d t < 1 → S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4) * t) <
      S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := fun t ht => by
    rw [map_mul]
    exact mul_lt_of_lt_one_right hvPos ht
  have hq4 : S.w d ((ζ * a 2 / a 1) ^ 4 - 1) =
      S.w d (-(ζ ^ 4) * ((a 1 ^ 4 - a 2 ^ 4) / a 1 ^ 4)) := by
    refine charP_pow_val_le S ?_ d
    have e1 : (ζ * a 2 / a 1) ^ 4 - 1 - -(ζ ^ 4) * ((a 1 ^ 4 - a 2 ^ 4) / a 1 ^ 4) = ζ ^ 4 - 1 := by
      field_simp
      ring
    rw [e1, map_mul, Valuation.map_neg, map_pow, hBaseZetaUnit, one_pow, one_mul, map_div₀, hQ, map_pow,
      hN, div_self (pow_ne_zero 4 hNBound)]
    exact hzAux9
  have hT1 : S.w d ((derivativeBracket D a 1 3 / (a 1 * a 3)) * ((ζ * a 2 / a 1) ^ 4 - 1)) <
      S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := by
    rw [map_mul, hvProp, hq4, ← map_mul]
    have e1 : e * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (-(ζ ^ 4) * ((a 1 ^ 4 - a 2 ^ 4) / a 1 ^ 4)) =
        e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4) *
          (-(ζ ^ 4) * ((a 0 ^ 4 - a 2 ^ 4) / a 1 ^ 4)) := by
      ring
    rw [e1]
    refine hFactorEq13 _ ?_
    rw [map_mul, Valuation.map_neg, map_pow, hExtZetaUnit, one_pow, one_mul]
    exact hRs
  have hxBound : S.w d ((a 2 / a 1) ^ 4 - 1) < 1 := by
    have e1 : (a 2 / a 1) ^ 4 - 1 = -((a 1 ^ 4 - a 2 ^ 4) / a 1 ^ 4) := by
      field_simp
      ring
    rw [e1, Valuation.map_neg]
    exact hQs
  have hB5 : S.w d (ζ * a 2 / a 1 - 1) < 1 := by
    rw [mul_div_assoc]
    exact val_zeta_sub_one (S.w d) ζ (a 2 / a 1) hTwoPow hz8 hxBound
  have hE := (hHeightEstimates K F (S.w d) (S.δ d) hTwoPow (S.ap d)).2 (ζ * a 2 / a 1) hB5
  have hEightBound : S.w d ((ζ * a 2 / a 1) ^ 8 - 1) = S.w d (((a 1 ^ 4 - a 2 ^ 4) / a 1 ^ 4) ^ 2) := by
    refine charP_pow_val_le S ?_ d
    have e1 : (ζ * a 2 / a 1) ^ 8 - 1 - ((a 1 ^ 4 - a 2 ^ 4) / a 1 ^ 4) ^ 2 =
        2 * (-(a 1 ^ 8 + a 2 ^ 8 - a 1 ^ 4 * a 2 ^ 4) / a 1 ^ 8) := by
      rw [div_pow, mul_pow, hz8]
      field_simp
      ring
    have hg : S.projectedUnitValuation (((a 1 ^ 4 - a 2 ^ 4) / a 1 ^ 4) ^ 2) = 1 := by
      rw [map_pow, map_div₀, hQ, map_pow, hN, div_self (pow_ne_zero 4 hNBound), one_pow]
    rw [e1, hg, map_mul]
    refine lt_of_le_of_lt (mul_le_of_le_one_right' ?_) hPow20
    rw [map_div₀, Valuation.map_neg, map_pow, hN]
    refine (div_le_one₀ (zero_lt_iff.mpr (pow_ne_zero 8 hNBound))).mpr ?_
    exact Valuation.map_sub_le _ (Valuation.map_add_le _ (le_of_eq (by rw [map_pow, hN]))
      (le_of_eq (by rw [map_pow, hN])))
      (le_of_eq (by rw [map_mul, map_pow, map_pow, hN, hN, ← pow_add]))
  have hM1 : S.w d (2 * ((ζ * a 2 / a 1) ^ 2 - 1)) ≤ S.w d 2 := by
    rw [map_mul]
    refine mul_le_of_le_one_right' (Valuation.map_sub_le _ ?_ (le_of_eq (map_one _)))
    rw [map_pow, hMatVec, one_pow]
  have hL2 : S.w d (derivativeBracket D a 1 3 / (a 1 * a 3)) * S.w d 2 <
      S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := by
    rw [mul_comm, ← map_mul]
    exact hTwoLogLe
  have hM3 : S.w d (derivativeBracket D a 1 3 / (a 1 * a 3)) * S.w d ((ζ * a 2 / a 1) ^ 8 - 1) <
      S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := by
    rw [hvProp, hEightBound, ← map_mul]
    have e1 : e * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * ((a 1 ^ 4 - a 2 ^ 4) / a 1 ^ 4) ^ 2 =
        e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4) *
          ((a 0 ^ 4 - a 2 ^ 4) / a 1 ^ 4 * ((a 1 ^ 4 - a 2 ^ 4) / a 1 ^ 4)) := by
      ring
    rw [e1]
    refine hFactorEq13 _ ?_
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (le_of_lt hQs)) hRs
  have hUpperBound : S.w d ((derivativeBracket D a 1 3 / (a 1 * a 3)) *
      (S.δ d ((ζ * a 2 / a 1) ^ 8 - 1) / 2 - 4 * (ζ * a 2 / a 1) ^ 7 * S.δ d (ζ * a 2 / a 1) -
        ((ζ * a 2 / a 1) ^ 4 - 1))) < S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := by
    rw [map_mul]
    refine lt_of_le_of_lt (mul_le_mul' le_rfl hE) ?_
    rcases max_cases (S.w d (2 * ((ζ * a 2 / a 1) ^ 2 - 1)))
        (max (S.w d 4) (S.w d ((ζ * a 2 / a 1) ^ 8 - 1))) with ⟨hm, -⟩ | ⟨hm, -⟩ <;> rw [hm]
    · exact lt_of_le_of_lt (mul_le_mul' le_rfl hM1) hL2
    · rcases max_cases (S.w d 4) (S.w d ((ζ * a 2 / a 1) ^ 8 - 1)) with ⟨hm', -⟩ | ⟨hm', -⟩ <;>
        rw [hm']
      · exact lt_of_le_of_lt (mul_le_mul' le_rfl hCardLog) hL2
      · exact hM3
  have hc : S.w d (4 * (S.δ d (ζ * a 2 / a 1) / (ζ * a 2 / a 1) - S.δ d (a 2 / a 1) / (a 2 / a 1)) -
      ζ ^ 4) ≤ S.w d 2 := by
    rw [mul_div_assoc ζ (a 2)]
    have A := (S.ap d).mul ζ (a 2 / a 1)
    have c2 : ((2 : ℕ) : F) = 2 := by norm_num
    rw [c2] at A
    have K1 := height_zeta_bound hHeightEstimates (K := K) (S.w d) (S.δ d) hTwoPow (S.ap d) ζ hz8
    have hx0 : a 2 / a 1 ≠ 0 := div_ne_zero h2 h1
    have hxd : S.w d (a 2 / a 1) = 1 := by rw [map_div₀, hd, hd, div_self hNPos11]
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
            mul_le_mul' (le_trans hCardLog (le_of_lt hTwoPow)) A
        _ = S.w d 2 := by rw [hExtZetaUnit, hxd, one_mul, one_mul, mul_one]
    · rw [map_mul, hxd, one_mul]
      exact K1
  have hTCube : S.w d ((ζ * a 2 / a 1) ^ 8 *
      (4 * (S.δ d (ζ * a 2 / a 1) / (ζ * a 2 / a 1) - S.δ d (a 2 / a 1) / (a 2 / a 1)) - ζ ^ 4) *
        (derivativeBracket D a 1 3 / (a 1 * a 3))) < S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := by
    rw [map_mul, map_mul, map_pow, hMatVec, one_pow, one_mul, mul_comm]
    exact lt_of_le_of_lt (mul_le_mul' le_rfl hc) hL2
  have hFourLe : S.w d ((ζ * a 2 / a 1) ^ 8 * (ζ ^ 4 - 1) * (derivativeBracket D a 1 3 / (a 1 * a 3))) <
      S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := by
    rw [mul_assoc, map_mul, map_pow, hMatVec, one_pow, one_mul]
    exact hLAux9
  have hdiff := ext_unit_root_val D (S.δ d) a ζ hZeta hDerivAlg h1 h2 h3
  have hSumBound : (derivativeBracket D a 1 3 / (a 1 * a 3)) * ((ζ * a 2 / a 1) ^ 4 - 1) +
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
  have hRest : S.w d ((derivativeBracket D a 1 3 / (a 1 * a 3)) * ((ζ * a 2 / a 1) ^ 4 - 1) +
        (derivativeBracket D a 1 3 / (a 1 * a 3)) * (S.δ d ((ζ * a 2 / a 1) ^ 8 - 1) / 2 -
          4 * (ζ * a 2 / a 1) ^ 7 * S.δ d (ζ * a 2 / a 1) - ((ζ * a 2 / a 1) ^ 4 - 1)) +
        (ζ * a 2 / a 1) ^ 8 *
          (4 * (S.δ d (ζ * a 2 / a 1) / (ζ * a 2 / a 1) - S.δ d (a 2 / a 1) / (a 2 / a 1)) -
            ζ ^ 4) * (derivativeBracket D a 1 3 / (a 1 * a 3)) +
        (ζ * a 2 / a 1) ^ 8 * (ζ ^ 4 - 1) * (derivativeBracket D a 1 3 / (a 1 * a 3))) <
      S.w d ((ζ * a 2 / a 1) ^ 8 *
        (derivativeBracket D a 1 3 / (a 1 * a 3) + 4 * symbol D (S.δ d) (a 2 / a 1) (a 3 / a 1))) := by
    rw [map_mul, map_pow, hMatVec, one_pow, one_mul, hu]
    exact Valuation.map_add_lt _ (Valuation.map_add_lt _ (Valuation.map_add_lt _ hT1 hUpperBound) hTCube) hFourLe
  have hRatioPowEight : S.w d ((ζ * a 2 / a 1) ^ 8) = 1 := by rw [map_pow, hMatVec, one_pow]
  have ha : S.w d ((a 1 / a 3) ^ 4) = 1 := by
    rw [map_pow, map_div₀, hd, hd, div_self hNPos11, one_pow]
  rw [hSumBound, map_mul, map_mul, Valuation.map_add_eq_of_lt_left _ hRest, map_mul, hu, hvProp, hRatioPowEight, ha,
    one_mul, one_mul, ← map_mul]
  congr 1
  ring

theorem val_b_lt_one {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (N : Γ)
    (hb : ∀ i, w (b i) = N) : n746359 w b = N := by
  unfold n746359
  refine le_antisymm (Finset.sup_le fun i _ => le_of_eq (hb i)) ?_
  rw [← hb 0]
  exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0)

theorem eq_of_sq_eq_antisymm {x y : Γ} (h : x ^ 2 = y ^ 2) : x = y :=
  le_antisymm ((pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h.le)
    ((pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h.ge)

theorem ext_sq_val_le {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (hNonzero : ∀ i, a i ≠ 0) (d : S.Dir)
    (hd : ∀ i, S.w d (a i) = n746359 (S.w d) a) : ∀ i, S.projectedUnitValuation (a i) = n746359 S.projectedUnitValuation a := by
  have hdNonneg : S.w d (a 0) ≠ 0 := by simpa using hNonzero 0
  have hBase4 : ∀ i, S.projectedUnitValuation (a i / a 0) = 1 := fun i => by
    have hBasicBound : S.w d (a i / a 0) = 1 := by
      rw [map_div₀, hd i, ← hd 0]
      exact div_self hdNonneg
    have h0 : S.projectedUnitValuation (a i / a 0) ≠ 0 := by simpa using div_ne_zero (hNonzero i) (hNonzero 0)
    refine eq_of_dim_eq_of_valuation_order_eq8 h0 one_ne_zero ?_ ?_
    · rw [← S.size d, hBasicBound]
    · rw [S.real2, ← map_one S.projectedUnitValuation, S.real2]
  have hi : ∀ i, S.projectedUnitValuation (a i) = S.projectedUnitValuation (a 0) := fun i => by
    have h := hBase4 i
    rw [map_div₀, div_eq_one_iff_eq (by simpa using hNonzero 0)] at h
    exact h
  intro i
  rw [val_b_lt_one S.projectedUnitValuation a (S.projectedUnitValuation (a 0)) hi, hi i]

theorem ext_sq_val_lt {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (N c : Γ)
    (hb : ∀ i, w (b i) = N) (hNBound : N ≠ 0) (h : chartBound5 D w δ b ≤ c) :
    w (m768693 D δ b 0 ^ 2 + b 1 * b 2 * derivativeBracket D b 1 3 * derivativeBracket D b 2 3) ≤ c * N ^ 6 := by
  have hnA := val_b_lt_one w b N hb
  unfold chartBound5 at h
  rw [if_pos (by rw [hb 0, hnA]), hnA] at h
  unfold firstChartExpression at h
  rw [map_div₀, map_pow, hb 0] at h
  have e : N * (w (m768693 D δ b 0 ^ 2 + b 1 * b 2 * derivativeBracket D b 1 3 * derivativeBracket D b 2 3) / N ^ 7) * N ^ 6 =
      w (m768693 D δ b 0 ^ 2 + b 1 * b 2 * derivativeBracket D b 1 3 * derivativeBracket D b 2 3) := by
    rw [mul_comm N, mul_assoc, ← pow_succ']
    exact div_mul_cancel₀ _ (pow_ne_zero _ hNBound)
  rw [← e]
  exact mul_le_mul' h le_rfl

theorem ext_sq_val_eq {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) :
    m768693 D δ (swapPairs3 a) 0 = m768693 D δ a 2 := by
  unfold m768693 deletedRowDerivativeMinor
  congr 1
  simp [Matrix.det_fin_three, swapPairs3, Fin.succAbove]
  try ring

theorem height_choice_root (hHeightEstimates : DyadicOcticApproximationBounds) (hCBound : Choice) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a)
    (ht : Top S a (algebraMap K F z) X)
    (h1 : S.projectedUnitValuation (a 0 ^ 4 - a 1 ^ 4) = n746359 S.projectedUnitValuation a ^ 4 ∧ S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) = n746359 S.projectedUnitValuation a ^ 4 ∧
      S.projectedUnitValuation (a 1 ^ 4 - a 2 ^ 4) = n746359 S.projectedUnitValuation a ^ 4)
    (e : F) (he : S.projectedUnitValuation e * n746359 S.projectedUnitValuation a ^ 8 = f670928 D S.projectedUnitValuation a ∧ ∀ i j, i ≠ j → S.projectedUnitValuation (a i) = n746359 S.projectedUnitValuation a →
      S.projectedUnitValuation (a j) = n746359 S.projectedUnitValuation a → S.projectedUnitValuation (a i ^ 8 + a j ^ 8) = n746359 S.projectedUnitValuation a ^ 8 ∧
        S.projectedUnitValuation (derivativeBracket D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.projectedUnitValuation a)
    (hjm : normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a ≤ f670928 D S.projectedUnitValuation a)
    (hUnit : ∀ k, chartBound5 D S.projectedUnitValuation S.δ0 (kleinFourPermute k a) ≤ S.projectedUnitValuation 2 * f670928 D S.projectedUnitValuation a ^ 2)
    (d : S.Dir) (s : Bool)
    (hr : IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (2, s)))
    (hc : ¬ e721402 (S.w d) (selectedColumn a (algebraMap K F z) (2, s)) < 1)
    (hon : S.w d (a 0 ^ 4 - a 1 ^ 4) < n746359 (S.w d) a ^ 4 ∧
      S.w d (a 0 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4 ∧ S.w d (a 1 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4)
    (hq : ¬ min (S.w d (a 0 ^ 4 - a 1 ^ 4)) (S.w d (a 0 ^ 4 - a 2 ^ 4)) ≤
      S.w d (a 1 ^ 4 - a 2 ^ 4)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hd := val_a_mul_lt (S.w d) a hs.eq hon
  have hw0 := ext_sq_val_le S a hs.ne d hd
  have hNBound : n746359 S.projectedUnitValuation a ≠ 0 := by rw [← hw0 0]; simpa using hs.ne 0
  have hN2 : n746359 S.projectedUnitValuation a ^ 2 ≠ 0 := pow_ne_zero _ hNBound
  have hsup : ∀ i j, S.projectedUnitValuation (derivativeBracket D a i j) ≤
      Finset.univ.sup fun q : Fin 4 × Fin 4 => S.projectedUnitValuation (derivativeBracket D a q.1 q.2) := fun i j =>
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.projectedUnitValuation (derivativeBracket D a q.1 q.2)) (Finset.mem_univ (i, j))
  have hTAux : f670928 D S.projectedUnitValuation a * n746359 S.projectedUnitValuation a ^ 2 =
      Finset.univ.sup fun q : Fin 4 × Fin 4 => S.projectedUnitValuation (derivativeBracket D a q.1 q.2) := by
    unfold f670928
    exact div_mul_cancel₀ _ hN2
  have hLabelBound : ∀ i j, S.projectedUnitValuation (derivativeBracket D a i j) ≤ f670928 D S.projectedUnitValuation a * n746359 S.projectedUnitValuation a ^ 2 := fun i j => by
    rw [hTAux]; exact hsup i j
  have hT0 : f670928 D S.projectedUnitValuation a ≠ 0 := by
    intro h0
    have h := hLabelBound 0 1
    rw [h0, zero_mul] at h
    exact hs.exists_nondegenerate_index 0 1 (by decide) ((Valuation.zero_iff _).mp (le_antisymm h zero_le))
  have hIndexBound19 : ∀ k, S.projectedUnitValuation (m768693 D S.δ0 a k) ≤ f670928 D S.projectedUnitValuation a * n746359 S.projectedUnitValuation a ^ 3 := fun k => by
    have h := le_trans (Finset.le_sup (f := normalizedCubicMinor D S.projectedUnitValuation S.δ0 a) (Finset.mem_univ k)) hjm
    unfold normalizedCubicMinor at h
    have e : S.projectedUnitValuation (m768693 D S.δ0 a k) / n746359 S.projectedUnitValuation a ^ 3 * n746359 S.projectedUnitValuation a ^ 3 = S.projectedUnitValuation (m768693 D S.δ0 a k) :=
      div_mul_cancel₀ _ (pow_ne_zero _ hNBound)
    rw [← e]
    exact mul_le_mul' h le_rfl
  have hBoundC2 := ext_sq_val_lt D S.projectedUnitValuation S.δ0 a _ _ hw0 hNBound (hUnit 0)
  have hu2 := ext_unit_pow_val S d a e _ _ hs.eq hw0 hNBound he.1 hT0 hLabelBound
    (he.2 1 3 (by decide) (hw0 1) (hw0 3)).2 (he.2 2 3 (by decide) (hw0 2) (hw0 3)).2
    (hIndexBound19 0) hBoundC2
  have cF := height_unit_bound hHeightEstimates S d a z hz e _ _ _ hs.eq hs.ne hs.off.2.2 hw0 hNBound
    he.1 hT0 hLabelBound (he.2 1 3 (by decide) (hw0 1) (hw0 3)).2 hu2 h1.2.1 h1.2.2 hd hon.2.1 hon.2.2
  have hNonneg6 : swapPairs3 a 0 = a 2 := rfl
  have hb1 : swapPairs3 a 1 = a 3 := rfl
  have hb2 : swapPairs3 a 2 = a 0 := rfl
  have hBBound : swapPairs3 a 3 = a 1 := rfl
  have hσ : ∀ i, ∃ k, swapPairs3 a i = a k := by
    intro i
    fin_cases i
    exacts [⟨2, rfl⟩, ⟨3, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩]
  have hOcticEq : swapPairs3 a 0 ^ 8 + swapPairs3 a 3 ^ 8 = swapPairs3 a 1 ^ 8 + swapPairs3 a 2 ^ 8 := by
    rw [hNonneg6, hb1, hb2, hBBound]; linear_combination (-1 : F) * hs.eq
  have hneb : ∀ i, swapPairs3 a i ≠ 0 := fun i => by
    obtain ⟨k, hk⟩ := hσ i; rw [hk]; exact hs.ne k
  have hSwapSum03NeZero : swapPairs3 a 0 ^ 8 + swapPairs3 a 3 ^ 8 ≠ 0 := by
    rw [hNonneg6, hBBound]
    intro h
    exact hs.off.2.2 (by linear_combination hs.eq + h)
  have hNAux : ∀ i, S.projectedUnitValuation (swapPairs3 a i) = n746359 S.projectedUnitValuation a := fun i => by
    obtain ⟨k, hk⟩ := hσ i; rw [hk]; exact hw0 k
  have hdb : ∀ i, S.w d (swapPairs3 a i) = n746359 (S.w d) a := fun i => by
    obtain ⟨k, hk⟩ := hσ i; rw [hk]; exact hd k
  have hComboLe : ∀ i j, S.projectedUnitValuation (derivativeBracket D (swapPairs3 a) i j) ≤ f670928 D S.projectedUnitValuation a * n746359 S.projectedUnitValuation a ^ 2 := fun i j => by
    obtain ⟨k, hk⟩ := hσ i
    obtain ⟨l, hl⟩ := hσ j
    unfold derivativeBracket
    rw [hk, hl]
    exact hLabelBound k l
  have hmb : S.projectedUnitValuation (m768693 D S.δ0 (swapPairs3 a) 0) ≤ f670928 D S.projectedUnitValuation a * n746359 S.projectedUnitValuation a ^ 3 := by
    rw [ext_sq_val_eq]; exact hIndexBound19 2
  have hSwapBaseEstimate := ext_sq_val_lt D S.projectedUnitValuation S.δ0 (swapPairs3 a) _ _ hNAux hNBound (hUnit 2)
  have hSwapExtEstimate := ext_unit_pow_val S d (swapPairs3 a) e _ _ hOcticEq hNAux hNBound he.1 hT0 hComboLe
    (he.2 3 1 (by decide) (hw0 3) (hw0 1)).2 (he.2 0 1 (by decide) (hw0 0) (hw0 1)).2 hmb hSwapBaseEstimate
  have hdiff : (a 3 ^ 4 - a 0 ^ 4) ^ 2 - (a 1 ^ 4 - a 2 ^ 4) ^ 2 =
      2 * (a 1 ^ 4 * a 2 ^ 4 - a 3 ^ 4 * a 0 ^ 4) := by linear_combination hs.eq
  have hQBound : S.projectedUnitValuation ((a 1 ^ 4 - a 2 ^ 4) ^ 2) = n746359 S.projectedUnitValuation a ^ 8 := by
    rw [map_pow, h1.2.2, ← pow_mul]
  have hOff2 : S.projectedUnitValuation ((a 3 ^ 4 - a 0 ^ 4) ^ 2 - (a 1 ^ 4 - a 2 ^ 4) ^ 2) <
      S.projectedUnitValuation ((a 1 ^ 4 - a 2 ^ 4) ^ 2) := by
    have h2 : S.projectedUnitValuation 2 < 1 := by have := S.small; exact_mod_cast this
    have hpos : 0 < n746359 S.projectedUnitValuation a ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ hNBound)
    rw [hdiff, hQBound, map_mul]
    calc S.projectedUnitValuation 2 * S.projectedUnitValuation (a 1 ^ 4 * a 2 ^ 4 - a 3 ^ 4 * a 0 ^ 4) ≤ S.projectedUnitValuation 2 * n746359 S.projectedUnitValuation a ^ 8 :=
          mul_le_mul' le_rfl (Valuation.map_sub_le _ (charP_prod_val_eq S a 1 2)
            (charP_prod_val_eq S a 3 0))
      _ < n746359 S.projectedUnitValuation a ^ 8 := mul_lt_of_lt_one_left hpos h2
  have hQb : S.projectedUnitValuation (swapPairs3 a 1 ^ 4 - swapPairs3 a 2 ^ 4) = n746359 S.projectedUnitValuation a ^ 4 := by
    rw [hb1, hb2]
    refine eq_of_sq_eq_antisymm ?_
    rw [← map_pow, Valuation.map_eq_of_sub_lt _ hOff2, hQBound, ← pow_mul]
  have hQAux : S.w d (a 3 ^ 4 - a 0 ^ 4) = S.w d (a 1 ^ 4 - a 2 ^ 4) := by
    refine eq_of_sq_eq_antisymm ?_
    rw [← map_pow, ← map_pow]
    exact charP_pow_val_le S hOff2 d
  have hRb : S.projectedUnitValuation (swapPairs3 a 0 ^ 4 - swapPairs3 a 2 ^ 4) = n746359 S.projectedUnitValuation a ^ 4 := by
    rw [hNonneg6, hb2, Valuation.map_sub_swap]; exact h1.2.1
  have hSwapDiff02Bound : S.w d (swapPairs3 a 0 ^ 4 - swapPairs3 a 2 ^ 4) < n746359 (S.w d) a ^ 4 := by
    rw [hNonneg6, hb2, Valuation.map_sub_swap]; exact hon.2.1
  have hSwapDiff12Lt : S.w d (swapPairs3 a 1 ^ 4 - swapPairs3 a 2 ^ 4) < n746359 (S.w d) a ^ 4 := by
    rw [hb1, hb2, hQAux]; exact hon.2.2
  have hCard7 := height_unit_bound hHeightEstimates S d (swapPairs3 a) z hz e _ _ _ hOcticEq hneb hSwapSum03NeZero hNAux hNBound
    he.1 hT0 hComboLe (he.2 3 1 (by decide) (hw0 3) (hw0 1)).2 hSwapExtEstimate hRb hQb hdb hSwapDiff02Bound hSwapDiff12Lt
  have hch : selectedColumn a (algebraMap K F z) (2, true) = selectedColumn (swapPairs3 a) (algebraMap K F z) (2, false) := by
    funext i; fin_cases i <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]
  have hV : S.w d (weightedSymbol D (S.δ d) (selectedColumn a (algebraMap K F z) (2, s))) =
      S.w d (e ^ 2 * (a 0 ^ 4 - a 2 ^ 4) ^ 3 * (a 1 ^ 4 - a 2 ^ 4)) := by
    cases s
    · exact cF
    · rw [hch, hCard7, hNonneg6, hb1, hb2]
      simp only [map_mul, map_pow]
      rw [Valuation.map_sub_swap (S.w d) (a 2 ^ 4), hQAux]
  have hE := choice_root_min_le hCBound D S a z X hz hs ht d s hr hc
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

theorem step_sq_root_bound (hHeightEstimates : DyadicOcticApproximationBounds) (hCBound : Choice) (hCAux7 : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X)
    (ho : IsSelectionBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.projectedUnitValuation a ^ 4)
    (hO : ¬ ∀ i j, S.projectedUnitValuation (a i - a j) < n746359 S.projectedUnitValuation a)
    (hNondeg : ∀ i j, i ≠ j → max (S.projectedUnitValuation (a i)) (S.projectedUnitValuation (a j)) = n746359 S.projectedUnitValuation a)
    (hX : X = f670928 D S.projectedUnitValuation a ^ 2) (hjm : normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a ≤ f670928 D S.projectedUnitValuation a)
    (hUnit : ∀ k, chartBound5 D S.projectedUnitValuation S.δ0 (kleinFourPermute k a) ≤ S.projectedUnitValuation 2 * f670928 D S.projectedUnitValuation a ^ 2)
    (h1 : S.projectedUnitValuation (a 0 ^ 4 - a 1 ^ 4) = n746359 S.projectedUnitValuation a ^ 4 ∧ S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) = n746359 S.projectedUnitValuation a ^ 4 ∧
      S.projectedUnitValuation (a 1 ^ 4 - a 2 ^ 4) = n746359 S.projectedUnitValuation a ^ 4)
    (e : F) (he : S.projectedUnitValuation e * n746359 S.projectedUnitValuation a ^ 8 = f670928 D S.projectedUnitValuation a ∧ ∀ i j, i ≠ j → S.projectedUnitValuation (a i) = n746359 S.projectedUnitValuation a →
      S.projectedUnitValuation (a j) = n746359 S.projectedUnitValuation a → S.projectedUnitValuation (a i ^ 8 + a j ^ 8) = n746359 S.projectedUnitValuation a ^ 8 ∧
        S.projectedUnitValuation (derivativeBracket D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.projectedUnitValuation a)
    (d : S.Dir)
    (s : Bool)
    (hr : IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (2, s)))
    (hc : ¬ e721402 (S.w d) (selectedColumn a (algebraMap K F z) (2, s)) < 1)
    (hDataZ : primaryBoundSquared D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (2, s)) ≤ X ^ 2)
    (hZAux9 : secondaryBound D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (2, s)) ≤ S.w d 2 * X)
    (hon : S.w d (a 0 ^ 4 - a 1 ^ 4) < n746359 (S.w d) a ^ 4 ∧ S.w d (a 0 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4 ∧
      S.w d (a 1 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  exact choice_root_min_lt hCBound D S a z X hz hs ht hNondeg h1 e he d s hr hon
    (fun hq => height_choice_root hHeightEstimates hCBound D S a z X hz hs ht h1 e he hjm hUnit d s hr hc
      hon hq)

end Estimates22

theorem step_sq_eval_bound (hHeightEstimates : DyadicOcticApproximationBounds) (hCBound : Choice) (hCAux7 : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X)
    (ho : IsSelectionBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.projectedUnitValuation a ^ 4)
    (hO : ¬ ∀ i j, S.projectedUnitValuation (a i - a j) < n746359 S.projectedUnitValuation a)
    (hNondeg : ∀ i j, i ≠ j → max (S.projectedUnitValuation (a i)) (S.projectedUnitValuation (a j)) = n746359 S.projectedUnitValuation a)
    (hX : X = f670928 D S.projectedUnitValuation a ^ 2) (hjm : normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a ≤ f670928 D S.projectedUnitValuation a)
    (hUnit : ∀ k, chartBound5 D S.projectedUnitValuation S.δ0 (kleinFourPermute k a) ≤ S.projectedUnitValuation 2 * f670928 D S.projectedUnitValuation a ^ 2)
    (h1 : S.projectedUnitValuation (a 0 ^ 4 - a 1 ^ 4) = n746359 S.projectedUnitValuation a ^ 4 ∧ S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) = n746359 S.projectedUnitValuation a ^ 4 ∧
      S.projectedUnitValuation (a 1 ^ 4 - a 2 ^ 4) = n746359 S.projectedUnitValuation a ^ 4)
    (e : F) (he : S.projectedUnitValuation e * n746359 S.projectedUnitValuation a ^ 8 = f670928 D S.projectedUnitValuation a ∧ ∀ i j, i ≠ j → S.projectedUnitValuation (a i) = n746359 S.projectedUnitValuation a →
      S.projectedUnitValuation (a j) = n746359 S.projectedUnitValuation a → S.projectedUnitValuation (a i ^ 8 + a j ^ 8) = n746359 S.projectedUnitValuation a ^ 8 ∧
        S.projectedUnitValuation (derivativeBracket D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.projectedUnitValuation a)
    (d : S.Dir) (hd : ∃ q, IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) q)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  obtain ⟨⟨f, s⟩, hq⟩ := hd
  obtain ⟨hDataZ, hZAux9⟩ := choice_pow_val_bound hCBound D S a z X hz hs ht d (f, s) hq
  by_cases hc : e721402 (S.w d) (selectedColumn a (algebraMap K F z) (f, s)) < 1
  · fin_cases f
    · exact Estimates22.step_mul_bound hHeightEstimates hCBound hCAux7 D S a z X hz hs ht ho hA hB hO hNondeg hX hjm hUnit h1 e he d s hq hc hDataZ hZAux9
    · exact Estimates22.step_quot_bound hHeightEstimates hCBound hCAux7 D S a z X hz hs ht ho hA hB hO hNondeg hX hjm hUnit h1 e he d s hq hc hDataZ hZAux9
    · exact Estimates22.step_ne_zero hHeightEstimates hCBound hCAux7 D S a z X hz hs ht ho hA hB hO hNondeg hX hjm hUnit h1 e he d s hq hc hDataZ hZAux9
  · by_cases hon : S.w d (a 0 ^ 4 - a 1 ^ 4) < n746359 (S.w d) a ^ 4 ∧ S.w d (a 0 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4 ∧
        S.w d (a 1 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4
    · fin_cases f
      · exact Estimates22.step_height_root hHeightEstimates hCBound hCAux7 D S a z X hz hs ht ho hA hB hO hNondeg hX hjm hUnit h1 e he d s hq hc hDataZ hZAux9 hon
      · exact Estimates22.step_height_mul hHeightEstimates hCBound hCAux7 D S a z X hz hs ht ho hA hB hO hNondeg hX hjm hUnit h1 e he d s hq hc hDataZ hZAux9 hon
      · exact Estimates22.step_sq_root_bound hHeightEstimates hCBound hCAux7 D S a z X hz hs ht ho hA hB hO hNondeg hX hjm hUnit h1 e he d s hq hc hDataZ hZAux9 hon
    · fin_cases f
      · exact Estimates22.step_unit_bound hHeightEstimates hCBound hCAux7 D S a z X hz hs ht ho hA hB hO hNondeg hX hjm hUnit h1 e he d s hq hc hDataZ hZAux9 hon
      · exact Estimates22.step_lift_bound hHeightEstimates hCBound hCAux7 D S a z X hz hs ht ho hA hB hO hNondeg hX hjm hUnit h1 e he d s hq hc hDataZ hZAux9 hon
      · exact Estimates22.step_gamma_bound hHeightEstimates hCBound hCAux7 D S a z X hz hs ht ho hA hB hO hNondeg hX hjm hUnit h1 e he d s hq hc hDataZ hZAux9 hon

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
  have hHtBound : S.w d h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  by_cases hg : g = 0
  · rw [hg, map_zero]
    exact zero_lt_iff.mpr hHtBound
  have hValGNeZero : S.projectedUnitValuation g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have hValH2 : S.projectedUnitValuation h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  have hl : size2 (S.projectedUnitValuation g) < size2 (S.projectedUnitValuation h) := by
    by_contra hc
    replace hc := not_lt.mp hc
    rcases lt_or_eq_of_le hc with hc | hc
    · exact absurd hgh (not_lt.mpr (le_of_lt (lt_of_dim_lt_mul hValH2 hValGNeZero hc)))
    · have := eq_of_dim_eq_of_valuation_order_eq8 hValGNeZero hValH2 hc.symm (by rw [S.real2, S.real2])
      rw [this] at hgh
      exact lt_irrefl _ hgh
  apply lt_of_dim_lt_mul ((Valuation.ne_zero_iff _).mpr hg) hHtBound
  rw [S.size, S.size]
  exact hl

theorem charP_sq_val_lt {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem p K F D) {g h : F} (d : S.Dir) (hg : S.projectedUnitValuation g ≤ S.projectedUnitValuation h)
    (hd : S.w d h ≤ S.w d g) : S.projectedUnitValuation g = S.projectedUnitValuation h :=
  le_antisymm hg (not_lt.mp fun hlt => absurd (charP_sq_val_le S hlt d) (not_lt.mpr hd))

theorem ext_cube_val_le {K F : Type} [Field K] [Field F] [Algebra K F] (V : Valuation F Γ)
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
    (∀ i, V (c i) = V (a (σ i))) ∧ n746359 V c = n746359 V a ∧ f670928 D V c = f670928 D V a := by
  have h1 : ∀ i, V (c i) = V (a (σ i)) := fun i => by rw [hc, map_mul, hu, one_mul]
  have h2 : ∀ i j, V (derivativeBracket D c i j) = V (derivativeBracket D a (σ i) (σ j)) := fun i j => by
    have e : derivativeBracket D c i j = u i * u j * derivativeBracket D a (σ i) (σ j) := by
      simp only [derivativeBracket, hc, Derivation.leibniz, hD, smul_eq_mul, mul_zero, add_zero]
      ring
    rw [e, map_mul, map_mul, hu, hu, one_mul, one_mul]
  have hn : n746359 V c = n746359 V a := by
    unfold n746359
    apply le_antisymm
    · exact Finset.sup_le fun i _ => (h1 i).le.trans
        (Finset.le_sup (f := fun i => V (a i)) (Finset.mem_univ (σ i)))
    · refine Finset.sup_le fun i _ => ?_
      have := h1 (τ i)
      rw [hστ] at this
      exact this.symm.le.trans (Finset.le_sup (f := fun i => V (c i)) (Finset.mem_univ (τ i)))
  refine ⟨h1, hn, ?_⟩
  unfold f670928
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

theorem gamma_EQ_bound (E Q N t f670928 P : Γ) (hN : 0 < N) (ht : 0 < t)
    (hP : P = E * N ^ 8 * (N * (t * N))) (hPl : P ≤ f670928 * N ^ 2) (hQ : Q ≤ (t * N) ^ 4 * N ^ 12) :
    E ^ 2 * Q ≤ (t * f670928) ^ 2 := by
  have hpos : 0 < (t * N ^ 10) ^ 2 := pow_pos (mul_pos ht (pow_pos hN 10)) 2
  rw [← mul_le_mul_iff_left₀ hpos]
  calc E ^ 2 * Q * (t * N ^ 10) ^ 2 = P ^ 2 * Q := by
        rw [hP]
        simp only [pow_succ, pow_zero, one_mul]
        ac_rfl
    _ ≤ (f670928 * N ^ 2) ^ 2 * ((t * N) ^ 4 * N ^ 12) :=
        mul_le_mul' (pow_le_pow_left₀ zero_le hPl 2) hQ
    _ = (t * f670928) ^ 2 * (t * N ^ 10) ^ 2 := by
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
  have hAdd2 : S.w d (x ^ 4 - y ^ 4 + 2 * y ^ 4) = S.w d (x ^ 4 - y ^ 4) :=
    Valuation.map_add_eq_of_lt_left _ (charP_sq_val_le S h2 d)
  have hb : S.w d (s ^ 8 - t ^ 8) ≤ m ^ 8 :=
    Valuation.map_sub_le _ (by rw [map_pow]; exact pow_le_pow_left₀ zero_le hs 8)
      (by rw [map_pow]; exact pow_le_pow_left₀ zero_le ht 8)
  rw [← he, hf, map_mul, hAdd2, ← pow_two] at hb
  exact le_of_pow_le_pow_left₀ (n := 2) (by norm_num) zero_le (by rw [← pow_mul]; exact hb)

theorem charP_cube_val_lt {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem p K F D) (d : S.Dir) (x y s t : F) (m : Γ)
    (he : x ^ 8 + y ^ 8 = s ^ 8 + t ^ 8) (hs : S.w d s ≤ m) (ht : S.w d t ≤ m)
    (h2 : S.projectedUnitValuation (2 * x ^ 4 * y ^ 4) < S.projectedUnitValuation ((x ^ 4 - y ^ 4) ^ 2)) :
    S.w d (x ^ 4 - y ^ 4) ≤ m ^ 4 := by
  have hf : s ^ 8 + t ^ 8 = (x ^ 4 - y ^ 4) ^ 2 + 2 * x ^ 4 * y ^ 4 := by rw [← he]; ring
  have hAdd2 : S.w d ((x ^ 4 - y ^ 4) ^ 2 + 2 * x ^ 4 * y ^ 4) = S.w d ((x ^ 4 - y ^ 4) ^ 2) :=
    Valuation.map_add_eq_of_lt_left _ (charP_sq_val_le S h2 d)
  have hb : S.w d (s ^ 8 + t ^ 8) ≤ m ^ 8 :=
    Valuation.map_add_le _ (by rw [map_pow]; exact pow_le_pow_left₀ zero_le hs 8)
      (by rw [map_pow]; exact pow_le_pow_left₀ zero_le ht 8)
  rw [hf, hAdd2, map_pow] at hb
  exact le_of_pow_le_pow_left₀ (n := 2) (by norm_num) zero_le (by rw [← pow_mul]; exact hb)

theorem ext_cube_val_eq {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (hs : NondegenerateSolution D a)
    (h1 : S.projectedUnitValuation (a 0 ^ 4 - a 1 ^ 4) = n746359 S.projectedUnitValuation a ^ 4 ∧ S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) = n746359 S.projectedUnitValuation a ^ 4 ∧
      S.projectedUnitValuation (a 1 ^ 4 - a 2 ^ 4) = n746359 S.projectedUnitValuation a ^ 4) (d : S.Dir) (i j : Fin 4) (hij : i ≠ j) (m : Γ)
    (hi : S.w d (a i) ≤ m) (hj : S.w d (a j) ≤ m) :
    S.w d ((a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤
        m ^ 4 * n746359 (S.w d) a ^ 12 ∧
      S.w d ((a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤
        m ^ 4 * n746359 (S.w d) a ^ 12 := by
  have hle : ∀ k, S.w d (a k) ≤ n746359 (S.w d) a := fun k =>
    Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ k)
  have hRankBound : ∀ k, S.projectedUnitValuation (a k) ≤ n746359 S.projectedUnitValuation a := fun k =>
    Finset.le_sup (f := fun k => S.projectedUnitValuation (a k)) (Finset.mem_univ k)
  have hNBound : 0 < n746359 S.projectedUnitValuation a :=
    lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hs.ne 0))) (hRankBound 0)
  have h2 : S.projectedUnitValuation (2 : F) < 1 := by simpa using S.small
  have hSqrtLe4 : ∀ y x : F, S.projectedUnitValuation y ≤ n746359 S.projectedUnitValuation a → S.projectedUnitValuation x = n746359 S.projectedUnitValuation a ^ 4 →
      S.projectedUnitValuation (2 * y ^ 4) < S.projectedUnitValuation x := by
    intro y x hy hx
    rw [hx, map_mul, map_pow]
    exact lt_of_le_of_lt (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hy 4))
      (mul_lt_of_lt_one_left (pow_pos hNBound 4) h2)
  have hAuxBound2 : ∀ x y : F, S.projectedUnitValuation x ≤ n746359 S.projectedUnitValuation a → S.projectedUnitValuation y ≤ n746359 S.projectedUnitValuation a →
      S.projectedUnitValuation (x ^ 4 - y ^ 4) = n746359 S.projectedUnitValuation a ^ 4 →
      S.projectedUnitValuation (2 * x ^ 4 * y ^ 4) < S.projectedUnitValuation ((x ^ 4 - y ^ 4) ^ 2) := by
    intro x y hx hy hΔ
    rw [map_pow, hΔ, map_mul, map_mul, map_pow, map_pow, mul_assoc, pow_two]
    exact lt_of_le_of_lt (mul_le_mul' le_rfl (mul_le_mul' (pow_le_pow_left₀ zero_le hx 4)
      (pow_le_pow_left₀ zero_le hy 4)))
      (mul_lt_of_lt_one_left (mul_pos (pow_pos hNBound 4) (pow_pos hNBound 4)) h2)
  have hEntry01 : a 0 ^ 8 - a 1 ^ 8 = a 2 ^ 8 - a 3 ^ 8 := by linear_combination hs.eq
  have hIndexAux3 : a 0 ^ 8 - a 2 ^ 8 = a 1 ^ 8 - a 3 ^ 8 := by linear_combination hs.eq
  have hBlockUpperRight : a 1 ^ 8 + a 2 ^ 8 = a 0 ^ 8 + a 3 ^ 8 := hs.eq.symm
  have key : S.w d (a 0 ^ 4 - a 1 ^ 4) ≤ m ^ 4 ∨ S.w d (a 0 ^ 4 - a 2 ^ 4) ≤ m ^ 4 ∨
      S.w d (a 1 ^ 4 - a 2 ^ 4) ≤ m ^ 4 := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact Or.inl (val_x_le_V _ _ _ m hi hj)
    · exact Or.inr (Or.inl (val_x_le_V _ _ _ m hi hj))
    · exact Or.inr (Or.inr (charP_cube_val_lt S d _ _ _ _ m hBlockUpperRight hi hj
        (hAuxBound2 _ _ (hRankBound 1) (hRankBound 2) h1.2.2)))
    · exact Or.inl (val_x_le_V _ _ _ m hj hi)
    · exact absurd rfl hij
    · exact Or.inr (Or.inr (val_x_le_V _ _ _ m hi hj))
    · exact Or.inr (Or.inl (charP_cube_val_le S d _ _ _ _ m hIndexAux3 hi hj
        (hSqrtLe4 _ _ (hRankBound 2) h1.2.1)))
    · exact Or.inr (Or.inl (val_x_le_V _ _ _ m hj hi))
    · exact Or.inr (Or.inr (val_x_le_V _ _ _ m hj hi))
    · exact absurd rfl hij
    · exact Or.inl (charP_cube_val_le S d _ _ _ _ m hEntry01 hi hj (hSqrtLe4 _ _ (hRankBound 1) h1.1))
    · exact Or.inr (Or.inr (charP_cube_val_lt S d _ _ _ _ m hBlockUpperRight hj hi
        (hAuxBound2 _ _ (hRankBound 1) (hRankBound 2) h1.2.2)))
    · exact Or.inr (Or.inl (charP_cube_val_le S d _ _ _ _ m hIndexAux3 hj hi
        (hSqrtLe4 _ _ (hRankBound 2) h1.2.1)))
    · exact Or.inl (charP_cube_val_le S d _ _ _ _ m hEntry01 hj hi (hSqrtLe4 _ _ (hRankBound 1) h1.1))
    · exact absurd rfl hij
  have := gamma_N_pow_four_bound _ _ _ m _ (val_x_le_V _ _ _ _ (hle 0) (hle 1))
    (val_x_le_V _ _ _ _ (hle 0) (hle 2)) (val_x_le_V _ _ _ _ (hle 1) (hle 2))
    key
  simp only [map_mul, map_pow]
  exact this

theorem ext_cube_ne_zero {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a c : Fin 4 → F) (X : Γ) (hs : NondegenerateSolution D a)
    (hNondeg : ∀ i j, i ≠ j → max (S.projectedUnitValuation (a i)) (S.projectedUnitValuation (a j)) = n746359 S.projectedUnitValuation a)
    (e : F) (he : S.projectedUnitValuation e * n746359 S.projectedUnitValuation a ^ 8 = f670928 D S.projectedUnitValuation a ∧ ∀ i j, i ≠ j → S.projectedUnitValuation (a i) = n746359 S.projectedUnitValuation a →
      S.projectedUnitValuation (a j) = n746359 S.projectedUnitValuation a → S.projectedUnitValuation (a i ^ 8 + a j ^ 8) = n746359 S.projectedUnitValuation a ^ 8 ∧
        S.projectedUnitValuation (derivativeBracket D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.projectedUnitValuation a)
    (d : S.Dir) (i j : Fin 4) (hij : i ≠ j)
    (hc0 : S.w d (c 0) = S.w d (a i)) (hc1 : S.w d (c 1) = S.w d (a j))
    (hnA : n746359 (S.w d) c = n746359 (S.w d) a) (hep : f670928 D (S.w d) c = f670928 D (S.w d) a)
    (hem : e721402 (S.w d) c < 1) (hR : ¬ IsAdmissibleBlock D (S.w d) (S.δ d) c)
    (hxi : max (normalizedFirstMinor D (S.w d) c * f670928 D (S.w d) a) (normalizedCubicMinor D (S.w d) (S.δ d) c 2 ^ 2) ^ 2 ≤ X ^ 2)
    (hdiag : ∀ m, S.w d (a i) ≤ m → S.w d (a j) ≤ m →
      S.w d ((a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤
          m ^ 4 * n746359 (S.w d) a ^ 12 ∧
        S.w d ((a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤
          m ^ 4 * n746359 (S.w d) a ^ 12) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hle : ∀ k, S.w d (a k) ≤ n746359 (S.w d) a := fun k =>
    Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ k)
  have hRankBound : ∀ k, S.projectedUnitValuation (a k) ≤ n746359 S.projectedUnitValuation a := fun k =>
    Finset.le_sup (f := fun k => S.projectedUnitValuation (a k)) (Finset.mem_univ k)
  have hpos : ∀ k, 0 < S.w d (a k) := fun k =>
    zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hs.ne k))
  have hNBound : 0 < n746359 (S.w d) a := lt_of_lt_of_le (hpos 0) (hle 0)
  have hRatioEq9 : e721402 (S.w d) c = max (S.w d (a i)) (S.w d (a j)) / n746359 (S.w d) a := by
    rw [e721402, hc0, hc1, hnA]
  have hmN : max (S.w d (a i)) (S.w d (a j)) < n746359 (S.w d) a := by
    rw [hRatioEq9] at hem
    exact (div_lt_one₀ hNBound).mp hem
  have hX1 : max (normalizedFirstMinor D (S.w d) c * f670928 D (S.w d) a) (normalizedCubicMinor D (S.w d) (S.δ d) c 2 ^ 2) ≤ X :=
    le_of_pow_le_pow_left₀ (n := 2) (by norm_num) zero_le hxi
  have hXe : (e721402 (S.w d) c * f670928 D (S.w d) a) ^ 2 ≤ X := by
    rw [IsAdmissibleBlock, if_pos hem, hep] at hR
    by_cases hp : normalizedFirstMinor D (S.w d) c < e721402 (S.w d) c * f670928 D (S.w d) a
    · have hq : e721402 (S.w d) c * f670928 D (S.w d) a ≤ normalizedCubicMinor D (S.w d) (S.δ d) c 2 :=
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
  have hi'0 : S.projectedUnitValuation (a i') = n746359 S.projectedUnitValuation a := by
    obtain ⟨l', hlChoice, hl'⟩ : ∃ l', (l' = i ∨ l' = j) ∧ S.projectedUnitValuation (a l') = n746359 S.projectedUnitValuation a := by
      rcases le_total (S.projectedUnitValuation (a i)) (S.projectedUnitValuation (a j)) with h | h
      · exact ⟨j, Or.inr rfl, (max_eq_right h).symm.trans (hNondeg i j hij)⟩
      · exact ⟨i, Or.inl rfl, (max_eq_left h).symm.trans (hNondeg i j hij)⟩
    have hd' : S.w d (a l') ≤ S.w d (a i') := by
      rw [hMaxIndexEq]
      rcases hlChoice with h | h <;> rw [h]
      · exact le_max_left _ _
      · exact le_max_right _ _
    exact (charP_sq_val_lt S d ((hRankBound i').trans hl'.symm.le) hd').trans hl'
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    fun k => S.w d (a k)
  have hkLe : S.w d (a k) = n746359 (S.w d) a := hk.symm
  have hkReal : S.projectedUnitValuation (a k) = n746359 S.projectedUnitValuation a := by
    obtain ⟨l, -, hl⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      fun k => S.projectedUnitValuation (a k)
    exact (charP_sq_val_lt S d ((hRankBound k).trans hl.le)
      ((hle l).trans hkLe.symm.le)).trans hl.symm
  have hki : k ≠ i' := by
    intro h
    rw [h, hMaxIndexEq] at hkLe
    rw [hkLe] at hmN
    exact lt_irrefl _ hmN
  obtain ⟨hEighthPowLe, hdiff⟩ := he.2 k i' hki hkReal hi'0
  have hAttainment : S.projectedUnitValuation (e * (a k ^ 8 + a i' ^ 8)) = f670928 D S.projectedUnitValuation a := by
    rw [map_mul, hEighthPowLe, he.1]
  have h0 : S.projectedUnitValuation (derivativeBracket D a k i' / (a k * a i') - e * (a k ^ 8 + a i' ^ 8)) <
      S.projectedUnitValuation (e * (a k ^ 8 + a i' ^ 8)) := by
    rw [hAttainment]
    exact hdiff
  have hPreimageEq := Valuation.map_eq_of_sub_lt _ (charP_sq_val_le S h0 d)
  have hsum : S.w d (a k ^ 8 + a i' ^ 8) = n746359 (S.w d) a ^ 8 := by
    rw [Valuation.map_add_eq_of_lt_left, map_pow, hkLe]
    rw [map_pow, map_pow, hkLe, hMaxIndexEq]
    exact pow_lt_pow_left₀ hmN zero_le (by norm_num)
  have htReal2 : e721402 (S.w d) c * n746359 (S.w d) a = S.w d (a i') := by
    rw [hRatioEq9, div_mul_cancel₀ _ hNBound.ne', hMaxIndexEq]
  have hPos12 : 0 < e721402 (S.w d) c := by
    refine zero_lt_iff.mpr fun h0 => ?_
    rw [h0, zero_mul] at htReal2
    exact (hpos i').ne' htReal2.symm
  have hP : S.w d (derivativeBracket D a k i') = S.w d e * n746359 (S.w d) a ^ 8 *
      (n746359 (S.w d) a * (e721402 (S.w d) c * n746359 (S.w d) a)) := by
    rw [Valuation.map_div, map_mul, map_mul, hsum, hkLe, ← htReal2] at hPreimageEq
    exact (div_eq_iff (mul_pos hNBound (mul_pos hPos12 hNBound)).ne').mp hPreimageEq
  have hLabelBound : S.w d (derivativeBracket D a k i') ≤ f670928 D (S.w d) a * n746359 (S.w d) a ^ 2 := by
    unfold f670928
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hNBound.ne')]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (derivativeBracket D a q.1 q.2))
      (Finset.mem_univ (k, i'))
  have hQ := hdiag (S.w d (a i')) (by rw [hMaxIndexEq]; exact le_max_left _ _)
    (by rw [hMaxIndexEq]; exact le_max_right _ _)
  rw [← htReal2] at hQ
  have e1 : e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4) =
      e ^ 2 * ((a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := by ring
  have e2 : e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4) =
      e ^ 2 * ((a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) := by ring
  rw [e1, e2]
  constructor
  · rw [map_mul, map_pow]
    exact (gamma_EQ_bound _ _ _ _ _ _ hNBound hPos12 hP hLabelBound hQ.1).trans hXe
  · rw [map_mul, map_pow]
    exact (gamma_EQ_bound _ _ _ _ _ _ hNBound hPos12 hP hLabelBound hQ.2).trans hXe

theorem step_cube_bound (hHeightEstimates : DyadicOcticApproximationBounds) (hCBound : Choice) (hCAux7 : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X)
    (ho : IsSelectionBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.projectedUnitValuation a ^ 4)
    (hO : ¬ ∀ i j, S.projectedUnitValuation (a i - a j) < n746359 S.projectedUnitValuation a)
    (hNondeg : ∀ i j, i ≠ j → max (S.projectedUnitValuation (a i)) (S.projectedUnitValuation (a j)) = n746359 S.projectedUnitValuation a)
    (hX : X = f670928 D S.projectedUnitValuation a ^ 2) (hjm : normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a ≤ f670928 D S.projectedUnitValuation a)
    (hUnit : ∀ k, chartBound5 D S.projectedUnitValuation S.δ0 (kleinFourPermute k a) ≤ S.projectedUnitValuation 2 * f670928 D S.projectedUnitValuation a ^ 2)
    (h1 : S.projectedUnitValuation (a 0 ^ 4 - a 1 ^ 4) = n746359 S.projectedUnitValuation a ^ 4 ∧ S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) = n746359 S.projectedUnitValuation a ^ 4 ∧
      S.projectedUnitValuation (a 1 ^ 4 - a 2 ^ 4) = n746359 S.projectedUnitValuation a ^ 4)
    (e : F) (he : S.projectedUnitValuation e * n746359 S.projectedUnitValuation a ^ 8 = f670928 D S.projectedUnitValuation a ∧ ∀ i j, i ≠ j → S.projectedUnitValuation (a i) = n746359 S.projectedUnitValuation a →
      S.projectedUnitValuation (a j) = n746359 S.projectedUnitValuation a → S.projectedUnitValuation (a i ^ 8 + a j ^ 8) = n746359 S.projectedUnitValuation a ^ 8 ∧
        S.projectedUnitValuation (derivativeBracket D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.projectedUnitValuation a)
    (d : S.Dir) (hd : ¬ ∃ q, IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) q))
    (hd' : ∃ q, e721402 (S.w d) (selectedColumn a (algebraMap K F z) q) < 1) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hxi : selectedPrimaryBoundSquared D (S.w d) (S.δ d) a (algebraMap K F z) ≤ X ^ 2 := ht.1.2.2.2 d
  unfold selectedPrimaryBoundSquared at hxi
  rw [dif_neg hd, dif_pos hd'] at hxi
  obtain ⟨σ, τ, u, hστ, hc, hu⟩ := quartic_eval_zeta_sum a (algebraMap K F z) hd'.choose
  have hu1 : ∀ i, S.w d (u i) = 1 := fun i => by
    rcases hu i with h | h <;> rw [h]
    · exact map_one _
    · exact ext_cube_val_le _ z hz
  have hD : ∀ i, D (u i) = 0 := fun i => by
    rcases hu i with h | h <;> rw [h]
    · exact D.map_one_eq_zero
    · exact D.map_algebraMap z
  obtain ⟨hcSpec, hnA, hep⟩ := ext_cube_val_lt D (S.w d) a _ u σ τ hστ hc hu1 hD
  have hinj : Function.Injective σ :=
    Finite.injective_iff_surjective.mpr fun i => ⟨τ i, hστ i⟩
  have hPair2 : σ 0 ≠ σ 1 := hinj.ne (by decide)
  exact ext_cube_ne_zero D S a _ X hs hNondeg e he d (σ 0) (σ 1) hPair2 (hcSpec 0) (hcSpec 1) hnA hep
    hd'.choose_spec (fun h => hd ⟨_, h⟩) hxi
    (fun m hi hj => ext_cube_val_eq S a hs h1 d (σ 0) (σ 1) hPair2 m hi hj)

theorem charP_cube_val_eq {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem p K F D) (g h : F) (hgh : S.projectedUnitValuation g < S.projectedUnitValuation h) (d : S.Dir) :
    S.w d g < S.w d h := by
  have hh : h ≠ 0 := by
    rintro rfl
    simp at hgh
  have hHAux6 : S.w d h ≠ 0 := by simpa using hh
  by_cases hg : g = 0
  · rw [hg, map_zero]
    exact zero_lt_iff.mpr hHAux6
  have hg0 : S.projectedUnitValuation g ≠ 0 := by simpa using hg
  have hhNonneg2 : S.projectedUnitValuation h ≠ 0 := by simpa using hh
  have hgd : S.w d g ≠ 0 := by simpa using hg
  have hOrder8 : ∀ {γ γ' : Γ}, γ ≠ 0 → γ' ≠ 0 →
      (γ < γ' ↔ size2 γ < size2 γ' ∨ size2 γ = size2 γ' ∧ secondaryOrder γ' < secondaryOrder γ) := by
    intro γ γ' h1 h2
    have e : γ < γ' ↔ toLex (size2 γ, -secondaryOrder γ) < toLex (size2 γ', -secondaryOrder γ') := by
      conv_lhs => rw [eq_coe_of_add_dim_neg_valuation_order2 h1, eq_coe_of_add_dim_neg_valuation_order2 h2]
      rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt]
    rw [e, Prod.Lex.toLex_lt_toLex]
    simp only [neg_lt_neg_iff]
  have hl : size2 (S.projectedUnitValuation g) < size2 (S.projectedUnitValuation h) := by
    rcases (hOrder8 hg0 hhNonneg2).mp hgh with h1 | ⟨-, h2⟩
    · exact h1
    · rw [S.real2, S.real2] at h2
      exact absurd h2 (lt_irrefl _)
  exact (hOrder8 hgd hHAux6).mpr (Or.inl (by rw [S.size, S.size]; exact hl))

theorem val_c_add_le {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (h : ¬ e721402 w c < 1) (k : Fin 4) : w (c k) ≤ max (w (c 0)) (w (c 1)) := by
  have hk : w (c k) ≤ n746359 w c := Finset.le_sup (f := fun k => w (c k)) (Finset.mem_univ k)
  refine le_trans hk ?_
  by_cases hN : n746359 w c = 0
  · rw [hN]
    exact zero_le'
  simp only [e721402, not_lt] at h
  rwa [le_div_iff₀ (zero_lt_iff.mpr hN), one_mul] at h

theorem val_a_sq_le {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (i j : Fin 4) (h0 : w (a 0) ≤ max (w (a i)) (w (a j)))
    (h1 : w (a 1) ≤ max (w (a i)) (w (a j))) (h2 : w (a 2) ≤ max (w (a i)) (w (a j)))
    (h3 : w (a 3) ≤ max (w (a i)) (w (a j))) :
    w (a i) = n746359 w a ∨ w (a j) = n746359 w a := by
  have hm : max (w (a i)) (w (a j)) = n746359 w a := by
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
    (hN : n746359 S.projectedUnitValuation a ≠ 0) (hB : S.projectedUnitValuation B = n746359 S.projectedUnitValuation a ^ 4) (hy : S.projectedUnitValuation y ≤ n746359 S.projectedUnitValuation a ^ 8)
    (hby : a i ^ 8 + a j ^ 8 - B ^ 2 = 2 * y) (he0 : S.projectedUnitValuation e * n746359 S.projectedUnitValuation a ^ 8 = f670928 D S.projectedUnitValuation a)
    (hl : S.projectedUnitValuation (derivativeBracket D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.projectedUnitValuation a)
    (d : S.Dir) (hai : a i ≠ 0) (hi : S.w d (a i) = n746359 (S.w d) a)
    (hj : S.w d (a j) = n746359 (S.w d) a) :
    S.w d e * S.w d B ^ 2 ≤ f670928 D (S.w d) a := by
  have h2 : S.projectedUnitValuation 2 < 1 := by simpa using S.small
  have hEightLower : 0 < n746359 S.projectedUnitValuation a ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have hBLe2 : S.projectedUnitValuation (B ^ 2) = n746359 S.projectedUnitValuation a ^ 8 := by
    rw [Valuation.map_pow, hB, ← pow_mul]
  have general_type_specialization_of_inputs : S.projectedUnitValuation (2 * y) < S.projectedUnitValuation (B ^ 2) := by
    rw [hBLe2, Valuation.map_mul]
    exact lt_of_le_of_lt (mul_le_mul' le_rfl hy) (mul_lt_of_lt_one_left hEightLower h2)
  have hs : a i ^ 8 + a j ^ 8 = B ^ 2 + 2 * y := by rw [← hby]; ring
  have hs0 : S.projectedUnitValuation (a i ^ 8 + a j ^ 8) = n746359 S.projectedUnitValuation a ^ 8 := by
    rw [hs, Valuation.map_add_eq_of_lt_left _ general_type_specialization_of_inputs, hBLe2]
  have hs2 : S.w d (a i ^ 8 + a j ^ 8) = S.w d B ^ 2 := by
    rw [hs, Valuation.map_add_eq_of_lt_left _ (charP_cube_val_eq S _ _ general_type_specialization_of_inputs d), Valuation.map_pow]
  have exists_integer_log_deriv_relation : S.projectedUnitValuation (e * (a i ^ 8 + a j ^ 8)) = f670928 D S.projectedUnitValuation a := by
    rw [Valuation.map_mul, hs0, he0]
  have hl' : S.projectedUnitValuation (derivativeBracket D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) <
      S.projectedUnitValuation (e * (a i ^ 8 + a j ^ 8)) := by
    rw [exists_integer_log_deriv_relation]
    exact hl
  have hLogD : S.w d (derivativeBracket D a i j / (a i * a j)) = S.w d e * S.w d B ^ 2 := by
    have eq : derivativeBracket D a i j / (a i * a j) = e * (a i ^ 8 + a j ^ 8) +
        (derivativeBracket D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) := by ring
    rw [eq, Valuation.map_add_eq_of_lt_left _ (charP_cube_val_eq S _ _ hl' d),
      Valuation.map_mul, hs2]
  rw [← hLogD]
  have hNBound2 : n746359 (S.w d) a ≠ 0 := by
    rw [← hi]
    simpa using hai
  have hp : S.w d (derivativeBracket D a i j) ≤ f670928 D (S.w d) a * n746359 (S.w d) a ^ 2 := by
    unfold f670928
    rw [div_mul_cancel₀ _ (pow_ne_zero _ hNBound2)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (derivativeBracket D a q.1 q.2))
      (Finset.mem_univ (i, j))
  rw [map_div₀, Valuation.map_mul, hi, hj, ← sq]
  calc S.w d (derivativeBracket D a i j) / n746359 (S.w d) a ^ 2
      ≤ f670928 D (S.w d) a * n746359 (S.w d) a ^ 2 / n746359 (S.w d) a ^ 2 := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul' hp le_rfl
    _ = f670928 D (S.w d) a := mul_div_cancel_right₀ _ (pow_ne_zero _ hNBound2)

theorem val_e_le_one {F : Type} [Field F] (w : Valuation F Γ) (e P R Q : F) (T X : Γ)
    (hP : w e * w P ^ 2 ≤ T) (hR : w e * w R ^ 2 ≤ T) (hQ : w e * w Q ^ 2 ≤ T)
    (hT : T ^ 4 ≤ X ^ 2) :
    w (e ^ 2 * P ^ 2 * R * Q) ≤ X ∧ w (e ^ 2 * P * R ^ 2 * Q) ≤ X := by
  have hFourLe : T ^ 2 * T * T = T ^ 4 := by rw [← pow_succ, ← pow_succ]
  constructor
  · apply le_of_pow_le_pow_left₀ two_ne_zero zero_le'
    have e1 : w (e ^ 2 * P ^ 2 * R * Q) ^ 2 =
        (w e * w P ^ 2) ^ 2 * (w e * w R ^ 2) * (w e * w Q ^ 2) := by
      simp only [map_mul, sq]
      ac_rfl
    rw [e1]
    exact le_trans (hFourLe ▸ mul_le_mul' (mul_le_mul' (pow_le_pow_left' hP 2) hR) hQ) hT
  · apply le_of_pow_le_pow_left₀ two_ne_zero zero_le'
    have e1 : w (e ^ 2 * P * R ^ 2 * Q) ^ 2 =
        (w e * w R ^ 2) ^ 2 * (w e * w P ^ 2) * (w e * w Q ^ 2) := by
      simp only [map_mul, sq]
      ac_rfl
    rw [e1]
    exact le_trans (hFourLe ▸ mul_le_mul' (mul_le_mul' (pow_le_pow_left' hR 2) hP) hQ) hT

theorem step_e_bound (hHeightEstimates : DyadicOcticApproximationBounds) (hCBound : Choice) (hCAux7 : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X)
    (ho : IsSelectionBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.projectedUnitValuation a ^ 4)
    (hO : ¬ ∀ i j, S.projectedUnitValuation (a i - a j) < n746359 S.projectedUnitValuation a)
    (hNondeg : ∀ i j, i ≠ j → max (S.projectedUnitValuation (a i)) (S.projectedUnitValuation (a j)) = n746359 S.projectedUnitValuation a)
    (hX : X = f670928 D S.projectedUnitValuation a ^ 2) (hjm : normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a ≤ f670928 D S.projectedUnitValuation a)
    (hUnit : ∀ k, chartBound5 D S.projectedUnitValuation S.δ0 (kleinFourPermute k a) ≤ S.projectedUnitValuation 2 * f670928 D S.projectedUnitValuation a ^ 2)
    (h1 : S.projectedUnitValuation (a 0 ^ 4 - a 1 ^ 4) = n746359 S.projectedUnitValuation a ^ 4 ∧ S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) = n746359 S.projectedUnitValuation a ^ 4 ∧
      S.projectedUnitValuation (a 1 ^ 4 - a 2 ^ 4) = n746359 S.projectedUnitValuation a ^ 4)
    (e : F) (he : S.projectedUnitValuation e * n746359 S.projectedUnitValuation a ^ 8 = f670928 D S.projectedUnitValuation a ∧ ∀ i j, i ≠ j → S.projectedUnitValuation (a i) = n746359 S.projectedUnitValuation a →
      S.projectedUnitValuation (a j) = n746359 S.projectedUnitValuation a → S.projectedUnitValuation (a i ^ 8 + a j ^ 8) = n746359 S.projectedUnitValuation a ^ 8 ∧
        S.projectedUnitValuation (derivativeBracket D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.projectedUnitValuation a)
    (d : S.Dir) (hd : ¬ ∃ q, IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) q))
    (hd' : ¬ ∃ q, e721402 (S.w d) (selectedColumn a (algebraMap K F z) q) < 1) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hN : n746359 S.projectedUnitValuation a ≠ 0 := by
    have h0 : S.projectedUnitValuation (a 0) ≤ n746359 S.projectedUnitValuation a :=
      Finset.le_sup (f := fun i => S.projectedUnitValuation (a i)) (Finset.mem_univ 0)
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (by simpa using hs.ne 0)) h0)
  have hT : f670928 D (S.w d) a ^ 4 ≤ X ^ 2 := by
    have h := ht.1.2.2.2 d
    unfold selectedPrimaryBoundSquared at h
    rw [dif_neg hd, dif_neg hd'] at h
    exact le_trans (pow_le_pow_left' (le_max_left _ _) 4) h
  have hLt : S.w d (algebraMap K F z) = 1 := by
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
  have hInvBounds := val_a_sq_le (S.w d) a 0 1
    (le_max_left _ _)
    (le_max_right _ _)
    (by simpa [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, hLt] using hc (0, false) 2)
    (by simpa [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, hLt] using hc (0, false) 3)
  have hPP23Le := val_a_sq_le (S.w d) a 2 3
    (by simpa [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, hLt] using hc (0, true) 2)
    (by simpa [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, hLt] using hc (0, true) 3)
    (le_max_left _ _)
    (le_max_right _ _)
  have hPP02Le := val_a_sq_le (S.w d) a 0 2
    (le_max_left _ _)
    (by simpa [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, hLt] using hc (1, false) 2)
    (le_max_right _ _)
    (by simpa [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, hLt] using hc (1, false) 3)
  have hPP13 := val_a_sq_le (S.w d) a 1 3
    (by simpa [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, hLt] using hc (1, true) 2)
    (le_max_left _ _)
    (by simpa [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, hLt] using hc (1, true) 3)
    (le_max_right _ _)
  have error_zero_three_decomposition := val_a_sq_le (S.w d) a 0 3
    (le_max_left _ _)
    (by simpa [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, hLt] using hc (2, false) 3)
    (by simpa [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, hLt] using hc (2, false) 2)
    (le_max_right _ _)
  have kernel_inf_preserves_components := val_a_sq_le (S.w d) a 2 1
    (by simpa [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, hLt] using hc (2, true) 2)
    (le_max_right _ _)
    (le_max_left _ _)
    (by simpa [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, hLt] using hc (2, true) 3)
  have hcd : ∀ i, S.w d (a i) = n746359 (S.w d) a → S.projectedUnitValuation (a i) = n746359 S.projectedUnitValuation a := by
    intro i hi
    by_contra h0
    obtain ⟨hInvJNonneg, -, hj0⟩ :=
      Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun k => S.projectedUnitValuation (a k))
    have e0 : n746359 S.projectedUnitValuation a = S.projectedUnitValuation (a hInvJNonneg) := hj0
    have hlt : S.projectedUnitValuation (a i) < S.projectedUnitValuation (a hInvJNonneg) := by
      rw [← e0]
      exact lt_of_le_of_ne (Finset.le_sup (f := fun k => S.projectedUnitValuation (a k)) (Finset.mem_univ i)) h0
    have h3 := charP_cube_val_eq S _ _ hlt d
    have h4 : S.w d (a hInvJNonneg) ≤ n746359 (S.w d) a :=
      Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ hInvJNonneg)
    rw [hi] at h3
    exact lt_irrefl _ (lt_of_lt_of_le h3 h4)
  have key : ∀ i j, i ≠ j → ∀ B y : F, S.projectedUnitValuation B = n746359 S.projectedUnitValuation a ^ 4 → S.projectedUnitValuation y ≤ n746359 S.projectedUnitValuation a ^ 8 →
      a i ^ 8 + a j ^ 8 - B ^ 2 = 2 * y → S.w d (a i) = n746359 (S.w d) a →
      S.w d (a j) = n746359 (S.w d) a → S.w d e * S.w d B ^ 2 ≤ f670928 D (S.w d) a :=
    fun i j hij B y hB hy hby hi hj => ext_sq_ne_zero S a e i j B y hN hB hy hby he.1
      (he.2 i j hij (hcd i hi) (hcd j hj)).2 d (hs.ne i) hi hj
  have hle : ∀ i, S.projectedUnitValuation (a i) ≤ n746359 S.projectedUnitValuation a := fun i =>
    Finset.le_sup (f := fun k => S.projectedUnitValuation (a k)) (Finset.mem_univ i)
  have hFourthProdLe : ∀ i j, S.projectedUnitValuation (a i ^ 4 * a j ^ 4) ≤ n746359 S.projectedUnitValuation a ^ 8 := fun i j => by
    rw [Valuation.map_mul, Valuation.map_pow, Valuation.map_pow,
      show (8 : ℕ) = 4 + 4 from rfl, pow_add]
    exact mul_le_mul' (pow_le_pow_left' (hle i) 4) (pow_le_pow_left' (hle j) 4)
  have hSecondBound3 : ∀ i, S.projectedUnitValuation (a i ^ 8) ≤ n746359 S.projectedUnitValuation a ^ 8 := fun i => by
    rw [Valuation.map_pow]
    exact pow_le_pow_left' (hle i) 8
  have hMixedTermOneLe : S.projectedUnitValuation (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) ≤ n746359 S.projectedUnitValuation a ^ 8 :=
    Valuation.map_add_le _ (Valuation.map_sub_le _ (hSecondBound3 1) (hSecondBound3 0)) (hFourthProdLe 0 2)
  have hMixedTermTwoLe : S.projectedUnitValuation (a 2 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 1 ^ 4) ≤ n746359 S.projectedUnitValuation a ^ 8 :=
    Valuation.map_add_le _ (Valuation.map_sub_le _ (hSecondBound3 2) (hSecondBound3 0)) (hFourthProdLe 0 1)
  have hKeyZeroOne := key 0 1 (by decide) _ _ h1.1 (hFourthProdLe 0 1) (by ring)
  have hKey02 := key 0 2 (by decide) _ _ h1.2.1 (hFourthProdLe 0 2) (by ring)
  have hPair12Aux := key 1 2 (by decide) _ _ h1.2.2 (hFourthProdLe 1 2) (by ring)
  have hKeyZeroThree := key 0 3 (by decide) _ _ h1.2.2 (hFourthProdLe 1 2) (by linear_combination hs.eq)
  have hRatio11 := key 1 3 (by decide) _ _ h1.2.1 hMixedTermOneLe (by linear_combination hs.eq)
  have hKey23 := key 2 3 (by decide) _ _ h1.1 hMixedTermTwoLe (by linear_combination hs.eq)
  have fin := val_e_le_one (S.w d) e (a 0 ^ 4 - a 1 ^ 4) (a 0 ^ 4 - a 2 ^ 4)
    (a 1 ^ 4 - a 2 ^ 4) (f670928 D (S.w d) a) X
  by_cases t0 : S.w d (a 0) = n746359 (S.w d) a
  · by_cases t1 : S.w d (a 1) = n746359 (S.w d) a
    · by_cases t2 : S.w d (a 2) = n746359 (S.w d) a
      · exact fin (hKeyZeroOne t0 t1) (hKey02 t0 t2) (hPair12Aux t1 t2) hT
      · have hEstimate13 := hPP23Le.resolve_left t2
        exact fin (hKeyZeroOne t0 t1) (hRatio11 t1 hEstimate13) (hKeyZeroThree t0 hEstimate13) hT
    · have t2 := kernel_inf_preserves_components.resolve_right t1
      have hEstimate13 := hPP13.resolve_left t1
      exact fin (hKey23 t2 hEstimate13) (hKey02 t0 t2) (hKeyZeroThree t0 hEstimate13) hT
  · have t1 := hInvBounds.resolve_left t0
    have t2 := hPP02Le.resolve_left t0
    have hEstimate13 := error_zero_three_decomposition.resolve_left t0
    exact fin (hKey23 t2 hEstimate13) (hRatio11 t1 hEstimate13) (hPair12Aux t1 t2) hT

theorem charP_e_val_le {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem p K F D) {x y : F} (h : S.projectedUnitValuation x < S.projectedUnitValuation y) (d : S.Dir) :
    S.w d x < S.w d y := by
  have hy : y ≠ 0 := by rintro rfl; simp at h
  have hy0 : S.w d y ≠ 0 := by simpa using hy
  by_cases hx : x = 0
  · rw [hx, map_zero]; exact zero_lt_iff.mpr hy0
  have hx0 : S.projectedUnitValuation x ≠ 0 := by simpa using hx
  have hValNeZero : S.projectedUnitValuation y ≠ 0 := by simpa using hy
  have hxd : S.w d x ≠ 0 := by simpa using hx
  have hl : size2 (S.projectedUnitValuation x) < size2 (S.projectedUnitValuation y) := by
    have e := h
    rw [eq_coe_of_add_dim_neg_valuation_order2 hx0, eq_coe_of_add_dim_neg_valuation_order2 hValNeZero, WithZero.coe_lt_coe, Multiplicative.ofAdd_lt,
      Prod.Lex.toLex_lt_toLex] at e
    rcases e with e | ⟨-, e⟩
    · simpa using e
    · simp [S.real2] at e
  rw [eq_coe_of_add_dim_neg_valuation_order2 hxd, eq_coe_of_add_dim_neg_valuation_order2 hy0, WithZero.coe_lt_coe, Multiplicative.ofAdd_lt,
    Prod.Lex.toLex_lt_toLex]
  left
  simpa [S.size] using hl

theorem charP_e_val_lt {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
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

theorem step_e_lt_bound (hHeightEstimates : DyadicOcticApproximationBounds) (hCBound : Choice) (hCAux7 : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X)
    (ho : IsSelectionBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.projectedUnitValuation a ^ 4)
    (hO : ¬ ∀ i j, S.projectedUnitValuation (a i - a j) < n746359 S.projectedUnitValuation a)
    (hNondeg : ∀ i j, i ≠ j → max (S.projectedUnitValuation (a i)) (S.projectedUnitValuation (a j)) = n746359 S.projectedUnitValuation a)
    (hX : X = f670928 D S.projectedUnitValuation a ^ 2) (hjm : normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a ≤ f670928 D S.projectedUnitValuation a)
    (hUnit : ∀ k, chartBound5 D S.projectedUnitValuation S.δ0 (kleinFourPermute k a) ≤ S.projectedUnitValuation 2 * f670928 D S.projectedUnitValuation a ^ 2)
    (h1 : S.projectedUnitValuation (a 0 ^ 4 - a 1 ^ 4) = n746359 S.projectedUnitValuation a ^ 4 ∧ S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) = n746359 S.projectedUnitValuation a ^ 4 ∧
      S.projectedUnitValuation (a 1 ^ 4 - a 2 ^ 4) = n746359 S.projectedUnitValuation a ^ 4)
    (e : F) (he : S.projectedUnitValuation e * n746359 S.projectedUnitValuation a ^ 8 = f670928 D S.projectedUnitValuation a ∧ ∀ i j, i ≠ j → S.projectedUnitValuation (a i) = n746359 S.projectedUnitValuation a →
      S.projectedUnitValuation (a j) = n746359 S.projectedUnitValuation a → S.projectedUnitValuation (a i ^ 8 + a j ^ 8) = n746359 S.projectedUnitValuation a ^ 8 ∧
        S.projectedUnitValuation (derivativeBracket D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.projectedUnitValuation a)
    (hK : ∃ c : K, S.projectedUnitValuation (algebraMap K F c) = 1 ∧ S.projectedUnitValuation (algebraMap K F c - 1) = 1 ∧
      S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) = n746359 S.projectedUnitValuation a ^ 4 ∧
      S.projectedUnitValuation ((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) < n746359 S.projectedUnitValuation a ^ 4)
    (hG : ∀ d, S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) = X) :
    ∀ i j, i ≠ j → S.projectedUnitValuation (a i) = n746359 S.projectedUnitValuation a → S.projectedUnitValuation (a j) = n746359 S.projectedUnitValuation a →
      ∀ d, S.w d (derivativeBracket D a i j / (a i * a j)) ≤ f670928 D S.projectedUnitValuation a := by
  intro i j hij hi hj d
  obtain ⟨c, hc1, hcBound3, hR, hPc⟩ := hK
  have hai : ∀ k, S.projectedUnitValuation (a k) ≤ n746359 S.projectedUnitValuation a := fun k =>
    Finset.le_sup (f := fun i => S.projectedUnitValuation (a i)) (Finset.mem_univ k)
  have hN : n746359 S.projectedUnitValuation a ≠ 0 := by
    intro h0
    have hZeroAux := hai 0
    rw [h0] at hZeroAux
    exact hs.ne 0 ((Valuation.zero_iff _).mp (le_antisymm hZeroAux zero_le))
  have h2 : S.projectedUnitValuation (2 : F) < 1 := by simpa using S.small
  have hNFourth : 0 < n746359 S.projectedUnitValuation a ^ 4 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have hEightLower : 0 < n746359 S.projectedUnitValuation a ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have h4 : ∀ k, S.projectedUnitValuation (a k ^ 4) ≤ n746359 S.projectedUnitValuation a ^ 4 := fun k => by
    rw [map_pow]; exact pow_le_pow_left₀ zero_le (hai k) 4
  have hMulLe33 : ∀ k l, S.projectedUnitValuation (a k ^ 4 * a l ^ 4) ≤ n746359 S.projectedUnitValuation a ^ 8 := fun k l =>
    calc S.projectedUnitValuation (a k ^ 4 * a l ^ 4) = S.projectedUnitValuation (a k ^ 4) * S.projectedUnitValuation (a l ^ 4) := map_mul _ _ _
      _ ≤ n746359 S.projectedUnitValuation a ^ 4 * n746359 S.projectedUnitValuation a ^ 4 := mul_le_mul' (h4 k) (h4 l)
      _ = n746359 S.projectedUnitValuation a ^ 8 := by rw [← pow_add]
  have hsAux : S.projectedUnitValuation (a 0 ^ 4 + a 1 ^ 4 + a 2 ^ 4 + a 3 ^ 4) < n746359 S.projectedUnitValuation a ^ 4 := by
    have e : (a 0 ^ 4 + a 1 ^ 4 + a 2 ^ 4 + a 3 ^ 4) ^ 2 = 2 * (a 1 ^ 4 * a 1 ^ 4 +
        a 2 ^ 4 * a 2 ^ 4 + a 0 ^ 4 * a 1 ^ 4 + a 0 ^ 4 * a 2 ^ 4 + a 0 ^ 4 * a 3 ^ 4 +
        a 1 ^ 4 * a 2 ^ 4 + a 1 ^ 4 * a 3 ^ 4 + a 2 ^ 4 * a 3 ^ 4) := by
      linear_combination hs.eq
    have hu : S.projectedUnitValuation (a 1 ^ 4 * a 1 ^ 4 + a 2 ^ 4 * a 2 ^ 4 + a 0 ^ 4 * a 1 ^ 4 +
        a 0 ^ 4 * a 2 ^ 4 + a 0 ^ 4 * a 3 ^ 4 + a 1 ^ 4 * a 2 ^ 4 + a 1 ^ 4 * a 3 ^ 4 +
        a 2 ^ 4 * a 3 ^ 4) ≤ n746359 S.projectedUnitValuation a ^ 8 := by
      repeat' apply Valuation.map_add_le
      all_goals exact hMulLe33 _ _
    have hsq : S.projectedUnitValuation (a 0 ^ 4 + a 1 ^ 4 + a 2 ^ 4 + a 3 ^ 4) ^ 2 < (n746359 S.projectedUnitValuation a ^ 4) ^ 2 := by
      rw [← map_pow, e, map_mul, ← pow_mul]
      calc _ ≤ S.projectedUnitValuation 2 * n746359 S.projectedUnitValuation a ^ 8 := mul_le_mul' le_rfl hu
        _ < n746359 S.projectedUnitValuation a ^ 8 := mul_lt_of_lt_one_left hEightLower h2
    exact (pow_lt_pow_iff_left₀ zero_le zero_le two_ne_zero).mp hsq
  have hOff2 : ∀ t, S.projectedUnitValuation t ≤ n746359 S.projectedUnitValuation a ^ 4 →
      S.projectedUnitValuation (a 0 ^ 4 + a 1 ^ 4 + a 2 ^ 4 + a 3 ^ 4 - 2 * t) < n746359 S.projectedUnitValuation a ^ 4 := fun t ht =>
    lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hsAux (by
      rw [map_mul]
      calc _ ≤ S.projectedUnitValuation 2 * n746359 S.projectedUnitValuation a ^ 4 := mul_le_mul' le_rfl ht
        _ < n746359 S.projectedUnitValuation a ^ 4 := mul_lt_of_lt_one_left hNFourth h2))
  have hwc := charP_e_val_eq S c hc1
  have hc' : S.projectedUnitValuation (algebraMap K F (1 - c)) = 1 := by
    rw [map_sub, map_one, Valuation.map_sub_swap, hcBound3]
  have hNatDegEq : ∀ d, S.w d (a 0 ^ 4 - a 1 ^ 4) = S.w d (a 0 ^ 4 - a 2 ^ 4) := by
    have h : S.projectedUnitValuation ((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) <
        S.projectedUnitValuation (algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) := by
      rw [map_mul, hc1, one_mul, hR]; exact hPc
    intro d
    rw [charP_e_val_lt S h d, map_mul, hwc, one_mul]
  have hQAux : ∀ d, S.w d (a 1 ^ 4 - a 2 ^ 4) = S.w d (a 0 ^ 4 - a 2 ^ 4) := by
    have h : S.projectedUnitValuation ((a 1 ^ 4 - a 2 ^ 4) - algebraMap K F (1 - c) * (a 0 ^ 4 - a 2 ^ 4)) <
        S.projectedUnitValuation (algebraMap K F (1 - c) * (a 0 ^ 4 - a 2 ^ 4)) := by
      rw [map_mul, hc', one_mul, hR]
      have e : (a 1 ^ 4 - a 2 ^ 4) - algebraMap K F (1 - c) * (a 0 ^ 4 - a 2 ^ 4) =
          -((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) := by
        rw [map_sub, map_one]; ring
      rw [e, Valuation.map_neg]; exact hPc
    intro d
    rw [charP_e_val_lt S h d, map_mul, charP_e_val_eq S _ hc', one_mul]
  have hLt03 : ∀ d, S.w d (a 0 ^ 4 - a 3 ^ 4) = S.w d (a 0 ^ 4 - a 2 ^ 4) := by
    have h : S.projectedUnitValuation ((a 0 ^ 4 - a 3 ^ 4) - (a 1 ^ 4 - a 2 ^ 4)) < S.projectedUnitValuation (a 1 ^ 4 - a 2 ^ 4) := by
      have e : (a 0 ^ 4 - a 3 ^ 4) - (a 1 ^ 4 - a 2 ^ 4) =
          a 0 ^ 4 + a 1 ^ 4 + a 2 ^ 4 + a 3 ^ 4 - 2 * (a 1 ^ 4 + a 3 ^ 4) := by ring
      rw [e, h1.2.2]; exact hOff2 _ (Valuation.map_add_le _ (h4 1) (h4 3))
    intro d; rw [charP_e_val_lt S h d, hQAux]
  have h13 : ∀ d, S.w d (a 1 ^ 4 - a 3 ^ 4) = S.w d (a 0 ^ 4 - a 2 ^ 4) := by
    have h : S.projectedUnitValuation ((a 1 ^ 4 - a 3 ^ 4) - (a 0 ^ 4 - a 2 ^ 4)) < S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) := by
      have e : (a 1 ^ 4 - a 3 ^ 4) - (a 0 ^ 4 - a 2 ^ 4) =
          a 0 ^ 4 + a 1 ^ 4 + a 2 ^ 4 + a 3 ^ 4 - 2 * (a 0 ^ 4 + a 3 ^ 4) := by ring
      rw [e, hR]; exact hOff2 _ (Valuation.map_add_le _ (h4 0) (h4 3))
    intro d; rw [charP_e_val_lt S h d]
  have h23 : ∀ d, S.w d (a 2 ^ 4 - a 3 ^ 4) = S.w d (a 0 ^ 4 - a 2 ^ 4) := by
    have h : S.projectedUnitValuation ((a 2 ^ 4 - a 3 ^ 4) - (a 0 ^ 4 - a 1 ^ 4)) < S.projectedUnitValuation (a 0 ^ 4 - a 1 ^ 4) := by
      have e : (a 2 ^ 4 - a 3 ^ 4) - (a 0 ^ 4 - a 1 ^ 4) =
          a 0 ^ 4 + a 1 ^ 4 + a 2 ^ 4 + a 3 ^ 4 - 2 * (a 0 ^ 4 + a 3 ^ 4) := by ring
      rw [e, h1.1]; exact hOff2 _ (Valuation.map_add_le _ (h4 0) (h4 3))
    intro d; rw [charP_e_val_lt S h d, hNatDegEq]
  have hsym : ∀ k l d, S.w d (a k ^ 4 - a l ^ 4) = S.w d (a l ^ 4 - a k ^ 4) := by
    intro k l d; rw [← Valuation.map_neg, neg_sub]
  have hT : S.w d (a i ^ 4 - a j ^ 4) = S.w d (a 0 ^ 4 - a 2 ^ 4) := by
    fin_cases i <;> fin_cases j
    all_goals first
      | exact absurd rfl hij
      | exact hNatDegEq d | exact rfl | exact hQAux d | exact hLt03 d | exact h13 d | exact h23 d
      | exact (hsym _ _ d).trans (hNatDegEq d) | exact hsym _ _ d | exact (hsym _ _ d).trans (hQAux d)
      | exact (hsym _ _ d).trans (hLt03 d) | exact (hsym _ _ d).trans (h13 d)
      | exact (hsym _ _ d).trans (h23 d)
  obtain ⟨hy, happ⟩ := he.2 i j hij hi hj
  have hsq : S.w d ((a i ^ 4 - a j ^ 4) ^ 2) = S.w d (a i ^ 8 + a j ^ 8) := by
    have h : S.projectedUnitValuation ((a i ^ 4 - a j ^ 4) ^ 2 - (a i ^ 8 + a j ^ 8)) < S.projectedUnitValuation (a i ^ 8 + a j ^ 8) := by
      have e : (a i ^ 4 - a j ^ 4) ^ 2 - (a i ^ 8 + a j ^ 8) = -(2 * (a i ^ 4 * a j ^ 4)) := by
        ring
      rw [e, Valuation.map_neg, map_mul, hy]
      calc _ ≤ S.projectedUnitValuation 2 * n746359 S.projectedUnitValuation a ^ 8 := mul_le_mul' le_rfl (hMulLe33 i j)
        _ < n746359 S.projectedUnitValuation a ^ 8 := mul_lt_of_lt_one_left hEightLower h2
    exact charP_e_val_lt S h d
  have hE : S.projectedUnitValuation (e * (a i ^ 8 + a j ^ 8)) = f670928 D S.projectedUnitValuation a := by rw [map_mul, hy, he.1]
  have hla : S.w d (derivativeBracket D a i j / (a i * a j)) = S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 := by
    rw [charP_e_val_lt S (by rw [hE]; exact happ) d, map_mul, ← hsq, map_pow, hT]
  have hG' := hG d
  simp only [map_mul, map_pow, hNatDegEq d, hQAux d] at hG'
  have key : (S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2) ^ 2 = f670928 D S.projectedUnitValuation a ^ 2 := by
    rw [← hX, ← hG']
    simp only [mul_pow, pow_succ, pow_zero, one_mul]
    ac_rfl
  rw [hla]
  exact (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp (le_of_eq key)

end Construction13

theorem step_e_le_bound (hHeightEstimates : DyadicOcticApproximationBounds) (hCBound : Choice) (hCAux7 : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X) (ho : IsSelectionBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.projectedUnitValuation a ^ 4)
    (hO : ¬ ∀ i j, S.projectedUnitValuation (a i - a j) < n746359 S.projectedUnitValuation a) :
    (∃ c : K, S.projectedUnitValuation (algebraMap K F c) = 1 ∧ S.projectedUnitValuation (algebraMap K F c - 1) = 1 ∧
      S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) = n746359 S.projectedUnitValuation a ^ 4 ∧
      S.projectedUnitValuation ((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) < n746359 S.projectedUnitValuation a ^ 4) ∧
    (∀ i j, i ≠ j → S.projectedUnitValuation (a i) = n746359 S.projectedUnitValuation a → S.projectedUnitValuation (a j) = n746359 S.projectedUnitValuation a → ∃ κ : K,
      S.projectedUnitValuation (algebraMap K F κ) = f670928 D S.projectedUnitValuation a ∧
      S.projectedUnitValuation (derivativeBracket D a i j / (a i * a j) - algebraMap K F κ) < f670928 D S.projectedUnitValuation a) := by
  have hN : n746359 S.projectedUnitValuation a ≠ 0 := by
    have h0 : S.projectedUnitValuation (a 0) ≤ n746359 S.projectedUnitValuation a :=
      Finset.le_sup (f := fun i => S.projectedUnitValuation (a i)) (Finset.mem_univ 0)
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (by simpa using hs.ne 0)) h0)
  obtain ⟨hNondeg, hX, hjm, hUnit⟩ := Construction13.step_zeta_bound hHeightEstimates hCBound hCAux7 D S a z X hz hs ht ho hA hB hO
  have key : (S.projectedUnitValuation (a 0 ^ 4 - a 1 ^ 4) = n746359 S.projectedUnitValuation a ^ 4 ∧ S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) = n746359 S.projectedUnitValuation a ^ 4 ∧
      S.projectedUnitValuation (a 1 ^ 4 - a 2 ^ 4) = n746359 S.projectedUnitValuation a ^ 4) ∧ ∃ e : F, S.projectedUnitValuation e * n746359 S.projectedUnitValuation a ^ 8 = f670928 D S.projectedUnitValuation a ∧ ∀ i j, i ≠ j → S.projectedUnitValuation (a i) = n746359 S.projectedUnitValuation a →
      S.projectedUnitValuation (a j) = n746359 S.projectedUnitValuation a → S.projectedUnitValuation (a i ^ 8 + a j ^ 8) = n746359 S.projectedUnitValuation a ^ 8 ∧
        S.projectedUnitValuation (derivativeBracket D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.projectedUnitValuation a := by
    by_cases imported_bound_spec : ∀ i, S.projectedUnitValuation (a i) = n746359 S.projectedUnitValuation a
    · have hrAux8 := Construction13.step_sq_bound hHeightEstimates hCBound hCAux7 D S a z X hz hs ht ho hA hB hO hNondeg hX hjm hUnit imported_bound_spec
      have hCube := Construction13.step_two_adic_bound hHeightEstimates hCBound hCAux7 D S a z X hz hs ht ho hA hB hO hNondeg hX hjm hUnit imported_bound_spec
      obtain ⟨hP, hR⟩ := Construction13.step_scaled_bound hHeightEstimates hCBound hCAux7 D S a z X hz hs ht ho hA hB hO hNondeg hX hjm hUnit imported_bound_spec hrAux8 hCube
      have hQ := Construction13.step_poly_root_bound hHeightEstimates hCBound hCAux7 D S a z X hz hs ht ho hA hB hO hNondeg hX hjm hUnit imported_bound_spec hrAux8 hCube
      exact ⟨⟨hP, hR, hQ⟩, Construction13.step_two_pow_bound hHeightEstimates hCBound hCAux7 D S a z X hz hs ht ho hA hB hO hNondeg hX hjm hUnit imported_bound_spec hrAux8 hCube ⟨hP, hR, hQ⟩⟩
    · have hk : ∃ k, S.projectedUnitValuation (a k) < n746359 S.projectedUnitValuation a := by
        push_neg at imported_bound_spec
        obtain ⟨k, hk⟩ := imported_bound_spec
        exact ⟨k, lt_of_le_of_ne (Finset.le_sup (f := fun i => S.projectedUnitValuation (a i)) (Finset.mem_univ k)) hk⟩
      have h1 := Construction13.step_scaling_bound hHeightEstimates hCBound hCAux7 D S a z X hz hs ht ho hA hB hO hNondeg hX hjm hUnit hk
      exact ⟨h1, Construction13.step_max_bound hHeightEstimates hCBound hCAux7 D S a z X hz hs ht ho hA hB hO hNondeg hX hjm hUnit hk h1⟩
  obtain ⟨h1, e, he⟩ := key
  have he0 := he.1
  have hMove5 := he.2
  have hT : f670928 D S.projectedUnitValuation a ≠ 0 := fun h => ht.1.1 (by rw [hX, h]; exact zero_pow two_ne_zero)
  have hXZero : 0 < X := zero_lt_iff.mpr ht.1.1
  have hNFourth : n746359 S.projectedUnitValuation a ^ 4 ≠ 0 := pow_ne_zero _ hN
  have hP0 : a 0 ^ 4 - a 1 ^ 4 ≠ 0 := fun h => hNFourth (by rw [← h1.1, h, map_zero])
  have hRBound : a 0 ^ 4 - a 2 ^ 4 ≠ 0 := fun h => hNFourth (by rw [← h1.2.1, h, map_zero])
  have hQNonneg : a 1 ^ 4 - a 2 ^ 4 ≠ 0 := fun h => hNFourth (by rw [← h1.2.2, h, map_zero])
  have heNeZero2 : e ≠ 0 := by
    rintro rfl
    apply hT
    rw [← he0, map_zero, zero_mul]
  have hGNe : e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ heNeZero2) hP0) (pow_ne_zero _ hRBound)) hQNonneg
  have hEvalEq41 : S.projectedUnitValuation (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) = X := by
    simp only [map_mul, map_pow, h1.1, h1.2.1, h1.2.2]
    rw [hX, ← he0, mul_pow, ← pow_mul, ← pow_mul]
    simp only [mul_assoc, ← pow_add]
  have hG2 : ∀ d, S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧ S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
    intro d
    by_cases hDerivAux9 : ∃ q, IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) q)
    · exact Construction13.step_sq_eval_bound hHeightEstimates hCBound hCAux7 D S a z X hz hs ht ho hA hB hO hNondeg hX hjm hUnit h1 e he d hDerivAux9
    · by_cases hTwoPow : ∃ q, e721402 (S.w d) (selectedColumn a (algebraMap K F z) q) < 1
      · exact Construction13.step_cube_bound hHeightEstimates hCBound hCAux7 D S a z X hz hs ht ho hA hB hO hNondeg hX hjm hUnit h1 e he d hDerivAux9 hTwoPow
      · exact Construction13.step_e_bound hHeightEstimates hCBound hCAux7 D S a z X hz hs ht ho hA hB hO hNondeg hX hjm hUnit h1 e he d hDerivAux9 hTwoPow
  have hGBound4 : ∀ d, S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) = X := fun d =>
    charP_root_val_eq S X ht.1.1 ht.1.2.1 (fun d => S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4))) (fun d => by simpa using hGNe)
      (fun d => (hG2 d).2) (fun d => by rw [S.size, hEvalEq41]) _ hGNe (by rw [hEvalEq41]) (fun d => le_rfl) d
  have h2 : ∀ d, S.w d ((a 0 ^ 4 - a 1 ^ 4) / (a 0 ^ 4 - a 2 ^ 4)) ≤ 1 := by
    intro d
    have eq : (a 0 ^ 4 - a 1 ^ 4) / (a 0 ^ 4 - a 2 ^ 4) = (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) / (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) := by
      rw [div_eq_div_iff hRBound hGNe]
      ring
    rw [eq, map_div₀, hGBound4 d, div_le_one₀ hXZero]
    exact (hG2 d).1
  have hK := ext_poly_eval_ne S a hN h1.1 h1.2.1 h1.2.2 h2
  have h4 := Construction13.step_e_lt_bound hHeightEstimates hCBound hCAux7 D S a z X hz hs ht ho hA hB hO hNondeg hX hjm hUnit h1 e he hK hGBound4
  refine ⟨hK, ext_poly_eval_val S a hs fun i j hij hi hj => ⟨?_, h4 i j hij hi hj⟩⟩
  obtain ⟨hu, hl⟩ := hMove5 i j hij hi hj
  have hWitness : S.projectedUnitValuation (e * (a i ^ 8 + a j ^ 8)) = f670928 D S.projectedUnitValuation a := by rw [map_mul, hu, he0]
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
  have hValH : S.w d h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  by_cases hg : g = 0
  · rw [hg, map_zero]
    exact zero_lt_iff.mpr hValH
  have hValG : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have hgValAux : S.projectedUnitValuation g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have hhValAux : S.projectedUnitValuation h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  have hl : size2 (S.projectedUnitValuation g) < size2 (S.projectedUnitValuation h) := by
    rcases (lt_iff_dim_ord hgValAux hhValAux).mp hgh with h1 | ⟨-, h2⟩
    · exact h1
    · rw [S.real2, S.real2] at h2
      exact absurd h2 (lt_irrefl 0)
  exact (lt_iff_dim_ord hValG hValH).mpr (Or.inl (by rw [S.size, S.size]; exact hl))

theorem ext_e_val_lt {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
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

theorem val_x_lt_of {F : Type} [Field F] (v : Valuation F Γ) {x : F} (hx : x ^ 8 = -1) :
    v x = 1 := by
  have hMulLe33 : v x ^ 8 = 1 := by rw [← map_pow, hx, Valuation.map_neg, map_one]
  rcases lt_trichotomy (v x) 1 with h | h | h
  · exact absurd hMulLe33 (ne_of_lt (pow_lt_one₀ zero_le h (by norm_num)))
  · exact h
  · exact absurd hMulLe33 (ne_of_gt (one_lt_pow₀ h (by norm_num)))

theorem val_p_lt_of {F : Type} [Field F] (v : Valuation F Γ) {p q r : F}
    (h : v (p - q) = v (q - r)) (hq : v q < v p) (hr : v r < v p) : False := by
  have e1 : v (p - q) = v p := Valuation.map_sub_eq_of_lt_left v hq
  have e3 : v (q - r) < v p := Valuation.map_sub_lt v hq hr
  rw [← h, e1] at e3
  exact lt_irrefl _ e3

theorem val_two_eq_of {F : Type} [Field F] (v : Valuation F Γ) (h2 : v 2 < 1) {p q : F}
    {T : Γ} (hT : T ≠ 0) (hp : v p = T) (hq : v q = T) (hd : v (p - q) = T) :
    v (p ^ 2 - q ^ 2) = T ^ 2 ∧ v (p ^ 2 + q ^ 2) = T ^ 2 := by
  have hUpperBound : 0 < T * T := zero_lt_iff.mpr (mul_ne_zero hT hT)
  have hsq : v ((p - q) ^ 2) = T ^ 2 := by rw [map_pow, hd]
  have hs1 : v (2 * q * (p - q)) < v ((p - q) ^ 2) := by
    rw [hsq, map_mul, map_mul, hq, hd, mul_assoc, sq]
    exact mul_lt_of_lt_one_left hUpperBound h2
  have hSqrtLe4 : v (2 * p * q) < v ((p - q) ^ 2) := by
    rw [hsq, map_mul, map_mul, hp, hq, mul_assoc, sq]
    exact mul_lt_of_lt_one_left hUpperBound h2
  constructor
  · have e : p ^ 2 - q ^ 2 = (p - q) ^ 2 + 2 * q * (p - q) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left v hs1, hsq]
  · have e : p ^ 2 + q ^ 2 = (p - q) ^ 2 + 2 * p * q := by ring
    rw [e, Valuation.map_add_eq_of_lt_left v hSqrtLe4, hsq]

theorem fin4_prod_le_pow (x : Fin 4 → Γ) (B : Γ) (hle : ∀ k, x k ≤ B) (hex : ∃ k, x k = B)
    (ten_pow_eight_le_T : ¬ (x 1 < x 0 ∧ x 2 < x 0)) (T1 : ¬ (x 0 < x 1 ∧ x 2 < x 1))
    (hMulLe17 : ¬ (x 0 < x 2 ∧ x 1 < x 2)) (U : ¬ (x 0 < x 3 ∧ x 1 < x 3 ∧ x 2 < x 3))
    (hPair01Bound : ¬ (x 0 = B ∧ x 1 = B ∧ x 2 < B ∧ x 3 < B))
    (hNotMax02 : ¬ (x 0 = B ∧ x 2 = B ∧ x 1 < B ∧ x 3 < B))
    (hNotMax12 : ¬ (x 1 = B ∧ x 2 = B ∧ x 0 < B ∧ x 3 < B))
    (i j : Fin 4) (hij : i ≠ j) (hi : x i < B) (hj : x j < B) : False := by
  have hN : ¬ (x 0 < B ∧ x 1 < B ∧ x 2 < B ∧ x 3 < B) := by
    rintro ⟨a0, a1, a2, a3⟩
    obtain ⟨m, hm⟩ := hex
    fin_cases m <;> simp_all
  clear hex
  have relativeMass := hle 0
  have l1 := hle 1
  have routing_lower_bound := hle 2
  have routing_index_count_le_two_pow_T := hle 3
  clear hle
  rcases relativeMass.lt_or_eq with h0 | h0 <;> rcases l1.lt_or_eq with h1 | h1 <;>
    rcases routing_lower_bound.lt_or_eq with h2 | h2 <;> rcases routing_index_count_le_two_pow_T.lt_or_eq with h3 | h3 <;>
    fin_cases i <;> fin_cases j <;> simp_all

theorem val_b_le_of {F : Type} [Field F] (v : Valuation F Γ) (b : Fin 4 → F) (B : Γ)
    (hB : B ≠ 0) (h2 : v 2 < 1) (hle : ∀ k, v (b k) ≤ B) (hex : ∃ k, v (b k) = B)
    (heq : b 0 ^ 2 + b 3 ^ 2 = b 1 ^ 2 + b 2 ^ 2)
    (h1 : v (b 0 - b 1) = v (b 0 - b 2)) (h3 : v (b 2 - b 1) = v (b 0 - b 2))
    (i j : Fin 4) (hij : i ≠ j) (hi : v (b i) < B) (hj : v (b j) < B) : False := by
  have hEntry2 : v (b 1 - b 0) = v (b 0 - b 2) := by rw [Valuation.map_sub_swap, h1]
  have hBlockUpperRight : v (b 1 - b 2) = v (b 0 - b 2) := by rw [Valuation.map_sub_swap, h3]
  have e2_zero : v (b 2 - b 0) = v (b 0 - b 2) := Valuation.map_sub_swap _ _ _
  have ten_pow_eight_le_T : ¬ (v (b 1) < v (b 0) ∧ v (b 2) < v (b 0)) := fun ⟨hq, hr⟩ =>
    val_p_lt_of v (p := b 0) (q := b 1) (r := b 2) (by rw [h1, hBlockUpperRight]) hq hr
  have T1 : ¬ (v (b 0) < v (b 1) ∧ v (b 2) < v (b 1)) := fun ⟨hq, hr⟩ =>
    val_p_lt_of v (p := b 1) (q := b 0) (r := b 2) (by rw [hEntry2]) hq hr
  have hMulLe17 : ¬ (v (b 0) < v (b 2) ∧ v (b 1) < v (b 2)) := fun ⟨hq, hr⟩ =>
    val_p_lt_of v (p := b 2) (q := b 0) (r := b 1) (by rw [e2_zero, h1]) hq hr
  have hSquareStrictMono : ∀ k l, v (b k) < v (b l) → v (b k ^ 2) < v (b l ^ 2) := fun k l h => by
    rw [map_pow, map_pow]
    exact pow_lt_pow_left₀ h zero_le (by norm_num)
  have U : ¬ (v (b 0) < v (b 3) ∧ v (b 1) < v (b 3) ∧ v (b 2) < v (b 3)) := by
    rintro ⟨hStepAux5, g1, g2⟩
    have e : b 3 ^ 2 = b 1 ^ 2 + b 2 ^ 2 - b 0 ^ 2 := by linear_combination heq
    have := Valuation.map_sub_lt v (Valuation.map_add_lt v (hSquareStrictMono 1 3 g1) (hSquareStrictMono 2 3 g2))
      (hSquareStrictMono 0 3 hStepAux5)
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
    rintro ⟨hStepAux5, g1, g2, reduce_last_normalized_ratio_eq_one⟩
    have hV : v (b 0 - b 2) = B := by
      rw [Valuation.map_sub_eq_of_lt_left v (by rw [hStepAux5]; exact g2), hStepAux5]
    have := (val_two_eq_of v h2 hB hStepAux5 g1 (h1.trans hV)).1
    have e : b 0 ^ 2 - b 1 ^ 2 = b 2 ^ 2 - b 3 ^ 2 := by linear_combination heq
    rw [e] at this
    exact absurd this (ne_of_lt (small 2 3 g2 reduce_last_normalized_ratio_eq_one).1)
  have hNotMax02 : ¬ (v (b 0) = B ∧ v (b 2) = B ∧ v (b 1) < B ∧ v (b 3) < B) := by
    rintro ⟨hStepAux5, g2, g1, reduce_last_normalized_ratio_eq_one⟩
    have hV : v (b 0 - b 1) = B := by
      rw [Valuation.map_sub_eq_of_lt_left v (by rw [hStepAux5]; exact g1), hStepAux5]
    have := (val_two_eq_of v h2 hB hStepAux5 g2 (h1.symm.trans hV)).1
    have e : b 0 ^ 2 - b 2 ^ 2 = b 1 ^ 2 - b 3 ^ 2 := by linear_combination heq
    rw [e] at this
    exact absurd this (ne_of_lt (small 1 3 g1 reduce_last_normalized_ratio_eq_one).1)
  have hNotMax12 : ¬ (v (b 1) = B ∧ v (b 2) = B ∧ v (b 0) < B ∧ v (b 3) < B) := by
    rintro ⟨g1, g2, hStepAux5, reduce_last_normalized_ratio_eq_one⟩
    have hV : v (b 1 - b 0) = B := by
      rw [Valuation.map_sub_eq_of_lt_left v (by rw [g1]; exact hStepAux5), g1]
    have := (val_two_eq_of v h2 hB g2 g1 (h3.trans (hEntry2.symm.trans hV))).2
    have e : b 2 ^ 2 + b 1 ^ 2 = b 0 ^ 2 + b 3 ^ 2 := by linear_combination -heq
    rw [e] at this
    exact absurd this (ne_of_lt (small 0 3 hStepAux5 reduce_last_normalized_ratio_eq_one).2)
  exact fin4_prod_le_pow (fun k => v (b k)) B hle hex ten_pow_eight_le_T T1 hMulLe17 U hPair01Bound hNotMax02 hNotMax12 i j hij hi hj

theorem val_a_le_of {F : Type} [Field F] (v : Valuation F Γ) (a b : Fin 4 → F)
    (h1 : ∀ k, ∃ l, v (b k) = v (a l)) (h2 : ∀ l, ∃ k, v (a l) = v (b k)) :
    n746359 v b = n746359 v a := by
  unfold n746359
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
    (hn : n746359 v b = n746359 v a) (ha : n746359 v a ≠ 0)
    (hno : ∀ i j, i ≠ j → v (a i) < n746359 v a → v (a j) < n746359 v a → False) : ¬ e721402 v b < 1 := by
  intro h
  unfold e721402 at h
  rw [hn, div_lt_one₀ (zero_lt_iff.mpr ha), max_lt_iff, hi, hj] at h
  exact hno i j hij h.1 h.2

theorem step_coeff_lt_bound (hHeightEstimates : DyadicOcticApproximationBounds) (hCBound : Choice) (hCAux7 : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X) (ho : IsSelectionBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) (hO : ¬ ∀ i j, S.projectedUnitValuation (a i - a j) < n746359 S.projectedUnitValuation a)
    (hK : (∃ c : K, S.projectedUnitValuation (algebraMap K F c) = 1 ∧ S.projectedUnitValuation (algebraMap K F c - 1) = 1 ∧
      S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) = n746359 S.projectedUnitValuation a ^ 4 ∧
      S.projectedUnitValuation ((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) < n746359 S.projectedUnitValuation a ^ 4)) :
    ∀ d q, ¬ e721402 (S.w d) (selectedColumn a (algebraMap K F z) q) < 1 := by
  intro d
  obtain ⟨c, hc1, hcBound3, hB0, hlt⟩ := hK
  have h2 : S.w d 2 < 1 := by
    have := ext_e_val_le S d (g := 2) (h := 1) (by rw [map_one]; simpa using S.small)
    rwa [map_one] at this
  have hZetaPowEight : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hζ : S.w d (algebraMap K F z) = 1 := val_x_lt_of _ hZetaPowEight
  have hcSpec : S.w d (algebraMap K F c) = 1 := ext_e_val_lt S d c hc1
  have hcEq7 : S.w d (algebraMap K F c - 1) = 1 := by
    rw [← map_one (algebraMap K F), ← map_sub]
    exact ext_e_val_lt S d _ (by rw [map_sub, map_one]; exact hcBound3)
  have hlt' : S.w d ((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) <
      S.w d (a 0 ^ 4 - a 2 ^ 4) := ext_e_val_le S d (by rw [hB0]; exact hlt)
  have e1 : S.w d (a 0 ^ 4 - a 1 ^ 4) = S.w d (a 0 ^ 4 - a 2 ^ 4) := by
    have e : a 0 ^ 4 - a 1 ^ 4 = algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4) +
        ((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) := by ring
    have h' : S.w d (algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) = S.w d (a 0 ^ 4 - a 2 ^ 4) := by
      rw [map_mul, hcSpec, one_mul]
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [h']; exact hlt'), h']
  have e3 : S.w d (a 2 ^ 4 - a 1 ^ 4) = S.w d (a 0 ^ 4 - a 2 ^ 4) := by
    have e : a 2 ^ 4 - a 1 ^ 4 = (algebraMap K F c - 1) * (a 0 ^ 4 - a 2 ^ 4) +
        ((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) := by ring
    have h' : S.w d ((algebraMap K F c - 1) * (a 0 ^ 4 - a 2 ^ 4)) =
        S.w d (a 0 ^ 4 - a 2 ^ 4) := by
      rw [map_mul, hcEq7, one_mul]
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [h']; exact hlt'), h']
  have hle : ∀ k, S.w d (a k) ≤ n746359 (S.w d) a := fun k =>
    Finset.le_sup (f := fun i => S.w d (a i)) (Finset.mem_univ k)
  have hnA : n746359 (S.w d) a ≠ 0 := by
    intro h
    have := hle 0
    rw [h] at this
    exact hs.ne 0 ((Valuation.zero_iff _).mp (le_antisymm this zero_le))
  have hno : ∀ i j, i ≠ j → S.w d (a i) < n746359 (S.w d) a → S.w d (a j) < n746359 (S.w d) a →
      False := by
    intro i j hij hi hj
    obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.w d (a i))
    refine val_b_le_of (S.w d) (fun k => a k ^ 4) (n746359 (S.w d) a ^ 4) (pow_ne_zero _ hnA)
      h2 (fun k => ?_) ⟨m, ?_⟩ ?_ e1 e3 i j hij ?_ ?_
    · simp only [map_pow]
      exact pow_le_pow_left₀ zero_le (hle k) 4
    · simp only [map_pow]
      have hm' : n746359 (S.w d) a = S.w d (a m) := hm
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
      (val_a_le_of _ a _
        (fun k => by fin_cases k <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, Fin.exists_fin_succ])
        (fun l => by fin_cases l <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, Fin.exists_fin_succ]))
      hnA hno
  · exact val_a_lt_of _ a _ 0 2 (by decide) (by simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates])
      (by simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates])
      (val_a_le_of _ a _
        (fun k => by fin_cases k <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, Fin.exists_fin_succ])
        (fun l => by fin_cases l <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, Fin.exists_fin_succ]))
      hnA hno
  · exact val_a_lt_of _ a _ 1 3 (by decide) (by simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3])
      (by simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3])
      (val_a_le_of _ a _
        (fun k => by fin_cases k <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, Fin.exists_fin_succ])
        (fun l => by fin_cases l <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, Fin.exists_fin_succ]))
      hnA hno
  · exact val_a_lt_of _ a _ 0 3 (by decide) (by simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates])
      (by simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, hζ])
      (val_a_le_of _ a _
        (fun k => by fin_cases k <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, hζ, Fin.exists_fin_succ])
        (fun l => by fin_cases l <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, hζ, Fin.exists_fin_succ]))
      hnA hno
  · exact val_a_lt_of _ a _ 2 1 (by decide) (by simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3])
      (by simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, hζ])
      (val_a_le_of _ a _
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

theorem ext_coeff_lt_bound {K F : Type} [Field K] [Field F] [Algebra K F]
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

theorem val_zeta_le_of {F : Type} [Field F] (w : Valuation F Γ) {ζ : F}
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
      exact val_zeta_le_of w hζ
  have hD : ∀ k, D (u k) = 0 := fun k => by
    rcases hu k with h | h
    · rw [h, Derivation.map_one_eq_zero]
    · rw [h, Derivation.map_algebraMap]
  refine ⟨σ, hσ, fun k => by rw [hb, map_mul, hw, one_mul], fun k l => ?_⟩
  have e : derivativeBracket D (selectedColumn a (algebraMap K F z) q) k l = u k * u l * derivativeBracket D a (σ k) (σ l) := by
    simp only [derivativeBracket, hb, Derivation.leibniz, hD, smul_eq_mul]
    ring
  rw [e, map_mul, map_mul, hw, hw, one_mul, one_mul]

theorem val_a_le_one {F : Type} [Field F] (w : Valuation F Γ) (a b : Fin 4 → F)
    (σ : Fin 4 → Fin 4) (hσ : Function.Bijective σ) (hb : ∀ k, w (b k) = w (a (σ k))) :
    n746359 w b = n746359 w a := by
  unfold n746359
  apply le_antisymm
  · exact Finset.sup_le fun k _ => by
      rw [hb]
      exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ (σ k))
  · exact Finset.sup_le fun k _ => by
      obtain ⟨j, rfl⟩ := hσ.2 k
      rw [← hb]
      exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ j)

theorem val_b_le_one {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (N : Γ) (hN : N ≠ 0) (hnA : n746359 w b = N) (h0 : w (b 0) ≤ N) (h1 : w (b 1) ≤ N)
    (h : ¬ e721402 w b < 1) : w (b 0) = N ∨ w (b 1) = N := by
  unfold e721402 at h
  rw [hnA, div_lt_one₀ (zero_lt_iff.mpr hN), not_lt] at h
  rcases max_choice (w (b 0)) (w (b 1)) with e | e
  · rw [e] at h
    exact Or.inl (le_antisymm h0 h)
  · rw [e] at h
    exact Or.inr (le_antisymm h1 h)

theorem fin4_exists_of_pairs {P : Fin 4 → Prop} (e1 : P 0 ∨ P 1) (e2 : P 0 ∨ P 2)
    (e3 : P 0 ∨ P 3) (hEstimate12 : P 2 ∨ P 3) (hRelBound : P 1 ∨ P 3) (hSix2 : P 2 ∨ P 1) :
    ∀ k l, k ≠ l → P k ∨ P l := by
  intro k l hCeil
  fin_cases k <;> fin_cases l <;> simp at hCeil ⊢ <;> tauto

theorem ext_pair_val_le {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (a : Fin 4 → F) (hNonzero : ∀ i, a i ≠ 0)
    (i j : Fin 4) (κ : K) (hκ : S.projectedUnitValuation (algebraMap K F κ) = f670928 D S.projectedUnitValuation a)
    (hl : S.projectedUnitValuation (derivativeBracket D a i j / (a i * a j) - algebraMap K F κ) < f670928 D S.projectedUnitValuation a) :
    S.w d (derivativeBracket D a i j) = f670928 D S.projectedUnitValuation a * (S.w d (a i) * S.w d (a j)) := by
  rw [← hκ] at hl
  have h2 := ext_coeff_le_bound S d hl
  have h3 := (S.w d).map_add_eq_of_lt_left h2
  rw [add_sub_cancel, ext_coeff_lt_bound, hκ] at h3
  have e : derivativeBracket D a i j = derivativeBracket D a i j / (a i * a j) * (a i * a j) :=
    (div_mul_cancel₀ _ (mul_ne_zero (hNonzero i) (hNonzero j))).symm
  rw [e, map_mul, h3, map_mul]

theorem step_pair_bound (hHeightEstimates : DyadicOcticApproximationBounds) (hCBound : Choice) (hCAux7 : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X) (ho : IsSelectionBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.projectedUnitValuation a ^ 4)
    (hO : ¬ ∀ i j, S.projectedUnitValuation (a i - a j) < n746359 S.projectedUnitValuation a)
    (hK : (∃ c : K, S.projectedUnitValuation (algebraMap K F c) = 1 ∧ S.projectedUnitValuation (algebraMap K F c - 1) = 1 ∧
      S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) = n746359 S.projectedUnitValuation a ^ 4 ∧
      S.projectedUnitValuation ((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) < n746359 S.projectedUnitValuation a ^ 4) ∧
    (∀ i j, i ≠ j → S.projectedUnitValuation (a i) = n746359 S.projectedUnitValuation a → S.projectedUnitValuation (a j) = n746359 S.projectedUnitValuation a → ∃ κ : K,
      S.projectedUnitValuation (algebraMap K F κ) = f670928 D S.projectedUnitValuation a ∧
      S.projectedUnitValuation (derivativeBracket D a i j / (a i * a j) - algebraMap K F κ) < f670928 D S.projectedUnitValuation a))
    (hF : ∀ d q, ¬ e721402 (S.w d) (selectedColumn a (algebraMap K F z) q) < 1) :
    ∀ d q, ¬ IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) q) := by
  intro d q0 hRBound
  have hNonzero : ∀ i, a i ≠ 0 := hs.ne
  have hX : X ≠ 0 := ht.1.1
  have hPos10 : f670928 D S.projectedUnitValuation a ≠ 0 := by
    intro h0
    apply hX
    have : X ^ 2 = 0 := by rw [hB, h0]; simp
    exact pow_eq_zero_iff (by norm_num) |>.mp this
  have hN : n746359 (S.w d) a ≠ 0 := by
    intro h0
    have : S.w d (a 0) ≤ n746359 (S.w d) a :=
      Finset.le_sup (f := fun i => S.w d (a i)) (Finset.mem_univ 0)
    rw [h0] at this
    exact hNonzero 0 (by simpa using le_antisymm this zero_le)
  have hsub : ∀ k, S.projectedUnitValuation (a k) ≠ n746359 S.projectedUnitValuation a → S.w d (a k) ≠ n746359 (S.w d) a := by
    intro k hk
    obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.projectedUnitValuation (a i))
    have h1 : S.projectedUnitValuation (a k) < S.projectedUnitValuation (a m) := by
      rw [← hm]
      exact lt_of_le_of_ne (Finset.le_sup (f := fun i => S.projectedUnitValuation (a i)) (Finset.mem_univ k)) hk
    have h2 := ext_coeff_le_bound S d h1
    exact ne_of_lt (lt_of_lt_of_le h2
      (Finset.le_sup (f := fun i => S.w d (a i)) (Finset.mem_univ m)))
  have hG : ∀ q, S.w d (selectedColumn a (algebraMap K F z) q 0) = n746359 (S.w d) a ∨
      S.w d (selectedColumn a (algebraMap K F z) q 1) = n746359 (S.w d) a := by
    intro q
    obtain ⟨σ, hσ, hwb, -⟩ := ext_eval_zeta_val D (S.w d) a z hz q
    have hnA := val_a_le_one (S.w d) a _ σ hσ hwb
    refine val_b_le_one (S.w d) _ _ hN hnA ?_ ?_ (hF d q)
    · rw [hwb]
      exact Finset.le_sup (f := fun i => S.w d (a i)) (Finset.mem_univ _)
    · rw [hwb]
      exact Finset.le_sup (f := fun i => S.w d (a i)) (Finset.mem_univ _)
  have hZetaAux12 : S.w d (algebraMap K F z) = 1 :=
    val_zeta_le_of _ (by rw [← map_pow, hz, map_neg, map_one])
  have hOneOfPairMax : ∀ k l, k ≠ l → S.w d (a k) = n746359 (S.w d) a ∨ S.w d (a l) = n746359 (S.w d) a := by
    have e1 := hG (0, false)
    have e2 := hG (1, false)
    have e3 := hG (2, false)
    have hEstimate12 := hG (0, true)
    have hRelBound := hG (1, true)
    have hSix2 := hG (2, true)
    simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, hZetaAux12] at e1 e2 e3 hEstimate12 hRelBound hSix2
    exact fin4_exists_of_pairs (P := fun i => S.w d (a i) = n746359 (S.w d) a) e1 e2 e3 hEstimate12 hRelBound hSix2
  have hGood : ∀ i j, i ≠ j → S.w d (a i) = n746359 (S.w d) a → S.w d (a j) = n746359 (S.w d) a →
      f670928 D S.projectedUnitValuation a * n746359 (S.w d) a ^ 2 ≤ S.w d (derivativeBracket D a i j) := by
    intro i j hij hi hj
    have hiBound3 : S.projectedUnitValuation (a i) = n746359 S.projectedUnitValuation a := by
      by_contra h
      exact hsub i h hi
    have hj0 : S.projectedUnitValuation (a j) = n746359 S.projectedUnitValuation a := by
      by_contra h
      exact hsub j h hj
    obtain ⟨κ, hκ, hl⟩ := hK.2 i j hij hiBound3 hj0
    rw [ext_pair_val_le S d a hNonzero i j κ hκ hl, hi, hj, sq]
  have TowerZeroBound : ∀ q, f670928 D S.projectedUnitValuation a ≤ o153732 D (S.w d) (selectedColumn a (algebraMap K F z) q) := by
    intro q
    obtain ⟨σ, hσ, hwb, hLabelBound⟩ := ext_eval_zeta_val D (S.w d) a z hz q
    have hnA := val_a_le_one (S.w d) a _ σ hσ hwb
    have hnn : o153732 D (S.w d) (selectedColumn a (algebraMap K F z) q) =
        max (S.w d (derivativeBracket D a (σ 0) (σ 1))) (S.w d (derivativeBracket D a (σ 2) (σ 3))) / n746359 (S.w d) a ^ 2 := by
      unfold o153732
      rw [hnA, hLabelBound, hLabelBound]
    rw [hnn, le_div_iff₀ (zero_lt_iff.mpr (pow_ne_zero 2 hN))]
    by_cases hPair2 : S.w d (a (σ 0)) = n746359 (S.w d) a ∧ S.w d (a (σ 1)) = n746359 (S.w d) a
    · exact le_trans (hGood _ _ (hσ.1.ne (by decide)) hPair2.1 hPair2.2) (le_max_left _ _)
    · have hx : ∃ x, ¬ S.w d (a x) = n746359 (S.w d) a ∧ x ≠ σ 2 ∧ x ≠ σ 3 := by
        by_cases h0 : S.w d (a (σ 0)) = n746359 (S.w d) a
        · exact ⟨σ 1, fun h => hPair2 ⟨h0, h⟩, hσ.1.ne (by decide), hσ.1.ne (by decide)⟩
        · exact ⟨σ 0, h0, hσ.1.ne (by decide), hσ.1.ne (by decide)⟩
      obtain ⟨x, hx, hx2, hx3⟩ := hx
      have h2 := (hOneOfPairMax x (σ 2) hx2).resolve_left hx
      have h3 := (hOneOfPairMax x (σ 3) hx3).resolve_left hx
      exact le_trans (hGood _ _ (hσ.1.ne (by decide)) h2 h3) (le_max_right _ _)
  have h : ∃ q, IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) q) := ⟨q0, hRBound⟩
  have hq := h.choose_spec
  set b := selectedColumn a (algebraMap K F z) h.choose with hbDef
  have hxi : selectedPrimaryBoundSquared D (S.w d) (S.δ d) a (algebraMap K F z) = primaryBoundSquared D (S.w d) (S.δ d) b := by
    unfold selectedPrimaryBoundSquared
    rw [dif_pos h]
  unfold IsAdmissibleBlock at hq
  rw [if_neg (hF d h.choose)] at hq
  have hlt : o153732 D (S.w d) b < f670928 D (S.w d) b := hq.2.2.1
  have hz2 : (o153732 D (S.w d) b * f670928 D (S.w d) b) ^ 2 ≤ primaryBoundSquared D (S.w d) (S.δ d) b := by
    unfold primaryBoundSquared
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hBounded3 : primaryBoundSquared D (S.w d) (S.δ d) b ≤ f670928 D S.projectedUnitValuation a ^ 4 := by
    rw [← hxi, ← hB]
    exact ht.1.2.2.2 d
  have hk := TowerZeroBound h.choose
  have hpos : 0 < f670928 D S.projectedUnitValuation a := zero_lt_iff.mpr hPos10
  have hm : f670928 D S.projectedUnitValuation a * f670928 D S.projectedUnitValuation a < o153732 D (S.w d) b * f670928 D (S.w d) b :=
    calc f670928 D S.projectedUnitValuation a * f670928 D S.projectedUnitValuation a ≤ o153732 D (S.w d) b * f670928 D S.projectedUnitValuation a :=
          mul_le_mul_of_nonneg_right hk zero_le
      _ < o153732 D (S.w d) b * f670928 D (S.w d) b :=
        mul_lt_mul_of_pos_left (lt_of_le_of_lt hk hlt) (lt_of_lt_of_le hpos hk)
  have hHalfBound := pow_lt_pow_left₀ hm zero_le (n := 2) (by norm_num)
  rw [← sq, ← pow_mul] at hHalfBound
  exact absurd (lt_of_lt_of_le hHalfBound (le_trans hz2 hBounded3)) (lt_irrefl _)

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
  have hhNonneg2 : S.projectedUnitValuation h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  have hl : size2 (S.projectedUnitValuation g) ≤ size2 (S.projectedUnitValuation h) := by
    rw [← S.size d g, ← S.size d h]
    exact le_of_dim_le ((Valuation.ne_zero_iff _).mpr hg)
      ((Valuation.ne_zero_iff _).mpr hh) hle
  rcases hl.lt_or_eq with hl | hl
  · exact (lt_of_dim_lt_both hg0 hhNonneg2 hl).le
  · exact (eq_of_dim_eq_of_valuation_order_eq8 hg0 hhNonneg2 hl (by rw [S.real2, S.real2])).le

theorem ext_final_val_lt {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0)
    (hlt : S.projectedUnitValuation g < S.projectedUnitValuation h) : S.w d g < S.w d h := by
  have hg0 : S.projectedUnitValuation g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have hhNonneg2 : S.projectedUnitValuation h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  have hl : size2 (S.projectedUnitValuation g) < size2 (S.projectedUnitValuation h) := by
    rcases (le_of_dim_le hg0 hhNonneg2 hlt.le).lt_or_eq with hl | hl
    · exact hl
    · exact absurd (eq_of_dim_eq_of_valuation_order_eq8 hg0 hhNonneg2 hl (by rw [S.real2, S.real2])) hlt.ne
  apply lt_of_dim_lt_both ((Valuation.ne_zero_iff _).mpr hg)
    ((Valuation.ne_zero_iff _).mpr hh)
  rw [S.size d g, S.size d h]
  exact hl

theorem ext_final_root_unique {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (i : Fin 4) (hi : S.w d (a i) = n746359 (S.w d) a) : S.projectedUnitValuation (a i) = n746359 S.projectedUnitValuation a := by
  apply le_antisymm (Finset.le_sup (f := fun k => S.projectedUnitValuation (a k)) (Finset.mem_univ i))
  apply Finset.sup_le
  intro k _
  apply ext_final_val_le S d (ha k) (ha i)
  rw [hi]
  exact Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ k)

theorem val_a_final_le {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (i j : Fin 4) (h : n746359 w a ≤ max (w (a i)) (w (a j))) :
    w (a i) = n746359 w a ∨ w (a j) = n746359 w a := by
  have hi : w (a i) ≤ n746359 w a := Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ i)
  have hj : w (a j) ≤ n746359 w a := Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ j)
  rcases max_choice (w (a i)) (w (a j)) with e | e
  · rw [e] at h
    exact Or.inl (le_antisymm hi h)
  · rw [e] at h
    exact Or.inr (le_antisymm hj h)

theorem val_a_final_lt {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (ha : a 0 ≠ 0) (h : ¬ e721402 w a < 1) : n746359 w a ≤ max (w (a 0)) (w (a 1)) := by
  have hpos : 0 < n746359 w a :=
    lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr ha))
      (Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ 0))
  unfold e721402 at h
  rw [div_lt_one₀ hpos] at h
  exact not_lt.mp h

theorem val_a_final_eq {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) :
    n746359 w a ≤ n746359 w (swapPairs3 a) := by
  apply Finset.sup_le
  intro k _
  have e : a k = swapPairs3 a (k + 2) := by fin_cases k <;> rfl
  rw [e]
  exact Finset.le_sup (f := fun k => w (swapPairs3 a k)) (Finset.mem_univ _)

theorem ext_final_root_exists {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (X : Γ) (ha : ∀ i, a i ≠ 0)
    (hB : X ^ 2 = f670928 D S.projectedUnitValuation a ^ 4)
    (hK : ∀ i j, i ≠ j → S.projectedUnitValuation (a i) = n746359 S.projectedUnitValuation a → S.projectedUnitValuation (a j) = n746359 S.projectedUnitValuation a → ∃ κ : K,
      S.projectedUnitValuation (algebraMap K F κ) = f670928 D S.projectedUnitValuation a ∧
      S.projectedUnitValuation (derivativeBracket D a i j / (a i * a j) - algebraMap K F κ) < f670928 D S.projectedUnitValuation a)
    (d : S.Dir) (i j : Fin 4) (hij : i ≠ j) (hi : S.w d (a i) = n746359 (S.w d) a)
    (hj : S.w d (a j) = n746359 (S.w d) a) : X ^ 2 ≤ f670928 D (S.w d) a ^ 4 := by
  rw [hB]
  apply pow_le_pow_left'
  obtain ⟨κ, hκ, hr⟩ :=
    hK i j hij (ext_final_root_unique S d a ha i hi) (ext_final_root_unique S d a ha j hj)
  by_cases hKappaPos : algebraMap K F κ = 0
  · rw [← hκ, hKappaPos, map_zero]
    exact zero_le
  have hKappaVal2 : S.w d (algebraMap K F κ) = S.projectedUnitValuation (algebraMap K F κ) :=
    eq_of_dim_eq_of_valuation_order_eq8 ((Valuation.ne_zero_iff _).mpr hKappaPos) ((Valuation.ne_zero_iff _).mpr hKappaPos)
      (S.size d _) (by rw [S.const, S.real2])
  have hwr : S.w d (derivativeBracket D a i j / (a i * a j)) = S.w d (algebraMap K F κ) := by
    apply Valuation.map_eq_of_sub_lt
    by_cases hz : derivativeBracket D a i j / (a i * a j) - algebraMap K F κ = 0
    · rw [hz, map_zero]
      exact zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hKappaPos)
    · exact ext_final_val_lt S d hz hKappaPos (by rw [hκ]; exact hr)
  have hLabelBound : derivativeBracket D a i j = derivativeBracket D a i j / (a i * a j) * (a i * a j) :=
    (div_mul_cancel₀ _ (mul_ne_zero (ha i) (ha j))).symm
  have hN : n746359 (S.w d) a ≠ 0 := hi ▸ (Valuation.ne_zero_iff _).mpr (ha i)
  rw [← hκ, ← hKappaVal2, ← hwr]
  unfold f670928
  rw [le_div_iff₀ (zero_lt_iff.mpr (pow_ne_zero 2 hN))]
  calc S.w d (derivativeBracket D a i j / (a i * a j)) * n746359 (S.w d) a ^ 2 = S.w d (derivativeBracket D a i j) := by
        rw [hLabelBound, map_mul, map_mul, hi, hj, sq, div_mul_cancel₀ _ (mul_ne_zero (ha i) (ha j))]
    _ ≤ _ := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (derivativeBracket D a q.1 q.2))
        (Finset.mem_univ (i, j))

theorem step_final_bound (hHeightEstimates : DyadicOcticApproximationBounds) (hCBound : Choice) (hCAux7 : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (ht : Top S a (algebraMap K F z) X) (ho : IsSelectionBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.projectedUnitValuation a ^ 4)
    (hO : ¬ ∀ i j, S.projectedUnitValuation (a i - a j) < n746359 S.projectedUnitValuation a)
    (hK : (∃ c : K, S.projectedUnitValuation (algebraMap K F c) = 1 ∧ S.projectedUnitValuation (algebraMap K F c - 1) = 1 ∧
      S.projectedUnitValuation (a 0 ^ 4 - a 2 ^ 4) = n746359 S.projectedUnitValuation a ^ 4 ∧
      S.projectedUnitValuation ((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) < n746359 S.projectedUnitValuation a ^ 4) ∧
    (∀ i j, i ≠ j → S.projectedUnitValuation (a i) = n746359 S.projectedUnitValuation a → S.projectedUnitValuation (a j) = n746359 S.projectedUnitValuation a → ∃ κ : K,
      S.projectedUnitValuation (algebraMap K F κ) = f670928 D S.projectedUnitValuation a ∧
      S.projectedUnitValuation (derivativeBracket D a i j / (a i * a j) - algebraMap K F κ) < f670928 D S.projectedUnitValuation a))
    (hF : ∀ d q, ¬ e721402 (S.w d) (selectedColumn a (algebraMap K F z) q) < 1)
    (hG : ∀ d q, ¬ IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) q)) :
    ∀ d, X ^ 2 ≤ f670928 D (S.w d) a ^ 4 := by
  intro d
  have ha := hs.ne
  have e0 : selectedColumn a (algebraMap K F z) (0, false) = a := by simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates]
  have e1 : selectedColumn a (algebraMap K F z) (0, true) = swapPairs3 a := by simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates]
  have hPair2 := hF d (0, false)
  have h23 := hF d (0, true)
  rw [e0] at hPair2
  rw [e1] at h23
  have hTriZeroOne := val_a_final_le (S.w d) a 0 1 (val_a_final_lt (S.w d) a (ha 0) hPair2)
  have hMax23 : S.w d (a 2) = n746359 (S.w d) a ∨ S.w d (a 3) = n746359 (S.w d) a := by
    apply val_a_final_le (S.w d) a 2 3
    exact le_trans (val_a_final_eq (S.w d) a)
      (val_a_final_lt (S.w d) (swapPairs3 a) (ha 2) h23)
  have st := ext_final_root_exists S a X ha hB hK.2 d
  rcases hTriZeroOne with h0 | h0 <;> rcases hMax23 with h2 | h2
  · exact st 0 2 (by decide) h0 h2
  · exact st 0 3 (by decide) h0 h2
  · exact st 1 2 (by decide) h0 h2
  · exact st 1 3 (by decide) h0 h2

end main_frame_reduction

theorem main_frame_reduction : Hypotheses2 SegmentOutputsTransfer := by
  intro hHeightEstimates hCBound hCAux7 K F _ _ _ _ _ D S a z X hz hs ht ho
  have hA := main_frame_reduction.step_height_bound hHeightEstimates hCBound hCAux7 D S a z X hz hs ht ho
  have hB := main_frame_reduction.step_coeff_bound hHeightEstimates hCBound hCAux7 D S a z X hz hs ht ho hA
  have key : (∀ d q, ¬ e721402 (S.w d) (selectedColumn a (algebraMap K F z) q) < 1) ∧
      (∀ d, ¬ ∃ q, IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) q)) ∧
      ∀ d, X ^ 2 ≤ f670928 D (S.w d) a ^ 4 := by
    by_cases hO : ∀ i j, S.projectedUnitValuation (a i - a j) < n746359 S.projectedUnitValuation a
    · have hC := main_frame_reduction.step_disc_bound hHeightEstimates hCBound hCAux7 D S a z X hz hs ht ho hA hB hO
      have hD := main_frame_reduction.step_char_bound hHeightEstimates hCBound hCAux7 D S a z X hz hs ht ho hA hB hO hC
      exact ⟨hC, fun d ⟨q, hq⟩ => (hD d).1 q hq, fun d => (hD d).2⟩
    · have hK := main_frame_reduction.step_e_le_bound hHeightEstimates hCBound hCAux7 D S a z X hz hs ht ho hA hB hO
      have hF := main_frame_reduction.step_coeff_lt_bound hHeightEstimates hCBound hCAux7 D S a z X hz hs ht ho hA hO hK.1
      have hG := main_frame_reduction.step_pair_bound hHeightEstimates hCBound hCAux7 D S a z X hz hs ht ho hA hB hO hK hF
      have hH := main_frame_reduction.step_final_bound hHeightEstimates hCBound hCAux7 D S a z X hz hs ht ho hA hB hO hK hF hG
      exact ⟨hF, fun d ⟨q, hq⟩ => hG d q hq, hH⟩
  intro d
  refine main_frame_reduction.segment_outputs_of_top_no_admissible_block S a _ X ht key.2.1 (fun d => ?_) d
  have h2 : ¬ ∃ q, e721402 (S.w d) (selectedColumn a (algebraMap K F z) q) < 1 := fun ⟨q, hq⟩ => key.1 d q hq
  unfold selectedPrimaryBoundSquared
  rw [dif_neg (key.2.1 d), dif_neg h2]
  exact le_trans (key.2.2 d) (pow_le_pow_left' (le_max_left _ _) 4)

end ArithmeticCore.ExistsOcticWithUniqueSingularRoot
