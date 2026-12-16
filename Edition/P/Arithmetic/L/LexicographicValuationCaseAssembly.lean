/- Reading edition
Combines derivation estimates for flat, rigid and isolated cases using projections of
lexicographic valuations and permutations of four coordinates to establish the conditional
selection result.
-/

import P.Arithmetic.F.FourPolynomialDegreeAndPlaceReductions

noncomputable section

namespace ArithmeticCore.DiophantineExamples

open ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth Polynomial Equiv
open Classical

namespace LexicographicValuations

theorem eq_zero_or_exists_lex_coordinates (γ : Γ) :
    γ = 0 ∨ ∃ (r : ℝ) (n : ℤ), γ = ((Multiplicative.ofAdd (toLex (r, n)) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  rcases eq_or_ne γ 0 with h | h
  · exact Or.inl h
  · refine Or.inr ⟨(ofLex (Multiplicative.toAdd (WithZero.unzero h))).1,
      (ofLex (Multiplicative.toAdd (WithZero.unzero h))).2, ?_⟩
    conv_lhs => rw [← WithZero.coe_unzero h]
    rfl

theorem dim_lex_pair (r : ℝ) (n : ℤ) :
    size2 ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = r := by
  unfold size2
  split_ifs with h
  · exact absurd h WithZero.coe_ne_zero
  · rw [WithZero.unzero_coe]
    rfl

theorem valuation_order_lex_pair (r : ℝ) (n : ℤ) :
    secondaryOrder ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = -n := by
  unfold secondaryOrder
  split_ifs with h
  · exact absurd h WithZero.coe_ne_zero
  · rw [WithZero.unzero_coe]
    rfl

theorem exists_monotone_order_contraction : ∃ φ : Γ →*₀ Γ, Monotone φ ∧ (∀ γ, secondaryOrder γ = 0 → φ γ = γ) ∧
    ∀ a b : Γ, size2 a = size2 b → (a = 0 ↔ b = 0) → φ a = φ b := by
  let f : Multiplicative (ℝ ×ₗ ℤ) →* Multiplicative (ℝ ×ₗ ℤ) :=
    { toFun := fun x => Multiplicative.ofAdd (toLex ((ofLex (Multiplicative.toAdd x)).1, (0 : ℤ)))
      map_one' := rfl
      map_mul' := fun x y => by
        show Multiplicative.ofAdd _ = Multiplicative.ofAdd (_ + _)
        congr 1 }
  have hf : Monotone f := by
    intro x y hxy
    have hxy' := Multiplicative.toAdd_le.mpr hxy
    rw [← Multiplicative.toAdd_le]
    show (toLex ((ofLex (Multiplicative.toAdd x)).1, (0 : ℤ)) : ℝ ×ₗ ℤ) ≤
      toLex ((ofLex (Multiplicative.toAdd y)).1, (0 : ℤ))
    rw [Prod.Lex.toLex_le_toLex']
    exact ⟨Prod.Lex.monotone_fst (Multiplicative.toAdd x) (Multiplicative.toAdd y) hxy',
      fun _ => le_rfl⟩
  have hMapOfAdd : ∀ (r : ℝ) (n : ℤ), WithZero.map' f ((Multiplicative.ofAdd (toLex (r, n)) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) = ((Multiplicative.ofAdd (toLex (r, (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) := fun r n => rfl
  refine ⟨WithZero.map' f, WithZero.map'_mono hf, fun γ hγ => ?_, fun a b hab hz => ?_⟩
  · rcases eq_zero_or_exists_lex_coordinates γ with h | ⟨r, n, rfl⟩
    · rw [h]; rfl
    · rw [valuation_order_lex_pair] at hγ
      have hn : n = 0 := by omega
      rw [hMapOfAdd, hn]
  · rcases eq_zero_or_exists_lex_coordinates a with ha | ⟨r, n, rfl⟩
    · have hb : b = 0 := hz.mp ha
      rw [ha, hb]
    · rcases eq_zero_or_exists_lex_coordinates b with hb | ⟨r', n', rfl⟩
      · exact absurd (hz.mpr hb) WithZero.coe_ne_zero
      · rw [dim_lex_pair, dim_lex_pair] at hab
        rw [hMapOfAdd, hMapOfAdd, hab]

theorem two_lt_one_and_strict_gap_transfer (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) :
    S.w d 2 < 1 ∧ S.projectedUnitValuation 2 < 1 ∧
      ∀ v : Fin 4 → F, pairValuationMax D S.projectedUnitValuation v < pairValuationSup D S.projectedUnitValuation v → pairValuationMax D (S.w d) v < pairValuationSup D (S.w d) v := by
  obtain ⟨φ, hMono36, hStrictMono4, hPhiEq13⟩ := exists_monotone_order_contraction
  have hw : ∀ g, φ (S.w d g) = S.projectedUnitValuation g := by
    intro g
    rw [hPhiEq13 (S.w d g) (S.projectedUnitValuation g) (S.size d g) (by rw [Valuation.zero_iff, Valuation.zero_iff])]
    exact hStrictMono4 _ (S.real2 g)
  have h2 : S.w d 2 = S.projectedUnitValuation 2 := by
    have hc := S.const d 2
    rw [map_ofNat] at hc
    rw [← hStrictMono4 _ hc, hw]
  have hs : S.projectedUnitValuation 2 < 1 := by
    have := S.small
    rwa [Nat.cast_ofNat] at this
  refine ⟨h2 ▸ hs, hs, fun v hWitness => ?_⟩
  have hBotZero : (⊥ : Γ) = 0 := rfl
  have hbot : φ ⊥ = ⊥ := by rw [hBotZero, map_zero]
  have hsup : ∀ x y, φ (x ⊔ y) = φ x ⊔ φ y := fun x y => hMono36.map_sup x y
  have hnA : φ (maxCoordValuation (S.w d) v) = maxCoordValuation S.projectedUnitValuation v := by
    unfold ArithmeticCore.ValuationComplexes.maxCoordValuation
    rw [Finset.apply_sup_eq_sup_comp φ hsup hbot]
    exact Finset.sup_congr rfl fun i _ => hw (v i)
  have hpp : ∀ i j, φ (pp D (S.w d) v i j) = pp D S.projectedUnitValuation v i j := by
    intro i j
    unfold ArithmeticCore.DiophantineExamples.pp
    rw [map_div₀, map_pow, hw, hnA]
  have hep : φ (pairValuationSup D (S.w d) v) = pairValuationSup D S.projectedUnitValuation v := by
    unfold ArithmeticCore.DiophantineExamples.pairValuationSup
    rw [Finset.apply_sup_eq_sup_comp φ hsup hbot]
    exact Finset.sup_congr rfl fun c _ => hpp c.1 c.2
  have hnn : φ (pairValuationMax D (S.w d) v) = pairValuationMax D S.projectedUnitValuation v := by
    unfold ArithmeticCore.DiophantineExamples.pairValuationMax
    rw [hsup, hpp, hpp]
  by_contra h
  have hle := hMono36 (not_lt.mp h)
  rw [hep, hnn] at hle
  exact absurd hWitness (not_lt.mpr hle)

theorem flat_derivation_generator_bound (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ δ' : F → F) (φ g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    halfSymbol D δ' g h - halfSymbol D δ g h =
      ((δ' g - δ g - φ * D g) / g * logDeriv2 D h - (δ' h - δ h - φ * D h) / h * logDeriv2 D g) / 2 := by
  unfold halfSymbol symbol logDeriv2
  rw [← sub_div]
  congr 1
  field_simp
  ring

theorem rank_index_sub_le_max_block_vector (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (g h : F) :
    S.projectedUnitValuation (halfSymbol D (S.δ d) g h - halfSymbol D S.δ0 g h) ≤ max (S.projectedUnitValuation (logDeriv2 D g)) (S.projectedUnitValuation (logDeriv2 D h)) := by
  obtain ⟨φ, hφ⟩ := S.compat d
  by_cases hg : g = 0
  · simp [hg, halfSymbol, symbol]
  by_cases hh : h = 0
  · simp [hh, halfSymbol, symbol]
  by_cases h2 : (2 : F) = 0
  · rw [flat_derivation_generator_bound K F D S.δ0 (S.δ d) φ g h hg hh, h2, div_zero, map_zero]
    exact zero_le
  have hTwoPos7 : 0 < S.projectedUnitValuation 2 := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr h2)
  have he : ∀ x : F, x ≠ 0 → S.projectedUnitValuation ((S.δ d x - S.δ0 x - φ * D x) / x) ≤ S.projectedUnitValuation 2 := by
    intro x hx
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hx))]
    exact hφ x
  rw [flat_derivation_generator_bound K F D S.δ0 (S.δ d) φ g h hg hh, map_div₀, div_le_iff₀ hTwoPos7]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · rw [map_mul, mul_comm (max _ _)]
    exact mul_le_mul' (he g hg) (le_max_right _ _)
  · rw [map_mul, mul_comm (max _ _)]
    exact mul_le_mul' (he h hh) (le_max_left _ _)

theorem exists_monotone_real_projection : ∃ ρ : Γ →*₀ WithZero (Multiplicative ℝ), Monotone ρ ∧
    (∀ x y : Γ, ρ x = ρ y → size2 x = size2 y) ∧
    (∀ x y : Γ, (x = 0 ↔ y = 0) → size2 x = size2 y → ρ x = ρ y) := by
  let f : Multiplicative (ℝ ×ₗ ℤ) →* Multiplicative ℝ :=
    { toFun := fun x => Multiplicative.ofAdd (ofLex (Multiplicative.toAdd x)).1
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hf : Monotone f := by
    intro x y hxy
    show Multiplicative.ofAdd (ofLex (Multiplicative.toAdd x)).1 ≤
      Multiplicative.ofAdd (ofLex (Multiplicative.toAdd y)).1
    rw [Multiplicative.ofAdd_le]
    exact Prod.Lex.monotone_fst _ _ hxy
  have hlg : ∀ a : Multiplicative (ℝ ×ₗ ℤ), size2 (a : Γ) = (ofLex (Multiplicative.toAdd a)).1 := by
    intro a
    unfold size2
    simp only [WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
  refine ⟨WithZero.map' f, WithZero.map'_mono hf, ?_, ?_⟩
  · intro x y h
    induction x using WithZero.recZeroCoe <;> induction y using WithZero.recZeroCoe
    · rfl
    · simp [WithZero.map'_coe] at h
    · simp [WithZero.map'_coe] at h
    · rename_i a b
      rw [WithZero.map'_coe, WithZero.map'_coe, WithZero.coe_inj] at h
      rw [hlg, hlg]
      exact Multiplicative.ofAdd.injective h
  · intro x y hz h
    induction x using WithZero.recZeroCoe <;> induction y using WithZero.recZeroCoe
    · rfl
    · exact absurd (hz.1 rfl) WithZero.coe_ne_zero
    · exact absurd (hz.2 rfl) WithZero.coe_ne_zero
    · rename_i a b
      rw [hlg, hlg] at h
      rw [WithZero.map'_coe, WithZero.map'_coe, WithZero.coe_inj]
      show Multiplicative.ofAdd (ofLex (Multiplicative.toAdd a)).1 =
        Multiplicative.ofAdd (ofLex (Multiplicative.toAdd b)).1
      rw [h]

theorem projected_valuation_bound2 {F : Type} [Field F] {K : Type} [Field K] [Algebra K F]
    (D : Derivation K F F) (ρ : Γ →*₀ WithZero (Multiplicative ℝ)) (hm : Monotone ρ)
    (w w' : Valuation F Γ) (hw : ∀ g, ρ (w g) = ρ (w' g)) (v : Fin 4 → F) (X : F) :
    ρ (pairValuationSup D w v) = ρ (pairValuationSup D w' v) ∧
      ρ (w ((∏ i, v i) * X ^ 7) / maxCoordValuation w v ^ 4) = ρ (w' ((∏ i, v i) * X ^ 7) / maxCoordValuation w' v ^ 4) := by
  have hsup : ∀ {ι : Type} (s : Finset ι) (f : ι → Γ), ρ (s.sup f) = s.sup (ρ ∘ f) :=
    fun s f => Finset.apply_sup_eq_sup_comp_of_linearOrder ρ hm (map_zero ρ)
  have hn : ρ (maxCoordValuation w v) = ρ (maxCoordValuation w' v) := by
    unfold maxCoordValuation; rw [hsup, hsup]; congr 1; funext i; exact hw _
  refine ⟨?_, ?_⟩
  · unfold pairValuationSup; rw [hsup, hsup]; congr 1; funext c
    simp only [Function.comp, pp, map_div₀, map_pow, hn, hw]
  · rw [map_div₀, map_div₀, map_pow, map_pow, hn, hw]

theorem projected_valuation_comparison {F : Type} [Field F] {K : Type} [Field K] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (X : F)
    (h : w X ≤ max (w (logDeriv2 D (v 1 / v 3))) (w (logDeriv2 D (v 2 / v 3)))) :
    w ((∏ i, v i) * X ^ 7) / maxCoordValuation w v ^ 4 ≤ pairValuationSup D w v := by
  have hn : ∀ i, w (v i) ≤ maxCoordValuation w v := fun i =>
    Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
  have hpe : ∀ i j, pp D w v i j ≤ pairValuationSup D w v := fun i j =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (i, j))
  by_cases hN : maxCoordValuation w v = 0
  · rw [hN, zero_pow (by norm_num), div_zero]; exact zero_le
  have hN2 : (0 : Γ) < maxCoordValuation w v ^ 2 := pow_pos (zero_lt_iff.2 hN) 2
  have hq : ∀ a b, w (v a) * w (v b) / maxCoordValuation w v ^ 2 ≤ 1 := fun a b =>
    (div_le_one₀ hN2).2 (by rw [sq]; exact mul_le_mul' (hn a) (hn b))
  have h4 : maxCoordValuation w v ^ 4 = maxCoordValuation w v ^ 2 * maxCoordValuation w v ^ 2 := by rw [← pow_add]
  rw [map_mul, map_pow, Fin.prod_univ_four, map_mul, map_mul, map_mul]
  rcases le_total (w (logDeriv2 D (v 1 / v 3))) (w (logDeriv2 D (v 2 / v 3))) with h1 | h1
  · rw [max_eq_right h1] at h
    calc w (v 0) * w (v 1) * w (v 2) * w (v 3) * w X ^ 7 / maxCoordValuation w v ^ 4
        ≤ w (v 0) * w (v 1) * w (v 2) * w (v 3) * w (logDeriv2 D (v 2 / v 3)) ^ 7 / maxCoordValuation w v ^ 4 := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          exact mul_le_mul_left (mul_le_mul_right (pow_le_pow_left' h 7) _) _
      _ = pp D w v 2 3 * (w (v 0) * w (v 1) / maxCoordValuation w v ^ 2) := by
          unfold pp; rw [div_mul_div_comm, ← h4, map_mul, map_mul, map_pow]; congr 1
          simp only [mul_assoc, mul_comm, mul_left_comm]
      _ ≤ pp D w v 2 3 * 1 := mul_le_mul_right (hq 0 1) _
      _ ≤ pairValuationSup D w v := by rw [mul_one]; exact hpe 2 3
  · rw [max_eq_left h1] at h
    calc w (v 0) * w (v 1) * w (v 2) * w (v 3) * w X ^ 7 / maxCoordValuation w v ^ 4
        ≤ w (v 0) * w (v 1) * w (v 2) * w (v 3) * w (logDeriv2 D (v 1 / v 3)) ^ 7 / maxCoordValuation w v ^ 4 := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          exact mul_le_mul_left (mul_le_mul_right (pow_le_pow_left' h 7) _) _
      _ = pp D w v 1 3 * (w (v 0) * w (v 2) / maxCoordValuation w v ^ 2) := by
          unfold pp; rw [div_mul_div_comm, ← h4, map_mul, map_mul, map_pow]; congr 1
          simp only [mul_assoc, mul_comm, mul_left_comm]
      _ ≤ pp D w v 1 3 * 1 := mul_le_mul_right (hq 0 2) _
      _ ≤ pairValuationSup D w v := by rw [mul_one]; exact hpe 1 3

theorem dim_max_pair_rank_eq_base (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (v : Fin 4 → F) :
    size2 (max (pairValuationSup D (S.w d) v) (normalizedRankWeight D (S.w d) (S.δ d) v)) = size2 (max (pairValuationSup D S.projectedUnitValuation v) (normalizedRankWeight D S.projectedUnitValuation S.δ0 v)) := by
  obtain ⟨ρ, hm, hlg, hρ⟩ := exists_monotone_real_projection
  apply hlg
  have hw : ∀ g, ρ (S.w d g) = ρ (S.projectedUnitValuation g) := fun g =>
    hρ _ _ (by rw [Valuation.zero_iff, Valuation.zero_iff]) (S.size d g)
  have hw0 : ∀ g, ρ (S.projectedUnitValuation g) = ρ (S.projectedUnitValuation g) := fun _ => rfl
  set jetBase := halfSymbol D S.δ0 (v 1 / v 3) (v 2 / v 3) with hXZero
  set jetDelta := halfSymbol D (S.δ d) (v 1 / v 3) (v 2 / v 3) with hdStep
  have hBlockDef2 : normalizedRankWeight D (S.w d) (S.δ d) v = S.w d ((∏ i, v i) * jetDelta ^ 7) / maxCoordValuation (S.w d) v ^ 4 := rfl
  have hj0 : normalizedRankWeight D S.projectedUnitValuation S.δ0 v = S.projectedUnitValuation ((∏ i, v i) * jetBase ^ 7) / maxCoordValuation S.projectedUnitValuation v ^ 4 := rfl
  obtain ⟨he, hBound3⟩ := projected_valuation_bound2 D ρ hm (S.w d) S.projectedUnitValuation hw v jetDelta
  rw [hm.map_max, hm.map_max, he, hBlockDef2, hBound3, hj0]
  have hB : S.projectedUnitValuation (jetDelta - jetBase) ≤ max (S.projectedUnitValuation (logDeriv2 D (v 1 / v 3))) (S.projectedUnitValuation (logDeriv2 D (v 2 / v 3))) :=
    rank_index_sub_le_max_block_vector K F D S d (v 1 / v 3) (v 2 / v 3)
  by_cases hc : max (S.projectedUnitValuation (logDeriv2 D (v 1 / v 3))) (S.projectedUnitValuation (logDeriv2 D (v 2 / v 3))) < S.projectedUnitValuation jetBase
  · have hx : S.projectedUnitValuation jetDelta = S.projectedUnitValuation jetBase := by
      have := Valuation.map_add_eq_of_lt_left S.projectedUnitValuation (lt_of_le_of_lt hB hc)
      rwa [add_sub_cancel] at this
    rw [map_mul, map_mul, map_pow, map_pow, hx]
  · push Not at hc
    have hd : S.projectedUnitValuation jetDelta ≤ max (S.projectedUnitValuation (logDeriv2 D (v 1 / v 3))) (S.projectedUnitValuation (logDeriv2 D (v 2 / v 3))) := by
      have := Valuation.map_add S.projectedUnitValuation jetBase (jetDelta - jetBase)
      rw [add_sub_cancel] at this
      exact this.trans (max_le hc hB)
    rw [max_eq_left (hm (projected_valuation_comparison D S.projectedUnitValuation v jetDelta hd)),
      max_eq_left (hm (projected_valuation_comparison D S.projectedUnitValuation v jetBase hc))]

theorem dim_pow_of_exponent_ne_zero (γ : Γ) (n : ℕ) (hn : n ≠ 0) : size2 (γ ^ n) = n * size2 γ := by
  by_cases h : γ = 0
  · subst h; simp [size2, zero_pow hn]
  · obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
    rw [← WithZero.coe_pow]
    simp [size2, toAdd_pow]

theorem dim_max_of_ne_zero3 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    size2 (max a b) = max (size2 a) (size2 b) := by
  have key : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → x ≤ y → size2 x ≤ size2 y := by
    intro x y hx hy hxy
    obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
    obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
    simp only [size2, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe]
    exact Prod.Lex.monotone_fst _ _ (Multiplicative.toAdd_le.mpr (WithZero.coe_le_coe.mp hxy))
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (key a b ha hb h)]
  · rw [max_eq_left h, max_eq_left (key b a hb ha h)]

theorem dim_sup_fin_four (f : Fin 4 → Γ) (hf : ∀ k, f k ≠ 0) :
    size2 (Finset.univ.sup f) = max (size2 (f 0)) (max (size2 (f 1)) (max (size2 (f 2)) (size2 (f 3)))) := by
  have hs : Finset.univ.sup f = max (f 0) (max (f 1) (max (f 2) (f 3))) := by
    apply le_antisymm
    · refine Finset.sup_le fun k _ => ?_
      fin_cases k <;> simp
    · simp only [max_le_iff]
      exact ⟨Finset.le_sup (Finset.mem_univ _), Finset.le_sup (Finset.mem_univ _),
        Finset.le_sup (Finset.mem_univ _), Finset.le_sup (Finset.mem_univ _)⟩
  have hNonzero : ∀ a b : Γ, a ≠ 0 → max a b ≠ 0 := fun a b ha h =>
    ha (le_antisymm (h ▸ le_max_left a b) zero_le')
  rw [hs, dim_max_of_ne_zero3 (hf 0) (hNonzero _ _ (hf 1)), dim_max_of_ne_zero3 (hf 1) (hNonzero _ _ (hf 2)),
    dim_max_of_ne_zero3 (hf 2) (hf 3)]

theorem coordinate_sup_dim_bound {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) : maxCoordValuation w (u ∘ σ) = maxCoordValuation w u := by
  unfold maxCoordValuation
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem rigid_derivation_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) : pairValuationSup D w (u ∘ σ) = pairValuationSup D w u := by
  have hp : ∀ i j, pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
    intro i j; unfold pp; rw [coordinate_sup_dim_bound]; rfl
  unfold pairValuationSup
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [hp]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa [hp] using this

theorem rigid_coordinate_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) : pairValuationSup D w u ≠ 0 := by
  obtain ⟨i, j, h⟩ := hu.exists_nondegenerate_index
  have hij : u i / u j ≠ 0 := div_ne_zero (hu.ne i) (hu.ne j)
  have hom : logDeriv2 D (u i / u j) ≠ 0 := div_ne_zero h hij
  have hnA : maxCoordValuation w u ≠ 0 := by
    intro h0
    have : w (u 0) ≤ maxCoordValuation w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)
    rw [h0] at this
    exact (Valuation.ne_zero_iff w).mpr (hu.ne 0) (le_antisymm this zero_le')
  have hpp : pp D w u i j ≠ 0 := by
    unfold pp
    refine div_ne_zero ?_ (pow_ne_zero _ hnA)
    exact (Valuation.ne_zero_iff w).mpr
      (mul_ne_zero (mul_ne_zero (hu.ne i) (hu.ne j)) (pow_ne_zero _ hom))
  intro h0
  have : pp D w u i j ≤ pairValuationSup D w u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  rw [h0] at this
  exact hpp (le_antisymm this zero_le')

theorem rigid_product_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) :
    max (pairValuationSup D w u) (Finset.univ.sup fun k => normalizedRankWeight D w δ (u ∘ Equiv.swap 0 k)) =
      Finset.univ.sup fun k =>
        max (pairValuationSup D w (u ∘ Equiv.swap 0 k)) (normalizedRankWeight D w δ (u ∘ Equiv.swap 0 k)) := by
  simp only [rigid_derivation_bound]
  rw [show (fun k : Fin 4 => max (pairValuationSup D w u) (normalizedRankWeight D w δ (u ∘ Equiv.swap 0 k))) =
      (fun _ : Fin 4 => pairValuationSup D w u) ⊔ (fun k : Fin 4 => normalizedRankWeight D w δ (u ∘ Equiv.swap 0 k)) from rfl,
    Finset.sup_sup, Finset.sup_const Finset.univ_nonempty]

theorem dim_eq_of_no_submaximal_pairing (hA : LocalSymbolBounds) (hS : RadiusProperties) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (S : DirectionalValuationSystem 2 K F D)
    (q0 : F → F) (q : S.Dir → F → F) (hB : ∃ t, IsDerivativeControlParameter2 S t) (hLevel34 : QuadraticCorrectionBounds S.projectedUnitValuation S.δ0 q0)
    (hq : ∀ d, QuadraticCorrectionBounds (S.w d) (S.δ d) (q d)) (d : S.Dir)
    (hDataZ : ¬ HasSubmaximalPairing D (S.w d) u) :
    size2 (pairingGrowth D (S.w d) (S.δ d) u) = size2 (pairingGrowth D S.projectedUnitValuation S.δ0 u) := by
  have hSubmax : ¬ HasSubmaximalPairing D S.projectedUnitValuation u := by
    rintro ⟨i, hi⟩
    apply hDataZ
    refine ⟨i, ?_⟩
    have h1 : pairValuationMax D S.projectedUnitValuation (permutePairing i u) < pairValuationSup D S.projectedUnitValuation (permutePairing i u) := by
      rw [show permutePairing i u = u ∘ Equiv.swap 1 i.succ from rfl, rigid_derivation_bound]; exact hi
    have h2 := (two_lt_one_and_strict_gap_transfer K F D S d).2.2 _ h1
    rwa [show permutePairing i u = u ∘ Equiv.swap 1 i.succ from rfl, rigid_derivation_bound] at h2
  have hNonzero : ∀ (w : Valuation F Γ) (δ : F → F) (k : Fin 4),
      max (pairValuationSup D w (u ∘ Equiv.swap 0 k)) (normalizedRankWeight D w δ (u ∘ Equiv.swap 0 k)) ≠ 0 := by
    intro w δ k h
    rw [rigid_derivation_bound] at h
    exact rigid_coordinate_estimate D w u hu (le_antisymm (h ▸ le_max_left _ _) zero_le')
  unfold pairingGrowth
  rw [dif_neg hDataZ, dif_neg hSubmax, dim_pow_of_exponent_ne_zero _ _ (by norm_num),
    dim_pow_of_exponent_ne_zero _ _ (by norm_num), rigid_product_estimate, rigid_product_estimate,
    dim_sup_fin_four _ (hNonzero _ _), dim_sup_fin_four _ (hNonzero _ _)]
  simp only [dim_max_pair_rank_eq_base K F D S d]

def realMagnitude2 (γ : Γ) : ℝ := if γ = 0 then 0 else Real.exp (size2 γ)

theorem dim_coe_lex4 (x : Multiplicative (ℝ ×ₗ ℤ)) :
    size2 (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by
  simp [size2]

theorem valuation_order_coe_lex2 (x : Multiplicative (ℝ ×ₗ ℤ)) :
    secondaryOrder (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by
  simp [secondaryOrder]

theorem real_magnitude_coe (x : Multiplicative (ℝ ×ₗ ℤ)) :
    realMagnitude2 (x : Γ) = Real.exp (ofLex (Multiplicative.toAdd x)).1 := by
  simp [realMagnitude2, dim_coe_lex4]

theorem real_magnitude_zero : realMagnitude2 0 = 0 := by simp [realMagnitude2]

theorem real_magnitude_nonneg (γ : Γ) : 0 ≤ realMagnitude2 γ := by
  unfold realMagnitude2; split_ifs <;> positivity

theorem real_magnitude_pos2 {γ : Γ} (h : γ ≠ 0) : 0 < realMagnitude2 γ := by
  simp [realMagnitude2, h, Real.exp_pos]

theorem real_magnitude_mul (a b : Γ) :
    realMagnitude2 (a * b) = realMagnitude2 a * realMagnitude2 b := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [realMagnitude2]
  rcases eq_or_ne b 0 with rfl | hb
  · simp [realMagnitude2]
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  rw [← WithZero.coe_mul]
  simp only [real_magnitude_coe, toAdd_mul, ofLex_add, Prod.fst_add, Real.exp_add]

theorem real_magnitude_one : realMagnitude2 1 = 1 := by
  rw [← WithZero.coe_one, real_magnitude_coe]
  simp

theorem real_magnitude_inv (a : Γ) : realMagnitude2 a⁻¹ = (realMagnitude2 a)⁻¹ := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [realMagnitude2]
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  rw [← WithZero.coe_inv]
  simp only [real_magnitude_coe, toAdd_inv, ofLex_neg, Prod.fst_neg, Real.exp_neg]

theorem real_magnitude_div (a b : Γ) :
    realMagnitude2 (a / b) = realMagnitude2 a / realMagnitude2 b := by
  rw [div_eq_mul_inv, real_magnitude_mul, real_magnitude_inv, div_eq_mul_inv]

theorem real_magnitude_pow (a : Γ) (n : ℕ) : realMagnitude2 (a ^ n) = realMagnitude2 a ^ n := by
  induction n with
  | zero => simp [real_magnitude_one]
  | succ n ih => rw [pow_succ, real_magnitude_mul, ih, pow_succ]

theorem real_magnitude_monotone : Monotone realMagnitude2 := by
  intro a b h
  rcases eq_or_ne a 0 with rfl | ha
  · rw [real_magnitude_zero]; exact real_magnitude_nonneg b
  have hb : b ≠ 0 := by
    rintro rfl; exact ha (le_antisymm h zero_le)
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  rw [real_magnitude_coe, real_magnitude_coe]
  exact Real.exp_le_exp.2 (Prod.Lex.monotone_fst _ _ (WithZero.coe_le_coe.1 h))

theorem real_magnitude_max (a b : Γ) :
    realMagnitude2 (max a b) = max (realMagnitude2 a) (realMagnitude2 b) :=
  real_magnitude_monotone.map_max

theorem real_magnitude_min (a b : Γ) :
    realMagnitude2 (min a b) = min (realMagnitude2 a) (realMagnitude2 b) :=
  real_magnitude_monotone.map_min

theorem real_magnitude_lt_of_order_eq {a b : Γ} (h : a < b) (ho : secondaryOrder a = secondaryOrder b) :
    realMagnitude2 a < realMagnitude2 b := by
  have hb : b ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h)
  rcases eq_or_ne a 0 with rfl | ha
  · rw [real_magnitude_zero]; exact real_magnitude_pos2 hb
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  rw [valuation_order_coe_lex2, valuation_order_coe_lex2, neg_inj] at ho
  rw [real_magnitude_coe, real_magnitude_coe]
  have hxy : Multiplicative.toAdd x < Multiplicative.toAdd y := WithZero.coe_lt_coe.1 h
  rcases Prod.Lex.lt_iff.1 hxy with h1 | ⟨-, h2⟩
  · exact Real.exp_lt_exp.2 h1
  · exact absurd ho (ne_of_lt h2)

theorem dim_eq_log_real_magnitude (a : Γ) : size2 a = Real.log (realMagnitude2 a) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [size2, realMagnitude2]
  · simp [realMagnitude2, ha]

theorem real_magnitude_sup_congr {ι : Type} [Fintype ι] [Nonempty ι] (f g : ι → Γ)
    (h : ∀ i, realMagnitude2 (f i) = realMagnitude2 (g i)) :
    realMagnitude2 (Finset.univ.sup f) = realMagnitude2 (Finset.univ.sup g) := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty f
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty g
  apply le_antisymm
  · rw [hi, h i]
    exact real_magnitude_monotone (Finset.le_sup (f := g) (Finset.mem_univ i))
  · rw [hj, ← h j]
    exact real_magnitude_monotone (Finset.le_sup (f := f) (Finset.mem_univ j))

theorem matched_derivation_magnitude_eq {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (g : F) :
    realMagnitude2 (S.w d g) = realMagnitude2 (S.projectedUnitValuation g) := by
  by_cases hg : g = 0
  · simp [hg]
  · have h1 : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
    have h2 : S.projectedUnitValuation g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
    simp only [realMagnitude2, if_neg h1, if_neg h2, S.size d g]

theorem real_magnitude_projected_lt_of_projected_lt {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) {g h : F} (hgh : S.projectedUnitValuation g < S.projectedUnitValuation h) :
    realMagnitude2 (S.projectedUnitValuation g) < realMagnitude2 (S.projectedUnitValuation h) :=
  real_magnitude_lt_of_order_eq hgh ((S.real2 g).trans (S.real2 h).symm)

theorem coordinate_magnitude_congr {F : Type} [Field F] (w w' : Valuation F Γ)
    (hw : ∀ g, realMagnitude2 (w g) = realMagnitude2 (w' g))
    (u : Fin 4 → F) : realMagnitude2 (maxCoordValuation w u) = realMagnitude2 (maxCoordValuation w' u) :=
  real_magnitude_sup_congr _ _ fun i => hw (u i)

theorem derivation_magnitude_congr {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w w' : Valuation F Γ) (hw : ∀ g, realMagnitude2 (w g) = realMagnitude2 (w' g))
    (u : Fin 4 → F) (i j : Fin 4) :
    realMagnitude2 (pp D w u i j) = realMagnitude2 (pp D w' u i j) := by
  unfold pp
  rw [real_magnitude_div, real_magnitude_div, real_magnitude_pow, real_magnitude_pow, hw,
    coordinate_magnitude_congr w w' hw]

theorem generator_magnitude_congr {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w w' : Valuation F Γ) (hw : ∀ g, realMagnitude2 (w g) = realMagnitude2 (w' g))
    (u : Fin 4 → F) : realMagnitude2 (pairValuationSup D w u) = realMagnitude2 (pairValuationSup D w' u) :=
  real_magnitude_sup_congr _ _ fun c => derivation_magnitude_congr D w w' hw u c.1 c.2

theorem derivation_ratio_magnitude_congr {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w w' : Valuation F Γ) (hw : ∀ g, realMagnitude2 (w g) = realMagnitude2 (w' g))
    (u : Fin 4 → F) : realMagnitude2 (pairValuationMax D w u) = realMagnitude2 (pairValuationMax D w' u) := by
  unfold pairValuationMax
  rw [real_magnitude_max, real_magnitude_max, derivation_magnitude_congr D w w' hw, derivation_magnitude_congr D w w' hw]

theorem coordinate_sup_magnitude_congr {F : Type} [Field F] (w w' : Valuation F Γ)
    (hw : ∀ g, realMagnitude2 (w g) = realMagnitude2 (w' g))
    (u : Fin 4 → F) : realMagnitude2 (pairMaxRatio w u) = realMagnitude2 (pairMaxRatio w' u) := by
  unfold pairMaxRatio
  simp only [real_magnitude_div, real_magnitude_min, real_magnitude_max, hw, coordinate_magnitude_congr w w' hw]

theorem product_magnitude_congr {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (h : LocalConfiguration D w u) :
    realMagnitude2 (localValuationBound D w δ u) =
      max (max ((realMagnitude2 (pairValuationSup D w u) * realMagnitude2 (pairValuationMax D w u)) ^ 7)
        (((realMagnitude2 (w (u 0 + u 1)) / realMagnitude2 (maxCoordValuation w u)) ^ 7 *
          realMagnitude2 (pairValuationSup D w u) ^ 2 / realMagnitude2 (pairMaxRatio w u) ^ 5) ^ 7))
      (max ((realMagnitude2 (pairMaxRatio w u) * realMagnitude2 (pairValuationSup D w u)) ^ 6 *
          (realMagnitude2 (w (∏ i, u i)) * realMagnitude2 (w (scaledPairSumHalfSymbol D δ u)) ^ 7 *
            realMagnitude2 (maxCoordValuation w u) ^ 3) ^ 8)
        ((realMagnitude2 (w (∏ i, u i)) * realMagnitude2 (w (scaledPairSumHalfSymbol D δ u)) ^ 7 *
            realMagnitude2 (maxCoordValuation w u) ^ 3) ^ 14)) := by
  simp only [localValuationBound, symbolOrMinorSize, if_pos h, map_mul, map_pow, real_magnitude_max, real_magnitude_mul,
    real_magnitude_pow, real_magnitude_div]

theorem threshold_magnitude_congr {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (h0 : u 0 ≠ 0) (h1 : u 1 ≠ 0) (h3 : u 3 ≠ 0)
    (hb : u 0 + u 1 ≠ 0) :
    (u 0 + u 1) * logDeriv2 D ((u 0 + u 1) / u 3) =
      u 0 * logDeriv2 D (u 0 / u 1) + (u 0 + u 1) * logDeriv2 D (u 1 / u 3) := by
  simp only [logDeriv2, Derivation.leibniz_div, smul_eq_mul, map_add]
  field_simp
  ring

theorem isolated_magnitude_comparison {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (h2 : u 2 ≠ 0) (h3 : u 3 ≠ 0)
    (hb : u 0 + u 1 ≠ 0) (hs : u 0 + u 1 + u 2 + u 3 = 0) :
    (u 0 + u 1) * logDeriv2 D ((u 0 + u 1) / u 3) = -(u 2 * logDeriv2 D (u 2 / u 3)) := by
  have e : u 0 + u 1 = -u 2 - u 3 := by linear_combination hs
  rw [e] at hb ⊢
  simp only [logDeriv2, Derivation.leibniz_div, smul_eq_mul, map_sub, map_neg]
  field_simp
  ring

theorem isolated_max_bound (E n s t Y : ℝ) (hn : 0 ≤ n) (hNLeE2 : n ≤ E) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (ht : 0 ≤ t) (hRatioLe26 : t ≤ 1) (hY : 0 ≤ Y) (hYLe11 : Y ≤ max (t ^ 7 * s * E) n) :
    max ((s * E) ^ 6 * Y ^ 8) (Y ^ 14) ≤ max ((E * n) ^ 7) ((t ^ 7 * s ^ 2 * E ^ 2) ^ 7) := by
  have hE : 0 ≤ E := hn.trans hNLeE2
  rcases le_max_iff.1 hYLe11 with h | h
  · have hPow56Le : t ^ 56 ≤ t ^ 49 := pow_le_pow_of_le_one ht hRatioLe26 (by norm_num)
    have hPow98Le : t ^ 98 ≤ t ^ 49 := pow_le_pow_of_le_one ht hRatioLe26 (by norm_num)
    refine le_max_of_le_right (max_le ?_ ?_)
    · calc (s * E) ^ 6 * Y ^ 8 ≤ (s * E) ^ 6 * (t ^ 7 * s * E) ^ 8 := by gcongr
        _ = t ^ 56 * (s ^ 14 * E ^ 14) := by ring
        _ ≤ t ^ 49 * (s ^ 14 * E ^ 14) := by gcongr
        _ = (t ^ 7 * s ^ 2 * E ^ 2) ^ 7 := by ring
    · calc Y ^ 14 ≤ (t ^ 7 * s * E) ^ 14 := by gcongr
        _ = t ^ 98 * (s ^ 14 * E ^ 14) := by ring
        _ ≤ t ^ 49 * (s ^ 14 * E ^ 14) := by gcongr
        _ = (t ^ 7 * s ^ 2 * E ^ 2) ^ 7 := by ring
  · refine le_max_of_le_left (max_le ?_ ?_)
    · calc (s * E) ^ 6 * Y ^ 8 ≤ (1 * E) ^ 6 * n ^ 8 := by gcongr
        _ = E ^ 6 * n * n ^ 7 := by ring
        _ ≤ E ^ 6 * E * n ^ 7 := by gcongr
        _ = (E * n) ^ 7 := by ring
    · calc Y ^ 14 ≤ n ^ 14 := by gcongr
        _ = n ^ 7 * n ^ 7 := by ring
        _ ≤ E ^ 7 * n ^ 7 := by gcongr
        _ = (E * n) ^ 7 := by ring

theorem isolated_ratio_estimate (a1 a3 m N B E n coeffB12 bound31 δ : ℝ) (hm : 0 < m) (hN : 0 < N) (hB : 0 < B)
    (hmN : a1 * a3 = m * N) (hCoeffNonneg13 : 0 ≤ coeffB12) (hDeltaNonneg : 0 ≤ δ)
    (hδ : δ ≤ B / (a1 * a3) * max coeffB12 bound31) (h13 : m * N * coeffB12 ^ 7 ≤ E * N ^ 2)
    (hq : (B * bound31) ^ 7 ≤ max ((B * coeffB12) ^ 7) (m ^ 5 * N ^ 2 * n)) :
    (a1 * a3) ^ 2 * δ ^ 7 * N ^ 3 ≤ max ((B / m) ^ 7 * (m / N) * E) n := by
  rw [hmN] at hδ ⊢
  have hX : 0 ≤ max coeffB12 bound31 := le_max_of_le_left hCoeffNonneg13
  have k : 0 < m ^ 5 * N ^ 2 := by positivity
  have hScaledBound : (m * N) ^ 2 * δ ^ 7 * N ^ 3 ≤ (B * max coeffB12 bound31) ^ 7 / (m ^ 5 * N ^ 2) := by
    calc (m * N) ^ 2 * δ ^ 7 * N ^ 3 ≤ (m * N) ^ 2 * (B / (m * N) * max coeffB12 bound31) ^ 7 * N ^ 3 := by
          gcongr
      _ = (B * max coeffB12 bound31) ^ 7 / (m ^ 5 * N ^ 2) := by field_simp
  have hPowBound48 : (B * coeffB12) ^ 7 ≤ B ^ 7 * (E * N / m) := by
    rw [mul_pow]
    gcongr
    rw [le_div_iff₀ hm]
    exact le_of_mul_le_mul_right (by linarith) hN
  have hBX : (B * max coeffB12 bound31) ^ 7 ≤ max (B ^ 7 * (E * N / m)) (m ^ 5 * N ^ 2 * n) := by
    rcases le_total coeffB12 bound31 with h | h
    · rw [max_eq_right h]; exact hq.trans (max_le_max hPowBound48 le_rfl)
    · rw [max_eq_left h]; exact le_max_of_le_left hPowBound48
  calc _ ≤ (B * max coeffB12 bound31) ^ 7 / (m ^ 5 * N ^ 2) := hScaledBound
    _ ≤ max (B ^ 7 * (E * N / m)) (m ^ 5 * N ^ 2 * n) / (m ^ 5 * N ^ 2) := by gcongr
    _ = max (B ^ 7 * (E * N / m) / (m ^ 5 * N ^ 2)) (m ^ 5 * N ^ 2 * n / (m ^ 5 * N ^ 2)) :=
        (max_div_div_right k.le _ _).symm
    _ = max ((B / m) ^ 7 * (m / N) * E) n := by
        congr 1
        · field_simp
        · field_simp

theorem isolated_coordinate_comparison {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    maxCoordValuation w u = max (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3))) := by
  unfold maxCoordValuation
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i <;> simp
  · refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
      exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ _)

theorem max_comparison_of_eq_or_max_eq (A B C lhsVal rhsVal : ℝ)
    (h : lhsVal = rhsVal ∨ (max (C * lhsVal ^ 8) (lhsVal ^ 14) ≤ max A B ∧ max (C * rhsVal ^ 8) (rhsVal ^ 14) ≤ max A B)) :
    max (max A B) (max (C * rhsVal ^ 8) (rhsVal ^ 14)) = max (max A B) (max (C * lhsVal ^ 8) (lhsVal ^ 14)) := by
  rcases h with rfl | ⟨h0, hd⟩
  · rfl
  · rw [max_eq_left h0, max_eq_left hd]

theorem isolated_real_estimate (a0 a1 a2 a3 B E n s N P coeffA10 coeffB12 coeffC6 bound31 J δ rFirst rSecond : ℝ)
    (ha0 : a0 = a1) (hRightEq6 : a2 = a3) (h1 : 0 < a1) (h3 : 0 < a3) (hB : 0 < B)
    (hN : N = max a1 a3) (hs : s = min a1 a3 / max a1 a3) (hP : P = (a1 * a3) ^ 2)
    (h13 : a1 * a3 * coeffB12 ^ 7 / N ^ 2 ≤ E) (hSumNe12 : a0 * a1 * coeffA10 ^ 7 / N ^ 2 ≤ n)
    (h23 : a2 * a3 * coeffC6 ^ 7 / N ^ 2 ≤ n) (hn : 0 ≤ n) (hNLeE2 : n ≤ E)
    (hB1 : B ≤ a1) (hBLeRight : B ≤ a3) (hCoeffNonneg13 : 0 ≤ coeffB12) (hBound31 : 0 ≤ bound31)
    (hMaxLe13 : B * bound31 ≤ max (a0 * coeffA10) (B * coeffB12)) (hEqProd : B * bound31 = a2 * coeffC6)
    (hIndexJ : J ≤ max coeffB12 bound31) (hδ : δ = B * J / (a1 * a3))
    (hr0 : rFirst ≤ δ) (hrd : rSecond ≤ δ) (hEstimate22 : 0 ≤ rFirst) (hDegLe6 : 0 ≤ rSecond) :
    max ((s * E) ^ 6 * (P * rFirst ^ 7 * N ^ 3) ^ 8) ((P * rFirst ^ 7 * N ^ 3) ^ 14) ≤
        max ((E * n) ^ 7) (((B / N) ^ 7 * E ^ 2 / s ^ 5) ^ 7) ∧
      max ((s * E) ^ 6 * (P * rSecond ^ 7 * N ^ 3) ^ 8) ((P * rSecond ^ 7 * N ^ 3) ^ 14) ≤
        max ((E * n) ^ 7) (((B / N) ^ 7 * E ^ 2 / s ^ 5) ^ 7) := by
  rw [ha0] at hSumNe12 hMaxLe13
  rw [hRightEq6] at h23 hEqProd
  set m := min a1 a3 with hValMul
  have hm : 0 < m := lt_min h1 h3
  have hNPos : 0 < N := by rw [hN]; exact lt_max_of_lt_left h1
  have hmN : a1 * a3 = m * N := by
    rw [hN, hValMul]
    rcases le_total a1 a3 with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, mul_comm]
  rw [← hN] at hs
  have hDeltaNonneg : 0 ≤ δ := hEstimate22.trans hr0
  have hDeltaLe : δ ≤ B / (a1 * a3) * max coeffB12 bound31 := by
    rw [hδ]
    calc B * J / (a1 * a3) ≤ B * max coeffB12 bound31 / (a1 * a3) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hIndexJ hB.le) (by positivity)
      _ = B / (a1 * a3) * max coeffB12 bound31 := by ring
  have hN2 : 0 < N ^ 2 := by positivity
  rw [div_le_iff₀ hN2] at h13 hSumNe12 h23
  have hPowBound48 : m * N * coeffB12 ^ 7 ≤ E * N ^ 2 := by rw [← hmN]; exact h13
  have hq : (B * bound31) ^ 7 ≤ max ((B * coeffB12) ^ 7) (m ^ 5 * N ^ 2 * n) := by
    rcases le_total a1 a3 with h | h
    · have hm1 : m = a1 := min_eq_left h
      rcases le_max_iff.1 hMaxLe13 with h' | h'
      · apply le_max_of_le_right
        calc (B * bound31) ^ 7 ≤ (a1 * coeffA10) ^ 7 := by gcongr
          _ = a1 ^ 5 * (a1 * a1 * coeffA10 ^ 7) := by ring
          _ ≤ a1 ^ 5 * (n * N ^ 2) := by gcongr
          _ = m ^ 5 * N ^ 2 * n := by rw [hm1]; ring
      · exact le_max_of_le_left (by gcongr)
    · have hMEqA3 : m = a3 := min_eq_right h
      apply le_max_of_le_right
      rw [hEqProd]
      calc (a3 * coeffC6) ^ 7 = a3 ^ 5 * (a3 * a3 * coeffC6 ^ 7) := by ring
        _ ≤ a3 ^ 5 * (n * N ^ 2) := by gcongr
        _ = m ^ 5 * N ^ 2 * n := by rw [hMEqA3]; ring
  have hDeltaEstimate3 := isolated_ratio_estimate a1 a3 m N B E n coeffB12 bound31 δ hm hNPos hB hmN hCoeffNonneg13 hDeltaNonneg hDeltaLe
    hPowBound48 hq
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have hs1 : s ≤ 1 := by rw [hs, div_le_one hNPos, hN]; exact min_le_max
  have hRatioLe26 : B / m ≤ 1 := by rw [div_le_one hm]; exact le_min hB1 hBLeRight
  have hT : (B / N) ^ 7 * E ^ 2 / s ^ 5 = (B / m) ^ 7 * s ^ 2 * E ^ 2 := by
    rw [hs]; field_simp
  rw [hT]
  have key : ∀ r, 0 ≤ r → r ≤ δ →
      max ((s * E) ^ 6 * (P * r ^ 7 * N ^ 3) ^ 8) ((P * r ^ 7 * N ^ 3) ^ 14) ≤
      max ((E * n) ^ 7) (((B / m) ^ 7 * s ^ 2 * E ^ 2) ^ 7) := by
    intro r hr hR2
    apply isolated_max_bound E n s (B / m) _ hn hNLeE2 hs0 hs1 (by positivity) hRatioLe26 (by rw [hP]; positivity)
    calc P * r ^ 7 * N ^ 3 ≤ (a1 * a3) ^ 2 * δ ^ 7 * N ^ 3 := by rw [hP]; gcongr
      _ ≤ _ := hDeltaEstimate3
      _ = max ((B / m) ^ 7 * s * E) n := by rw [hs]
  exact ⟨key rFirst hEstimate22 hr0, key rSecond hDegLe6 hrd⟩

theorem dim_eq_of_strict_gap_controlled_base (hA : LocalSymbolBounds) (hS : RadiusProperties) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (S : DirectionalValuationSystem 2 K F D)
    (q0 : F → F) (q : S.Dir → F → F) (hB : ∃ t, IsDerivativeControlParameter2 S t) (hLevel34 : QuadraticCorrectionBounds S.projectedUnitValuation S.δ0 q0)
    (hq : ∀ d, QuadraticCorrectionBounds (S.w d) (S.δ d) (q d)) (d : S.Dir)
    (hNotLt17 : pairValuationMax D S.projectedUnitValuation u < pairValuationSup D S.projectedUnitValuation u) (hLt38 : pairValuationMax D (S.w d) u < pairValuationSup D (S.w d) u) (hMaxNe15 : LocalConfiguration D S.projectedUnitValuation u) :
    size2 (localValuationBound D (S.w d) (S.δ d) u) = size2 (localValuationBound D S.projectedUnitValuation S.δ0 u) := by
  classical
  have hw : ∀ g, realMagnitude2 (S.w d g) = realMagnitude2 (S.projectedUnitValuation g) := matched_derivation_magnitude_eq S d
  have hNonzero := hu.ne
  have hbe : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  obtain ⟨-, hb1, hSumLe65⟩ := hMaxNe15
  have hApprox75 : LocalConfiguration D (S.w d) u := by
    refine ⟨hLt38, ?_, ?_⟩
    · by_contra hc
      have h1 := real_magnitude_monotone (not_lt.1 hc)
      rw [hw, hw] at h1
      exact absurd (real_magnitude_projected_lt_of_projected_lt S hb1) (not_lt.2 h1)
    · by_contra hc
      have h1 := real_magnitude_monotone (not_lt.1 hc)
      rw [hw, hw] at h1
      exact absurd (real_magnitude_projected_lt_of_projected_lt S hSumLe65) (not_lt.2 h1)
  have hValFirst2 : S.projectedUnitValuation (u 0) = S.projectedUnitValuation (u 1) := by
    have h : u 0 = (u 0 + u 1) + -(u 1) := by ring
    rw [h, Valuation.map_add_eq_of_lt_right _ (by rwa [Valuation.map_neg]), Valuation.map_neg]
  have hValPair : S.projectedUnitValuation (u 2) = S.projectedUnitValuation (u 3) := by
    have h : u 2 = -(u 0 + u 1) + -(u 3) := by linear_combination hsum
    rw [h, Valuation.map_add_eq_of_lt_right _ (by rwa [Valuation.map_neg, Valuation.map_neg]),
      Valuation.map_neg]
  rw [dim_eq_log_real_magnitude, dim_eq_log_real_magnitude]
  congr 1
  rw [product_magnitude_congr D _ _ _ hApprox75, product_magnitude_congr D _ _ _ ⟨hNotLt17, hb1, hSumLe65⟩,
    generator_magnitude_congr D _ _ hw, derivation_ratio_magnitude_congr D _ _ hw, coordinate_sup_magnitude_congr _ _ hw, coordinate_magnitude_congr _ _ hw]
  simp only [hw]
  apply max_comparison_of_eq_or_max_eq
  set pairDelta := scaledPairSumHalfSymbol D (S.δ d) u with hBlockDef2
  set jetVal := scaledPairSumHalfSymbol D S.δ0 u with hj0
  by_cases hlt : S.projectedUnitValuation (pairDelta - jetVal) < S.projectedUnitValuation jetVal
  · left
    have h : S.projectedUnitValuation pairDelta = S.projectedUnitValuation jetVal := by
      have e : pairDelta = jetVal + (pairDelta - jetVal) := by ring
      rw [e, Valuation.map_add_eq_of_lt_left _ hlt]
    rw [h]
  right
  rw [not_lt] at hlt
  have hValLeDiff : S.projectedUnitValuation pairDelta ≤ S.projectedUnitValuation (pairDelta - jetVal) := by
    have e : pairDelta = jetVal + (pairDelta - jetVal) := by ring
    calc S.projectedUnitValuation pairDelta = S.projectedUnitValuation (jetVal + (pairDelta - jetVal)) := by rw [← e]
      _ ≤ max (S.projectedUnitValuation jetVal) (S.projectedUnitValuation (pairDelta - jetVal)) := Valuation.map_add _ _ _
      _ = S.projectedUnitValuation (pairDelta - jetVal) := max_eq_right hlt
  have hr0 := real_magnitude_monotone hlt
  have hrd := real_magnitude_monotone hValLeDiff
  have hJetEq := real_magnitude_monotone (rank_index_sub_le_max_block_vector K F D S d (u 1 / u 3) ((u 0 + u 1) / u 3))
  rw [real_magnitude_max] at hJetEq
  have hdiff : pairDelta - jetVal = (u 0 + u 1) * (halfSymbol D (S.δ d) (u 1 / u 3) ((u 0 + u 1) / u 3) -
      halfSymbol D S.δ0 (u 1 / u 3) ((u 0 + u 1) / u 3)) / (u 1 * u 3) := by
    rw [hBlockDef2, hj0]; unfold scaledPairSumHalfSymbol; ring
  have hMagDiffEq : realMagnitude2 (S.projectedUnitValuation (pairDelta - jetVal)) = realMagnitude2 (S.projectedUnitValuation (u 0 + u 1)) *
      realMagnitude2 (S.projectedUnitValuation (halfSymbol D (S.δ d) (u 1 / u 3) ((u 0 + u 1) / u 3) -
        halfSymbol D S.δ0 (u 1 / u 3) ((u 0 + u 1) / u 3))) /
      (realMagnitude2 (S.projectedUnitValuation (u 1)) * realMagnitude2 (S.projectedUnitValuation (u 3))) := by
    rw [hdiff, map_div₀, map_mul, map_mul, real_magnitude_div, real_magnitude_mul, real_magnitude_mul]
  have hMaxLe13 := real_magnitude_monotone (Valuation.map_add S.projectedUnitValuation (u 0 * logDeriv2 D (u 0 / u 1))
    ((u 0 + u 1) * logDeriv2 D (u 1 / u 3)))
  rw [← threshold_magnitude_congr D u (hNonzero 0) (hNonzero 1) (hNonzero 3) hbe] at hMaxLe13
  simp only [map_mul, real_magnitude_max, real_magnitude_mul] at hMaxLe13
  have hEqProd := congrArg (fun z => realMagnitude2 (S.projectedUnitValuation z))
    (isolated_magnitude_comparison D u (hNonzero 2) (hNonzero 3) hbe hsum)
  simp only [map_mul, Valuation.map_neg, real_magnitude_mul] at hEqProd
  have hpp : ∀ i j, realMagnitude2 (pp D S.projectedUnitValuation u i j) = realMagnitude2 (S.projectedUnitValuation (u i)) *
      realMagnitude2 (S.projectedUnitValuation (u j)) * realMagnitude2 (S.projectedUnitValuation (logDeriv2 D (u i / u j))) ^ 7 /
        realMagnitude2 (maxCoordValuation S.projectedUnitValuation u) ^ 2 := by
    intro i j
    unfold pp
    simp only [map_mul, map_pow, real_magnitude_div, real_magnitude_mul, real_magnitude_pow]
  have h13 : realMagnitude2 (pp D S.projectedUnitValuation u 1 3) ≤ realMagnitude2 (pairValuationSup D S.projectedUnitValuation u) :=
    real_magnitude_monotone (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.projectedUnitValuation u c.1 c.2)
      (Finset.mem_univ ((1 : Fin 4), (3 : Fin 4))))
  have hSumNe12 : realMagnitude2 (pp D S.projectedUnitValuation u 0 1) ≤ realMagnitude2 (pairValuationMax D S.projectedUnitValuation u) :=
    real_magnitude_monotone (le_max_left _ _)
  have h23 : realMagnitude2 (pp D S.projectedUnitValuation u 2 3) ≤ realMagnitude2 (pairValuationMax D S.projectedUnitValuation u) :=
    real_magnitude_monotone (le_max_right _ _)
  rw [hpp] at h13 hSumNe12 h23
  have hNormEq46 : realMagnitude2 (maxCoordValuation S.projectedUnitValuation u) =
      max (realMagnitude2 (S.projectedUnitValuation (u 1))) (realMagnitude2 (S.projectedUnitValuation (u 3))) := by
    rw [isolated_coordinate_comparison, real_magnitude_max, real_magnitude_max, real_magnitude_max, hValFirst2, hValPair,
      max_self, max_self]
  have hMatched18 : realMagnitude2 (pairMaxRatio S.projectedUnitValuation u) = min (realMagnitude2 (S.projectedUnitValuation (u 1)))
      (realMagnitude2 (S.projectedUnitValuation (u 3))) /
        max (realMagnitude2 (S.projectedUnitValuation (u 1))) (realMagnitude2 (S.projectedUnitValuation (u 3))) := by
    unfold pairMaxRatio
    rw [real_magnitude_div, real_magnitude_min, real_magnitude_max, real_magnitude_max, hValFirst2, hValPair,
      max_self, max_self, hNormEq46]
  have hMagProdEq : realMagnitude2 (S.projectedUnitValuation (∏ i, u i)) =
      (realMagnitude2 (S.projectedUnitValuation (u 1)) * realMagnitude2 (S.projectedUnitValuation (u 3))) ^ 2 := by
    rw [Fin.prod_univ_four]
    simp only [map_mul, real_magnitude_mul]
    rw [hValFirst2, hValPair]
    ring
  have hpos : ∀ g, g ≠ 0 → 0 < realMagnitude2 (S.projectedUnitValuation g) :=
    fun g hg => real_magnitude_pos2 ((Valuation.ne_zero_iff _).2 hg)
  exact isolated_real_estimate _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by rw [hValFirst2]) (by rw [hValPair])
    (hpos _ (hNonzero 1)) (hpos _ (hNonzero 3)) (hpos _ hbe) hNormEq46 hMatched18 hMagProdEq h13 hSumNe12 h23
    (real_magnitude_nonneg _) (real_magnitude_monotone hNotLt17.le) (real_magnitude_monotone hb1.le)
    (real_magnitude_monotone hSumLe65.le) (real_magnitude_nonneg _) (real_magnitude_nonneg _) hMaxLe13 hEqProd hJetEq hMagDiffEq
    hr0 hrd (real_magnitude_nonneg _) (real_magnitude_nonneg _)

theorem eq_zero_or_exists_lex_pair (γ : Γ) :
    γ = 0 ∨ ∃ (r : ℝ) (n : ℤ), γ = ((Multiplicative.ofAdd (toLex (r, n)) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  rcases eq_or_ne γ 0 with h | h
  · exact Or.inl h
  · refine Or.inr ⟨(ofLex (Multiplicative.toAdd (WithZero.unzero h))).1,
      (ofLex (Multiplicative.toAdd (WithZero.unzero h))).2, ?_⟩
    exact (WithZero.coe_unzero h).symm

theorem dim_of_lex_pair (r : ℝ) (n : ℤ) :
    size2 ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = r := by
  unfold size2
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]
  rfl

theorem valuation_order_of_lex_pair (r : ℝ) (n : ℤ) :
    secondaryOrder ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = -n := by
  unfold secondaryOrder
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]
  rfl

theorem exists_monotone_order_retraction : ∃ φ : Γ →*₀ Γ, Monotone φ ∧ (∀ γ, secondaryOrder γ = 0 → φ γ = γ) ∧
    (∀ a b : Γ, size2 a = size2 b → (a = 0 ↔ b = 0) → φ a = φ b) ∧ ∀ γ, size2 (φ γ) = size2 γ := by
  let f : Multiplicative (ℝ ×ₗ ℤ) →* Multiplicative (ℝ ×ₗ ℤ) :=
    { toFun := fun x => Multiplicative.ofAdd (toLex ((ofLex (Multiplicative.toAdd x)).1, (0 : ℤ)))
      map_one' := rfl
      map_mul' := fun x y => by
        show Multiplicative.ofAdd _ = Multiplicative.ofAdd (_ + _)
        congr 1 }
  have hf : Monotone f := by
    intro x y hxy
    show Multiplicative.ofAdd (toLex (_, (0 : ℤ))) ≤ Multiplicative.ofAdd (toLex (_, (0 : ℤ)))
    rw [Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex']
    have h1 : (ofLex (Multiplicative.toAdd x)).1 ≤ (ofLex (Multiplicative.toAdd y)).1 :=
      Prod.Lex.monotone_fst_ofLex (Multiplicative.toAdd_le.mpr hxy)
    exact ⟨h1, fun _ => le_rfl⟩
  have hMapOfAdd : ∀ (r : ℝ) (n : ℤ), WithZero.map' f ((Multiplicative.ofAdd (toLex (r, n)) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) = ((Multiplicative.ofAdd (toLex (r, (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) := fun r n => rfl
  refine ⟨WithZero.map' f, WithZero.map'_mono hf, fun γ hγ => ?_, fun a b hab hz => ?_,
    fun γ => ?_⟩
  · rcases eq_zero_or_exists_lex_pair γ with h | ⟨r, n, rfl⟩
    · rw [h]; rfl
    · rw [valuation_order_of_lex_pair] at hγ
      have hn : n = 0 := by omega
      rw [hMapOfAdd, hn]
  · rcases eq_zero_or_exists_lex_pair a with ha | ⟨r, n, rfl⟩
    · have hb : b = 0 := hz.mp ha
      rw [ha, hb]
    · rcases eq_zero_or_exists_lex_pair b with hb | ⟨r', n', rfl⟩
      · exact absurd (hz.mpr hb) WithZero.coe_ne_zero
      · rw [dim_of_lex_pair, dim_of_lex_pair] at hab
        rw [hMapOfAdd, hMapOfAdd, hab]
  · rcases eq_zero_or_exists_lex_pair γ with h | ⟨r, n, rfl⟩
    · rw [h, map_zero]
    · rw [hMapOfAdd, dim_of_lex_pair, dim_of_lex_pair]

theorem div_le_div_right2 {a b : Γ} (h : a ≤ b) (c : Γ) : a / c ≤ b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul' h le_rfl

theorem max_seventh_powers_absorb_lower_terms (e n b s j : Γ) (hn : n ≤ e) (hs : s ≤ 1) (hs0 : s ≠ 0) (hb : s ≤ b)
    (hj : j ≤ max (s * e) n) :
    max (max ((e * n) ^ 7) ((b ^ 7 * e ^ 2 / s ^ 5) ^ 7)) (max ((s * e) ^ 6 * j ^ 8) (j ^ 14)) =
      max ((e * n) ^ 7) ((b ^ 7 * e ^ 2 / s ^ 5) ^ 7) := by
  have h5 : s ^ 5 ≠ 0 := pow_ne_zero 5 hs0
  have ht : (s * e) ^ 14 ≤ (b ^ 7 * e ^ 2 / s ^ 5) ^ 7 := by
    have h2 : (s * e) ^ 2 = s ^ 7 * e ^ 2 / s ^ 5 := by
      rw [eq_div_iff h5]
      rw [mul_pow, mul_right_comm, ← pow_add]
    have h3 : (s * e) ^ 2 ≤ b ^ 7 * e ^ 2 / s ^ 5 := by
      rw [h2]
      exact div_le_div_right2 (mul_le_mul' (pow_le_pow_left' hb 7) le_rfl) _
    calc (s * e) ^ 14 = ((s * e) ^ 2) ^ 7 := by rw [← pow_mul]
      _ ≤ _ := pow_le_pow_left' h3 7
  have hr : n ^ 14 ≤ (e * n) ^ 7 := by
    calc n ^ 14 = n ^ 7 * n ^ 7 := by rw [← pow_add]
      _ ≤ e ^ 7 * n ^ 7 := mul_le_mul' (pow_le_pow_left' hn 7) le_rfl
      _ = (e * n) ^ 7 := by rw [mul_pow]
  apply max_eq_left
  rcases le_total (s * e) n with hProdLe41 | hProdLe41
  · rw [max_eq_right hProdLe41] at hj
    have hPowBound44 : (s * e) ^ 6 * n ^ 8 ≤ (e * n) ^ 7 := by
      calc (s * e) ^ 6 * n ^ 8 = s ^ 6 * (e ^ 6 * n * n ^ 7) := by
            rw [mul_pow, show (8 : ℕ) = 1 + 7 from rfl, pow_add, pow_one]
            simp only [mul_assoc]
        _ ≤ 1 * (e ^ 6 * e * n ^ 7) :=
            mul_le_mul' ((pow_le_pow_left' hs 6).trans (one_pow 6).le)
              (mul_le_mul' (mul_le_mul' le_rfl hn) le_rfl)
        _ = (e * n) ^ 7 := by rw [one_mul, ← pow_succ, mul_pow]
    refine max_le ?_ ?_
    · exact le_max_of_le_left ((mul_le_mul' le_rfl (pow_le_pow_left' hj 8)).trans hPowBound44)
    · exact le_max_of_le_left ((pow_le_pow_left' hj 14).trans hr)
  · rw [max_eq_left hProdLe41] at hj
    refine max_le ?_ ?_
    · refine le_max_of_le_right (le_trans ?_ ht)
      calc (s * e) ^ 6 * j ^ 8 ≤ (s * e) ^ 6 * (s * e) ^ 8 :=
            mul_le_mul' le_rfl (pow_le_pow_left' hj 8)
        _ = (s * e) ^ 14 := by rw [← pow_add]
    · exact le_max_of_le_right ((pow_le_pow_left' hj 14).trans ht)

theorem threshold_derivation_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (h0 : w (u 0) = maxCoordValuation w u)
    (hN : ¬ (w (u 0 + u 1) < w (u 1) ∧ w (u 0 + u 1) < w (u 3))) :
    pairMaxRatio w u = max (w (u 2)) (w (u 3)) / maxCoordValuation w u ∧ pairMaxRatio w u ≤ 1 ∧ pairMaxRatio w u ≠ 0 ∧
      pairMaxRatio w u ≤ w (u 0 + u 1) / maxCoordValuation w u := by
  have hle : ∀ i, w (u i) ≤ maxCoordValuation w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hMaxNe15 : maxCoordValuation w u ≠ 0 := by
    rw [← h0]; exact (Valuation.ne_zero_iff w).mpr (hu.ne 0)
  have hM : max (w (u 2)) (w (u 3)) ≤ maxCoordValuation w u := max_le (hle 2) (hle 3)
  have hValEq61 : w (u 1) ≤ w (u 0) := by rw [h0]; exact hle 1
  have hScaleEq36 : pairMaxRatio w u = max (w (u 2)) (w (u 3)) / maxCoordValuation w u := by
    unfold ArithmeticCore.ValuationComplexes.pairMaxRatio
    rw [max_eq_left hValEq61, h0, min_eq_right hM]
  have h2 : u 2 = -(u 0 + u 1) - u 3 := by
    have := hu.eq
    rw [Fin.sum_univ_four] at this
    linear_combination this
  have hbe : max (w (u 2)) (w (u 3)) ≤ w (u 0 + u 1) := by
    by_cases h3 : w (u 3) ≤ w (u 0 + u 1)
    · refine max_le ?_ h3
      rw [h2]
      refine (Valuation.map_sub w _ _).trans (max_le ?_ h3)
      rw [Valuation.map_neg]
    · have h1 : w (u 1) ≤ w (u 0 + u 1) := by
        by_contra h1
        exact hN ⟨lt_of_not_ge h1, lt_of_not_ge h3⟩
      have hFirstLe11 : w (u 0) ≤ w (u 0 + u 1) := by
        have := Valuation.map_sub w (u 0 + u 1) (u 1)
        rw [add_sub_cancel_right] at this
        exact this.trans (max_le le_rfl h1)
      rw [h0] at hFirstLe11
      exact hM.trans hFirstLe11
  have hMaxNe16 : max (w (u 2)) (w (u 3)) ≠ 0 :=
    (lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hu.ne 2)))
      (le_max_left _ _)).ne'
  refine ⟨hScaleEq36, ?_, ?_, ?_⟩
  · rw [hScaleEq36]
    exact (div_le_div_right2 hM _).trans (div_self hMaxNe15).le
  · rw [hScaleEq36]
    exact div_ne_zero hMaxNe16 hMaxNe15
  · rw [hScaleEq36]
    exact div_le_div_right2 hbe _

theorem threshold_product_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (h0 : w (u 0) = maxCoordValuation w u)
    (hScaleEq36 : pairMaxRatio w u = max (w (u 2)) (w (u 3)) / maxCoordValuation w u) (x : F)
    (hx : w x ≤ max (w (logDeriv2 D (u 1 / u 3))) (w (logDeriv2 D (u 2 / u 3)))) :
    w ((∏ i, u i) * x ^ 7) / maxCoordValuation w u ^ 4 ≤ max (pairMaxRatio w u * pairValuationSup D w u) (pairValuationMax D w u) := by
  have hle : ∀ i, w (u i) ≤ maxCoordValuation w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hMaxNe15 : maxCoordValuation w u ≠ 0 := by
    rw [← h0]; exact (Valuation.ne_zero_iff w).mpr (hu.ne 0)
  have hPowSplit21 : maxCoordValuation w u ^ 4 = maxCoordValuation w u * maxCoordValuation w u ^ 3 := by rw [pow_succ']
  have hCubeSplit : maxCoordValuation w u ^ 3 = maxCoordValuation w u * maxCoordValuation w u ^ 2 := by rw [pow_succ']
  have hProdPerm3 : w ((∏ i, u i) * x ^ 7) =
      maxCoordValuation w u * w (u 1) * w (u 2) * w (u 3) * w x ^ 7 := by
    rw [map_mul, map_pow, Fin.prod_univ_four, map_mul, map_mul, map_mul, h0]
  rcases le_max_iff.mp hx with hx | hx
  · have hpp : pp D w u 1 3 ≤ pairValuationSup D w u :=
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (1, 3))
    have hL : w ((∏ i, u i) * x ^ 7) / maxCoordValuation w u ^ 4 =
        w (u 2) * (w (u 1) * w (u 3) * w x ^ 7) / maxCoordValuation w u ^ 3 := by
      rw [hProdPerm3, hPowSplit21, show maxCoordValuation w u * w (u 1) * w (u 2) * w (u 3) * w x ^ 7 =
        maxCoordValuation w u * (w (u 2) * (w (u 1) * w (u 3) * w x ^ 7)) by ac_rfl, mul_div_mul_left _ _ hMaxNe15]
    have hR : pairMaxRatio w u * pp D w u 1 3 = max (w (u 2)) (w (u 3)) *
        (w (u 1) * w (u 3) * w (logDeriv2 D (u 1 / u 3)) ^ 7) / maxCoordValuation w u ^ 3 := by
      unfold ArithmeticCore.DiophantineExamples.pp
      rw [hScaleEq36, div_mul_div_comm, ← hCubeSplit, map_mul, map_mul, map_pow]
    refine le_max_of_le_left ?_
    calc w ((∏ i, u i) * x ^ 7) / maxCoordValuation w u ^ 4 ≤ pairMaxRatio w u * pp D w u 1 3 := by
          rw [hL, hR]
          exact div_le_div_right2
            (mul_le_mul' (le_max_left _ _) (mul_le_mul' le_rfl (pow_le_pow_left' hx 7))) _
      _ ≤ pairMaxRatio w u * pairValuationSup D w u := mul_le_mul' le_rfl hpp
  · have hL : w ((∏ i, u i) * x ^ 7) / maxCoordValuation w u ^ 4 =
        w (u 1) * (w (u 2) * w (u 3) * w x ^ 7) / maxCoordValuation w u ^ 3 := by
      rw [hProdPerm3, hPowSplit21, show maxCoordValuation w u * w (u 1) * w (u 2) * w (u 3) * w x ^ 7 =
        maxCoordValuation w u * (w (u 1) * (w (u 2) * w (u 3) * w x ^ 7)) by ac_rfl, mul_div_mul_left _ _ hMaxNe15]
    have hR : pp D w u 2 3 = maxCoordValuation w u *
        (w (u 2) * w (u 3) * w (logDeriv2 D (u 2 / u 3)) ^ 7) / maxCoordValuation w u ^ 3 := by
      unfold ArithmeticCore.DiophantineExamples.pp
      rw [hCubeSplit, mul_div_mul_left _ _ hMaxNe15, map_mul, map_mul, map_pow]
    refine le_max_of_le_right (le_trans ?_ (le_max_right _ _))
    rw [hL, hR]
    exact div_le_div_right2
      (mul_le_mul' (hle 1) (mul_le_mul' le_rfl (pow_le_pow_left' hx 7))) _

theorem dim_eq_of_uncontrolled_direction_max (hA : LocalSymbolBounds) (hS : RadiusProperties) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (S : DirectionalValuationSystem 2 K F D)
    (q0 : F → F) (q : S.Dir → F → F) (hB : ∃ t, IsDerivativeControlParameter2 S t) (hLevel34 : QuadraticCorrectionBounds S.projectedUnitValuation S.δ0 q0)
    (hq : ∀ d, QuadraticCorrectionBounds (S.w d) (S.δ d) (q d)) (d : S.Dir)
    (hNotLt17 : pairValuationMax D S.projectedUnitValuation u < pairValuationSup D S.projectedUnitValuation u) (hLt38 : pairValuationMax D (S.w d) u < pairValuationSup D (S.w d) u) (hApprox75 : ¬ LocalConfiguration D (S.w d) u) (hd : S.w d (u 0) = maxCoordValuation (S.w d) u) :
    size2 (localValuationBound D (S.w d) (S.δ d) u) = size2 (localValuationBound D S.projectedUnitValuation S.δ0 u) := by
  obtain ⟨φ, hMono36, hStrictMono4, hPhiEq13, hPhiConclusion⟩ := exists_monotone_order_retraction
  have hw : ∀ g, φ (S.w d g) = S.projectedUnitValuation g := by
    intro g
    rw [hPhiEq13 (S.w d g) (S.projectedUnitValuation g) (S.size d g) (by rw [Valuation.zero_iff, Valuation.zero_iff])]
    exact hStrictMono4 _ (S.real2 g)
  have hBotZero : (⊥ : Γ) = 0 := le_antisymm bot_le zero_le'
  have hbot : φ ⊥ = ⊥ := by rw [hBotZero, map_zero]
  have hsup : ∀ x y, φ (x ⊔ y) = φ x ⊔ φ y := fun x y => hMono36.map_sup x y
  have hnA : φ (maxCoordValuation (S.w d) u) = maxCoordValuation S.projectedUnitValuation u := by
    unfold ArithmeticCore.ValuationComplexes.maxCoordValuation
    rw [Finset.comp_sup_eq_sup_comp φ hsup hbot]
    exact Finset.sup_congr rfl fun i _ => hw (u i)
  have hpp : ∀ i j, φ (pp D (S.w d) u i j) = pp D S.projectedUnitValuation u i j := by
    intro i j
    unfold ArithmeticCore.DiophantineExamples.pp
    rw [map_div₀, map_pow, hw, hnA]
  have hep : φ (pairValuationSup D (S.w d) u) = pairValuationSup D S.projectedUnitValuation u := by
    unfold ArithmeticCore.DiophantineExamples.pairValuationSup
    rw [Finset.comp_sup_eq_sup_comp φ hsup hbot]
    exact Finset.sup_congr rfl fun c _ => hpp c.1 c.2
  have hnn : φ (pairValuationMax D (S.w d) u) = pairValuationMax D S.projectedUnitValuation u := by
    unfold ArithmeticCore.DiophantineExamples.pairValuationMax
    rw [hMono36.map_max, hpp, hpp]
  have hScaleEq36 : φ (pairMaxRatio (S.w d) u) = pairMaxRatio S.projectedUnitValuation u := by
    unfold ArithmeticCore.ValuationComplexes.pairMaxRatio
    rw [map_div₀, hMono36.map_min, hMono36.map_max, hMono36.map_max, hw, hw, hw, hw, hnA]
  have hFirstMax7 : S.projectedUnitValuation (u 0) = maxCoordValuation S.projectedUnitValuation u := by rw [← hw, ← hnA, hd]
  have hlt : ∀ g h, S.projectedUnitValuation g < S.projectedUnitValuation h → S.w d g < S.w d h := by
    intro g h hgh
    by_contra hc
    have := hMono36 (not_lt.mp hc)
    rw [hw, hw] at this
    exact absurd hgh (not_lt.mpr this)
  have hMaxNe15 : ¬ (S.projectedUnitValuation (u 0 + u 1) < S.projectedUnitValuation (u 1) ∧ S.projectedUnitValuation (u 0 + u 1) < S.projectedUnitValuation (u 3)) :=
    fun h => hApprox75 ⟨hLt38, hlt _ _ h.1, hlt _ _ h.2⟩
  have hSymbolEq6 : symbolOrMinorSize D (S.w d) (S.δ d) u = normalizedRankWeight D (S.w d) (S.δ d) u := by
    unfold ArithmeticCore.DiophantineExamples.symbolOrMinorSize; rw [if_neg hApprox75, if_pos hd]
  have hSymbolEq5 : symbolOrMinorSize D S.projectedUnitValuation S.δ0 u = normalizedRankWeight D S.projectedUnitValuation S.δ0 u := by
    unfold ArithmeticCore.DiophantineExamples.symbolOrMinorSize; rw [if_neg (fun h => hMaxNe15 ⟨h.2.1, h.2.2⟩), if_pos hFirstMax7]
  obtain ⟨baseVal, hBaseValDef⟩ : ∃ baseVal, baseVal = S.projectedUnitValuation ((∏ i, u i) *
      halfSymbol D (S.δ d) (u 1 / u 3) (u 2 / u 3) ^ 7) / maxCoordValuation S.projectedUnitValuation u ^ 4 := ⟨_, rfl⟩
  obtain ⟨modVal, hModValDef⟩ : ∃ modVal, modVal = S.projectedUnitValuation ((∏ i, u i) *
      halfSymbol D S.δ0 (u 1 / u 3) (u 2 / u 3) ^ 7) / maxCoordValuation S.projectedUnitValuation u ^ 4 := ⟨_, rfl⟩
  have hjk : φ (normalizedRankWeight D (S.w d) (S.δ d) u) = baseVal := by
    rw [hBaseValDef]; unfold ArithmeticCore.DiophantineExamples.normalizedRankWeight; rw [map_div₀, map_pow, hw, hnA]
  have hBlockEndEq : normalizedRankWeight D S.projectedUnitValuation S.δ0 u = modVal := by rw [hModValDef]; rfl
  have hz : ∀ (w : Valuation F Γ) (δ : F → F), localValuationBound D w δ u =
      max (max ((pairValuationSup D w u * pairValuationMax D w u) ^ 7)
        (((w (u 0 + u 1) / maxCoordValuation w u) ^ 7 * pairValuationSup D w u ^ 2 / pairMaxRatio w u ^ 5) ^ 7))
      (max ((pairMaxRatio w u * pairValuationSup D w u) ^ 6 * symbolOrMinorSize D w δ u ^ 8) (symbolOrMinorSize D w δ u ^ 14)) := fun _ _ => rfl
  have key : φ (localValuationBound D (S.w d) (S.δ d) u) = localValuationBound D S.projectedUnitValuation S.δ0 u := by
    rw [hz, hz, hSymbolEq6, hSymbolEq5, hBlockEndEq]
    simp only [hMono36.map_max, map_mul, map_pow, map_div₀, hep, hnn, hScaleEq36, hw, hnA, hjk]
    obtain ⟨hDegScaleNe, hs1, hsn, hScaleAux⟩ := threshold_derivation_estimate D S.projectedUnitValuation u hu hFirstMax7 hMaxNe15
    have hnle : pairValuationMax D S.projectedUnitValuation u ≤ pairValuationSup D S.projectedUnitValuation u := hNotLt17.le
    have hB := rank_index_sub_le_max_block_vector K F D S d (u 1 / u 3) (u 2 / u 3)
    have hsplit : halfSymbol D (S.δ d) (u 1 / u 3) (u 2 / u 3) = halfSymbol D S.δ0 (u 1 / u 3) (u 2 / u 3) +
        (halfSymbol D (S.δ d) (u 1 / u 3) (u 2 / u 3) - halfSymbol D S.δ0 (u 1 / u 3) (u 2 / u 3)) := by ring
    by_cases hgt : max (S.projectedUnitValuation (logDeriv2 D (u 1 / u 3))) (S.projectedUnitValuation (logDeriv2 D (u 2 / u 3))) <
        S.projectedUnitValuation (halfSymbol D S.δ0 (u 1 / u 3) (u 2 / u 3))
    · have heq : S.projectedUnitValuation (halfSymbol D (S.δ d) (u 1 / u 3) (u 2 / u 3)) =
          S.projectedUnitValuation (halfSymbol D S.δ0 (u 1 / u 3) (u 2 / u 3)) := by
        rw [hsplit]
        exact Valuation.map_add_eq_of_lt_left _ (lt_of_le_of_lt hB hgt)
      rw [hBaseValDef, hModValDef, map_mul, map_mul, map_pow, map_pow, heq]
    · have hGtLe := not_lt.mp hgt
      have hJetValLe : S.projectedUnitValuation (halfSymbol D (S.δ d) (u 1 / u 3) (u 2 / u 3)) ≤
          max (S.projectedUnitValuation (logDeriv2 D (u 1 / u 3))) (S.projectedUnitValuation (logDeriv2 D (u 2 / u 3))) := by
        rw [hsplit]
        exact (Valuation.map_add _ _ _).trans (max_le hGtLe hB)
      have hBoundD := hBaseValDef ▸ threshold_product_estimate D S.projectedUnitValuation u hu hFirstMax7 hDegScaleNe _ hJetValLe
      have hBound0 := hModValDef ▸ threshold_product_estimate D S.projectedUnitValuation u hu hFirstMax7 hDegScaleNe _ hGtLe
      rw [max_seventh_powers_absorb_lower_terms _ _ _ _ _ hnle hs1 hsn hScaleAux hBoundD,
        max_seventh_powers_absorb_lower_terms _ _ _ _ _ hnle hs1 hsn hScaleAux hBound0]
  rw [← hPhiConclusion, key]

theorem dim_coe6 (a : Multiplicative (ℝ ×ₗ ℤ)) :
    size2 (a : Γ) = (ofLex (Multiplicative.toAdd a)).1 := by
  simp [size2]

theorem valuation_order_coe9 (a : Multiplicative (ℝ ×ₗ ℤ)) :
    secondaryOrder (a : Γ) = -(ofLex (Multiplicative.toAdd a)).2 := by
  simp [secondaryOrder]

theorem dim_mul10 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : size2 (x * y) = size2 x + size2 y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [← WithZero.coe_mul, dim_coe6, dim_coe6, dim_coe6, toAdd_mul,
    ofLex_add, Prod.fst_add]

theorem dim_inv5 (x : Γ) : size2 x⁻¹ = -size2 x := by
  by_cases hx : x = 0
  · simp [hx, size2]
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  rw [← WithZero.coe_inv, dim_coe6, dim_coe6, toAdd_inv, ofLex_neg, Prod.fst_neg]

theorem dim_pow12 (x : Γ) (n : ℕ) : size2 (x ^ n) = n * size2 x := by
  by_cases hx : x = 0
  · rcases n with _ | n
    · rw [pow_zero, ← WithZero.coe_one, dim_coe6]
      simp
    · simp [hx, size2]
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  rw [← WithZero.coe_pow, dim_coe6, dim_coe6, toAdd_pow]
  simp [nsmul_eq_mul]

theorem dim_le_of_le7 {x y : Γ} (hx : x ≠ 0) (h : x ≤ y) : size2 x ≤ size2 y := by
  have hy : y ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hx) h)
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [dim_coe6, dim_coe6]
  exact Prod.Lex.monotone_fst _ _ (Multiplicative.toAdd_le.2 (WithZero.coe_le_coe.1 h))

theorem lt_of_dim_lt12 {x y : Γ} (hy : y ≠ 0) (h : size2 x < size2 y) : x < y := by
  by_contra h'
  linarith [dim_le_of_le7 hy (not_lt.1 h')]

theorem compare_of_valuation_order_eq {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (ho : secondaryOrder x = secondaryOrder y)
    (h : size2 x = size2 y) : x = y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [dim_coe6, dim_coe6] at h
  rw [valuation_order_coe9, valuation_order_coe9, neg_inj] at ho
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext h ho

theorem dim_max5 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    size2 (max x y) = max (size2 x) (size2 y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (dim_le_of_le7 hx h)]
  · rw [max_eq_left h, max_eq_left (dim_le_of_le7 hy h)]

theorem dim_min {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    size2 (min x y) = min (size2 x) (size2 y) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, min_eq_left (dim_le_of_le7 hx h)]
  · rw [min_eq_right h, min_eq_right (dim_le_of_le7 hy h)]

def SameDimAndZero (x y : Γ) : Prop := (x = 0 ↔ y = 0) ∧ size2 x = size2 y

theorem same_dim_and_zero_mul {x x' y y' : Γ} (h : SameDimAndZero x x') (k : SameDimAndZero y y') :
    SameDimAndZero (x * y) (x' * y') := by
  refine ⟨by simp [mul_eq_zero, h.1, k.1], ?_⟩
  by_cases hx : x = 0
  · simp [hx, h.1.1 hx]
  by_cases hy : y = 0
  · simp [hy, k.1.1 hy]
  rw [dim_mul10 hx hy, dim_mul10 (fun e => hx (h.1.2 e)) (fun e => hy (k.1.2 e)),
    h.2, k.2]

theorem same_dim_and_zero_inv {x x' : Γ} (h : SameDimAndZero x x') : SameDimAndZero x⁻¹ x'⁻¹ :=
  ⟨by simp [h.1], by rw [dim_inv5, dim_inv5, h.2]⟩

theorem same_dim_and_zero_div {x x' y y' : Γ} (h : SameDimAndZero x x') (k : SameDimAndZero y y') :
    SameDimAndZero (x / y) (x' / y') := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact same_dim_and_zero_mul h (same_dim_and_zero_inv k)

theorem same_dim_and_zero_pow {x x' : Γ} (h : SameDimAndZero x x') (n : ℕ) :
    SameDimAndZero (x ^ n) (x' ^ n) :=
  ⟨by simp [pow_eq_zero_iff', h.1], by rw [dim_pow12, dim_pow12, h.2]⟩

theorem same_dim_and_zero_max {x x' y y' : Γ} (h : SameDimAndZero x x') (k : SameDimAndZero y y') :
    SameDimAndZero (max x y) (max x' y') := by
  by_cases hx : x = 0
  · rw [hx, h.1.1 hx, max_eq_right (zero_le : (0 : Γ) ≤ y), max_eq_right (zero_le : (0 : Γ) ≤ y')]
    exact k
  by_cases hy : y = 0
  · rw [hy, k.1.1 hy, max_eq_left (zero_le : (0 : Γ) ≤ x), max_eq_left (zero_le : (0 : Γ) ≤ x')]
    exact h
  have hx' : x' ≠ 0 := fun e => hx (h.1.2 e)
  have hy' : y' ≠ 0 := fun e => hy (k.1.2 e)
  refine ⟨iff_of_false ?_ ?_, ?_⟩
  · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hx) (le_max_left _ _))
  · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hx') (le_max_left _ _))
  · rw [dim_max5 hx hy, dim_max5 hx' hy', h.2, k.2]

theorem same_dim_and_zero_min {x x' y y' : Γ} (h : SameDimAndZero x x') (k : SameDimAndZero y y') :
    SameDimAndZero (min x y) (min x' y') := by
  by_cases hx : x = 0
  · rw [hx, h.1.1 hx, min_eq_left (zero_le : (0 : Γ) ≤ y), min_eq_left (zero_le : (0 : Γ) ≤ y')]
    exact ⟨Iff.rfl, rfl⟩
  by_cases hy : y = 0
  · rw [hy, k.1.1 hy, min_eq_right (zero_le : (0 : Γ) ≤ x), min_eq_right (zero_le : (0 : Γ) ≤ x')]
    exact ⟨Iff.rfl, rfl⟩
  have hx' : x' ≠ 0 := fun e => hx (h.1.2 e)
  have hy' : y' ≠ 0 := fun e => hy (k.1.2 e)
  refine ⟨iff_of_false ?_ ?_, ?_⟩
  · rcases min_choice x y with e | e <;> rw [e] <;> assumption
  · rcases min_choice x' y' with e | e <;> rw [e] <;> assumption
  · rw [dim_min hx hy, dim_min hx' hy', h.2, k.2]

theorem same_dim_and_zero_sup {ι : Type} (s : Finset ι) (f g : ι → Γ)
    (h : ∀ i, SameDimAndZero (f i) (g i)) : SameDimAndZero (s.sup f) (s.sup g) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨Iff.rfl, rfl⟩
  | insert a s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert]
    exact same_dim_and_zero_max (h a) ih


theorem valuation_same_dim_and_zero {F : Type} [Field F]
    {v1 v2 : Valuation F Γ} (hl : ∀ g, size2 (v1 g) = size2 (v2 g)) (g : F) :
    SameDimAndZero (v1 g) (v2 g) :=
  ⟨by simp, hl g⟩

theorem coordinate_sup_same_dim_and_zero {F : Type} [Field F]
    {v1 v2 : Valuation F Γ} (hl : ∀ g, size2 (v1 g) = size2 (v2 g)) (a : Fin 4 → F) :
    SameDimAndZero (maxCoordValuation v1 a) (maxCoordValuation v2 a) :=
  same_dim_and_zero_sup _ _ _ fun _ => valuation_same_dim_and_zero hl _

theorem derivation_same_dim_and_zero {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {v1 v2 : Valuation F Γ} (hl : ∀ g, size2 (v1 g) = size2 (v2 g)) (u : Fin 4 → F) :
    SameDimAndZero (pairValuationSup D v1 u) (pairValuationSup D v2 u) := by
  unfold pairValuationSup
  exact same_dim_and_zero_sup _ _ _ fun c => by
    unfold pp
    exact same_dim_and_zero_div (valuation_same_dim_and_zero hl _) (same_dim_and_zero_pow (coordinate_sup_same_dim_and_zero hl _) 2)

theorem generator_same_dim_and_zero {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {v1 v2 : Valuation F Γ} (hl : ∀ g, size2 (v1 g) = size2 (v2 g)) (u : Fin 4 → F) :
    SameDimAndZero (pairValuationMax D v1 u) (pairValuationMax D v2 u) := by
  unfold pairValuationMax pp
  exact same_dim_and_zero_max
    (same_dim_and_zero_div (valuation_same_dim_and_zero hl _) (same_dim_and_zero_pow (coordinate_sup_same_dim_and_zero hl _) 2))
    (same_dim_and_zero_div (valuation_same_dim_and_zero hl _) (same_dim_and_zero_pow (coordinate_sup_same_dim_and_zero hl _) 2))

theorem coordinate_product_same_dim_and_zero {F : Type} [Field F]
    {v1 v2 : Valuation F Γ} (hl : ∀ g, size2 (v1 g) = size2 (v2 g)) (u : Fin 4 → F) :
    SameDimAndZero (pairMaxRatio v1 u) (pairMaxRatio v2 u) := by
  unfold pairMaxRatio
  exact same_dim_and_zero_div (same_dim_and_zero_min (same_dim_and_zero_max (valuation_same_dim_and_zero hl _)
    (valuation_same_dim_and_zero hl _)) (same_dim_and_zero_max (valuation_same_dim_and_zero hl _) (valuation_same_dim_and_zero hl _)))
    (coordinate_sup_same_dim_and_zero hl _)

def coordinateThreshold {F : Type} [Field F]
    (u : Fin 4 → F) (w : Valuation F Γ) (m : F) : Γ :=
  w ((∏ i, swapPairs3 u i) * m ^ 7) / maxCoordValuation w (swapPairs3 u) ^ 4

def derivationThreshold {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (w : Valuation F Γ) (m : F) : Γ :=
  max (max ((pairValuationSup D w u * pairValuationMax D w u) ^ 7)
      (((w (u 0 + u 1) / maxCoordValuation w u) ^ 7 * pairValuationSup D w u ^ 2 / pairMaxRatio w u ^ 5) ^ 7))
    (max ((pairMaxRatio w u * pairValuationSup D w u) ^ 6 * coordinateThreshold u w m ^ 8) (coordinateThreshold u w m ^ 14))

theorem derivation_threshold_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (w : Valuation F Γ) (δ : F → F) (hN : ¬ LocalConfiguration D w u)
    (h0 : w (u 0) ≠ maxCoordValuation w u) :
    localValuationBound D w δ u = derivationThreshold D u w (halfSymbol D δ (u 3 / u 1) (u 0 / u 1)) := by
  simp only [localValuationBound, symbolOrMinorSize, hN, h0, ↓reduceIte]
  rfl

theorem derivation_threshold_comparison {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {v1 v2 : Valuation F Γ} (hl : ∀ g, size2 (v1 g) = size2 (v2 g)) (u : Fin 4 → F)
    (m : F) : SameDimAndZero (derivationThreshold D u v1 m) (derivationThreshold D u v2 m) := by
  have hIndexJ : SameDimAndZero (coordinateThreshold u v1 m) (coordinateThreshold u v2 m) :=
    same_dim_and_zero_div (valuation_same_dim_and_zero hl _) (same_dim_and_zero_pow (coordinate_sup_same_dim_and_zero hl _) 4)
  have he := derivation_same_dim_and_zero D hl u
  have hs := coordinate_product_same_dim_and_zero hl u
  exact same_dim_and_zero_max (same_dim_and_zero_max (same_dim_and_zero_pow (same_dim_and_zero_mul he
    (generator_same_dim_and_zero D hl u)) 7) (same_dim_and_zero_pow (same_dim_and_zero_div (same_dim_and_zero_mul
    (same_dim_and_zero_pow (same_dim_and_zero_div (valuation_same_dim_and_zero hl _) (coordinate_sup_same_dim_and_zero hl _)) 7)
    (same_dim_and_zero_pow he 2)) (same_dim_and_zero_pow hs 5)) 7))
    (same_dim_and_zero_max (same_dim_and_zero_mul (same_dim_and_zero_pow (same_dim_and_zero_mul hs he) 6)
    (same_dim_and_zero_pow hIndexJ 8)) (same_dim_and_zero_pow hIndexJ 14))

theorem derivation_threshold_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (w : Valuation F Γ) {m m' : F} (h : w m = w m') :
    derivationThreshold D u w m = derivationThreshold D u w m' := by
  simp only [derivationThreshold, coordinateThreshold, map_mul, map_pow, h]



theorem coordinate_threshold_bound {F : Type} [Field F]
    (w : Valuation F Γ) (u : Fin 4 → F) (i : Fin 4) : w (u i) ≤ maxCoordValuation w u :=
  Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)

theorem coordinate_threshold_comparison {F : Type} [Field F]
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) : 0 < maxCoordValuation w u :=
  lt_of_lt_of_le ((Valuation.pos_iff w).2 (hu 0)) (coordinate_threshold_bound w u 0)

theorem coordinate_threshold_sup_bound {F : Type} [Field F]
    (w : Valuation F Γ) (u : Fin 4 → F) : maxCoordValuation w (swapPairs3 u) = maxCoordValuation w u := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => by fin_cases i <;> exact coordinate_threshold_bound w u _
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i
    · exact coordinate_threshold_bound w (swapPairs3 u) 2
    · exact coordinate_threshold_bound w (swapPairs3 u) 3
    · exact coordinate_threshold_bound w (swapPairs3 u) 0
    · exact coordinate_threshold_bound w (swapPairs3 u) 1

theorem prod_swap_halves {F : Type} [Field F]
    (u : Fin 4 → F) : ∏ i, swapPairs3 u i = u 0 * u 1 * u 2 * u 3 := by
  rw [Fin.prod_univ_four]
  show u 2 * u 3 * u 0 * u 1 = _
  ring

theorem derivation_swap_halves {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) :
    coordinateThreshold u w (logDeriv2 D (u 3 / u 1)) ≤ pairMaxRatio w u * pairValuationSup D w u := by
  have hn := coordinate_threshold_comparison w u hu
  have hp : pp D w u 3 1 ≤ pairValuationSup D w u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (3, 1))
  have key : coordinateThreshold u w (logDeriv2 D (u 3 / u 1)) =
      w (u 0) * w (u 2) / maxCoordValuation w u ^ 2 * pp D w u 3 1 := by
    unfold coordinateThreshold pp
    rw [coordinate_threshold_sup_bound]
    rw [prod_swap_halves]
    simp only [map_mul, map_pow]
    rw [div_mul_div_comm, ← pow_add]
    congr 1
    simp only [mul_comm, mul_left_comm, mul_assoc]
  rw [key]
  refine mul_le_mul' ?_ hp
  unfold pairMaxRatio
  have h1 : w (u 0) * w (u 2) / maxCoordValuation w u ≤ max (w (u 0)) (w (u 1)) := by
    rw [div_le_iff₀ hn]
    exact mul_le_mul' (le_max_left _ _) (coordinate_threshold_bound w u 2)
  have h2 : w (u 0) * w (u 2) / maxCoordValuation w u ≤ max (w (u 2)) (w (u 3)) := by
    rw [div_le_iff₀ hn, mul_comm (w (u 0))]
    exact mul_le_mul' (le_max_left _ _) (coordinate_threshold_bound w u 0)
  calc w (u 0) * w (u 2) / maxCoordValuation w u ^ 2 = w (u 0) * w (u 2) / maxCoordValuation w u / maxCoordValuation w u := by
        rw [pow_two, div_div]
    _ ≤ _ := div_le_div_of_nonneg_right (le_min h1 h2) zero_le

theorem generator_swap_halves {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) :
    coordinateThreshold u w (logDeriv2 D (u 0 / u 1)) ≤ pairValuationMax D w u := by
  have hn := coordinate_threshold_comparison w u hu
  have key : coordinateThreshold u w (logDeriv2 D (u 0 / u 1)) =
      w (u 2) * w (u 3) / maxCoordValuation w u ^ 2 * pp D w u 0 1 := by
    unfold coordinateThreshold pp
    rw [coordinate_threshold_sup_bound]
    rw [prod_swap_halves]
    simp only [map_mul, map_pow]
    rw [div_mul_div_comm, ← pow_add]
    congr 1
    simp only [mul_comm, mul_left_comm, mul_assoc]
  rw [key]
  have h : w (u 2) * w (u 3) / maxCoordValuation w u ^ 2 ≤ 1 := by
    rw [div_le_one₀ (pow_pos hn 2), pow_two]
    exact mul_le_mul' (coordinate_threshold_bound w u 2) (coordinate_threshold_bound w u 3)
  exact (mul_le_of_le_one_left' h).trans (le_max_left _ _)

theorem coordinate_threshold_swap_halves {F : Type} [Field F]
    (u : Fin 4 → F) (w : Valuation F Γ) {m m' : F} (h : w m ≤ w m') :
    coordinateThreshold u w m ≤ coordinateThreshold u w m' := by
  unfold coordinateThreshold
  simp only [map_mul, map_pow]
  exact div_le_div_of_nonneg_right (mul_le_mul_right (pow_le_pow_left' h 7) _) zero_le

theorem derivation_threshold_swap_halves {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u)
    (hb : w (u 1) ≤ w (u 0 + u 1) ∨ w (u 3) ≤ w (u 0 + u 1)) :
    pairMaxRatio w u ≤ w (u 0 + u 1) / maxCoordValuation w u := by
  unfold pairMaxRatio
  apply div_le_div_of_nonneg_right _ zero_le
  rcases hb with h | h
  · apply min_le_of_left_le
    refine max_le ?_ h
    have e : w (u 0) = w ((u 0 + u 1) - u 1) := by congr 1; ring
    rw [e]
    exact Valuation.map_sub_le w le_rfl h
  · apply min_le_of_right_le
    refine max_le ?_ h
    have hs := hu.eq
    simp only [Fin.sum_univ_four] at hs
    have e : w (u 2) = w (-(u 0 + u 1) - u 3) := by congr 1; linear_combination hs
    rw [e]
    exact Valuation.map_sub_le w (by rw [Valuation.map_neg]) h

theorem coordinate_product_bound3 {F : Type} [Field F]
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) : 0 < pairMaxRatio w u := by
  unfold pairMaxRatio
  refine zero_lt_iff.2 (div_ne_zero ?_ (coordinate_threshold_comparison w u hu).ne')
  rcases min_choice (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3))) with e | e <;> rw [e]
  · exact ((Valuation.pos_iff w).2 (hu 0)).trans_le (le_max_left _ _) |>.ne'
  · exact ((Valuation.pos_iff w).2 (hu 2)).trans_le (le_max_left _ _) |>.ne'

theorem coordinate_sup_threshold_estimate {F : Type} [Field F]
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) : pairMaxRatio w u ≤ 1 := by
  unfold pairMaxRatio
  rw [div_le_one₀ (coordinate_threshold_comparison w u hu)]
  exact min_le_of_left_le (max_le (coordinate_threshold_bound w u 0) (coordinate_threshold_bound w u 1))

theorem derivation_product_threshold_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u)
    (hz : pairValuationMax D w u < pairValuationSup D w u) (hb : w (u 1) ≤ w (u 0 + u 1) ∨ w (u 3) ≤ w (u 0 + u 1)) (m : F)
    (hm : coordinateThreshold u w m ≤ pairMaxRatio w u * pairValuationSup D w u ∨ coordinateThreshold u w m ≤ pairValuationMax D w u) :
    derivationThreshold D u w m = max ((pairValuationSup D w u * pairValuationMax D w u) ^ 7)
      (((w (u 0 + u 1) / maxCoordValuation w u) ^ 7 * pairValuationSup D w u ^ 2 / pairMaxRatio w u ^ 5) ^ 7) := by
  unfold derivationThreshold
  apply max_eq_left
  have hs1 := coordinate_sup_threshold_estimate w u hu.ne
  have hs0 := coordinate_product_bound3 w u hu.ne
  have hst := derivation_threshold_swap_halves D w u hu hb
  have hNe := hz.le
  generalize coordinateThreshold u w m = j at hm ⊢
  generalize pairMaxRatio w u = s at *
  generalize pairValuationSup D w u = e at *
  generalize pairValuationMax D w u = N at *
  generalize w (u 0 + u 1) / maxCoordValuation w u = t at *
  rcases hm with h | h
  · have key : (s * e) ^ 14 ≤ (t ^ 7 * e ^ 2 / s ^ 5) ^ 7 := by
      rw [show (s * e) ^ 14 = ((s * e) ^ 2) ^ 7 by rw [← pow_mul]]
      apply pow_le_pow_left'
      rw [le_div_iff₀ (pow_pos hs0 5), mul_pow, mul_right_comm, ← pow_add]
      exact mul_le_mul' (pow_le_pow_left' hst 7) le_rfl
    apply max_le
    · calc (s * e) ^ 6 * j ^ 8 ≤ (s * e) ^ 6 * (s * e) ^ 8 :=
          mul_le_mul_right (pow_le_pow_left' h 8) _
        _ = (s * e) ^ 14 := by rw [← pow_add]
        _ ≤ _ := key.trans (le_max_right _ _)
    · exact (pow_le_pow_left' h 14).trans (key.trans (le_max_right _ _))
  · have hPowBound49 : e ^ 6 * N ^ 8 ≤ (e * N) ^ 7 :=
      calc e ^ 6 * N ^ 8 = e ^ 6 * N ^ 7 * N := by rw [pow_succ N 7, mul_assoc]
        _ ≤ e ^ 6 * N ^ 7 * e := mul_le_mul_right hNe _
        _ = (e * N) ^ 7 := by rw [mul_pow, pow_succ e 6]; simp only [mul_comm, mul_assoc]
    apply max_le
    · calc (s * e) ^ 6 * j ^ 8 ≤ e ^ 6 * N ^ 8 :=
          mul_le_mul' (pow_le_pow_left' (mul_le_of_le_one_left' hs1) 6) (pow_le_pow_left' h 8)
        _ ≤ _ := hPowBound49.trans (le_max_left _ _)
    · calc j ^ 14 ≤ N ^ 14 := pow_le_pow_left' h 14
        _ = N ^ 6 * N ^ 8 := by rw [← pow_add]
        _ ≤ e ^ 6 * N ^ 8 := mul_le_mul_left (pow_le_pow_left' hNe 6) _
        _ ≤ _ := hPowBound49.trans (le_max_left _ _)


theorem valuation_threshold_case_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) {a b : F} (h : S.projectedUnitValuation a < S.projectedUnitValuation b) : S.w d a < S.w d b := by
  have hb : b ≠ 0 := by
    rintro rfl
    simp at h
  by_cases ha : a = 0
  · subst ha
    simpa using (Valuation.pos_iff (S.w d)).2 hb
  have ha0 : S.projectedUnitValuation a ≠ 0 := (Valuation.ne_zero_iff _).2 ha
  have hBotZero : S.projectedUnitValuation b ≠ 0 := (Valuation.ne_zero_iff _).2 hb
  apply lt_of_dim_lt12 ((Valuation.ne_zero_iff _).2 hb)
  rw [S.size, S.size]
  refine lt_of_le_of_ne (dim_le_of_le7 ha0 h.le) fun e => h.ne ?_
  exact compare_of_valuation_order_eq ha0 hBotZero (by rw [S.real2, S.real2]) e

theorem dim_eq_of_uncontrolled_base_nonmax (hA : LocalSymbolBounds) (hS : RadiusProperties) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (S : DirectionalValuationSystem 2 K F D)
    (q0 : F → F) (q : S.Dir → F → F) (hB : ∃ t, IsDerivativeControlParameter2 S t) (hLevel34 : QuadraticCorrectionBounds S.projectedUnitValuation S.δ0 q0)
    (hq : ∀ d, QuadraticCorrectionBounds (S.w d) (S.δ d) (q d)) (d : S.Dir)
    (hNotLt17 : pairValuationMax D S.projectedUnitValuation u < pairValuationSup D S.projectedUnitValuation u) (hLt38 : pairValuationMax D (S.w d) u < pairValuationSup D (S.w d) u) (hApprox75 : ¬ LocalConfiguration D (S.w d) u) (h0 : S.projectedUnitValuation (u 0) ≠ maxCoordValuation S.projectedUnitValuation u) :
    size2 (localValuationBound D (S.w d) (S.δ d) u) = size2 (localValuationBound D S.projectedUnitValuation S.δ0 u) := by
  have hNonzero := hu.ne
  have hl : ∀ g, size2 (S.w d g) = size2 (S.projectedUnitValuation g) := S.size d
  have hMaxNe15 : ¬ LocalConfiguration D S.projectedUnitValuation u := by
    rintro ⟨_, h1, h3⟩
    exact hApprox75 ⟨hLt38, valuation_threshold_case_estimate D S d h1, valuation_threshold_case_estimate D S d h3⟩
  have hFirstMax7 : S.w d (u 0) ≠ maxCoordValuation (S.w d) u := by
    intro e
    apply h0
    obtain ⟨k, -, hk⟩ :=
      Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => S.projectedUnitValuation (u i))
    have hk' : maxCoordValuation S.projectedUnitValuation u = S.projectedUnitValuation (u k) := hk
    have hlg : size2 (S.projectedUnitValuation (u 0)) = size2 (maxCoordValuation S.projectedUnitValuation u) := by
      rw [← hl, e]
      exact (coordinate_sup_same_dim_and_zero hl u).2
    refine compare_of_valuation_order_eq ((Valuation.ne_zero_iff _).2 (hNonzero 0)) ?_ ?_ hlg
    · rw [hk']
      exact (Valuation.ne_zero_iff _).2 (hNonzero k)
    · rw [hk', S.real2, S.real2]
  rw [derivation_threshold_bound D u (S.w d) (S.δ d) hApprox75 hFirstMax7, derivation_threshold_bound D u S.projectedUnitValuation S.δ0 hMaxNe15 h0]
  have hJetSwapEq := rank_index_sub_le_max_block_vector K F D S d (u 3 / u 1) (u 0 / u 1)
  generalize halfSymbol D (S.δ d) (u 3 / u 1) (u 0 / u 1) = M' at hJetSwapEq ⊢
  generalize halfSymbol D S.δ0 (u 3 / u 1) (u 0 / u 1) = M at hJetSwapEq ⊢
  have hDataZ : derivationThreshold D u S.projectedUnitValuation M' = derivationThreshold D u S.projectedUnitValuation M := by
    by_cases hValEq81 : S.projectedUnitValuation M' = S.projectedUnitValuation M
    · exact derivation_threshold_estimate D u S.projectedUnitValuation hValEq81
    have hmax : S.projectedUnitValuation M' ≤ max (S.projectedUnitValuation (logDeriv2 D (u 3 / u 1))) (S.projectedUnitValuation (logDeriv2 D (u 0 / u 1))) ∧
        S.projectedUnitValuation M ≤ max (S.projectedUnitValuation (logDeriv2 D (u 3 / u 1))) (S.projectedUnitValuation (logDeriv2 D (u 0 / u 1))) := by
      rcases lt_or_gt_of_ne hValEq81 with h | h
      · have e : S.projectedUnitValuation (M' - M) = S.projectedUnitValuation M := Valuation.map_sub_eq_of_lt_right S.projectedUnitValuation h
        rw [e] at hJetSwapEq
        exact ⟨h.le.trans hJetSwapEq, hJetSwapEq⟩
      · have e : S.projectedUnitValuation (M' - M) = S.projectedUnitValuation M' := Valuation.map_sub_eq_of_lt_left S.projectedUnitValuation h
        rw [e] at hJetSwapEq
        exact ⟨hJetSwapEq, h.le.trans hJetSwapEq⟩
    have hb : S.projectedUnitValuation (u 1) ≤ S.projectedUnitValuation (u 0 + u 1) ∨ S.projectedUnitValuation (u 3) ≤ S.projectedUnitValuation (u 0 + u 1) := by
      by_contra hc
      rw [not_or, not_le, not_le] at hc
      exact hMaxNe15 ⟨hNotLt17, hc.1, hc.2⟩
    have hm : ∀ m, S.projectedUnitValuation m ≤ max (S.projectedUnitValuation (logDeriv2 D (u 3 / u 1))) (S.projectedUnitValuation (logDeriv2 D (u 0 / u 1))) →
        coordinateThreshold u S.projectedUnitValuation m ≤ pairMaxRatio S.projectedUnitValuation u * pairValuationSup D S.projectedUnitValuation u ∨ coordinateThreshold u S.projectedUnitValuation m ≤ pairValuationMax D S.projectedUnitValuation u := by
      intro m hm
      rcases le_max_iff.1 hm with h | h
      · exact Or.inl ((coordinate_threshold_swap_halves u S.projectedUnitValuation h).trans (derivation_swap_halves D S.projectedUnitValuation u hNonzero))
      · exact Or.inr ((coordinate_threshold_swap_halves u S.projectedUnitValuation h).trans (generator_swap_halves D S.projectedUnitValuation u hNonzero))
    rw [derivation_product_threshold_bound D S.projectedUnitValuation u hu hNotLt17 hb M' (hm _ hmax.1),
      derivation_product_threshold_bound D S.projectedUnitValuation u hu hNotLt17 hb M (hm _ hmax.2)]
  rw [← hDataZ]
  exact (derivation_threshold_comparison D hl u M').2

theorem final_derivation_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : logDeriv2 D (a / b) = D a / a - D b / b := by
  unfold logDeriv2
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem valuation_bilinear_bound {F : Type} [Field F] (w : Valuation F Γ) (a b x y : F) :
    w (a * b * (x - y) ^ 7) = w (b * a * (y - x) ^ 7) := by
  rw [show b * a * (y - x) ^ 7 = -(a * b * (x - y) ^ 7) by ring, Valuation.map_neg]

theorem max_product_comparison (m a b c x A : Γ) (hm : m ≠ 0) (hb : b ≤ m) (hc : c ≤ m)
    (h : m * x ≤ c * A) : a * b * x ^ 7 ≤ a * c * A ^ 7 := by
  have h7 : (m * x) ^ 7 ≤ (c * A) ^ 7 := pow_le_pow_left' h 7
  have hk : b * c ^ 6 ≤ m ^ 7 := by
    calc b * c ^ 6 ≤ m * m ^ 6 := mul_le_mul' hb (pow_le_pow_left' hc 6)
      _ = m ^ 7 := by rw [pow_succ' m 6]
  have hMulPowLe : m ^ 7 * (a * b * x ^ 7) ≤ m ^ 7 * (a * c * A ^ 7) := by
    calc m ^ 7 * (a * b * x ^ 7) = a * b * (m * x) ^ 7 := by rw [mul_pow]; ac_rfl
      _ ≤ a * b * (c * A) ^ 7 := mul_le_mul' le_rfl h7
      _ = (b * c ^ 6) * (a * c * A ^ 7) := by
        rw [mul_pow, pow_succ c 6]; simp only [mul_comm, mul_left_comm, mul_assoc]
      _ ≤ m ^ 7 * (a * c * A ^ 7) := mul_le_mul' hk le_rfl
  have hMPowNe : m ^ 7 ≠ 0 := pow_ne_zero _ hm
  calc a * b * x ^ 7 = (m ^ 7)⁻¹ * (m ^ 7 * (a * b * x ^ 7)) := (inv_mul_cancel_left₀ hMPowNe _).symm
    _ ≤ (m ^ 7)⁻¹ * (m ^ 7 * (a * c * A ^ 7)) := mul_le_mul' le_rfl hMulPowLe
    _ = a * c * A ^ 7 := inv_mul_cancel_left₀ hMPowNe _

theorem valuation_weighted_product_bound {F : Type} [Field F] (w : Valuation F Γ) (m P Q : Γ)
    (a b c e la lb lc le : F) (hm : w (a + b) = m) (hm0 : m ≠ 0) (ha : w a ≤ m) (hb : w b ≤ m)
    (hc : w c ≤ m) (he : w e ≤ m) (hs : c + e = -(a + b))
    (hl : a * la + b * lb + c * lc + e * le = 0)
    (hP : w (a * b * (la - lb) ^ 7) = P) (hQ : w (c * e * (lc - le) ^ 7) = Q) :
    w (a * c * (la - lc) ^ 7) ≤ max P Q := by
  have hLinComb3 : (a + b) * (la - lc) = -(b * (lb - la) + e * (le - lc)) := by
    linear_combination hl - lc * hs
  have hx : m * w (la - lc) ≤ max (w b * w (la - lb)) (w e * w (lc - le)) := by
    rw [← hm, ← Valuation.map_mul, hLinComb3, Valuation.map_neg]
    refine (Valuation.map_add _ _ _).trans ?_
    rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_sub_swap w lb la,
      Valuation.map_sub_swap w le lc]
  rw [← hP, ← hQ]
  simp only [Valuation.map_mul, Valuation.map_pow]
  rcases le_max_iff.mp hx with h | h
  · exact le_max_of_le_left (max_product_comparison m (w a) (w c) (w b) _ _ hm0 hc hb h)
  · refine le_max_of_le_right ?_
    calc w a * w c * w (la - lc) ^ 7 = w c * w a * w (la - lc) ^ 7 := by ac_rfl
      _ ≤ _ := max_product_comparison m (w c) (w a) (w e) _ _ hm0 ha he h

theorem coordinate_weighted_product_bound {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (i : Fin 4) :
    w (u i) ≤ maxCoordValuation w u :=
  Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)

theorem derivation_weighted_product_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u)
    (hz : ArithmeticCore.DiophantineExamples.pairValuationMax D w u < ArithmeticCore.DiophantineExamples.pairValuationSup D w u) : w (u 0 + u 1) < maxCoordValuation w u := by
  have hle : w (u 0 + u 1) ≤ maxCoordValuation w u :=
    (Valuation.map_add _ _ _).trans (max_le (coordinate_weighted_product_bound w u 0) (coordinate_weighted_product_bound w u 1))
  rcases lt_or_eq_of_le hle with h | hm
  · exact h
  exfalso
  refine (not_le.mpr hz) ?_
  have hm0 : maxCoordValuation w u ≠ 0 := by
    rw [← hm]; exact (Valuation.ne_zero_iff w).mpr (hu.off 0 1 (by decide))
  have h4 : u 0 + u 1 + u 2 + u 3 = 0 := by rw [← Fin.sum_univ_four]; exact hu.eq
  have hD : D (u 0) + D (u 1) + D (u 2) + D (u 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, h4, map_zero]
  have hul : ∀ i, u i * (D (u i) / u i) = D (u i) := fun i => mul_div_cancel₀ _ (hu.ne i)
  have hl : u 0 * (D (u 0) / u 0) + u 1 * (D (u 1) / u 1) + u 2 * (D (u 2) / u 2) +
      u 3 * (D (u 3) / u 3) = 0 := by rw [hul, hul, hul, hul]; exact hD
  have hSum23 : u 2 + u 3 = -(u 0 + u 1) := by linear_combination h4
  have hSumPairNeg : u 3 + u 2 = -(u 0 + u 1) := by linear_combination h4
  have hValSumEq : w (u 1 + u 0) = maxCoordValuation w u := by rw [add_comm]; exact hm
  have hb := coordinate_weighted_product_bound w u
  have hpp : ∀ i j, ArithmeticCore.DiophantineExamples.pp D w u i j =
      w (u i * u j * (D (u i) / u i - D (u j) / u j) ^ 7) / maxCoordValuation w u ^ 2 := by
    intro i j
    unfold ArithmeticCore.DiophantineExamples.pp
    rw [final_derivation_estimate D (hu.ne i) (hu.ne j)]
  have key : ∀ i j, w (u i * u j * (D (u i) / u i - D (u j) / u j) ^ 7) ≤
      max (w (u 0 * u 1 * (D (u 0) / u 0 - D (u 1) / u 1) ^ 7))
        (w (u 2 * u 3 * (D (u 2) / u 2 - D (u 3) / u 3) ^ 7)) := by
    have hPair0123 := valuation_weighted_product_bound w _ _ _ (u 0) (u 1) (u 2) (u 3)
      (D (u 0) / u 0) (D (u 1) / u 1) (D (u 2) / u 2) (D (u 3) / u 3) hm hm0 (hb 0) (hb 1)
      (hb 2) (hb 3) hSum23 hl rfl rfl
    have hPair0132 := valuation_weighted_product_bound w _ _ _ (u 0) (u 1) (u 3) (u 2)
      (D (u 0) / u 0) (D (u 1) / u 1) (D (u 3) / u 3) (D (u 2) / u 2) hm hm0 (hb 0) (hb 1)
      (hb 3) (hb 2) hSumPairNeg (by linear_combination hl) rfl (valuation_bilinear_bound w _ _ _ _)
    have hMixed1023 := valuation_weighted_product_bound w _ _ _ (u 1) (u 0) (u 2) (u 3)
      (D (u 1) / u 1) (D (u 0) / u 0) (D (u 2) / u 2) (D (u 3) / u 3) hValSumEq hm0 (hb 1) (hb 0)
      (hb 2) (hb 3) (by linear_combination h4) (by linear_combination hl)
      (valuation_bilinear_bound w _ _ _ _) rfl
    have hMixed1032 := valuation_weighted_product_bound w _ _ _ (u 1) (u 0) (u 3) (u 2)
      (D (u 1) / u 1) (D (u 0) / u 0) (D (u 3) / u 3) (D (u 2) / u 2) hValSumEq hm0 (hb 1) (hb 0)
      (hb 3) (hb 2) (by linear_combination h4) (by linear_combination hl)
      (valuation_bilinear_bound w _ _ _ _) (valuation_bilinear_bound w _ _ _ _)
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
    all_goals first
      | (simp only [sub_self]; simp)
      | exact le_max_left _ _
      | exact le_max_right _ _
      | exact (valuation_bilinear_bound w _ _ _ _).le.trans (le_max_left _ _)
      | exact (valuation_bilinear_bound w _ _ _ _).le.trans (le_max_right _ _)
      | exact hPair0123 | exact hPair0132 | exact hMixed1023 | exact hMixed1032
      | exact (valuation_bilinear_bound w _ _ _ _).le.trans hPair0123
      | exact (valuation_bilinear_bound w _ _ _ _).le.trans hPair0132
      | exact (valuation_bilinear_bound w _ _ _ _).le.trans hMixed1023
      | exact (valuation_bilinear_bound w _ _ _ _).le.trans hMixed1032
  unfold ArithmeticCore.DiophantineExamples.pairValuationSup ArithmeticCore.DiophantineExamples.pairValuationMax
  refine Finset.sup_le fun c _ => ?_
  have hDivMono : ∀ x y : Γ, x ≤ y → x / maxCoordValuation w u ^ 2 ≤ y / maxCoordValuation w u ^ 2 := fun x y h => by
    rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul' h le_rfl
  rw [hpp, hpp, hpp]
  rcases le_max_iff.mp (key c.1 c.2) with h | h
  · exact le_max_of_le_left (hDivMono _ _ h)
  · exact le_max_of_le_right (hDivMono _ _ h)

theorem lt_of_dim_lt_of_ne_zero4 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : size2 x < size2 y) : x < y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [size2, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, Prod.Lex.lt_iff]
  exact Or.inl h

theorem compare_of_valuation_order_zero {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hx0 : secondaryOrder x = 0) (hy0 : secondaryOrder y = 0)
    (h : x < y) : size2 x < size2 y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [secondaryOrder, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero] at hx0 hy0
  simp only [size2, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, Prod.Lex.lt_iff] at h
  rcases h with h | ⟨-, h⟩
  · exact h
  · rw [hx0, hy0] at h; exact absurd h (lt_irrefl _)

theorem dim_eq_of_base_max_direction_nonmax (hA : LocalSymbolBounds) (hS : RadiusProperties) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (S : DirectionalValuationSystem 2 K F D)
    (q0 : F → F) (q : S.Dir → F → F) (hB : ∃ t, IsDerivativeControlParameter2 S t) (hLevel34 : QuadraticCorrectionBounds S.projectedUnitValuation S.δ0 q0)
    (hq : ∀ d, QuadraticCorrectionBounds (S.w d) (S.δ d) (q d)) (d : S.Dir)
    (hNotLt17 : pairValuationMax D S.projectedUnitValuation u < pairValuationSup D S.projectedUnitValuation u) (hLt38 : pairValuationMax D (S.w d) u < pairValuationSup D (S.w d) u) (hApprox75 : ¬ LocalConfiguration D (S.w d) u) (h0 : S.projectedUnitValuation (u 0) = maxCoordValuation S.projectedUnitValuation u) (hd : S.w d (u 0) ≠ maxCoordValuation (S.w d) u) :
    size2 (localValuationBound D (S.w d) (S.δ d) u) = size2 (localValuationBound D S.projectedUnitValuation S.δ0 u) := by
  exfalso
  apply hApprox75
  have hNonzero : ∀ (v : Valuation F Γ) {g : F}, g ≠ 0 → v g ≠ 0 :=
    fun v g hg => (Valuation.ne_zero_iff v).mpr hg
  have hBotZero := derivation_weighted_product_bound D S.projectedUnitValuation u hu hNotLt17
  have hCase25 := derivation_weighted_product_bound D (S.w d) u hu hLt38
  have h4 : u 0 + u 1 + u 2 + u 3 = 0 := by rw [← Fin.sum_univ_four]; exact hu.eq
  have h1 : S.projectedUnitValuation (u 1) = maxCoordValuation S.projectedUnitValuation u := by
    have hlt : S.projectedUnitValuation (u 0 + u 1) < S.projectedUnitValuation (-u 0) := by rw [Valuation.map_neg, h0]; exact hBotZero
    have := Valuation.map_add_eq_of_lt_right S.projectedUnitValuation hlt
    rw [show u 0 + u 1 + -u 0 = u 1 by ring, Valuation.map_neg] at this
    rw [this, h0]
  have hFirstMax7 : S.w d (u 0) < maxCoordValuation (S.w d) u := lt_of_le_of_ne (coordinate_weighted_product_bound _ u 0) hd
  have hSecondLt2 : S.w d (u 1) < maxCoordValuation (S.w d) u := by
    refine lt_of_le_of_ne (coordinate_weighted_product_bound _ u 1) fun hValEq => ?_
    have := Valuation.map_add_eq_of_lt_right (S.w d) (hFirstMax7.trans_eq hValEq.symm)
    exact absurd (this.trans hValEq) (ne_of_lt hCase25)
  have h23 : S.w d (u 2 + u 3) < maxCoordValuation (S.w d) u := by
    rw [show u 2 + u 3 = -(u 0 + u 1) by linear_combination h4, Valuation.map_neg]; exact hCase25
  have h3 : S.w d (u 3) = maxCoordValuation (S.w d) u := by
    by_contra h3
    have hLtMax2 : S.w d (u 3) < maxCoordValuation (S.w d) u := lt_of_le_of_ne (coordinate_weighted_product_bound _ u 3) h3
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.w d (u i))
    change maxCoordValuation (S.w d) u = S.w d (u k) at hk
    fin_cases k
    · exact absurd hk (ne_of_gt hFirstMax7)
    · exact absurd hk (ne_of_gt hSecondLt2)
    · have := Valuation.map_add_eq_of_lt_left (S.w d) (hLtMax2.trans_eq hk)
      exact absurd (this.trans hk.symm) (ne_of_lt h23)
    · exact absurd hk (ne_of_gt hLtMax2)
  refine ⟨hLt38, ?_, h3 ▸ hCase25⟩
  apply lt_of_dim_lt_of_ne_zero4 (hNonzero _ (hu.off 0 1 (by decide))) (hNonzero _ (hu.ne 1))
  rw [S.size, S.size]
  apply compare_of_valuation_order_zero (hNonzero _ (hu.off 0 1 (by decide))) (hNonzero _ (hu.ne 1)) (S.real2 _) (S.real2 _)
  rw [h1]
  exact hBotZero

theorem dim_coe_multiplicative (x : Multiplicative (ℝ ×ₗ ℤ)) :
    size2 (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by
  simp [size2]

theorem valuation_order_coe_multiplicative (x : Multiplicative (ℝ ×ₗ ℤ)) :
    secondaryOrder (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by
  simp [secondaryOrder]

def realMagnitudeHom : Γ →*₀ ℝ where
  toFun γ := if γ = 0 then 0 else Real.exp (size2 γ)
  map_zero' := by simp
  map_one' := by
    have h1 : (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
    simp only [one_ne_zero, ↓reduceIte, h1, dim_coe_multiplicative]
    simp
  map_mul' a b := by
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    rcases eq_or_ne b 0 with rfl | hb
    · simp
    obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
    obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
    rw [← WithZero.coe_mul]
    simp only [WithZero.coe_ne_zero, ↓reduceIte, dim_coe_multiplicative, toAdd_mul, ofLex_add,
      Prod.fst_add, Real.exp_add]

theorem real_magnitude_hom_of_ne_zero {a : Γ} (ha : a ≠ 0) : realMagnitudeHom a = Real.exp (size2 a) := by
  simp [realMagnitudeHom, ha]

theorem real_magnitude_hom_eq_zero_iff {a : Γ} : realMagnitudeHom a = 0 ↔ a = 0 := by
  constructor
  · intro h
    by_contra ha
    rw [real_magnitude_hom_of_ne_zero ha] at h
    exact (Real.exp_pos _).ne' h
  · rintro rfl
    simp

theorem real_magnitude_hom_nonneg (a : Γ) : 0 ≤ realMagnitudeHom a := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · rw [real_magnitude_hom_of_ne_zero ha]
    exact (Real.exp_pos _).le

theorem real_magnitude_hom_monotone : Monotone realMagnitudeHom := by
  intro a b hab
  rcases eq_or_ne a 0 with rfl | ha
  · simpa using real_magnitude_hom_nonneg b
  have hb : b ≠ 0 := by
    rintro rfl
    exact ha (le_antisymm hab zero_le)
  rw [real_magnitude_hom_of_ne_zero ha, real_magnitude_hom_of_ne_zero hb]
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [dim_coe_multiplicative, dim_coe_multiplicative]
  apply Real.exp_le_exp.mpr
  have h2 : Multiplicative.toAdd x ≤ Multiplicative.toAdd y :=
    Multiplicative.toAdd_le.mpr (WithZero.coe_le_coe.mp hab)
  exact (Prod.Lex.le_iff'.mp h2).1

theorem real_magnitude_hom_eq_of_dim_eq {a b : Γ} (h : size2 a = size2 b) (hz : a = 0 ↔ b = 0) :
    realMagnitudeHom a = realMagnitudeHom b := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [hz.mp rfl]
  · rw [real_magnitude_hom_of_ne_zero ha, real_magnitude_hom_of_ne_zero (fun hb => ha (hz.mpr hb)), h]

theorem dim_eq_of_real_magnitude_hom_eq {a b : Γ} (h : realMagnitudeHom a = realMagnitudeHom b) : size2 a = size2 b := by
  rcases eq_or_ne a 0 with rfl | ha
  · have hb : b = 0 := real_magnitude_hom_eq_zero_iff.mp (by rw [← h]; simp)
    rw [hb]
  have hb : b ≠ 0 := fun hb => ha (real_magnitude_hom_eq_zero_iff.mp (by rw [h, hb]; simp))
  rw [real_magnitude_hom_of_ne_zero ha, real_magnitude_hom_of_ne_zero hb] at h
  exact Real.exp_injective h

theorem order_zero_magnitude_comparison {a b : Γ} (ha : secondaryOrder a = 0) (hb : secondaryOrder b = 0)
    (h : realMagnitudeHom a = realMagnitudeHom b) : a = b := by
  rcases eq_or_ne a 0 with rfl | ha0
  · exact (real_magnitude_hom_eq_zero_iff.mp (by rw [← h]; simp)).symm
  have hBotZero : b ≠ 0 := fun hb => ha0 (real_magnitude_hom_eq_zero_iff.mp (by rw [h, hb]; simp))
  have hl := dim_eq_of_real_magnitude_hom_eq h
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha0
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hBotZero
  rw [dim_coe_multiplicative, dim_coe_multiplicative] at hl
  rw [valuation_order_coe_multiplicative] at ha hb
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext hl (by omega)

theorem real_magnitude_hom_max (a b : Γ) :
    realMagnitudeHom (max a b) = max (realMagnitudeHom a) (realMagnitudeHom b) :=
  real_magnitude_hom_monotone.map_max

theorem real_magnitude_hom_min (a b : Γ) :
    realMagnitudeHom (min a b) = min (realMagnitudeHom a) (realMagnitudeHom b) :=
  real_magnitude_hom_monotone.map_min

theorem sup_fin_four_eq_max4 (f : Fin 4 → Γ) :
    Finset.univ.sup f = max (max (max (f 0) (f 1)) (f 2)) (f 3) := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i <;> simp
  · simp only [max_le_iff]
    exact ⟨⟨⟨Finset.le_sup (f := f) (Finset.mem_univ 0),
      Finset.le_sup (f := f) (Finset.mem_univ 1)⟩,
      Finset.le_sup (f := f) (Finset.mem_univ 2)⟩, Finset.le_sup (f := f) (Finset.mem_univ 3)⟩

def realValuation {F : Type} [Field F] (w : Valuation F Γ) (x : F) : ℝ := realMagnitudeHom (w x)

theorem real_valuation_mul {F : Type} [Field F] (w : Valuation F Γ) (x y : F) :
    realValuation w (x * y) = realValuation w x * realValuation w y := by
  simp [realValuation]

theorem real_valuation_div {F : Type} [Field F] (w : Valuation F Γ) (x y : F) :
    realValuation w (x / y) = realValuation w x / realValuation w y := by
  simp [realValuation, map_div₀]

theorem real_valuation_inv {F : Type} [Field F] (w : Valuation F Γ) (x : F) :
    realValuation w x⁻¹ = (realValuation w x)⁻¹ := by
  simp [realValuation, map_inv₀]

theorem real_valuation_pow {F : Type} [Field F] (w : Valuation F Γ) (x : F) (n : ℕ) :
    realValuation w (x ^ n) = realValuation w x ^ n := by
  simp [realValuation]

theorem real_valuation_neg {F : Type} [Field F] (w : Valuation F Γ) (x : F) :
    realValuation w (-x) = realValuation w x := by
  simp [realValuation]

theorem real_valuation_one {F : Type} [Field F] (w : Valuation F Γ) : realValuation w 1 = 1 := by
  simp [realValuation]

theorem real_valuation_nonneg {F : Type} [Field F] (w : Valuation F Γ) (x : F) :
    0 ≤ realValuation w x := real_magnitude_hom_nonneg _

theorem real_valuation_pos {F : Type} [Field F] (w : Valuation F Γ) {x : F} (hx : x ≠ 0) :
    0 < realValuation w x := by
  refine lt_of_le_of_ne (real_valuation_nonneg w x) (fun h => hx ?_)
  exact (Valuation.zero_iff w).mp (real_magnitude_hom_eq_zero_iff.mp h.symm)

theorem real_valuation_le_of_valuation_le {F : Type} [Field F] (w : Valuation F Γ) {x : F} {c : Γ} (h : w x ≤ c) :
    realValuation w x ≤ realMagnitudeHom c := real_magnitude_hom_monotone h

theorem real_valuation_add_le_max {F : Type} [Field F] (w : Valuation F Γ) (x y : F) :
    realValuation w (x + y) ≤ max (realValuation w x) (realValuation w y) := by
  unfold realValuation
  rw [← real_magnitude_hom_max]
  exact real_magnitude_hom_monotone (w.map_add x y)

theorem real_valuation_sub_le_max {F : Type} [Field F] (w : Valuation F Γ) (x y : F) :
    realValuation w (x - y) ≤ max (realValuation w x) (realValuation w y) := by
  rw [sub_eq_add_neg, ← real_valuation_neg w y]
  exact real_valuation_add_le_max w x (-y)

theorem real_valuation_add_comparison {F : Type} [Field F] (w : Valuation F Γ) (x y : F) :
    realValuation w x ≤ max (realValuation w (x - y)) (realValuation w y) := by
  have := real_valuation_add_le_max w (x - y) y
  rwa [sub_add_cancel] at this

theorem real_derivative_bound {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hδ : IsApproximateDerivation2 2 w δ) (g h : F) :
    realValuation w (δ (g + h) - δ g - δ h) ≤
      realValuation w 2 * max (realValuation w g) (realValuation w h) := by
  have := real_magnitude_hom_monotone (hδ.add g h)
  simpa [realValuation, real_magnitude_hom_max] using this

theorem real_log_derivative_bound {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hδ : IsApproximateDerivation2 2 w δ) (g h : F) :
    realValuation w (δ (g * h) - g * δ h - h * δ g) ≤
      realValuation w 2 * (realValuation w g * realValuation w h) := by
  have := real_magnitude_hom_monotone (hδ.mul g h)
  simpa [realValuation] using this

theorem real_derivative_product_bound {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hδ : IsApproximateDerivation2 2 w δ) : δ 0 = 0 := by
  have := hδ.mul 0 0
  simp only [mul_zero, zero_mul, sub_zero, map_zero] at this
  exact (Valuation.zero_iff w).mp (le_antisymm this zero_le)

theorem real_derivative_quotient_bound {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hδ : IsApproximateDerivation2 2 w δ) : realValuation w (δ 1) ≤ realValuation w 2 := by
  have := real_log_derivative_bound hδ 1 1
  simp only [real_valuation_one, one_mul, mul_one] at this
  rwa [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, real_valuation_neg] at this

theorem real_derivative_difference_bound {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hδ : IsApproximateDerivation2 2 w δ) : realValuation w (δ (-1)) ≤ realValuation w 2 := by
  have h1 := real_derivative_bound hδ 1 (-1)
  rw [add_neg_cancel, real_derivative_product_bound hδ, real_valuation_neg, real_valuation_one, max_self, mul_one] at h1
  have h2 := real_valuation_add_comparison w (δ (-1)) (-(0 - δ 1 - δ (-1)))
  rw [show δ (-1) - -(0 - δ 1 - δ (-1)) = -δ 1 by ring, real_valuation_neg, real_valuation_neg] at h2
  exact h2.trans (max_le (real_derivative_quotient_bound hδ) h1)

theorem real_valuation_two_bound {F : Type} [Field F] (w : Valuation F Γ) (h2 : (2 : F) ≠ 0) {x : F} {c : ℝ}
    (h : realValuation w x ≤ realValuation w 2 * c) : realValuation w (x / 2) ≤ c := by
  rw [real_valuation_div, div_le_iff₀ (real_valuation_pos w h2)]
  linarith

theorem derivation_real_valuation_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : IsApproximateDerivation2 2 w δ) (h2 : (2 : F) ≠ 0) {g h h' : F}
    (hg : g ≠ 0) (hh : h ≠ 0) (hh' : h' ≠ 0) :
    realValuation w (halfSymbol D δ g (h * h') - halfSymbol D δ g h - halfSymbol D δ g h') ≤ realValuation w (logDeriv2 D g) := by
  have e : halfSymbol D δ g (h * h') - halfSymbol D δ g h - halfSymbol D δ g h' =
      (-(δ (h * h') - h * δ h' - h' * δ h) * (D g / g) / (h * h')) / 2 := by
    unfold halfSymbol symbol
    rw [D.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  rw [e]
  apply real_valuation_two_bound w h2
  rw [real_valuation_div, real_valuation_mul, real_valuation_neg, real_valuation_mul,
    div_le_iff₀ (mul_pos (real_valuation_pos w hh) (real_valuation_pos w hh'))]
  have := real_log_derivative_bound hδ h h'
  have hn := real_valuation_nonneg w (logDeriv2 D g)
  unfold logDeriv2 at hn ⊢
  nlinarith [real_valuation_nonneg w (D g / g)]

theorem generator_real_valuation_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : IsApproximateDerivation2 2 w δ) (h2 : (2 : F) ≠ 0) {g : F} (hg : g ≠ 0) :
    realValuation w (halfSymbol D δ g (-1)) ≤ realValuation w (logDeriv2 D g) := by
  have e : halfSymbol D δ g (-1) = δ (-1) * (D g / g) / 2 := by
    unfold halfSymbol symbol
    rw [map_neg, D.map_one_eq_zero]
    field_simp
    ring
  rw [e]
  apply real_valuation_two_bound w h2
  rw [real_valuation_mul]
  unfold logDeriv2
  exact mul_le_mul_of_nonneg_right (real_derivative_difference_bound hδ) (real_valuation_nonneg _ _)

theorem derivation_real_product_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : IsApproximateDerivation2 2 w δ) (h2 : (2 : F) ≠ 0) {g h : F}
    (hg : g ≠ 0) (hh : h ≠ 0) :
    realValuation w (halfSymbol D δ g (-h) - halfSymbol D δ g h) ≤ realValuation w (logDeriv2 D g) := by
  have h1 := derivation_real_valuation_bound D hδ h2 hg (neg_ne_zero.mpr one_ne_zero) hh
  rw [neg_one_mul] at h1
  have h3 := real_valuation_add_le_max w (halfSymbol D δ g (-h) - halfSymbol D δ g (-1) - halfSymbol D δ g h) (halfSymbol D δ g (-1))
  rw [show halfSymbol D δ g (-h) - halfSymbol D δ g (-1) - halfSymbol D δ g h + halfSymbol D δ g (-1) =
    halfSymbol D δ g (-h) - halfSymbol D δ g h by ring] at h3
  exact h3.trans (max_le h1 (generator_real_valuation_bound D hδ h2 hg))

theorem derivation_real_ratio_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g : F) : halfSymbol D δ g g = 0 := by
  unfold halfSymbol symbol
  simp

theorem derivation_real_difference_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : IsApproximateDerivation2 2 w δ) (h2 : (2 : F) ≠ 0) {g h : F}
    (hg : g ≠ 0) (hh : h ≠ 0) :
    realValuation w (halfSymbol D δ g⁻¹ h + halfSymbol D δ g h) ≤ realValuation w (logDeriv2 D h) := by
  have e : halfSymbol D δ g⁻¹ h + halfSymbol D δ g h =
      (δ 1 - (δ (g * g⁻¹) - g * δ g⁻¹ - g⁻¹ * δ g)) * (D h / h) / 2 := by
    rw [mul_inv_cancel₀ hg]
    unfold halfSymbol symbol
    rw [D.leibniz_inv, smul_eq_mul]
    field_simp
    ring
  rw [e]
  apply real_valuation_two_bound w h2
  rw [real_valuation_mul]
  unfold logDeriv2
  apply mul_le_mul_of_nonneg_right _ (real_valuation_nonneg _ _)
  have hm := real_log_derivative_bound hδ g g⁻¹
  have hgg : realValuation w g * realValuation w g⁻¹ = 1 := by
    rw [← real_valuation_mul, mul_inv_cancel₀ hg, real_valuation_one]
  rw [hgg, mul_one] at hm
  exact (real_valuation_sub_le_max w _ _).trans (max_le (real_derivative_quotient_bound hδ) hm)

theorem derivation_real_coordinate_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : IsApproximateDerivation2 2 w δ) (h2 : (2 : F) ≠ 0) {g h : F}
    (hg : g ≠ 0) (hh : h ≠ 0) (hOneAddNe4 : 1 + h ≠ 0) :
    realValuation w ((1 + h) * halfSymbol D δ g (1 + h) - h * halfSymbol D δ g h) ≤
      max 1 (realValuation w h) * realValuation w (logDeriv2 D g) := by
  have e : (1 + h) * halfSymbol D δ g (1 + h) - h * halfSymbol D δ g h =
      -((δ (1 + h) - δ 1 - δ h) + δ 1) * (D g / g) / 2 := by
    unfold halfSymbol symbol
    rw [map_add, D.map_one_eq_zero, zero_add]
    field_simp
    ring
  rw [e]
  apply real_valuation_two_bound w h2
  rw [real_valuation_mul, real_valuation_neg]
  unfold logDeriv2
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (real_valuation_nonneg _ _)
  have ha := real_derivative_bound hδ 1 h
  rw [real_valuation_one] at ha
  have h1 := real_derivative_quotient_bound hδ
  have h2p := real_valuation_nonneg w 2
  refine (real_valuation_add_le_max w _ _).trans (max_le ha ?_)
  nlinarith [le_max_left 1 (realValuation w h)]

theorem derivation_real_sup_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (x : F) :
    realValuation w (logDeriv2 D x) = realValuation w (D x) / realValuation w x := by
  unfold logDeriv2
  rw [real_valuation_div]

theorem derivation_real_max_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x : F) : logDeriv2 D (-x) = logDeriv2 D x := by
  unfold logDeriv2
  rw [map_neg, neg_div_neg_eq]

theorem derivation_real_threshold_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) {x : F} (hx : x ≠ 0) :
    realValuation w (logDeriv2 D x⁻¹) = realValuation w (logDeriv2 D x) := by
  have e : logDeriv2 D x⁻¹ = -logDeriv2 D x := by
    unfold logDeriv2
    rw [D.leibniz_inv, smul_eq_mul]
    field_simp
  rw [e, real_valuation_neg]

theorem derivation_real_power_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    realValuation w (logDeriv2 D (x * y)) ≤ max (realValuation w (logDeriv2 D x)) (realValuation w (logDeriv2 D y)) := by
  have e : logDeriv2 D (x * y) = logDeriv2 D x + logDeriv2 D y := by
    unfold logDeriv2
    rw [D.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  rw [e]
  exact real_valuation_add_le_max w _ _

theorem derivation_real_normalized_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) {c : F} (h : realValuation w (1 + c) = realValuation w c) :
    realValuation w (logDeriv2 D (1 + c)) = realValuation w (logDeriv2 D c) := by
  rw [derivation_real_sup_bound, derivation_real_sup_bound, h, map_add, D.map_one_eq_zero, zero_add]

theorem derivation_real_product_comparison {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ δ' : F → F} (hδ : IsApproximateDerivation2 2 w δ) (h2 : (2 : F) ≠ 0) {U h : F}
    (hU : U ≠ 0) (hh : h ≠ 0) (hk : 1 + h ≠ 0)
    (hDiffLe11 : realValuation w (halfSymbol D δ' U (-(1 + h)) - halfSymbol D δ U (-(1 + h))) ≤
      max (realValuation w (logDeriv2 D U)) (realValuation w (logDeriv2 D (-(1 + h)))))
    (hValOne45 : realValuation w h = 1) (hrk : realValuation w (1 + h) = 1) :
    realValuation w (-(1 + h) * halfSymbol D δ' U (-(1 + h)) + h * halfSymbol D δ U h) ≤
      max (realValuation w (logDeriv2 D U)) (realValuation w (logDeriv2 D h)) := by
  have hBlockValSymm : realValuation w (logDeriv2 D (-(1 + h))) = realValuation w (logDeriv2 D h) := by
    rw [derivation_real_max_bound, derivation_real_normalized_bound D w (hrk.trans hValOne45.symm)]
  rw [hBlockValSymm] at hDiffLe11
  have e : -(1 + h) * halfSymbol D δ' U (-(1 + h)) + h * halfSymbol D δ U h =
      -(1 + h) * (halfSymbol D δ' U (-(1 + h)) - halfSymbol D δ U (-(1 + h))) +
      (-(1 + h) * (halfSymbol D δ U (-(1 + h)) - halfSymbol D δ U (1 + h))) +
      -((1 + h) * halfSymbol D δ U (1 + h) - h * halfSymbol D δ U h) := by ring
  rw [e]
  have t2 := derivation_real_product_bound D hδ h2 hU hk
  have hEst9 := derivation_real_coordinate_bound D hδ h2 hU hh hk
  rw [hValOne45, max_self, one_mul] at hEst9
  refine (real_valuation_add_le_max w _ _).trans (max_le ((real_valuation_add_le_max w _ _).trans (max_le ?_ ?_)) ?_)
  · rw [real_valuation_mul, real_valuation_neg, hrk, one_mul]
    exact hDiffLe11
  · rw [real_valuation_mul, real_valuation_neg, hrk, one_mul]
    exact t2.trans (le_max_left _ _)
  · rw [real_valuation_neg]
    exact hEst9.trans (le_max_left _ _)

theorem derivation_real_case_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ δ' : F → F} (hδ : IsApproximateDerivation2 2 w δ) (h2 : (2 : F) ≠ 0) {U b : F}
    (hU : U ≠ 0) (hb : b ≠ 0) (hA : 1 + -(b * U⁻¹) ≠ 0)
    (hDiffLe11 : realValuation w (halfSymbol D δ' U b - halfSymbol D δ U b) ≤
      max (realValuation w (logDeriv2 D U)) (realValuation w (logDeriv2 D b)))
    (hValEq82 : realValuation w b = realValuation w U) (hValLeOne19 : realValuation w (1 + -(b * U⁻¹)) ≤ 1) :
    realValuation w (b * halfSymbol D δ' U b - U * (1 + -(b * U⁻¹)) * halfSymbol D δ U⁻¹ (-(1 + -(b * U⁻¹)))) ≤
      realValuation w U * max (realValuation w (logDeriv2 D U)) (realValuation w (logDeriv2 D b)) := by
  set V := U⁻¹ with hV
  set m := -(b * V) with hm
  set A := 1 + m with hADef
  have hV0 : V ≠ 0 := inv_ne_zero hU
  have hBVNe : b * V ≠ 0 := mul_ne_zero hb hV0
  have hm0 : m ≠ 0 := neg_ne_zero.mpr hBVNe
  have hUnitVal := real_valuation_pos w hU
  have hrm : realValuation w m = 1 := by
    rw [hm, real_valuation_neg, real_valuation_mul, hV, real_valuation_inv, hValEq82]
    field_simp
  have hBlockValEq : realValuation w (logDeriv2 D V) = realValuation w (logDeriv2 D U) := derivation_real_threshold_bound D w hU
  have e : b * halfSymbol D δ' U b - U * A * halfSymbol D δ V (-A) =
      b * (halfSymbol D δ' U b - halfSymbol D δ U b) + b * (halfSymbol D δ V b + halfSymbol D δ U b) +
      b * ((halfSymbol D δ V (-(b * V)) - halfSymbol D δ V (b * V)) +
        (halfSymbol D δ V (b * V) - halfSymbol D δ V b - halfSymbol D δ V V) + halfSymbol D δ V V) -
      U * (A * halfSymbol D δ V A - m * halfSymbol D δ V m) + U * A * (-(halfSymbol D δ V (-A) - halfSymbol D δ V A)) := by
    have hUMulM : U * m = -b := by rw [hm, hV]; field_simp
    rw [hADef, ← hm]
    linear_combination (-(halfSymbol D δ V m)) * hUMulM
  rw [e]
  have hBoundU := derivation_real_difference_bound D hδ h2 hU hb
  have hBoundV := derivation_real_product_bound D hδ h2 hV0 hBVNe
  have hBoundVb := derivation_real_valuation_bound D hδ h2 hV0 hb hV0
  have hBoundM := derivation_real_coordinate_bound D hδ h2 hV0 hm0 hA
  have hBoundA := derivation_real_product_bound D hδ h2 hV0 hA
  rw [hrm, max_self, one_mul] at hBoundM
  rw [derivation_real_ratio_bound] at hBoundVb ⊢
  rw [hBlockValEq] at hBoundV hBoundVb hBoundM hBoundA
  set M := max (realValuation w (logDeriv2 D U)) (realValuation w (logDeriv2 D b))
  have hM1 : realValuation w (logDeriv2 D U) ≤ M := le_max_left _ _
  have hM2 : realValuation w (logDeriv2 D b) ≤ M := le_max_right _ _
  have hMNonneg : 0 ≤ M := (real_valuation_nonneg _ _).trans hM1
  have hDiffBound13 : realValuation w ((halfSymbol D δ V (-(b * V)) - halfSymbol D δ V (b * V)) +
      (halfSymbol D δ V (b * V) - halfSymbol D δ V b - 0) + 0) ≤ M := by
    rw [add_zero]
    refine (real_valuation_add_le_max w _ _).trans (max_le (hBoundV.trans hM1) ?_)
    rw [sub_zero]
    simpa using hBoundVb.trans hM1
  refine (real_valuation_add_le_max w _ _).trans (max_le ((real_valuation_sub_le_max w _ _).trans (max_le
    ((real_valuation_add_le_max w _ _).trans (max_le ((real_valuation_add_le_max w _ _).trans
      (max_le ?_ ?_)) ?_)) ?_)) ?_)
  · rw [real_valuation_mul, hValEq82]
    exact mul_le_mul_of_nonneg_left hDiffLe11 hUnitVal.le
  · rw [real_valuation_mul, hValEq82]
    exact mul_le_mul_of_nonneg_left (hBoundU.trans hM2) hUnitVal.le
  · rw [real_valuation_mul, hValEq82]
    exact mul_le_mul_of_nonneg_left hDiffBound13 hUnitVal.le
  · rw [real_valuation_mul]
    exact mul_le_mul_of_nonneg_left (hBoundM.trans hM1) hUnitVal.le
  · rw [real_valuation_mul, real_valuation_mul, real_valuation_neg]
    calc realValuation w U * realValuation w A * realValuation w (halfSymbol D δ V (-A) - halfSymbol D δ V A)
        ≤ realValuation w U * 1 * M := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hValLeOne19 hUnitVal.le) (hBoundA.trans hM1)
            (real_valuation_nonneg _ _) (by positivity)
      _ = realValuation w U * M := by ring

theorem real_valuation_difference_comparison {F : Type} [Field F] (w : Valuation F Γ) (x y : F) :
    realValuation w x ≤ max (realValuation w (x + y)) (realValuation w y) := by
  have := real_valuation_sub_le_max w (x + y) y
  rwa [add_sub_cancel_right] at this

theorem real_coordinate_sup_bound {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) :
    realMagnitudeHom (maxCoordValuation w v) = max (max (max (realValuation w (v 0)) (realValuation w (v 1)))
      (realValuation w (v 2))) (realValuation w (v 3)) := by
  unfold maxCoordValuation
  rw [sup_fin_four_eq_max4]
  simp only [real_magnitude_hom_max, realValuation]

theorem sup_congr_of_pointwise_comparison {ι : Type} (s : Finset ι) (hs : s.Nonempty) (f g : ι → Γ)
    (h : ∀ i, realMagnitudeHom (f i) = realMagnitudeHom (g i)) :
    realMagnitudeHom (s.sup f) = realMagnitudeHom (s.sup g) := by
  obtain ⟨i, hi, hfi⟩ := Finset.exists_mem_eq_sup s hs f
  obtain ⟨j, hj, hSupEq⟩ := Finset.exists_mem_eq_sup s hs g
  apply le_antisymm
  · rw [hfi, h i]
    exact real_magnitude_hom_monotone (Finset.le_sup hi)
  · rw [hSupEq, ← h j]
    exact real_magnitude_hom_monotone (Finset.le_sup hj)

theorem derivation_sup_comparison {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) :
    realMagnitudeHom (ArithmeticCore.DiophantineExamples.pp D w u i j) =
      realValuation w (u i * u j * logDeriv2 D (u i / u j) ^ 7) / realMagnitudeHom (maxCoordValuation w u) ^ 2 := by
  unfold ArithmeticCore.DiophantineExamples.pp
  rw [map_div₀, map_pow]
  rfl

theorem coordinate_sup_real_comparison {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    realMagnitudeHom (pairMaxRatio w u) = min (max (realValuation w (u 0)) (realValuation w (u 1)))
      (max (realValuation w (u 2)) (realValuation w (u 3))) / realMagnitudeHom (maxCoordValuation w u) := by
  unfold pairMaxRatio
  rw [map_div₀, real_magnitude_hom_min, real_magnitude_hom_max, real_magnitude_hom_max]
  rfl

def realSeventhPowerBound (e n b N s j : ℝ) : ℝ :=
  max (max ((e * n) ^ 7) (((b / N) ^ 7 * e ^ 2 / s ^ 5) ^ 7))
    (max ((s * e) ^ 6 * j ^ 8) (j ^ 14))

theorem derivation_seventh_power_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) :
    realMagnitudeHom (ArithmeticCore.DiophantineExamples.localValuationBound D w δ u) = realSeventhPowerBound (realMagnitudeHom (ArithmeticCore.DiophantineExamples.pairValuationSup D w u))
      (realMagnitudeHom (ArithmeticCore.DiophantineExamples.pairValuationMax D w u)) (realValuation w (u 0 + u 1))
      (realMagnitudeHom (maxCoordValuation w u)) (realMagnitudeHom (pairMaxRatio w u))
      (realMagnitudeHom (ArithmeticCore.DiophantineExamples.symbolOrMinorSize D w δ u)) := by
  unfold ArithmeticCore.DiophantineExamples.localValuationBound realSeventhPowerBound
  simp only [real_magnitude_hom_max, map_mul, map_pow, map_div₀]
  rfl

theorem real_seventh_power_bound_mono {e n b N s j j' : ℝ} (he : 0 ≤ e) (hn : 0 ≤ n) (hNonzero : n ≤ e) (hs : 0 < s)
    (hb : b / N = s) (hj : 0 ≤ j) (hj' : 0 ≤ j')
    (h1 : j ≤ max j' (max (s * e) n)) (h2 : j' ≤ max j (max (s * e) n)) :
    realSeventhPowerBound e n b N s j = realSeventhPowerBound e n b N s j' := by
  have hRatioLe26 : ((b / N) ^ 7 * e ^ 2 / s ^ 5) ^ 7 = (s * e) ^ 14 := by
    rw [hb]
    field_simp
  have hProdLe41 : 0 ≤ s * e := mul_nonneg hs.le he
  have key : ∀ x, 0 ≤ x → x ≤ max (s * e) n →
      max ((s * e) ^ 6 * x ^ 8) (x ^ 14) ≤ max ((e * n) ^ 7) ((s * e) ^ 14) := by
    intro x hx hxm
    rcases le_total (s * e) n with hc | hc
    · rw [max_eq_right hc] at hxm
      have hPowLe83 : n ^ 14 ≤ (e * n) ^ 7 := by
        rw [mul_pow, show n ^ 14 = n ^ 7 * n ^ 7 by ring]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn hNonzero 7) (pow_nonneg hn 7)
      refine le_max_of_le_left (max_le ?_ ?_)
      · calc (s * e) ^ 6 * x ^ 8 ≤ n ^ 6 * n ^ 8 :=
              mul_le_mul (pow_le_pow_left₀ hProdLe41 hc 6) (pow_le_pow_left₀ hx hxm 8)
                (pow_nonneg hx 8) (pow_nonneg hn 6)
          _ = n ^ 14 := by ring
          _ ≤ _ := hPowLe83
      · exact (pow_le_pow_left₀ hx hxm 14).trans hPowLe83
    · rw [max_eq_left hc] at hxm
      refine le_max_of_le_right (max_le ?_ ?_)
      · calc (s * e) ^ 6 * x ^ 8 ≤ (s * e) ^ 6 * (s * e) ^ 8 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxm 8) (pow_nonneg hProdLe41 6)
          _ = (s * e) ^ 14 := by ring
      · exact pow_le_pow_left₀ hx hxm 14
  unfold realSeventhPowerBound
  rw [hRatioLe26]
  by_cases hjm : j ≤ max (s * e) n
  · by_cases hIndexBound19 : j' ≤ max (s * e) n
    · rw [max_eq_left (key j hj hjm), max_eq_left (key j' hj' hIndexBound19)]
    · exact absurd (h2.trans (max_le hjm le_rfl)) hIndexBound19
  · have hj1 : j ≤ j' := by
      rcases le_max_iff.mp h1 with h | h
      · exact h
      · exact absurd h hjm
    have hIndexBound19 : ¬ j' ≤ max (s * e) n := fun h => hjm (hj1.trans h)
    have hj2 : j' ≤ j := by
      rcases le_max_iff.mp h2 with h | h
      · exact h
      · exact absurd h hIndexBound19
    rw [le_antisymm hj1 hj2]

theorem real_normalized_product_estimate {P N x z E M : ℝ} (hP : 0 ≤ P) (hN : 0 ≤ N) (hx : 0 ≤ x) (hz : 0 ≤ z)
    (h1 : x ≤ max z E) (h2 : z ≤ max x E) (hM : P * E ^ 7 * N ^ 3 ≤ M) :
    P * x ^ 7 * N ^ 3 ≤ max (P * z ^ 7 * N ^ 3) M ∧
      P * z ^ 7 * N ^ 3 ≤ max (P * x ^ 7 * N ^ 3) M := by
  have mono : ∀ a b : ℝ, 0 ≤ a → a ≤ b → P * a ^ 7 * N ^ 3 ≤ P * b ^ 7 * N ^ 3 := by
    intro a b ha hab
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab 7) hP)
      (pow_nonneg hN 3)
  constructor
  · rcases le_total z E with h | h
    · rw [max_eq_right h] at h1
      exact le_max_of_le_right ((mono x E hx h1).trans hM)
    · rw [max_eq_left h] at h1
      exact le_max_of_le_left (mono x z hx h1)
  · rcases le_total x E with h | h
    · rw [max_eq_right h] at h2
      exact le_max_of_le_right ((mono z E hz h2).trans hM)
    · rw [max_eq_left h] at h2
      exact le_max_of_le_left (mono z x hz h2)

theorem matched_derivation_real_estimate {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (u : Fin 4 → F) : secondaryOrder (maxCoordValuation S.projectedUnitValuation u) = 0 := by
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => S.projectedUnitValuation (u i))
  unfold maxCoordValuation
  rw [hk]
  exact S.real2 _

theorem prod_swap_halves_eq {F : Type} [Field F] (u : Fin 4 → F) :
    (∏ i, swapPairs3 u i) = ∏ i, u i := by
  simp [swapPairs3, Fin.prod_univ_four]
  ring

theorem valuation_prod_swap_halves {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    realMagnitudeHom (maxCoordValuation w (swapPairs3 u)) = realMagnitudeHom (maxCoordValuation w u) := by
  rw [real_coordinate_sup_bound, real_coordinate_sup_bound]
  simp only [swapPairs3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  apply le_antisymm <;> refine max_le (max_le (max_le ?_ ?_) ?_) ?_ <;>
    simp only [le_max_iff, le_refl, true_or, or_true]

theorem div_mul_div_cancel_factor (a N M : ℝ) (ha : a ≠ 0) : a / N * M / a = M / N := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · field_simp

theorem dim_eq_of_controlled_direction_only (hA : LocalSymbolBounds) (hS : RadiusProperties) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (S : DirectionalValuationSystem 2 K F D)
    (q0 : F → F) (q : S.Dir → F → F) (hB : ∃ t, IsDerivativeControlParameter2 S t) (hLevel34 : QuadraticCorrectionBounds S.projectedUnitValuation S.δ0 q0)
    (hq : ∀ d, QuadraticCorrectionBounds (S.w d) (S.δ d) (q d)) (d : S.Dir)
    (hNotLt17 : pairValuationMax D S.projectedUnitValuation u < pairValuationSup D S.projectedUnitValuation u) (hLt38 : pairValuationMax D (S.w d) u < pairValuationSup D (S.w d) u) (hApprox75 : LocalConfiguration D (S.w d) u) (hMaxNe15 : ¬ LocalConfiguration D S.projectedUnitValuation u) :
    size2 (localValuationBound D (S.w d) (S.δ d) u) = size2 (localValuationBound D S.projectedUnitValuation S.δ0 u) := by
  have h2 : (2 : F) ≠ 0 := by
    have h := (map_ne_zero (algebraMap K F)).mpr (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at h
  have hValAgree : ∀ g, realValuation (S.w d) g = realValuation S.projectedUnitValuation g := fun g =>
    real_magnitude_hom_eq_of_dim_eq (S.size d g) (by rw [Valuation.zero_iff, Valuation.zero_iff])
  have hnA : realMagnitudeHom (maxCoordValuation (S.w d) u) = realMagnitudeHom (maxCoordValuation S.projectedUnitValuation u) := by
    rw [real_coordinate_sup_bound, real_coordinate_sup_bound]
    simp only [hValAgree]
  have hpp : ∀ i j, realMagnitudeHom (ArithmeticCore.DiophantineExamples.pp D (S.w d) u i j) =
      realMagnitudeHom (ArithmeticCore.DiophantineExamples.pp D S.projectedUnitValuation u i j) := by
    intro i j
    rw [derivation_sup_comparison, derivation_sup_comparison, hValAgree, hnA]
  have hep : realMagnitudeHom (ArithmeticCore.DiophantineExamples.pairValuationSup D (S.w d) u) =
      realMagnitudeHom (ArithmeticCore.DiophantineExamples.pairValuationSup D S.projectedUnitValuation u) :=
    sup_congr_of_pointwise_comparison _ Finset.univ_nonempty _ _ (fun c => hpp c.1 c.2)
  have hnn : realMagnitudeHom (ArithmeticCore.DiophantineExamples.pairValuationMax D (S.w d) u) =
      realMagnitudeHom (ArithmeticCore.DiophantineExamples.pairValuationMax D S.projectedUnitValuation u) := by
    unfold ArithmeticCore.DiophantineExamples.pairValuationMax
    rw [real_magnitude_hom_max, real_magnitude_hom_max, hpp, hpp]
  have hScaleEq36 : realMagnitudeHom (pairMaxRatio (S.w d) u) = realMagnitudeHom (pairMaxRatio S.projectedUnitValuation u) := by
    rw [coordinate_sup_real_comparison, coordinate_sup_real_comparison]
    simp only [hValAgree, hnA]
  have hSymbolEq6 : realMagnitudeHom (ArithmeticCore.DiophantineExamples.symbolOrMinorSize D (S.w d) (S.δ d) u) =
      realValuation S.projectedUnitValuation ((∏ i, u i) * ArithmeticCore.DiophantineExamples.scaledPairSumHalfSymbol D (S.δ d) u ^ 7) *
        realMagnitudeHom (maxCoordValuation S.projectedUnitValuation u) ^ 3 := by
    unfold ArithmeticCore.DiophantineExamples.symbolOrMinorSize
    simp only [hApprox75, ↓reduceIte]
    rw [map_mul, map_pow, hnA]
    exact congrArg (· * _) (hValAgree _)
  apply dim_eq_of_real_magnitude_hom_eq
  rw [derivation_seventh_power_bound, derivation_seventh_power_bound, hep, hnn, hValAgree, hnA, hScaleEq36, hSymbolEq6]
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    simpa [Fin.sum_univ_four] using this
  have hNonzero := hu.ne
  have hSumNe12 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hValFirst2 : S.w d (u 0) = S.w d (u 1) := by
    have e : u 0 = -u 1 + (u 0 + u 1) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_neg]; exact hApprox75.2.1),
      Valuation.map_neg]
  have hValPair : S.w d (u 2) = S.w d (u 3) := by
    have e : u 2 = -u 3 + -(u 0 + u 1) := by linear_combination hsum
    rw [e, Valuation.map_add_eq_of_lt_left _
      (by rw [Valuation.map_neg, Valuation.map_neg]; exact hApprox75.2.2), Valuation.map_neg]
  have hVal01Eq : realValuation S.projectedUnitValuation (u 0) = realValuation S.projectedUnitValuation (u 1) := by
    rw [← hValAgree (u 0), ← hValAgree (u 1)]
    unfold realValuation
    rw [hValFirst2]
  have hVal23Eq : realValuation S.projectedUnitValuation (u 2) = realValuation S.projectedUnitValuation (u 3) := by
    rw [← hValAgree (u 2), ← hValAgree (u 3)]
    unfold realValuation
    rw [hValPair]
  have hb1 : realValuation S.projectedUnitValuation (u 0 + u 1) ≤ realValuation S.projectedUnitValuation (u 1) := by
    rw [← hValAgree (u 0 + u 1), ← hValAgree (u 1)]
    exact real_magnitude_hom_monotone hApprox75.2.1.le
  have hSumLe65 : realValuation S.projectedUnitValuation (u 0 + u 1) ≤ realValuation S.projectedUnitValuation (u 3) := by
    rw [← hValAgree (u 0 + u 1), ← hValAgree (u 3)]
    exact real_magnitude_hom_monotone hApprox75.2.2.le
  have hValCases : realValuation S.projectedUnitValuation (u 1) ≤ realValuation S.projectedUnitValuation (u 0 + u 1) ∨
      realValuation S.projectedUnitValuation (u 3) ≤ realValuation S.projectedUnitValuation (u 0 + u 1) := by
    by_contra hc
    rw [not_or, not_le, not_le] at hc
    apply hMaxNe15
    refine ⟨hNotLt17, ?_, ?_⟩
    · by_contra h
      rw [not_lt] at h
      exact absurd (real_magnitude_hom_monotone h) (not_le.mpr hc.1)
    · by_contra h
      rw [not_lt] at h
      exact absurd (real_magnitude_hom_monotone h) (not_le.mpr hc.2)
  have hN := real_coordinate_sup_bound S.projectedUnitValuation u
  have hs := coordinate_sup_real_comparison S.projectedUnitValuation u
  have hne' : realMagnitudeHom (ArithmeticCore.DiophantineExamples.pairValuationMax D S.projectedUnitValuation u) ≤ realMagnitudeHom (ArithmeticCore.DiophantineExamples.pairValuationSup D S.projectedUnitValuation u) :=
    real_magnitude_hom_monotone hNotLt17.le
  have hPP13Le2 : realMagnitudeHom (ArithmeticCore.DiophantineExamples.pp D S.projectedUnitValuation u 1 3) ≤
      realMagnitudeHom (ArithmeticCore.DiophantineExamples.pairValuationSup D S.projectedUnitValuation u) :=
    real_magnitude_hom_monotone (Finset.le_sup
      (f := fun c : Fin 4 × Fin 4 => ArithmeticCore.DiophantineExamples.pp D S.projectedUnitValuation u c.1 c.2)
      (Finset.mem_univ (1, 3)))
  have hPP23Le : realMagnitudeHom (ArithmeticCore.DiophantineExamples.pp D S.projectedUnitValuation u 2 3) ≤
      realMagnitudeHom (ArithmeticCore.DiophantineExamples.pairValuationMax D S.projectedUnitValuation u) :=
    real_magnitude_hom_monotone (le_max_right _ _)
  have hPP01Le : realMagnitudeHom (ArithmeticCore.DiophantineExamples.pp D S.projectedUnitValuation u 0 1) ≤
      realMagnitudeHom (ArithmeticCore.DiophantineExamples.pairValuationMax D S.projectedUnitValuation u) :=
    real_magnitude_hom_monotone (le_max_left _ _)
  have hP : realValuation S.projectedUnitValuation (∏ i, u i) = realValuation S.projectedUnitValuation (u 0) * realValuation S.projectedUnitValuation (u 1) *
      realValuation S.projectedUnitValuation (u 2) * realValuation S.projectedUnitValuation (u 3) := by
    rw [Fin.prod_univ_four, real_valuation_mul, real_valuation_mul, real_valuation_mul]
  have hpos : ∀ i, 0 < realValuation S.projectedUnitValuation (u i) := fun i => real_valuation_pos _ (hNonzero i)
  have hβ := real_valuation_pos S.projectedUnitValuation hSumNe12
  rw [real_valuation_mul, real_valuation_pow]
  have hu0 := hNonzero 0
  have hu1 := hNonzero 1
  have hu2 := hNonzero 2
  have hu3 := hNonzero 3
  have hNPos : 0 < realMagnitudeHom (maxCoordValuation S.projectedUnitValuation u) := by
    rw [hN]
    exact lt_max_of_lt_right (hpos 3)
  have hNormMagNe : realMagnitudeHom (maxCoordValuation S.projectedUnitValuation u) ≠ 0 := hNPos.ne'
  have hMagPos : 0 < realMagnitudeHom (pairMaxRatio S.projectedUnitValuation u) := by
    rw [hs]
    exact div_pos (lt_min (lt_max_of_lt_left (hpos 0)) (lt_max_of_lt_left (hpos 2))) hNPos
  have he0 := real_magnitude_hom_nonneg (ArithmeticCore.DiophantineExamples.pairValuationSup D S.projectedUnitValuation u)
  have hMagAux := real_magnitude_hom_nonneg (ArithmeticCore.DiophantineExamples.pairValuationMax D S.projectedUnitValuation u)
  have hP0 := real_valuation_nonneg S.projectedUnitValuation (∏ i, u i)
  have hPP13Eq : realMagnitudeHom (ArithmeticCore.DiophantineExamples.pp D S.projectedUnitValuation u 1 3) = realValuation S.projectedUnitValuation (u 1) *
      realValuation S.projectedUnitValuation (u 3) * realValuation S.projectedUnitValuation (logDeriv2 D (u 1 / u 3)) ^ 7 /
        realMagnitudeHom (maxCoordValuation S.projectedUnitValuation u) ^ 2 := by
    rw [derivation_sup_comparison, real_valuation_mul, real_valuation_mul, real_valuation_pow]
  have hPP23Eq2 : realMagnitudeHom (ArithmeticCore.DiophantineExamples.pp D S.projectedUnitValuation u 2 3) = realValuation S.projectedUnitValuation (u 2) *
      realValuation S.projectedUnitValuation (u 3) * realValuation S.projectedUnitValuation (logDeriv2 D (u 2 / u 3)) ^ 7 /
        realMagnitudeHom (maxCoordValuation S.projectedUnitValuation u) ^ 2 := by
    rw [derivation_sup_comparison, real_valuation_mul, real_valuation_mul, real_valuation_pow]
  have hPP01Eq : realMagnitudeHom (ArithmeticCore.DiophantineExamples.pp D S.projectedUnitValuation u 0 1) = realValuation S.projectedUnitValuation (u 0) *
      realValuation S.projectedUnitValuation (u 1) * realValuation S.projectedUnitValuation (logDeriv2 D (u 0 / u 1)) ^ 7 /
        realMagnitudeHom (maxCoordValuation S.projectedUnitValuation u) ^ 2 := by
    rw [derivation_sup_comparison, real_valuation_mul, real_valuation_mul, real_valuation_pow]
  have hU : u 1 / u 3 ≠ 0 := div_ne_zero hu1 hu3
  by_cases hc : S.projectedUnitValuation (u 0) = maxCoordValuation S.projectedUnitValuation u
  ·
    have hSymbolEq5 : realMagnitudeHom (ArithmeticCore.DiophantineExamples.symbolOrMinorSize D S.projectedUnitValuation S.δ0 u) = realValuation S.projectedUnitValuation (∏ i, u i) *
        realValuation S.projectedUnitValuation (halfSymbol D S.δ0 (u 1 / u 3) (u 2 / u 3)) ^ 7 /
          realMagnitudeHom (maxCoordValuation S.projectedUnitValuation u) ^ 4 := by
      unfold ArithmeticCore.DiophantineExamples.symbolOrMinorSize ArithmeticCore.DiophantineExamples.normalizedRankWeight
      simp only [hMaxNe15, hc, ↓reduceIte]
      rw [map_div₀, map_pow]
      change realValuation S.projectedUnitValuation _ / _ = _
      rw [real_valuation_mul, real_valuation_pow]
    rw [hSymbolEq5]
    have hSizeZeroNeMax : realValuation S.projectedUnitValuation (u 0) = realMagnitudeHom (maxCoordValuation S.projectedUnitValuation u) := congrArg realMagnitudeHom hc
    have hSizeOneEqMax : realValuation S.projectedUnitValuation (u 1) = realMagnitudeHom (maxCoordValuation S.projectedUnitValuation u) := hVal01Eq ▸ hSizeZeroNeMax
    have hSizeThreeEqMax : realValuation S.projectedUnitValuation (u 3) ≤ realMagnitudeHom (maxCoordValuation S.projectedUnitValuation u) := by
      rw [hN]
      exact le_max_right _ _
    have hValSum3Eq : realValuation S.projectedUnitValuation (u 0 + u 1) = realValuation S.projectedUnitValuation (u 3) := by
      refine le_antisymm hSumLe65 ?_
      rcases hValCases with h' | h'
      · linarith
      · exact h'
    have hh : u 2 / u 3 ≠ 0 := div_ne_zero hu2 hu3
    have hRatioSum : (u 0 + u 1) / u 3 = -(1 + u 2 / u 3) := by
      field_simp
      linear_combination hsum
    have hk : 1 + u 2 / u 3 ≠ 0 := by
      intro h0
      apply div_ne_zero hSumNe12 hu3
      rw [hRatioSum, h0, neg_zero]
    have hValOne45 : realValuation S.projectedUnitValuation (u 2 / u 3) = 1 := by
      rw [real_valuation_div, hVal23Eq]
      exact div_self (hpos 3).ne'
    have hrk : realValuation S.projectedUnitValuation (1 + u 2 / u 3) = 1 := by
      have e : 1 + u 2 / u 3 = -((u 0 + u 1) / u 3) := by rw [hRatioSum, neg_neg]
      rw [e, real_valuation_neg, real_valuation_div, hValSum3Eq]
      exact div_self (hpos 3).ne'
    have hDiffLe11 : realValuation S.projectedUnitValuation (halfSymbol D (S.δ d) (u 1 / u 3) (-(1 + u 2 / u 3)) -
        halfSymbol D S.δ0 (u 1 / u 3) (-(1 + u 2 / u 3))) ≤ max (realValuation S.projectedUnitValuation (logDeriv2 D (u 1 / u 3)))
          (realValuation S.projectedUnitValuation (logDeriv2 D (-(1 + u 2 / u 3)))) := by
      have := real_magnitude_hom_monotone (rank_index_sub_le_max_block_vector K F D S d (u 1 / u 3) (-(1 + u 2 / u 3)))
      rwa [real_magnitude_hom_max] at this
    have hEst6 := derivation_real_product_comparison D S.generatorPencil2 h2 hU hh hk hDiffLe11 hValOne45 hrk
    have hSymbolEq4 : ArithmeticCore.DiophantineExamples.scaledPairSumHalfSymbol D (S.δ d) u =
        -(1 + u 2 / u 3) * halfSymbol D (S.δ d) (u 1 / u 3) (-(1 + u 2 / u 3)) / u 1 := by
      unfold ArithmeticCore.DiophantineExamples.scaledPairSumHalfSymbol
      rw [← hRatioSum]
      field_simp
    have hXZ : ArithmeticCore.DiophantineExamples.scaledPairSumHalfSymbol D (S.δ d) u + u 2 / u 3 * halfSymbol D S.δ0 (u 1 / u 3) (u 2 / u 3) / u 1 =
        (-(1 + u 2 / u 3) * halfSymbol D (S.δ d) (u 1 / u 3) (-(1 + u 2 / u 3)) +
          u 2 / u 3 * halfSymbol D S.δ0 (u 1 / u 3) (u 2 / u 3)) / u 1 := by
      rw [hSymbolEq4]
      ring
    set X := ArithmeticCore.DiophantineExamples.scaledPairSumHalfSymbol D (S.δ d) u
    set Z := u 2 / u 3 * halfSymbol D S.δ0 (u 1 / u 3) (u 2 / u 3) / u 1
    set E := max (realValuation S.projectedUnitValuation (logDeriv2 D (u 1 / u 3))) (realValuation S.projectedUnitValuation (logDeriv2 D (u 2 / u 3))) /
      realMagnitudeHom (maxCoordValuation S.projectedUnitValuation u)
    have hSizeAddLe : realValuation S.projectedUnitValuation (X + Z) ≤ E := by
      rw [hXZ, real_valuation_div, hSizeOneEqMax]
      exact div_le_div_of_nonneg_right hEst6 hNPos.le
    have hx : realValuation S.projectedUnitValuation X ≤ max (realValuation S.projectedUnitValuation Z) E := by
      refine (real_valuation_difference_comparison S.projectedUnitValuation X Z).trans ?_
      rw [max_comm]
      exact max_le_max le_rfl hSizeAddLe
    have hz : realValuation S.projectedUnitValuation Z ≤ max (realValuation S.projectedUnitValuation X) E := by
      refine (real_valuation_difference_comparison S.projectedUnitValuation Z X).trans ?_
      rw [max_comm, add_comm]
      exact max_le_max le_rfl hSizeAddLe
    have rZ : realValuation S.projectedUnitValuation Z = realValuation S.projectedUnitValuation (halfSymbol D S.δ0 (u 1 / u 3) (u 2 / u 3)) /
        realMagnitudeHom (maxCoordValuation S.projectedUnitValuation u) := by
      simp only [Z]
      rw [real_valuation_div, real_valuation_mul, hValOne45, one_mul, hSizeOneEqMax]
    have hB : realValuation S.projectedUnitValuation (∏ i, u i) *
        realValuation S.projectedUnitValuation (halfSymbol D S.δ0 (u 1 / u 3) (u 2 / u 3)) ^ 7 / realMagnitudeHom (maxCoordValuation S.projectedUnitValuation u) ^ 4 =
        realValuation S.projectedUnitValuation (∏ i, u i) * realValuation S.projectedUnitValuation Z ^ 7 *
          realMagnitudeHom (maxCoordValuation S.projectedUnitValuation u) ^ 3 := by
      rw [rZ]
      field_simp
    have hENonneg : 0 ≤ E := div_nonneg ((real_valuation_nonneg _ _).trans (le_max_left _ _)) hNPos.le
    have hMb : realValuation S.projectedUnitValuation (∏ i, u i) * E ^ 7 * realMagnitudeHom (maxCoordValuation S.projectedUnitValuation u) ^ 3 ≤
        max (realMagnitudeHom (pairMaxRatio S.projectedUnitValuation u) * realMagnitudeHom (ArithmeticCore.DiophantineExamples.pairValuationSup D S.projectedUnitValuation u))
          (realMagnitudeHom (ArithmeticCore.DiophantineExamples.pairValuationMax D S.projectedUnitValuation u)) := by
      simp only [E]
      rcases le_total (realValuation S.projectedUnitValuation (logDeriv2 D (u 1 / u 3))) (realValuation S.projectedUnitValuation (logDeriv2 D (u 2 / u 3)))
        with hle | hle
      · rw [max_eq_right hle]
        refine le_max_of_le_right (le_trans (le_of_eq ?_) hPP23Le)
        rw [hPP23Eq2, hP, hSizeZeroNeMax, hSizeOneEqMax, hVal23Eq]
        field_simp
      · rw [max_eq_left hle]
        refine le_max_of_le_left (le_trans (le_of_eq ?_)
          (mul_le_mul_of_nonneg_left hPP13Le2 hMagPos.le))
        rw [hPP13Eq, hP, hs, hSizeZeroNeMax, hSizeOneEqMax, hVal23Eq, max_self, max_self, min_eq_right hSizeThreeEqMax]
        field_simp
    have cl := real_normalized_product_estimate hP0 hNPos.le (real_valuation_nonneg _ _) (real_valuation_nonneg _ _)
      hx hz hMb
    rw [hB]
    have hRatioEq23 : realValuation S.projectedUnitValuation (u 0 + u 1) / realMagnitudeHom (maxCoordValuation S.projectedUnitValuation u) =
        realMagnitudeHom (pairMaxRatio S.projectedUnitValuation u) := by
      rw [hs, hVal01Eq, hVal23Eq, max_self, max_self, hSizeOneEqMax, min_eq_right hSizeThreeEqMax, hValSum3Eq]
    exact real_seventh_power_bound_mono he0 hMagAux hne' hMagPos hRatioEq23
      (mul_nonneg (mul_nonneg hP0 (pow_nonneg (real_valuation_nonneg _ _) 7))
        (pow_nonneg hNPos.le 3))
      (mul_nonneg (mul_nonneg hP0 (pow_nonneg (real_valuation_nonneg _ _) 7))
        (pow_nonneg hNPos.le 3)) cl.1 cl.2
  ·
    have hSymbolEq5 : realMagnitudeHom (ArithmeticCore.DiophantineExamples.symbolOrMinorSize D S.projectedUnitValuation S.δ0 u) = realValuation S.projectedUnitValuation (∏ i, u i) *
        realValuation S.projectedUnitValuation (halfSymbol D S.δ0 (u 3 / u 1) (u 0 / u 1)) ^ 7 /
          realMagnitudeHom (maxCoordValuation S.projectedUnitValuation u) ^ 4 := by
      unfold ArithmeticCore.DiophantineExamples.symbolOrMinorSize ArithmeticCore.DiophantineExamples.normalizedRankWeight
      simp only [hMaxNe15, hc, ↓reduceIte]
      rw [map_div₀, map_pow, valuation_prod_swap_halves]
      change realValuation S.projectedUnitValuation _ / _ = _
      rw [prod_swap_halves_eq, real_valuation_mul, real_valuation_pow]
      rfl
    rw [hSymbolEq5]
    have hVal1Ne : realValuation S.projectedUnitValuation (u 1) ≠ 0 := (hpos 1).ne'
    have hSizeZeroNeMax : realValuation S.projectedUnitValuation (u 0) ≠ realMagnitudeHom (maxCoordValuation S.projectedUnitValuation u) := fun h =>
      hc (order_zero_magnitude_comparison (S.real2 _) (matched_derivation_real_estimate S u) h)
    have hN' : realMagnitudeHom (maxCoordValuation S.projectedUnitValuation u) =
        max (realValuation S.projectedUnitValuation (u 1)) (realValuation S.projectedUnitValuation (u 3)) := by
      rw [hN, hVal01Eq, hVal23Eq]
      simp only [max_self, max_assoc]
    have hVal1Le3 : realValuation S.projectedUnitValuation (u 1) ≤ realValuation S.projectedUnitValuation (u 3) := by
      by_contra h
      rw [not_le] at h
      apply hSizeZeroNeMax
      rw [hN', hVal01Eq, max_eq_left h.le]
    have hSizeThreeEqMax : realValuation S.projectedUnitValuation (u 3) = realMagnitudeHom (maxCoordValuation S.projectedUnitValuation u) := by
      rw [hN', max_eq_right hVal1Le3]
    have hSizeOneLtThree : realValuation S.projectedUnitValuation (u 1) < realValuation S.projectedUnitValuation (u 3) := by
      refine lt_of_le_of_ne hVal1Le3 (fun h => hSizeZeroNeMax ?_)
      rw [hVal01Eq, h, hSizeThreeEqMax]
    have hValSum1Eq : realValuation S.projectedUnitValuation (u 0 + u 1) = realValuation S.projectedUnitValuation (u 1) := by
      refine le_antisymm hb1 ?_
      rcases hValCases with h' | h'
      · exact h'
      · linarith
    have hb : (u 0 + u 1) / u 3 ≠ 0 := div_ne_zero hSumNe12 hu3
    have hSimplify5 : 1 + -((u 0 + u 1) / u 3 * (u 1 / u 3)⁻¹) = -(u 0 / u 1) := by
      field_simp
      ring
    have e2 : -(1 + -((u 0 + u 1) / u 3 * (u 1 / u 3)⁻¹)) = u 0 / u 1 := by
      rw [hSimplify5, neg_neg]
    have hInvRatio : (u 1 / u 3)⁻¹ = u 3 / u 1 := inv_div _ _
    have hA : 1 + -((u 0 + u 1) / u 3 * (u 1 / u 3)⁻¹) ≠ 0 := by
      rw [hSimplify5]
      exact neg_ne_zero.mpr (div_ne_zero hu0 hu1)
    have hValEq82 : realValuation S.projectedUnitValuation ((u 0 + u 1) / u 3) = realValuation S.projectedUnitValuation (u 1 / u 3) := by
      rw [real_valuation_div, real_valuation_div, hValSum1Eq]
    have hValLeOne19 : realValuation S.projectedUnitValuation (1 + -((u 0 + u 1) / u 3 * (u 1 / u 3)⁻¹)) ≤ 1 := by
      rw [hSimplify5, real_valuation_neg, real_valuation_div, hVal01Eq, div_self (hpos 1).ne']
    have hDiffLe11 : realValuation S.projectedUnitValuation (halfSymbol D (S.δ d) (u 1 / u 3) ((u 0 + u 1) / u 3) -
        halfSymbol D S.δ0 (u 1 / u 3) ((u 0 + u 1) / u 3)) ≤ max (realValuation S.projectedUnitValuation (logDeriv2 D (u 1 / u 3)))
          (realValuation S.projectedUnitValuation (logDeriv2 D ((u 0 + u 1) / u 3))) := by
      have := real_magnitude_hom_monotone (rank_index_sub_le_max_block_vector K F D S d (u 1 / u 3) ((u 0 + u 1) / u 3))
      rwa [real_magnitude_hom_max] at this
    have hEst6 := derivation_real_case_estimate D S.generatorPencil2 h2 hU hb hA hDiffLe11 hValEq82 hValLeOne19
    rw [e2, hSimplify5, hInvRatio] at hEst6
    have hOrderB5 : realValuation S.projectedUnitValuation (logDeriv2 D ((u 0 + u 1) / u 3)) ≤
        max (realValuation S.projectedUnitValuation (logDeriv2 D (u 1 / u 3))) (realValuation S.projectedUnitValuation (logDeriv2 D (u 0 / u 1))) := by
      have eg : (u 0 + u 1) / u 3 = u 1 / u 3 * (1 + u 0 / u 1) := by
        field_simp
        ring
      have hg : 1 + u 0 / u 1 ≠ 0 := by
        intro h0
        apply hb
        rw [eg, h0, mul_zero]
      have hValOnePlus : realValuation S.projectedUnitValuation (1 + u 0 / u 1) = realValuation S.projectedUnitValuation (u 0 / u 1) := by
        have e : 1 + u 0 / u 1 = (u 0 + u 1) / u 1 := by rw [add_div, div_self hu1, add_comm]
        rw [e, real_valuation_div, real_valuation_div, hValSum1Eq, hVal01Eq]
      rw [eg]
      exact (derivation_real_power_bound D _ hU hg).trans
        (max_le_max le_rfl (le_of_eq (derivation_real_normalized_bound D _ hValOnePlus)))
    have hSymbolEq4 : ArithmeticCore.DiophantineExamples.scaledPairSumHalfSymbol D (S.δ d) u =
        (u 0 + u 1) / u 3 * halfSymbol D (S.δ d) (u 1 / u 3) ((u 0 + u 1) / u 3) / u 1 := by
      unfold ArithmeticCore.DiophantineExamples.scaledPairSumHalfSymbol
      field_simp
    have hXZ : ArithmeticCore.DiophantineExamples.scaledPairSumHalfSymbol D (S.δ d) u + u 0 / u 3 * halfSymbol D S.δ0 (u 3 / u 1) (u 0 / u 1) / u 1 =
        ((u 0 + u 1) / u 3 * halfSymbol D (S.δ d) (u 1 / u 3) ((u 0 + u 1) / u 3) -
          u 1 / u 3 * -(u 0 / u 1) * halfSymbol D S.δ0 (u 3 / u 1) (u 0 / u 1)) / u 1 := by
      rw [hSymbolEq4]
      field_simp
      ring
    set X := ArithmeticCore.DiophantineExamples.scaledPairSumHalfSymbol D (S.δ d) u
    set Z := u 0 / u 3 * halfSymbol D S.δ0 (u 3 / u 1) (u 0 / u 1) / u 1
    set E := max (realValuation S.projectedUnitValuation (logDeriv2 D (u 1 / u 3))) (realValuation S.projectedUnitValuation (logDeriv2 D (u 0 / u 1))) /
      realMagnitudeHom (maxCoordValuation S.projectedUnitValuation u)
    have hSizeAddLe : realValuation S.projectedUnitValuation (X + Z) ≤ E := by
      rw [hXZ, real_valuation_div]
      refine (div_le_div_of_nonneg_right (hEst6.trans (mul_le_mul_of_nonneg_left
        (max_le (le_max_left _ _) hOrderB5) (real_valuation_nonneg _ _))) (hpos 1).le).trans (le_of_eq ?_)
      simp only [E]
      rw [real_valuation_div, hSizeThreeEqMax]
      exact div_mul_div_cancel_factor _ _ _ hVal1Ne
    have hx : realValuation S.projectedUnitValuation X ≤ max (realValuation S.projectedUnitValuation Z) E := by
      refine (real_valuation_difference_comparison S.projectedUnitValuation X Z).trans ?_
      rw [max_comm]
      exact max_le_max le_rfl hSizeAddLe
    have hz : realValuation S.projectedUnitValuation Z ≤ max (realValuation S.projectedUnitValuation X) E := by
      refine (real_valuation_difference_comparison S.projectedUnitValuation Z X).trans ?_
      rw [max_comm, add_comm]
      exact max_le_max le_rfl hSizeAddLe
    have rZ : realValuation S.projectedUnitValuation Z = realValuation S.projectedUnitValuation (halfSymbol D S.δ0 (u 3 / u 1) (u 0 / u 1)) /
        realMagnitudeHom (maxCoordValuation S.projectedUnitValuation u) := by
      simp only [Z]
      rw [real_valuation_div, real_valuation_mul, real_valuation_div, hVal01Eq, hSizeThreeEqMax]
      field_simp
    have hB : realValuation S.projectedUnitValuation (∏ i, u i) *
        realValuation S.projectedUnitValuation (halfSymbol D S.δ0 (u 3 / u 1) (u 0 / u 1)) ^ 7 / realMagnitudeHom (maxCoordValuation S.projectedUnitValuation u) ^ 4 =
        realValuation S.projectedUnitValuation (∏ i, u i) * realValuation S.projectedUnitValuation Z ^ 7 *
          realMagnitudeHom (maxCoordValuation S.projectedUnitValuation u) ^ 3 := by
      rw [rZ]
      field_simp
    have hENonneg : 0 ≤ E := div_nonneg ((real_valuation_nonneg _ _).trans (le_max_left _ _)) hNPos.le
    have hsa : realMagnitudeHom (pairMaxRatio S.projectedUnitValuation u) =
        realValuation S.projectedUnitValuation (u 1) / realMagnitudeHom (maxCoordValuation S.projectedUnitValuation u) := by
      rw [hs, hVal01Eq, hVal23Eq, max_self, max_self, min_eq_left hVal1Le3]
    have hMb : realValuation S.projectedUnitValuation (∏ i, u i) * E ^ 7 * realMagnitudeHom (maxCoordValuation S.projectedUnitValuation u) ^ 3 ≤
        max (realMagnitudeHom (pairMaxRatio S.projectedUnitValuation u) * realMagnitudeHom (ArithmeticCore.DiophantineExamples.pairValuationSup D S.projectedUnitValuation u))
          (realMagnitudeHom (ArithmeticCore.DiophantineExamples.pairValuationMax D S.projectedUnitValuation u)) := by
      simp only [E]
      rcases le_total (realValuation S.projectedUnitValuation (logDeriv2 D (u 1 / u 3))) (realValuation S.projectedUnitValuation (logDeriv2 D (u 0 / u 1)))
        with hle | hle
      · rw [max_eq_right hle]
        refine le_max_of_le_right (le_trans (le_of_eq ?_) hPP01Le)
        rw [hPP01Eq, hP, hVal01Eq, hVal23Eq, ← hSizeThreeEqMax]
        field_simp
      · rw [max_eq_left hle]
        refine le_max_of_le_left (le_trans (le_of_eq ?_)
          (mul_le_mul_of_nonneg_left hPP13Le2 hMagPos.le))
        rw [hPP13Eq, hP, hsa, hVal01Eq, hVal23Eq, ← hSizeThreeEqMax]
        field_simp
    have cl := real_normalized_product_estimate hP0 hNPos.le (real_valuation_nonneg _ _) (real_valuation_nonneg _ _)
      hx hz hMb
    rw [hB]
    have hRatioEq23 : realValuation S.projectedUnitValuation (u 0 + u 1) / realMagnitudeHom (maxCoordValuation S.projectedUnitValuation u) =
        realMagnitudeHom (pairMaxRatio S.projectedUnitValuation u) := by
      rw [hsa, hValSum1Eq]
    exact real_seventh_power_bound_mono he0 hMagAux hne' hMagPos hRatioEq23
      (mul_nonneg (mul_nonneg hP0 (pow_nonneg (real_valuation_nonneg _ _) 7))
        (pow_nonneg hNPos.le 3))
      (mul_nonneg (mul_nonneg hP0 (pow_nonneg (real_valuation_nonneg _ _) 7))
        (pow_nonneg hNPos.le 3)) cl.1 cl.2

namespace repaired_dim_eq_of_controlled_approx

theorem coord_max_comp_perm4 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    maxCoordValuation w (u ∘ σ) = maxCoordValuation w u := by
  unfold maxCoordValuation
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem derivation_comp_perm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) : pairValuationSup D w (u ∘ σ) = pairValuationSup D w u := by
  have hp : ∀ i j, pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
    intro i j; unfold pp; rw [coord_max_comp_perm4]; rfl
  unfold pairValuationSup
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [hp]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa [hp] using this

theorem matched_basic_comp_perm5 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (σ : Perm (Fin 4)) : ArithmeticCore.DiophantineExamples.NondegenerateSolution D (u ∘ σ) where
  eq := by simpa [Function.comp] using (Equiv.sum_comp σ u).trans hu.eq
  ne := fun i => hu.ne (σ i)
  off := fun i j hij => hu.off (σ i) (σ j) (σ.injective.ne hij)
  exists_nondegenerate_index := by
    obtain ⟨i, j, h⟩ := hu.exists_nondegenerate_index
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem generator_comp_perm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ : F → F)
    (g h : F) : halfSymbol D δ g h = - halfSymbol D δ h g := by
  unfold halfSymbol symbol
  rw [mul_comm h g]
  ring

theorem derivation_bound_comp_perm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ : F → F)
    (g : F) : halfSymbol D δ g g = 0 := by
  unfold halfSymbol symbol
  simp

theorem valuation_derivative_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hδ : IsApproximateDerivation2 2 w δ) : δ 0 = 0 := by
  have h := hδ.add 0 0
  simp only [add_zero, map_zero, max_self, mul_zero] at h
  have h' : δ 0 - δ 0 - δ 0 = 0 := (Valuation.zero_iff w).1 (le_antisymm h zero_le)
  linear_combination -h'

theorem valuation_log_derivative_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hδ : IsApproximateDerivation2 2 w δ) : w (δ 1) ≤ w 2 := by
  have h := hδ.mul 1 1
  have e : δ (1 * 1) - 1 * δ 1 - 1 * δ 1 = -δ 1 := by rw [mul_one]; ring
  rw [e, Valuation.map_neg, Valuation.map_one, mul_one, mul_one, Nat.cast_ofNat] at h
  exact h

theorem valuation_derivative_ratio_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hδ : IsApproximateDerivation2 2 w δ) : w (δ (-1)) ≤ w 2 := by
  have h := hδ.add 1 (-1)
  have e : δ (1 + -1) - δ 1 - δ (-1) = -(δ 1 + δ (-1)) := by
    rw [add_neg_cancel, valuation_derivative_bound w δ hδ]; ring
  rw [e, Valuation.map_neg, Valuation.map_neg, Valuation.map_one, max_self, mul_one,
    Nat.cast_ofNat] at h
  have e2 : δ (-1) = (δ 1 + δ (-1)) - δ 1 := by ring
  rw [e2]
  exact (Valuation.map_sub w _ _).trans (max_le h (valuation_log_derivative_bound w δ hδ))

theorem valuation_derivative_difference_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hδ : IsApproximateDerivation2 2 w δ) (y : F) : w (δ (-y) + δ y) ≤ w 2 * w y := by
  have h := hδ.mul (-1) y
  have e : δ (-1 * y) - -1 * δ y - y * δ (-1) = δ (-y) + δ y - y * δ (-1) := by
    rw [neg_one_mul]; ring
  rw [e, Valuation.map_neg, Valuation.map_one, one_mul, Nat.cast_ofNat] at h
  have h2 : w (y * δ (-1)) ≤ w 2 * w y := by
    rw [Valuation.map_mul, mul_comm]
    exact mul_le_mul_left (valuation_derivative_ratio_bound w δ hδ) _
  have e2 : δ (-y) + δ y = (δ (-y) + δ y - y * δ (-1)) + y * δ (-1) := by ring
  rw [e2]
  exact (Valuation.map_add w _ _).trans (max_le h h2)

theorem derivation_error_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : IsApproximateDerivation2 2 w δ) (h2 : (2 : F) ≠ 0) (g y : F)
    (hg : g ≠ 0) (hy : y ≠ 0) :
    w (halfSymbol D δ g (-y) - halfSymbol D δ g y) ≤ w (logDeriv2 D g) ∧ w (halfSymbol D δ g 1) ≤ w (logDeriv2 D g) := by
  have hTwoPos7 : (0 : Γ) < w 2 := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 h2)
  have hwy : (0 : Γ) < w y := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hy)
  constructor
  · have key : 2 * y * (halfSymbol D δ g (-y) - halfSymbol D δ g y) = (δ (-y) + δ y) * logDeriv2 D g := by
      unfold halfSymbol symbol logDeriv2
      rw [map_neg]
      field_simp
      ring
    have hk := congrArg w key
    rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_mul] at hk
    have hle : w 2 * w y * w (halfSymbol D δ g (-y) - halfSymbol D δ g y) ≤ w 2 * w y * w (logDeriv2 D g) := by
      rw [hk]
      exact mul_le_mul_left (valuation_derivative_difference_bound w δ hδ y) _
    exact (mul_le_mul_iff_right₀ (mul_pos hTwoPos7 hwy)).1 hle
  · have key : 2 * halfSymbol D δ g 1 = -(δ 1) * logDeriv2 D g := by
      unfold halfSymbol symbol logDeriv2
      rw [Derivation.map_one_eq_zero]
      field_simp
      ring
    have hk := congrArg w key
    rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_neg] at hk
    have hle : w 2 * w (halfSymbol D δ g 1) ≤ w 2 * w (logDeriv2 D g) := by
      rw [hk]
      exact mul_le_mul_left (valuation_log_derivative_bound w δ hδ) _
    exact (mul_le_mul_iff_right₀ hTwoPos7).1 hle

theorem derivation_error_comparison {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : IsApproximateDerivation2 2 w δ) (h2 : (2 : F) ≠ 0) (g h : F)
    (hg : g ≠ 0) (hh : h ≠ 0) (h1 : 1 + h ≠ 0) :
    w ((1 + h) * halfSymbol D δ g (1 + h) - h * halfSymbol D δ g h) ≤ max 1 (w h) * w (logDeriv2 D g) := by
  have hD : D (1 + h) = D h := by simp
  have hLinComb3 : (1 + h) * halfSymbol D δ g (1 + h) - h * halfSymbol D δ g h =
      -((δ (1 + h) - δ h) * logDeriv2 D g) / 2 := by
    unfold halfSymbol symbol logDeriv2
    rw [hD]
    field_simp
    ring
  have hTwoPos7 : w (2 : F) ≠ 0 := (Valuation.ne_zero_iff w).mpr h2
  have hSecondLt2 : w (δ 1) ≤ w (2 : F) := by
    have hm := hδ.mul 1 1
    have e : δ (1 * 1) - 1 * δ 1 - 1 * δ 1 = -δ 1 := by rw [mul_one, one_mul]; ring
    rw [e, Valuation.map_neg] at hm
    simpa using hm
  have hda : w (δ (1 + h) - δ 1 - δ h) ≤ w (2 : F) * max 1 (w h) := by
    have ha := hδ.add 1 h
    simpa using ha
  have hdiff : w (δ (1 + h) - δ h) ≤ w (2 : F) * max 1 (w h) := by
    have e : δ (1 + h) - δ h = δ 1 + (δ (1 + h) - δ 1 - δ h) := by ring
    rw [e]
    refine le_trans (Valuation.map_add w _ _) (max_le ?_ hda)
    exact le_trans hSecondLt2 (le_mul_of_one_le_right' (le_max_left _ _))
  rw [hLinComb3, Valuation.map_div, Valuation.map_neg, Valuation.map_mul]
  rw [div_le_iff₀ (zero_lt_iff.mpr hTwoPos7)]
  calc w (δ (1 + h) - δ h) * w (logDeriv2 D g) ≤ w (2 : F) * max 1 (w h) * w (logDeriv2 D g) :=
        by gcongr
    _ = max 1 (w h) * w (logDeriv2 D g) * w 2 := by rw [mul_assoc, mul_comm]

theorem derivation_error_max_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : IsApproximateDerivation2 2 w δ) (h2 : (2 : F) ≠ 0) (g x y : F)
    (hg : g ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) :
    w (halfSymbol D δ g (x * y) - halfSymbol D δ g x - halfSymbol D δ g y) ≤ w (logDeriv2 D g) := by
  have hE := hδ.mul x y
  have hcast : ((2 : ℕ) : F) = 2 := by norm_num
  rw [hcast] at hE
  have key : halfSymbol D δ g (x * y) - halfSymbol D δ g x - halfSymbol D δ g y =
      -((δ (x * y) - x * δ y - y * δ x) / (x * y)) * logDeriv2 D g / 2 := by
    unfold halfSymbol symbol logDeriv2
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  rw [key, map_div₀, map_mul, Valuation.map_neg, map_div₀, map_mul]
  have hwTwoLtOne : w 2 ≠ 0 := by simpa using h2
  have hxw : w x ≠ 0 := by simpa using hx
  have hyw : w y ≠ 0 := by simpa using hy
  have hb : w 2 * (w x * w y) ≠ 0 := mul_ne_zero hwTwoLtOne (mul_ne_zero hxw hyw)
  have hle : w (δ (x * y) - x * δ y - y * δ x) / (w 2 * (w x * w y)) ≤ 1 :=
    (div_le_one₀ (zero_lt_iff.mpr hb)).mpr hE
  calc w (δ (x * y) - x * δ y - y * δ x) / (w x * w y) * w (logDeriv2 D g) / w 2
      = w (δ (x * y) - x * δ y - y * δ x) / (w 2 * (w x * w y)) * w (logDeriv2 D g) := by
        field_simp
    _ ≤ 1 * w (logDeriv2 D g) := by gcongr
    _ = w (logDeriv2 D g) := one_mul _

theorem max_valuation_eq_of_sub_le2 {F : Type} [Field F] (w : Valuation F Γ) (A B : F) (e : Γ)
    (h : w (A - B) ≤ e) : max (w A) e = max (w B) e := by
  apply le_antisymm
  · refine max_le ?_ (le_max_right _ _)
    calc w A = w ((A - B) + B) := by rw [sub_add_cancel]
      _ ≤ max (w (A - B)) (w B) := w.map_add _ _
      _ ≤ max (w B) e := max_le (h.trans (le_max_right _ _)) (le_max_left _ _)
  · refine max_le ?_ (le_max_right _ _)
    calc w B = w (A - (A - B)) := by rw [sub_sub_cancel]
      _ ≤ max (w A) (w (A - B)) := w.map_sub _ _
      _ ≤ max (w A) e := max_le (le_max_left _ _) (h.trans (le_max_right _ _))

theorem seventh_power_bound_of_max_eq (P x y e E : Γ) (hxy : max x e = max y e) (hP : P * e ^ 7 ≤ E) :
    max E (P * x ^ 7) = max E (P * y ^ 7) := by
  have hm : Monotone fun z : Γ => P * z ^ 7 :=
    fun a b hab => by
      dsimp only; rw [mul_comm P, mul_comm P]; exact mul_le_mul_left (pow_le_pow_left' hab 7) P
  have key : ∀ z : Γ, max E (P * z ^ 7) = max E (P * max z e ^ 7) := by
    intro z
    rw [show P * max z e ^ 7 = max (P * z ^ 7) (P * e ^ 7) from hm.map_max,
      max_comm (P * z ^ 7), ← max_assoc, max_eq_left hP]
  rw [key x, key y, hxy]

theorem val_half_symbol_combination_le_log_deriv {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : IsApproximateDerivation2 2 w δ) (h2 : (2 : F) ≠ 0) (g t : F)
    (hg : g ≠ 0) (hRatioNe23 : t ≠ 0) (ht : w t < 1) (h1t : 1 - t ≠ 0) :
    w ((1 - t) * halfSymbol D δ g ((-1) * (g * (1 - t))) + t * halfSymbol D δ g (g * t)) ≤ w (logDeriv2 D g) := by
  have hwt : w t ≤ 1 := ht.le
  have hOneSubLe : w (1 - t) ≤ 1 := by
    calc w (1 - t) ≤ max (w 1) (w t) := w.map_sub _ _
      _ ≤ 1 := by rw [w.map_one]; exact max_le le_rfl hwt
  obtain ⟨hA1, hA2⟩ := derivation_error_bound D w δ hδ h2 g 1 hg one_ne_zero
  have a3 : w (halfSymbol D δ g (-1)) ≤ w (logDeriv2 D g) := by
    have := w.map_add_le hA1 hA2
    rwa [sub_add_cancel] at this
  have a1 := derivation_error_max_bound D w δ hδ h2 g (-1) (g * (1 - t)) hg (neg_ne_zero.mpr one_ne_zero)
    (mul_ne_zero hg h1t)
  have a2 := derivation_error_max_bound D w δ hδ h2 g g (1 - t) hg hg h1t
  have hMulLeftLe := derivation_error_comparison D w δ hδ h2 g (-t) hg (neg_ne_zero.mpr hRatioNe23)
    (by rwa [← sub_eq_add_neg])
  rw [← sub_eq_add_neg, Valuation.map_neg, max_eq_left hwt, one_mul] at hMulLeftLe
  have hHeightMul := (derivation_error_bound D w δ hδ h2 g t hg hRatioNe23).1
  have hJetBound := derivation_error_max_bound D w δ hδ h2 g g t hg hg hRatioNe23
  have hE : (1 - t) * halfSymbol D δ g ((-1) * (g * (1 - t))) + t * halfSymbol D δ g (g * t) =
      (1 - t) * ((halfSymbol D δ g ((-1) * (g * (1 - t))) - halfSymbol D δ g (-1) - halfSymbol D δ g (g * (1 - t)))
        + (halfSymbol D δ g (g * (1 - t)) - halfSymbol D δ g g - halfSymbol D δ g (1 - t)) + halfSymbol D δ g (-1))
      + ((1 - t) * halfSymbol D δ g (1 - t) - -t * halfSymbol D δ g (-t))
      - t * (halfSymbol D δ g (-t) - halfSymbol D δ g t) + t * (halfSymbol D δ g (g * t) - halfSymbol D δ g g - halfSymbol D δ g t) := by
    rw [derivation_bound_comp_perm]; ring
  rw [hE]
  refine w.map_add_le (w.map_sub_le (w.map_add_le ?_ hMulLeftLe) ?_) ?_
  · rw [w.map_mul]
    exact (mul_le_of_le_one_left' hOneSubLe).trans (w.map_add_le (w.map_add_le a1 a2) a3)
  · rw [w.map_mul]; exact (mul_le_of_le_one_left' hwt).trans hHeightMul
  · rw [w.map_mul]; exact (mul_le_of_le_one_left' hwt).trans hJetBound

theorem derivation_seventh_power_comparison {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : IsApproximateDerivation2 2 w δ) (h2 : (2 : F) ≠ 0) (v : Fin 4 → F)
    (hWitness : ArithmeticCore.DiophantineExamples.NondegenerateSolution D v) (hN : LocalConfiguration D w v) (h3 : w (v 3) = maxCoordValuation w v) :
    max (pairValuationSup D w v) (normalizedRankWeight D w δ (v ∘ Equiv.swap 0 2)) = max (pairValuationSup D w v) (symbolOrMinorSize D w δ v) := by
  have hNonzero := hWitness.ne
  have hSwapFirst := hNonzero 0
  have hv1 := hNonzero 1
  have hSumRel4 := hNonzero 2
  have hThirdPos2 := hNonzero 3
  have hThirdNe4 : w (v 3) ≠ 0 := (Valuation.ne_zero_iff w).mpr (hNonzero 3)
  have hV3Pos : 0 < w (v 3) := zero_lt_iff.mpr hThirdNe4
  have hle : ∀ i, w (v i) ≤ w (v 3) := fun i => by
    rw [h3]; exact Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
  have hBotZero : v 0 + v 1 ≠ 0 := hWitness.off 0 1 (by decide)
  have hg : v 1 / v 3 ≠ 0 := div_ne_zero (hNonzero 1) (hNonzero 3)
  have hRatioNe23 : (v 0 + v 1) / v 1 ≠ 0 := div_ne_zero hBotZero (hNonzero 1)
  have hwt : w ((v 0 + v 1) / v 1) < 1 := by
    rw [Valuation.map_div]
    exact (div_lt_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hNonzero 1)))).mpr hN.2.1
  have h1t : w (1 - (v 0 + v 1) / v 1) = 1 := w.map_one_sub_of_lt hwt
  have hOneSubNe : 1 - (v 0 + v 1) / v 1 ≠ 0 := by
    intro h; rw [h, map_zero] at h1t; exact zero_ne_one h1t
  have hy : v 0 / v 3 = (-1) * (v 1 / v 3 * (1 - (v 0 + v 1) / v 1)) := by
    field_simp; ring
  have hh : (v 0 + v 1) / v 3 = v 1 / v 3 * ((v 0 + v 1) / v 1) := by
    field_simp
  have hJetStep := val_half_symbol_combination_le_log_deriv D w δ hδ h2 (v 1 / v 3) ((v 0 + v 1) / v 1) hg hRatioNe23 hwt hOneSubNe
  rw [← hy, ← hh] at hJetStep
  have hmax := max_valuation_eq_of_sub_le2 w ((1 - (v 0 + v 1) / v 1) * halfSymbol D δ (v 1 / v 3) (v 0 / v 3))
    (-((v 0 + v 1) / v 1 * halfSymbol D δ (v 1 / v 3) ((v 0 + v 1) / v 3))) (w (logDeriv2 D (v 1 / v 3)))
    (by rwa [sub_neg_eq_add])
  rw [w.map_mul, h1t, one_mul, Valuation.map_neg] at hmax
  have e1 : (v ∘ Equiv.swap 0 2) 1 = v 1 := by simp [Equiv.swap_apply_of_ne_of_ne]
  have e2 : (v ∘ Equiv.swap 0 2) 2 = v 0 := by simp
  have hSimplify5 : (v ∘ Equiv.swap 0 2) 3 = v 3 := by simp [Equiv.swap_apply_of_ne_of_ne]
  have hProdPerm3 : ∏ i, (v ∘ Equiv.swap 0 2) i = ∏ i, v i := Equiv.prod_comp (Equiv.swap 0 2) v
  have hjk : normalizedRankWeight D w δ (v ∘ Equiv.swap 0 2) =
      w ((∏ i, v i) / v 3 ^ 4) * w (halfSymbol D δ (v 1 / v 3) (v 0 / v 3)) ^ 7 := by
    unfold normalizedRankWeight
    rw [hProdPerm3, coord_max_comp_perm4, ← h3, e1, e2, hSimplify5, w.map_mul, w.map_div, w.map_pow, w.map_pow,
      mul_div_right_comm]
  have hjs : symbolOrMinorSize D w δ v = w ((∏ i, v i) / v 3 ^ 4) *
      w ((v 0 + v 1) / v 1 * halfSymbol D δ (v 1 / v 3) ((v 0 + v 1) / v 3)) ^ 7 := by
    unfold symbolOrMinorSize scaledPairSumHalfSymbol
    rw [ite_cond_eq_true _ _ (eq_true hN), ← h3, ← w.map_pow (v 3), ← w.map_mul, ← w.map_pow,
      ← w.map_mul]
    congr 1
    field_simp
  have hP : w ((∏ i, v i) / v 3 ^ 4) * w (logDeriv2 D (v 1 / v 3)) ^ 7 ≤ pairValuationSup D w v := by
    have hLinComb3 : (∏ i, v i) / v 3 ^ 4 * logDeriv2 D (v 1 / v 3) ^ 7 =
        (v 0 / v 3) * (v 2 / v 3) * (v 1 * v 3 * logDeriv2 D (v 1 / v 3) ^ 7 / v 3 ^ 2) := by
      rw [Fin.prod_univ_four]; field_simp
    have h0 : w (v 0 / v 3) ≤ 1 := by rw [w.map_div]; exact (div_le_one₀ hV3Pos).mpr (hle 0)
    have h2' : w (v 2 / v 3) ≤ 1 := by rw [w.map_div]; exact (div_le_one₀ hV3Pos).mpr (hle 2)
    calc w ((∏ i, v i) / v 3 ^ 4) * w (logDeriv2 D (v 1 / v 3)) ^ 7
        = w (v 0 / v 3) * w (v 2 / v 3) * pp D w v 1 3 := by
          unfold pp
          rw [← h3, ← w.map_pow, ← w.map_mul, hLinComb3, w.map_mul, w.map_mul,
            w.map_div (v 1 * v 3 * logDeriv2 D (v 1 / v 3) ^ 7), w.map_pow]
      _ ≤ pp D w v 1 3 := mul_le_of_le_one_left' (mul_le_one' h0 h2')
      _ ≤ pairValuationSup D w v := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2)
          (Finset.mem_univ (1, 3))
  rw [hjk, hjs]
  exact seventh_power_bound_of_max_eq _ _ _ _ _ hmax hP

theorem derivation_permutation_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : IsApproximateDerivation2 2 w δ) (h2 : (2 : F) ≠ 0) (g h : F)
    (hg : g ≠ 0) (hh : h ≠ 0) (h1 : 1 + h ≠ 0) (hlt : w h < 1) :
    w (halfSymbol D δ g (-(1 + h))) ≤ max (w h * w (halfSymbol D δ g h)) (w (logDeriv2 D g)) := by
  obtain ⟨hA, -⟩ := derivation_error_bound D w δ hδ h2 g (1 + h) hg h1
  have hB := derivation_error_comparison D w δ hδ h2 g h hg hh h1
  rw [max_eq_left hlt.le, one_mul] at hB
  have hy : w (1 + h) = 1 := w.map_one_add_of_lt hlt
  have hJetOnePlusLe : w (halfSymbol D δ g (1 + h)) ≤ max (w h * w (halfSymbol D δ g h)) (w (logDeriv2 D g)) := by
    have e : (1 + h) * halfSymbol D δ g (1 + h) =
        ((1 + h) * halfSymbol D δ g (1 + h) - h * halfSymbol D δ g h) + h * halfSymbol D δ g h := by ring
    have hm := w.map_add ((1 + h) * halfSymbol D δ g (1 + h) - h * halfSymbol D δ g h) (h * halfSymbol D δ g h)
    rw [← e, w.map_mul, hy, one_mul, w.map_mul h] at hm
    exact hm.trans (max_le (hB.trans (le_max_right _ _)) (le_max_left _ _))
  have e2 : halfSymbol D δ g (-(1 + h)) =
      (halfSymbol D δ g (-(1 + h)) - halfSymbol D δ g (1 + h)) + halfSymbol D δ g (1 + h) := by ring
  rw [e2]
  exact (w.map_add _ _).trans (max_le (hA.trans (le_max_right _ _)) hJetOnePlusLe)

theorem derivation_error_case_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : IsApproximateDerivation2 2 w δ) (h2 : (2 : F) ≠ 0) (v : Fin 4 → F)
    (hWitness : ArithmeticCore.DiophantineExamples.NondegenerateSolution D v) (hN : LocalConfiguration D w v) (h3 : w (v 3) = maxCoordValuation w v) :
    normalizedRankWeight D w δ v ≤ max (pairValuationSup D w v) (symbolOrMinorSize D w δ v) := by
  have hNonzero := hWitness.ne
  have hsum : v 0 + v 1 + v 2 + v 3 = 0 := by simpa [Fin.sum_univ_four] using hWitness.eq
  have hle : ∀ i, w (v i) ≤ maxCoordValuation w v := fun i =>
    Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
  have hn : maxCoordValuation w v ≠ 0 := by rw [← h3]; exact (Valuation.ne_zero_iff w).2 (hNonzero 3)
  have hpos : ∀ k : ℕ, 0 < maxCoordValuation w v ^ k := fun k => zero_lt_iff.2 (pow_ne_zero k hn)
  have hBotZero : v 0 + v 1 ≠ 0 := hWitness.off 0 1 (by decide)
  set h := (v 0 + v 1) / v 3 with hExpansion
  set g := v 1 / v 3 with mul_div_identity
  have hh : h ≠ 0 := div_ne_zero hBotZero (hNonzero 3)
  have hg : g ≠ 0 := div_ne_zero (hNonzero 1) (hNonzero 3)
  have heq : v 2 / v 3 = -(1 + h) := by
    rw [hExpansion]; field_simp [hNonzero 3]; linear_combination hsum
  have h1 : 1 + h ≠ 0 := by
    intro h0; apply div_ne_zero (hNonzero 2) (hNonzero 3); rw [heq, h0, neg_zero]
  have hlt : w h < 1 := by
    rw [hExpansion, w.map_div, div_lt_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (hNonzero 3)))]
    exact hN.2.2
  have hIndexJ := derivation_permutation_estimate D w δ hδ h2 g h hg hh h1 hlt
  set P := ∏ i, v i with prod_four_eq
  unfold normalizedRankWeight
  rw [← mul_div_identity, heq, div_le_iff₀ (hpos 4)]
  rcases le_max_iff.1 hIndexJ with hLeLeft | hbAux4
  ·
    have hPairEq : scaledPairSumHalfSymbol D δ v = h * halfSymbol D δ g h / v 1 := by
      unfold scaledPairSumHalfSymbol; rw [← mul_div_identity, hExpansion]; ring
    have hjs : symbolOrMinorSize D w δ v = w (P * (h * halfSymbol D δ g h / v 1) ^ 7) * maxCoordValuation w v ^ 3 := by
      unfold symbolOrMinorSize; rw [if_pos hN, hPairEq]
    have e1 : P * (h * halfSymbol D δ g h) ^ 7 = P * (h * halfSymbol D δ g h / v 1) ^ 7 * v 1 ^ 7 := by
      field_simp [hNonzero 1]
    calc w (P * halfSymbol D δ g (-(1 + h)) ^ 7) = w P * w (halfSymbol D δ g (-(1 + h))) ^ 7 := by
          rw [w.map_mul, w.map_pow]
      _ ≤ w P * (w h * w (halfSymbol D δ g h)) ^ 7 :=
          mul_le_mul_right (pow_le_pow_left₀ zero_le hLeLeft 7) _
      _ = w (P * (h * halfSymbol D δ g h / v 1) ^ 7) * w (v 1) ^ 7 := by
          rw [← w.map_mul h, ← w.map_pow, ← w.map_mul, e1, w.map_mul, w.map_pow]
      _ ≤ w (P * (h * halfSymbol D δ g h / v 1) ^ 7) * maxCoordValuation w v ^ 7 :=
          mul_le_mul_right (pow_le_pow_left₀ zero_le (hle 1) 7) _
      _ = symbolOrMinorSize D w δ v * maxCoordValuation w v ^ 4 := by rw [hjs, mul_assoc, ← pow_add]
      _ ≤ max (pairValuationSup D w v) (symbolOrMinorSize D w δ v) * maxCoordValuation w v ^ 4 := mul_le_mul_left (le_max_right _ _) _
  ·
    have hpp : pp D w v 1 3 ≤ pairValuationSup D w v :=
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (1, 3))
    have hProdEq58 : pp D w v 1 3 * maxCoordValuation w v ^ 4 = w (v 1) * w (v 3) * w (logDeriv2 D g) ^ 7 * maxCoordValuation w v ^ 2 := by
      unfold pp
      rw [← mul_div_identity, w.map_mul, w.map_mul, w.map_pow, div_mul_eq_mul_div, mul_div_assoc]
      have : maxCoordValuation w v ^ 4 / maxCoordValuation w v ^ 2 = maxCoordValuation w v ^ 2 := by
        rw [div_eq_iff (pow_ne_zero 2 hn), ← pow_add]
      rw [this]
    calc w (P * halfSymbol D δ g (-(1 + h)) ^ 7) = w P * w (halfSymbol D δ g (-(1 + h))) ^ 7 := by
          rw [w.map_mul, w.map_pow]
      _ ≤ w P * w (logDeriv2 D g) ^ 7 := mul_le_mul_right (pow_le_pow_left₀ zero_le hbAux4 7) _
      _ = w (v 1) * w (v 3) * w (logDeriv2 D g) ^ 7 * (w (v 0) * w (v 2)) := by
          rw [prod_four_eq, Fin.prod_univ_four, w.map_mul, w.map_mul, w.map_mul]; ac_rfl
      _ ≤ w (v 1) * w (v 3) * w (logDeriv2 D g) ^ 7 * (maxCoordValuation w v * maxCoordValuation w v) :=
          mul_le_mul_right (mul_le_mul' (hle 0) (hle 2)) _
      _ = pp D w v 1 3 * maxCoordValuation w v ^ 4 := by rw [hProdEq58, sq]
      _ ≤ max (pairValuationSup D w v) (symbolOrMinorSize D w δ v) * maxCoordValuation w v ^ 4 :=
          mul_le_mul_left (hpp.trans (le_max_left _ _)) _

theorem valuation_sub_le_of_le {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {M : Γ}
    (h1 : w (x - y) ≤ M) (h2 : w y ≤ M) : w x ≤ M := by
  have := w.map_add_le h1 h2
  simpa using this

theorem valuation_sub_le_trans {F : Type} [Field F] (w : Valuation F Γ) {a b c : F} {M : Γ}
    (ha : w a ≤ M) (hb : w b ≤ M) (hc : w c ≤ M) : w (a + b + c) ≤ M :=
  w.map_add_le (w.map_add_le ha hb) hc

theorem valuation_div_bound {F : Type} [Field F] (w : Valuation F Γ) {x y : F} (hy : y ≠ 0)
    (h : w x ≤ w y) : w (x / y) ≤ 1 := by
  have hy' : w y ≠ 0 := (Valuation.ne_zero_iff w).mpr hy
  rw [map_div₀, div_eq_mul_inv]
  calc w x * (w y)⁻¹ ≤ w y * (w y)⁻¹ := by gcongr
    _ = 1 := mul_inv_cancel₀ hy'

theorem valuation_mul_constant {F : Type} [Field F] (w : Valuation F Γ) (x c : F) (hc : w c ≤ 1) :
    w (x * c) ≤ w x := by
  rw [map_mul]
  exact mul_le_of_le_one_right' hc

theorem valuation_product_difference_bound {F : Type} [Field F] (w : Valuation F Γ) (P x y : F)
    (h : w x ≤ w y) : w (P * x ^ 7) ≤ w (P * y ^ 7) := by
  rw [map_mul, map_mul, map_pow, map_pow]
  gcongr

theorem derivation_difference_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : IsApproximateDerivation2 2 w δ) (h2 : (2 : F) ≠ 0) (g h : F)
    (hg : g ≠ 0) (hh : h ≠ 0) (h1 : 1 + h ≠ 0) (hlt : w h < 1) :
    w (halfSymbol D δ g (-(1 + h))) ≤ max (w (h * halfSymbol D δ g h)) (w (logDeriv2 D g)) := by
  have hA := (derivation_error_bound D w δ hδ h2 g (1 + h) hg h1).1
  have hB := derivation_error_comparison D w δ hδ h2 g h hg hh h1
  rw [max_eq_left hlt.le, one_mul] at hB
  have hu : w (1 + h) = 1 := Valuation.map_one_add_of_lt w hlt
  have e1 : w (halfSymbol D δ g (1 + h)) ≤ max (w (h * halfSymbol D δ g h)) (w (logDeriv2 D g)) := by
    have := valuation_sub_le_of_le w (x := (1 + h) * halfSymbol D δ g (1 + h)) (y := h * halfSymbol D δ g h)
      (hB.trans (le_max_right _ _)) (le_max_left _ _)
    rwa [map_mul, hu, one_mul] at this
  exact valuation_sub_le_of_le w (hA.trans (le_max_right _ _)) e1

theorem derivation_product_difference_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : IsApproximateDerivation2 2 w δ) (h2 : (2 : F) ≠ 0) (g h : F)
    (hg : g ≠ 0) (hh : h ≠ 0) (ht : w (h / g) < 1) :
    w (halfSymbol D δ h (-(g * (1 - h / g)))) ≤ max (w (halfSymbol D δ g h)) (w (logDeriv2 D h)) := by
  set M := max (w (halfSymbol D δ g h)) (w (logDeriv2 D h)) with hMDef
  set t := h / g with htDef2
  have hM : w (logDeriv2 D h) ≤ M := le_max_right _ _
  have hIndexJ : w (halfSymbol D δ h g) ≤ M := by
    rw [generator_comp_perm, Valuation.map_neg]
    exact le_max_left _ _
  have hRatioNe23 : t ≠ 0 := div_ne_zero hh hg
  have hnt : w (-t) < 1 := by rwa [Valuation.map_neg]
  have hu : w (1 + -t) = 1 := Valuation.map_one_add_of_lt w hnt
  have h1t : 1 + -t ≠ 0 := by
    intro e
    rw [e, map_zero] at hu
    exact zero_ne_one hu
  have hOneSubTNe : 1 - t ≠ 0 := by rwa [sub_eq_add_neg]
  have hRankInvLe : w (halfSymbol D δ h g⁻¹) ≤ M := by
    have c := derivation_error_max_bound D w δ hδ h2 h g g⁻¹ hh hg (inv_ne_zero hg)
    rw [mul_inv_cancel₀ hg] at c
    have a1 := (derivation_error_bound D w δ hδ h2 h 1 hh one_ne_zero).2
    have e : halfSymbol D δ h g⁻¹ =
        halfSymbol D δ h 1 - halfSymbol D δ h g - (halfSymbol D δ h 1 - halfSymbol D δ h g - halfSymbol D δ h g⁻¹) := by ring
    rw [e]
    exact w.map_sub_le (w.map_sub_le (a1.trans hM) hIndexJ) (c.trans hM)
  have eT : w (halfSymbol D δ h t) ≤ M := by
    have c := derivation_error_max_bound D w δ hδ h2 h h g⁻¹ hh hh (inv_ne_zero hg)
    rw [derivation_bound_comp_perm, sub_zero, ← div_eq_mul_inv] at c
    exact valuation_sub_le_of_le w (c.trans hM) hRankInvLe
  have hRankNegLe : w (halfSymbol D δ h (-t)) ≤ M :=
    valuation_sub_le_of_le w (((derivation_error_bound D w δ hδ h2 h t hh hRatioNe23).1).trans hM) eT
  have hRankOneSubLe : w (halfSymbol D δ h (1 + -t)) ≤ M := by
    have b := derivation_error_comparison D w δ hδ h2 h (-t) hh (neg_ne_zero.mpr hRatioNe23) h1t
    rw [max_eq_left hnt.le, one_mul] at b
    have hy : w (-t * halfSymbol D δ h (-t)) ≤ M := by
      rw [map_mul]
      exact (mul_le_of_le_one_left' hnt.le).trans hRankNegLe
    have := valuation_sub_le_of_le w (b.trans hM) hy
    rwa [map_mul, hu, one_mul] at this
  have hJetLeM : w (halfSymbol D δ h (g * (1 - t))) ≤ M := by
    have c := derivation_error_max_bound D w δ hδ h2 h g (1 - t) hh hg hOneSubTNe
    have e : halfSymbol D δ h (g * (1 - t)) = (halfSymbol D δ h (g * (1 - t)) - halfSymbol D δ h g - halfSymbol D δ h (1 - t)) +
        halfSymbol D δ h g + halfSymbol D δ h (1 - t) := by ring
    rw [e]
    refine valuation_sub_le_trans w (c.trans hM) hIndexJ ?_
    rwa [sub_eq_add_neg]
  exact valuation_sub_le_of_le w
    (((derivation_error_bound D w δ hδ h2 h (g * (1 - t)) hh (mul_ne_zero hg hOneSubTNe)).1).trans hM) hJetLeM

theorem derivation_quotient_difference_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : IsApproximateDerivation2 2 w δ) (h2 : (2 : F) ≠ 0) (v : Fin 4 → F)
    (hWitness : ArithmeticCore.DiophantineExamples.NondegenerateSolution D v) (hN : LocalConfiguration D w v) (h3 : w (v 3) = maxCoordValuation w v) :
    normalizedRankWeight D w δ (v ∘ Equiv.swap 0 1) ≤ max (pairValuationSup D w v) (symbolOrMinorSize D w δ v) := by
  have hThirdNe4 : v 3 ≠ 0 := hWitness.ne 3
  have hValEq61 : v 1 ≠ 0 := hWitness.ne 1
  have hFirstLe11 : v 0 ≠ 0 := hWitness.ne 0
  have hSecondNe5 : v 2 ≠ 0 := hWitness.ne 2
  have hBotZero : v 0 + v 1 ≠ 0 := hWitness.off 0 1 (by decide)
  have hsum : v 0 + v 1 + v 2 + v 3 = 0 := by simpa [Fin.sum_univ_four] using hWitness.eq
  have hN' := hN
  unfold LocalConfiguration at hN'
  obtain ⟨-, hb1, hSumLe65⟩ := hN'
  have hle : ∀ i, w (v i) ≤ w (v 3) := fun i => by
    rw [h3]
    exact Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
  have q0 : w (v 0 / v 3) ≤ 1 := valuation_div_bound w hThirdNe4 (hle 0)
  have hRatio1Le : w (v 1 / v 3) ≤ 1 := valuation_div_bound w hThirdNe4 (hle 1)
  have hRatio2Le : w (v 2 / v 3) ≤ 1 := valuation_div_bound w hThirdNe4 (hle 2)
  have hep : ∀ i j, pp D w v i j ≤ pairValuationSup D w v := fun i j =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (i, j))
  have hpp : ∀ i j, pp D w v i j = w (v i * v j * logDeriv2 D (v i / v j) ^ 7 / v 3 ^ 2) := by
    intro i j
    unfold pp
    rw [← h3, ← map_pow, ← map_div₀]
  set P : F := v 0 * v 1 * v 2 * v 3 / v 3 ^ 4 with hP
  set h : F := (v 0 + v 1) / v 3 with hDef2
  set g : F := v 1 / v 3 with hgDef
  have hHNe : h ≠ 0 := div_ne_zero hBotZero hThirdNe4
  have hg0 : g ≠ 0 := div_ne_zero hValEq61 hThirdNe4
  have hHLtOne : w h < 1 := by
    rw [hDef2, map_div₀]
    have hThirdPos2 : (0 : Γ) < w (v 3) := by
      rw [zero_lt_iff]
      exact (Valuation.ne_zero_iff w).mpr hThirdNe4
    exact (div_lt_one₀ hThirdPos2).mpr hSumLe65
  have hRatioLtOne : w (h / g) < 1 := by
    have e : h / g = (v 0 + v 1) / v 1 := by
      rw [hDef2, hgDef]
      field_simp
    rw [e, map_div₀]
    have hv1 : (0 : Γ) < w (v 1) := by
      rw [zero_lt_iff]
      exact (Valuation.ne_zero_iff w).mpr hValEq61
    exact (div_lt_one₀ hv1).mpr hb1
  have hk : v 2 / v 3 = -(1 + h) := by
    have e : v 2 = -(v 3 + (v 0 + v 1)) := by linear_combination hsum
    rw [e, hDef2, neg_div, add_div, div_self hThirdNe4]
  have hg' : v 0 / v 3 = -(g * (1 - h / g)) := by
    rw [hDef2, hgDef]
    field_simp
    ring
  have hOnePlusNe : 1 + h ≠ 0 := by
    rw [← neg_ne_zero, ← hk]
    exact div_ne_zero hSecondNe5 hThirdNe4
  have hX : w (halfSymbol D δ (v 0 / v 3) (v 2 / v 3)) ≤
      max (w (h * halfSymbol D δ g h)) (max (w (D h)) (w (logDeriv2 D (v 0 / v 3)))) := by
    have s1 := derivation_difference_estimate D w δ hδ h2 (v 0 / v 3) h (div_ne_zero hFirstLe11 hThirdNe4) hHNe hOnePlusNe hHLtOne
    rw [← hk] at s1
    have s2 := derivation_product_difference_bound D w δ hδ h2 g h hg0 hHNe hRatioLtOne
    rw [← hg'] at s2
    have hBound161 : w (h * halfSymbol D δ (v 0 / v 3) h) ≤ max (w (h * halfSymbol D δ g h)) (w (D h)) := by
      have hDerivSum2 : D h = h * logDeriv2 D h := by
        unfold logDeriv2
        field_simp
      rw [map_mul, generator_comp_perm, Valuation.map_neg, hDerivSum2, map_mul, map_mul]
      rcases le_max_iff.mp s2 with c | c
      · exact le_max_of_le_left (by gcongr)
      · exact le_max_of_le_right (by gcongr)
    refine s1.trans (max_le ?_ (le_max_of_le_right (le_max_right _ _)))
    exact hBound161.trans (max_le (le_max_left _ _) (le_max_of_le_right (le_max_left _ _)))
  have hDHLe : w (D h) ≤
      max (w (v 0 / v 3 * logDeriv2 D (v 0 / v 3))) (w (v 1 / v 3 * logDeriv2 D (v 1 / v 3))) := by
    have e : D h = v 0 / v 3 * logDeriv2 D (v 0 / v 3) + v 1 / v 3 * logDeriv2 D (v 1 / v 3) := by
      unfold logDeriv2
      rw [hDef2, add_div, map_add]
      field_simp
    rw [e]
    exact w.map_add _ _
  have hjk : normalizedRankWeight D w δ (v ∘ Equiv.swap 0 1) = w (P * halfSymbol D δ (v 0 / v 3) (v 2 / v 3) ^ 7) := by
    have s0 : (Equiv.swap (0 : Fin 4) 1) 0 = 1 := by decide
    have s1 : (Equiv.swap (0 : Fin 4) 1) 1 = 0 := by decide
    have s2 : (Equiv.swap (0 : Fin 4) 1) 2 = 2 := by decide
    have hBound161 : (Equiv.swap (0 : Fin 4) 1) 3 = 3 := by decide
    unfold normalizedRankWeight
    rw [coord_max_comp_perm4, ← h3, ← map_pow, ← map_div₀]
    simp only [Function.comp_apply, s0, s1, s2, hBound161, Fin.prod_univ_four]
    congr 1
    rw [hP]
    field_simp
  have hjs : symbolOrMinorSize D w δ v = w (v 0 * v 1 * v 2 * v 3 * scaledPairSumHalfSymbol D δ v ^ 7 * v 3 ^ 3) := by
    unfold symbolOrMinorSize
    simp only [hN, ↓reduceIte]
    rw [← h3, ← map_pow, ← map_mul, Fin.prod_univ_four]
  rw [hjk, hjs]
  have c1 : w (P * (h * halfSymbol D δ g h) ^ 7) ≤ w (v 0 * v 1 * v 2 * v 3 * scaledPairSumHalfSymbol D δ v ^ 7 * v 3 ^ 3) := by
    have e : P * (h * halfSymbol D δ g h) ^ 7 =
        v 0 * v 1 * v 2 * v 3 * scaledPairSumHalfSymbol D δ v ^ 7 * v 3 ^ 3 * (v 1 / v 3) ^ 7 := by
      unfold scaledPairSumHalfSymbol
      rw [hP, hDef2, hgDef]
      field_simp
    rw [e]
    exact valuation_mul_constant w _ _ (by rw [map_pow]; exact pow_le_one' hRatio1Le 7)
  have hFineThree : w (P * logDeriv2 D (v 0 / v 3) ^ 7) ≤ pairValuationSup D w v := by
    have e : P * logDeriv2 D (v 0 / v 3) ^ 7 =
        v 0 * v 3 * logDeriv2 D (v 0 / v 3) ^ 7 / v 3 ^ 2 * (v 1 / v 3 * (v 2 / v 3)) := by
      rw [hP]
      field_simp
    rw [e]
    refine (valuation_mul_constant w _ _ ?_).trans ((hpp 0 3).symm.le.trans (hep 0 3))
    rw [map_mul]
    exact mul_le_one' hRatio1Le hRatio2Le
  have hTerm0Le : w (P * (v 0 / v 3 * logDeriv2 D (v 0 / v 3)) ^ 7) ≤ pairValuationSup D w v := by
    have e : P * (v 0 / v 3 * logDeriv2 D (v 0 / v 3)) ^ 7 =
        v 0 * v 3 * logDeriv2 D (v 0 / v 3) ^ 7 / v 3 ^ 2 *
          (v 1 / v 3 * (v 2 / v 3) * (v 0 / v 3) ^ 7) := by
      rw [hP]
      field_simp
    rw [e]
    refine (valuation_mul_constant w _ _ ?_).trans ((hpp 0 3).symm.le.trans (hep 0 3))
    rw [map_mul, map_mul, map_pow]
    exact mul_le_one' (mul_le_one' hRatio1Le hRatio2Le) (pow_le_one' q0 7)
  have hTerm1Le : w (P * (v 1 / v 3 * logDeriv2 D (v 1 / v 3)) ^ 7) ≤ pairValuationSup D w v := by
    have e : P * (v 1 / v 3 * logDeriv2 D (v 1 / v 3)) ^ 7 =
        v 1 * v 3 * logDeriv2 D (v 1 / v 3) ^ 7 / v 3 ^ 2 *
          (v 0 / v 3 * (v 2 / v 3) * (v 1 / v 3) ^ 7) := by
      rw [hP]
      field_simp
    rw [e]
    refine (valuation_mul_constant w _ _ ?_).trans ((hpp 1 3).symm.le.trans (hep 1 3))
    rw [map_mul, map_mul, map_pow]
    exact mul_le_one' (mul_le_one' q0 hRatio2Le) (pow_le_one' hRatio1Le 7)
  rcases le_max_iff.mp hX with c | c
  · exact le_max_of_le_right ((valuation_product_difference_bound w P _ _ c).trans c1)
  rcases le_max_iff.mp c with c | c
  · rcases le_max_iff.mp (c.trans hDHLe) with c' | c'
    · exact le_max_of_le_left ((valuation_product_difference_bound w P _ _ c').trans hTerm0Le)
    · exact le_max_of_le_left ((valuation_product_difference_bound w P _ _ c').trans hTerm1Le)
  · exact le_max_of_le_left ((valuation_product_difference_bound w P _ _ c).trans hFineThree)

theorem derivation_normalization_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hδ : IsApproximateDerivation2 2 w δ)
    (h2 : (2 : F) ≠ 0) (g k x r : F) (hg : g ≠ 0) (hk : k ≠ 0) (hx : x ≠ 0) (hr : r ≠ 0)
    (hxr : x * r = 1) :
    w (halfSymbol D δ (g * r) (k * r) - (halfSymbol D δ g k - halfSymbol D δ g x - halfSymbol D δ x k)) ≤
      max (max (w (logDeriv2 D (g * r))) (w (logDeriv2 D k))) (max (w (logDeriv2 D r)) (w (logDeriv2 D g))) := by
  have hgr : g * r ≠ 0 := mul_ne_zero hg hr
  have e1 := derivation_error_max_bound D w δ hδ h2 (g * r) k r hgr hk hr
  have e2 := derivation_error_max_bound D w δ hδ h2 k g r hk hg hr
  have hSimplify5 := derivation_error_max_bound D w δ hδ h2 r g r hr hg hr
  have hProdEq58 := derivation_error_max_bound D w δ hδ h2 g x r hg hx hr
  have hJetBoundK := derivation_error_max_bound D w δ hδ h2 k x r hk hx hr
  have hMulLeftLe := (derivation_error_bound D w δ hδ h2 g 1 hg one_ne_zero).2
  have hHeightMul := (derivation_error_bound D w δ hδ h2 k 1 hk one_ne_zero).2
  rw [hxr] at hProdEq58 hJetBoundK
  have key : halfSymbol D δ (g * r) (k * r) - (halfSymbol D δ g k - halfSymbol D δ g x - halfSymbol D δ x k) =
      (halfSymbol D δ (g * r) (k * r) - halfSymbol D δ (g * r) k - halfSymbol D δ (g * r) r)
      - (halfSymbol D δ k (g * r) - halfSymbol D δ k g - halfSymbol D δ k r)
      + (halfSymbol D δ k 1 - halfSymbol D δ k x - halfSymbol D δ k r)
      - (halfSymbol D δ r (g * r) - halfSymbol D δ r g - halfSymbol D δ r r)
      - (halfSymbol D δ g 1 - halfSymbol D δ g x - halfSymbol D δ g r) + halfSymbol D δ g 1 - halfSymbol D δ k 1 := by
    have s1 := generator_comp_perm D δ (g * r) k
    have s2 := generator_comp_perm D δ (g * r) r
    have hBound161 := generator_comp_perm D δ k g
    have hJetIdentK := generator_comp_perm D δ k x
    have hDiffBound13 := derivation_bound_comp_perm D δ r
    have hJetIdentR := generator_comp_perm D δ r g
    linear_combination s1 + s2 - hJetIdentR - hBound161 + hJetIdentK - hDiffBound13
  rw [key]
  refine w.map_sub_le (w.map_add_le (w.map_sub_le (w.map_sub_le (w.map_add_le
    (w.map_sub_le ?_ ?_) ?_) ?_) ?_) ?_) ?_
  · exact e1.trans (le_max_of_le_left (le_max_left _ _))
  · exact e2.trans (le_max_of_le_left (le_max_right _ _))
  · exact hJetBoundK.trans (le_max_of_le_left (le_max_right _ _))
  · exact hSimplify5.trans (le_max_of_le_right (le_max_left _ _))
  · exact hProdEq58.trans (le_max_of_le_right (le_max_right _ _))
  · exact hMulLeftLe.trans (le_max_of_le_right (le_max_right _ _))
  · exact hHeightMul.trans (le_max_of_le_left (le_max_right _ _))

theorem mul_div_fourth_le_div_sq (X Y N : Γ) (hN : N ≠ 0) (hY : Y ≤ N ^ 2) :
    X * Y / N ^ 4 ≤ X / N ^ 2 := by
  calc X * Y / N ^ 4 ≤ X * N ^ 2 / N ^ 4 := by
        simp only [div_eq_mul_inv]
        exact mul_le_mul' (mul_le_mul' le_rfl hY) le_rfl
    _ = X / N ^ 2 := by
        rw [show N ^ 4 = N ^ 2 * N ^ 2 by rw [← pow_add],
          mul_div_mul_right _ _ (pow_ne_zero 2 hN)]

theorem derivation_fourth_power_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (hWitness : ArithmeticCore.DiophantineExamples.NondegenerateSolution D v)
    (i j a b : Fin 4) (hp : ∏ l, v l = v i * v j * (v a * v b)) :
    w (∏ l, v l) * w (logDeriv2 D (v i / v j)) ^ 7 / maxCoordValuation w v ^ 4 ≤ pairValuationSup D w v := by
  have hle : ∀ l, w (v l) ≤ maxCoordValuation w v := fun l =>
    Finset.le_sup (f := fun l => w (v l)) (Finset.mem_univ l)
  have hN : maxCoordValuation w v ≠ 0 := by
    intro h
    have h0 := hle 0
    rw [h] at h0
    exact hWitness.ne 0 ((Valuation.zero_iff w).1 (le_antisymm h0 zero_le))
  have hab : w (v a * v b) ≤ maxCoordValuation w v ^ 2 := by
    rw [map_mul, sq]
    exact mul_le_mul' (hle a) (hle b)
  have h1 : w (∏ l, v l) * w (logDeriv2 D (v i / v j)) ^ 7 / maxCoordValuation w v ^ 4 ≤ pp D w v i j := by
    unfold pp
    have hq : w (∏ l, v l) * w (logDeriv2 D (v i / v j)) ^ 7 =
        w (v i * v j * logDeriv2 D (v i / v j) ^ 7) * w (v a * v b) := by
      rw [hp]
      simp only [map_mul, map_pow]
      ac_rfl
    rw [hq]
    exact mul_div_fourth_le_div_sq _ _ _ hN hab
  exact h1.trans (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2)
    (Finset.mem_univ (i, j)))

theorem derivation_normalized_product_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : IsApproximateDerivation2 2 w δ) (h2 : (2 : F) ≠ 0) (v : Fin 4 → F)
    (hWitness : ArithmeticCore.DiophantineExamples.NondegenerateSolution D v) :
    normalizedRankWeight D w δ (v ∘ Equiv.swap 0 3) ≤ max (pairValuationSup D w v) (max (normalizedRankWeight D w δ v)
      (max (normalizedRankWeight D w δ (v ∘ Equiv.swap 0 1)) (normalizedRankWeight D w δ (v ∘ Equiv.swap 0 2)))) := by
  have hNonzero := hWitness.ne
  have h0 := hNonzero 0
  have h3 := hNonzero 3
  have e1 : v 1 / v 0 = v 1 / v 3 * (v 3 / v 0) := by field_simp
  have e2 : v 2 / v 0 = v 2 / v 3 * (v 3 / v 0) := by field_simp
  have hxr : v 0 / v 3 * (v 3 / v 0) = 1 := by field_simp
  have hS := derivation_normalization_estimate D w δ hδ h2 (v 1 / v 3) (v 2 / v 3) (v 0 / v 3) (v 3 / v 0)
    (div_ne_zero (hNonzero 1) h3) (div_ne_zero (hNonzero 2) h3) (div_ne_zero h0 h3) (div_ne_zero h3 h0) hxr
  rw [← e1, ← e2] at hS
  set A := w (∏ l, v l)
  set N := maxCoordValuation w v
  let f : Γ → Γ := fun t => A * t ^ 7 / N ^ 4
  have hf : Monotone f := fun s t hst => by
    simp only [f, div_eq_mul_inv]
    exact mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' hst 7)) le_rfl
  have hjk : ∀ (σ : Perm (Fin 4)) (y : F),
      halfSymbol D δ ((v ∘ σ) 1 / (v ∘ σ) 3) ((v ∘ σ) 2 / (v ∘ σ) 3) = y →
      normalizedRankWeight D w δ (v ∘ σ) = f (w y) := by
    intro σ y hy
    unfold normalizedRankWeight
    rw [hy, coord_max_comp_perm4, map_mul, map_pow]
    simp only [f, A, N]
    rw [show ∏ i, (v ∘ σ) i = ∏ i, v i from Equiv.prod_comp σ v]
  have hJThree := hjk (Equiv.swap 0 3) (halfSymbol D δ (v 1 / v 0) (v 2 / v 0)) (by
    simp [Function.comp, Equiv.swap_apply_def])
  have jetVal := hjk 1 (halfSymbol D δ (v 1 / v 3) (v 2 / v 3)) (by simp)
  have hJOne := hjk (Equiv.swap 0 1) (halfSymbol D δ (v 0 / v 3) (v 2 / v 3)) (by
    simp [Function.comp, Equiv.swap_apply_def])
  have hJTwo := hjk (Equiv.swap 0 2) (halfSymbol D δ (v 1 / v 3) (v 0 / v 3)) (by
    simp [Function.comp, Equiv.swap_apply_def])
  simp only [Perm.coe_one, Function.comp_id] at jetVal
  rw [hJThree, jetVal, hJOne, hJTwo]
  set T := halfSymbol D δ (v 1 / v 3) (v 2 / v 3) - halfSymbol D δ (v 1 / v 3) (v 0 / v 3) -
    halfSymbol D δ (v 0 / v 3) (v 2 / v 3)
  have hIndexJ : w (halfSymbol D δ (v 1 / v 0) (v 2 / v 0)) ≤
      max (max (max (w (halfSymbol D δ (v 1 / v 3) (v 2 / v 3))) (w (halfSymbol D δ (v 1 / v 3) (v 0 / v 3))))
        (w (halfSymbol D δ (v 0 / v 3) (v 2 / v 3))))
      (max (max (w (logDeriv2 D (v 1 / v 0))) (w (logDeriv2 D (v 2 / v 3))))
        (max (w (logDeriv2 D (v 3 / v 0))) (w (logDeriv2 D (v 1 / v 3))))) := by
    calc w (halfSymbol D δ (v 1 / v 0) (v 2 / v 0))
        = w (T + (halfSymbol D δ (v 1 / v 0) (v 2 / v 0) - T)) := by ring_nf
      _ ≤ max (w T) (w (halfSymbol D δ (v 1 / v 0) (v 2 / v 0) - T)) := w.map_add _ _
      _ ≤ _ := max_le_max ((w.map_sub _ _).trans (max_le_max (w.map_sub _ _) le_rfl)) hS
  refine (hf hIndexJ).trans ?_
  simp only [hf.map_max]
  have hep : ∀ (i j a b : Fin 4), ∏ l, v l = v i * v j * (v a * v b) →
      f (w (logDeriv2 D (v i / v j))) ≤ pairValuationSup D w v := fun i j a b hp =>
    derivation_fourth_power_bound D w v hWitness i j a b hp
  have hProdPerm3 := Fin.prod_univ_four v
  refine max_le (max_le (max_le ?_ ?_) ?_) (max_le (max_le ?_ ?_) (max_le ?_ ?_))
  · exact le_max_of_le_right (le_max_left _ _)
  · exact le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  · exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  · exact le_max_of_le_left (hep 1 0 2 3 (by rw [hProdPerm3]; ring))
  · exact le_max_of_le_left (hep 2 3 0 1 (by rw [hProdPerm3]; ring))
  · exact le_max_of_le_left (hep 3 0 1 2 (by rw [hProdPerm3]; ring))
  · exact le_max_of_le_left (hep 1 3 0 2 (by rw [hProdPerm3]; ring))

theorem dim_coe_lex_value (x : Multiplicative (ℝ ×ₗ ℤ)) :
    size2 (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by
  simp [size2]

theorem dim_mono_of_ne_zero5 {a b : Γ} (ha : a ≠ 0) (hab : a ≤ b) : size2 a ≤ size2 b := by
  have hb : b ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr ha) hab)
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [dim_coe_lex_value, dim_coe_lex_value]
  exact Prod.Lex.monotone_fst_ofLex (WithZero.coe_le_coe.mp hab)

theorem dim_mul_of_ne_zero5 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : size2 (a * b) = size2 a + size2 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul, dim_coe_lex_value, dim_coe_lex_value, dim_coe_lex_value]
  rfl

theorem dim_pow_of_ne_zero4 {a : Γ} (ha : a ≠ 0) (n : ℕ) : size2 (a ^ n) = n * size2 a := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul, ← WithZero.coe_one, dim_coe_lex_value]
    rfl
  | succ n ih =>
    rw [pow_succ, dim_mul_of_ne_zero5 (pow_ne_zero n ha) ha, ih]
    push_cast; ring

theorem derivation_dim_bound2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (v : Fin 4 → F) (hWitness : ArithmeticCore.DiophantineExamples.NondegenerateSolution D v) (hN : LocalConfiguration D w v) :
    localValuationBound D w δ v ≤ max (pairValuationSup D w v) (symbolOrMinorSize D w δ v) ^ 14 := by
  set e := pairValuationSup D w v
  set j := symbolOrMinorSize D w δ v
  set M := max e j
  have hA : maxCoordValuation w v ≠ 0 := by
    have h0 : w (v 0) ≠ 0 := (map_ne_zero w).mpr (hWitness.ne 0)
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr h0)
      (Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 0)))
  have hle : ∀ i, w (v i) ≤ maxCoordValuation w v := fun i =>
    Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
  have hs1 : pairMaxRatio w v ≤ 1 := by
    unfold pairMaxRatio
    rw [div_eq_mul_inv, ← mul_inv_cancel₀ hA]
    exact mul_le_mul_left (le_trans (min_le_left _ _) (max_le (hle 0) (hle 1))) _
  have hbs : w (v 0 + v 1) / maxCoordValuation w v ≤ pairMaxRatio w v := by
    unfold pairMaxRatio
    rw [div_eq_mul_inv, div_eq_mul_inv]
    refine mul_le_mul_left (le_min ?_ ?_) _
    · exact le_trans hN.2.1.le (le_max_right _ _)
    · exact le_trans hN.2.2.le (le_max_right _ _)
  have hELeM : e ≤ M := le_max_left _ _
  have hJLeM2 : j ≤ M := le_max_right _ _
  have hNormLeM : pairValuationMax D w v ≤ M := le_trans hN.1.le hELeM
  have hProdLe41 : pairMaxRatio w v * e ≤ M := le_trans (mul_le_of_le_one_left' hs1) hELeM
  have hPowLe83 : M ^ 14 = (M ^ 2) ^ 7 := by rw [← pow_mul]
  have h2 : (w (v 0 + v 1) / maxCoordValuation w v) ^ 7 * e ^ 2 / pairMaxRatio w v ^ 5 ≤ M ^ 2 := by
    by_cases hs0 : pairMaxRatio w v = 0
    · simp [hs0]
    · calc (w (v 0 + v 1) / maxCoordValuation w v) ^ 7 * e ^ 2 / pairMaxRatio w v ^ 5
            ≤ pairMaxRatio w v ^ 7 * e ^ 2 / pairMaxRatio w v ^ 5 := by
              rw [div_eq_mul_inv, div_eq_mul_inv (pairMaxRatio w v ^ 7 * e ^ 2)]
              exact mul_le_mul_left (mul_le_mul_left (pow_le_pow_left' hbs 7) _) _
        _ = (pairMaxRatio w v * e) ^ 2 := by
              rw [div_eq_mul_inv, show pairMaxRatio w v ^ 7 = pairMaxRatio w v ^ 2 * pairMaxRatio w v ^ 5 by rw [← pow_add],
                mul_pow]
              calc pairMaxRatio w v ^ 2 * pairMaxRatio w v ^ 5 * e ^ 2 * (pairMaxRatio w v ^ 5)⁻¹
                  = pairMaxRatio w v ^ 2 * e ^ 2 * (pairMaxRatio w v ^ 5 * (pairMaxRatio w v ^ 5)⁻¹) := by ac_rfl
                _ = pairMaxRatio w v ^ 2 * e ^ 2 := by rw [mul_inv_cancel₀ (pow_ne_zero 5 hs0), mul_one]
        _ ≤ M ^ 2 := pow_le_pow_left' hProdLe41 2
  unfold localValuationBound
  refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
  · rw [hPowLe83]; exact pow_le_pow_left' ((mul_le_mul' hELeM hNormLeM).trans_eq (pow_two M).symm) 7
  · rw [hPowLe83]; exact pow_le_pow_left' h2 7
  · calc (pairMaxRatio w v * e) ^ 6 * j ^ 8 ≤ M ^ 6 * M ^ 8 :=
          mul_le_mul' (pow_le_pow_left' hProdLe41 6) (pow_le_pow_left' hJLeM2 8)
      _ = M ^ 14 := by rw [← pow_add]
  · exact pow_le_pow_left' hJLeM2 14

theorem derivation_dim_comparison2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (v : Fin 4 → F) (hWitness : ArithmeticCore.DiophantineExamples.NondegenerateSolution D v) (hN : LocalConfiguration D w v)
    (hn : pairValuationMax D w v ≠ 0) (hl : size2 (pairValuationMax D w v) = size2 (pairValuationSup D w v)) :
    size2 (localValuationBound D w δ v) = size2 (max (pairValuationSup D w v) (symbolOrMinorSize D w δ v) ^ 14) := by
  have he : pairValuationSup D w v ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hN.1)
  have h1 : (pairValuationSup D w v * pairValuationMax D w v) ^ 7 ≤ localValuationBound D w δ v := by
    unfold localValuationBound; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have h4 : symbolOrMinorSize D w δ v ^ 14 ≤ localValuationBound D w δ v := by
    unfold localValuationBound; exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hProdPowNe : (pairValuationSup D w v * pairValuationMax D w v) ^ 7 ≠ 0 := pow_ne_zero 7 (mul_ne_zero he hn)
  have hz : localValuationBound D w δ v ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hProdPowNe) h1)
  apply le_antisymm (dim_mono_of_ne_zero5 hz (derivation_dim_bound2 D w δ v hWitness hN))
  rcases le_total (symbolOrMinorSize D w δ v) (pairValuationSup D w v) with hLe68 | hGe4
  · rw [max_eq_left hLe68]
    calc size2 (pairValuationSup D w v ^ 14) = size2 ((pairValuationSup D w v * pairValuationMax D w v) ^ 7) := by
          rw [dim_pow_of_ne_zero4 he, dim_pow_of_ne_zero4 (mul_ne_zero he hn),
            dim_mul_of_ne_zero5 he hn, hl]
          push_cast; ring
      _ ≤ size2 (localValuationBound D w δ v) := dim_mono_of_ne_zero5 hProdPowNe h1
  · rw [max_eq_right hGe4]
    have hj : symbolOrMinorSize D w δ v ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr he) hGe4)
    exact dim_mono_of_ne_zero5 (pow_ne_zero 14 hj) h4

theorem exists_monotone_dim_projection : ∃ ρ : Γ →*₀ WithZero (Multiplicative ℝ), Monotone ρ ∧
    (∀ x y : Γ, ρ x = ρ y → size2 x = size2 y) ∧
    (∀ x y : Γ, (x = 0 ↔ y = 0) → size2 x = size2 y → ρ x = ρ y) := by
  let f : Multiplicative (ℝ ×ₗ ℤ) →* Multiplicative ℝ :=
    { toFun := fun x => Multiplicative.ofAdd (ofLex (Multiplicative.toAdd x)).1
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hf : Monotone f := by
    intro x y hxy
    show Multiplicative.ofAdd (ofLex (Multiplicative.toAdd x)).1 ≤
      Multiplicative.ofAdd (ofLex (Multiplicative.toAdd y)).1
    rw [Multiplicative.ofAdd_le]
    exact Prod.Lex.monotone_fst _ _ hxy
  have hlg : ∀ a : Multiplicative (ℝ ×ₗ ℤ),
      size2 (a : Γ) = (ofLex (Multiplicative.toAdd a)).1 := by
    intro a
    unfold size2
    simp only [WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
  refine ⟨WithZero.map' f, WithZero.map'_mono hf, ?_, ?_⟩
  · intro x y h
    induction x using WithZero.recZeroCoe <;> induction y using WithZero.recZeroCoe
    · rfl
    · simp [WithZero.map'_coe] at h
    · simp [WithZero.map'_coe] at h
    · rename_i a b
      rw [WithZero.map'_coe, WithZero.map'_coe, WithZero.coe_inj] at h
      rw [hlg, hlg]
      exact Multiplicative.ofAdd.injective h
  · intro x y hz h
    induction x using WithZero.recZeroCoe <;> induction y using WithZero.recZeroCoe
    · rfl
    · exact absurd (hz.1 rfl) WithZero.coe_ne_zero
    · exact absurd (hz.2 rfl) WithZero.coe_ne_zero
    · rename_i a b
      rw [hlg, hlg] at h
      rw [WithZero.map'_coe, WithZero.map'_coe, WithZero.coe_inj]
      show Multiplicative.ofAdd (ofLex (Multiplicative.toAdd a)).1 =
        Multiplicative.ofAdd (ofLex (Multiplicative.toAdd b)).1
      rw [h]

theorem projected_derivation_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (ρ : Γ →*₀ WithZero (Multiplicative ℝ)) (hm : Monotone ρ)
    (w w' : Valuation F Γ) (hw : ∀ g, ρ (w g) = ρ (w' g)) (v : Fin 4 → F) :
    ρ (pairValuationSup D w v) = ρ (pairValuationSup D w' v) ∧ ρ (pairValuationMax D w v) = ρ (pairValuationMax D w' v) := by
  have hsup : ∀ {ι : Type} (s : Finset ι) (f : ι → Γ), ρ (s.sup f) = s.sup (ρ ∘ f) :=
    fun s f => Finset.apply_sup_eq_sup_comp_of_linearOrder ρ hm (map_zero ρ)
  have hn : ρ (maxCoordValuation w v) = ρ (maxCoordValuation w' v) := by
    unfold maxCoordValuation; rw [hsup, hsup]; congr 1; funext i; exact hw _
  have hp : ∀ a b, ρ (pp D w v a b) = ρ (pp D w' v a b) := by
    intro a b
    simp only [pp, map_div₀, map_pow, hn, hw]
  refine ⟨?_, ?_⟩
  · unfold pairValuationSup; rw [hsup, hsup]; congr 1; funext c
    exact hp c.1 c.2
  · unfold pairValuationMax; rw [hm.map_max, hm.map_max, hp, hp]

theorem projected_derivation_comparison {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (hWitness : ArithmeticCore.DiophantineExamples.NondegenerateSolution D v) :
    pairValuationMax D w v ≤ pairValuationSup D w v ∧ pairValuationSup D w v ≠ 0 := by
  have hpe : ∀ a b, pp D w v a b ≤ pairValuationSup D w v := fun a b =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (a, b))
  refine ⟨max_le (hpe 0 1) (hpe 2 3), ?_⟩
  obtain ⟨a, b, hab⟩ := hWitness.exists_nondegenerate_index
  have hx : v a / v b ≠ 0 := div_ne_zero (hWitness.ne a) (hWitness.ne b)
  have hom : logDeriv2 D (v a / v b) ≠ 0 := div_ne_zero hab hx
  have hnA : maxCoordValuation w v ≠ 0 := by
    have h1 : w (v 0) ≤ maxCoordValuation w v := Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 0)
    have h2 : w (v 0) ≠ 0 := (Valuation.ne_zero_iff w).2 (hWitness.ne 0)
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 h2) h1)
  have hpp : pp D w v a b ≠ 0 := by
    unfold pp
    refine div_ne_zero ((Valuation.ne_zero_iff w).2 ?_) (pow_ne_zero _ hnA)
    exact mul_ne_zero (mul_ne_zero (hWitness.ne a) (hWitness.ne b)) (pow_ne_zero _ hom)
  exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hpp) (hpe a b))

theorem projected_derivation_estimate (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (u : Fin 4 → F) (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (i : Fin 3)
    (h0 : ¬ HasSubmaximalPairing D S.projectedUnitValuation u) :
    pairValuationMax D (S.w d) (permutePairing i u) ≠ 0 ∧ size2 (pairValuationMax D (S.w d) (permutePairing i u)) = size2 (pairValuationSup D (S.w d) (permutePairing i u)) := by
  obtain ⟨ρ, hm, hlg, hρ⟩ := exists_monotone_dim_projection
  have hw : ∀ g, ρ (S.w d g) = ρ (S.projectedUnitValuation g) := fun g =>
    hρ _ _ (by rw [Valuation.zero_iff, Valuation.zero_iff]) (S.size d g)
  have hWitness : ArithmeticCore.DiophantineExamples.NondegenerateSolution D (permutePairing i u) := matched_basic_comp_perm5 hu (Equiv.swap 1 i.succ)
  obtain ⟨hCoordFirst, hCoordSecond⟩ := projected_derivation_comparison D S.projectedUnitValuation (permutePairing i u) hWitness
  have hep : pairValuationSup D S.projectedUnitValuation (permutePairing i u) = pairValuationSup D S.projectedUnitValuation u := derivation_comp_perm D S.projectedUnitValuation u (Equiv.swap 1 i.succ)
  have hNormEqMax2 : pairValuationMax D S.projectedUnitValuation (permutePairing i u) = pairValuationSup D S.projectedUnitValuation (permutePairing i u) := by
    refine le_antisymm hCoordFirst ?_
    rw [hep]
    exact not_lt.1 fun h => h0 ⟨i, h⟩
  obtain ⟨he, hn⟩ := projected_derivation_bound D ρ hm (S.w d) S.projectedUnitValuation hw (permutePairing i u)
  have hRhoNormEq : ρ (pairValuationMax D (S.w d) (permutePairing i u)) = ρ (pairValuationSup D (S.w d) (permutePairing i u)) := by
    rw [hn, hNormEqMax2, he]
  refine ⟨?_, hlg _ _ hRhoNormEq⟩
  refine (map_ne_zero ρ).1 ?_
  rw [hn, hNormEqMax2]
  exact (map_ne_zero ρ).2 hCoordSecond

theorem fin_four_pairwise_distinct_cases :
    ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    ∃ i : Fin 3,
      ((((a = (Equiv.swap (1 : Fin 4) i.succ) 0 ∧ b = (Equiv.swap (1 : Fin 4) i.succ) 1) ∨
          (a = (Equiv.swap (1 : Fin 4) i.succ) 1 ∧ b = (Equiv.swap (1 : Fin 4) i.succ) 0)) ∧
        ((c = (Equiv.swap (1 : Fin 4) i.succ) 2 ∧ d = (Equiv.swap (1 : Fin 4) i.succ) 3) ∨
          (c = (Equiv.swap (1 : Fin 4) i.succ) 3 ∧ d = (Equiv.swap (1 : Fin 4) i.succ) 2))) ∨
      (((a = (Equiv.swap (1 : Fin 4) i.succ) 2 ∧ b = (Equiv.swap (1 : Fin 4) i.succ) 3) ∨
          (a = (Equiv.swap (1 : Fin 4) i.succ) 3 ∧ b = (Equiv.swap (1 : Fin 4) i.succ) 2)) ∧
        ((c = (Equiv.swap (1 : Fin 4) i.succ) 0 ∧ d = (Equiv.swap (1 : Fin 4) i.succ) 1) ∨
          (c = (Equiv.swap (1 : Fin 4) i.succ) 1 ∧ d = (Equiv.swap (1 : Fin 4) i.succ) 0)))) := by
  intro a b c d hab hac hAD hbc hCase25 hcd
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    first
    | exact absurd rfl hab | exact absurd rfl hac | exact absurd rfl hAD
    | exact absurd rfl hbc | exact absurd rfl hCase25 | exact absurd rfl hcd
    | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩

theorem derivation_distinct_indices_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : F) : logDeriv2 D x⁻¹ = -logDeriv2 D x := by
  by_cases hx : x = 0
  · subst hx; simp [logDeriv2]
  · unfold logDeriv2
    rw [Derivation.leibniz_inv, smul_eq_mul]
    field_simp

theorem derivation_coordinate_permutation {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) :
    pp D w u i j = pp D w u j i := by
  unfold pp
  congr 1
  rw [← inv_div (u i) (u j), derivation_distinct_indices_bound, Odd.neg_pow (by decide), mul_neg,
    Valuation.map_neg, mul_comm (u j) (u i)]

theorem derivation_permuted_product_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (ρ : Perm (Fin 4)) :
    pairValuationMax D w (u ∘ ρ) = max (pp D w u (ρ 0) (ρ 1)) (pp D w u (ρ 2) (ρ 3)) := by
  have hp : ∀ i j, pp D w (u ∘ ρ) i j = pp D w u (ρ i) (ρ j) := by
    intro i j; unfold pp; rw [coord_max_comp_perm4]; rfl
  unfold pairValuationMax; rw [hp, hp]

theorem derivation_permuted_sup_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (h0 : ¬ HasSubmaximalPairing D w u) (π : Perm (Fin 4)) :
    ¬ HasSubmaximalPairing D w (u ∘ π) := by
  rintro ⟨i, hi⟩
  apply h0
  have hT : permutePairing i (u ∘ π) = u ∘ ⇑(π * Equiv.swap (1 : Fin 4) i.succ) := by
    unfold permutePairing; rfl
  rw [hT, derivation_permuted_product_bound, derivation_comp_perm] at hi
  set σ := π * Equiv.swap (1 : Fin 4) i.succ
  have hNonzero : ∀ x y : Fin 4, x ≠ y → σ x ≠ σ y := fun x y h e => h (σ.injective e)
  obtain ⟨j, hj⟩ := fin_four_pairwise_distinct_cases (σ 0) (σ 1) (σ 2) (σ 3) (hNonzero _ _ (by decide))
    (hNonzero _ _ (by decide)) (hNonzero _ _ (by decide)) (hNonzero _ _ (by decide)) (hNonzero _ _ (by decide))
    (hNonzero _ _ (by decide))
  refine ⟨j, ?_⟩
  have hT' : permutePairing j u = u ∘ ⇑(Equiv.swap (1 : Fin 4) j.succ) := rfl
  rw [hT', derivation_permuted_product_bound]
  refine lt_of_eq_of_lt ?_ hi
  set τ := Equiv.swap (1 : Fin 4) j.succ
  have hSwap10 := derivation_coordinate_permutation D w u (τ 1) (τ 0)
  have hSwap32 := derivation_coordinate_permutation D w u (τ 3) (τ 2)
  rcases hj with ⟨h1 | h1, h2 | h2⟩ | ⟨h1 | h1, h2 | h2⟩ <;>
    rw [h1.1, h1.2, h2.1, h2.2]
  · rw [hSwap32]
  · rw [hSwap10]
  · rw [hSwap10, hSwap32]
  · rw [max_comm]
  · rw [hSwap10, max_comm]
  · rw [hSwap32, max_comm]
  · rw [hSwap10, hSwap32, max_comm]

theorem derivation_distinct_case_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (hWitness : ArithmeticCore.DiophantineExamples.NondegenerateSolution D v) (hN : LocalConfiguration D w v) :
    w (v 0) = w (v 1) ∧ w (v 2) = w (v 3) ∧ (w (v 3) = maxCoordValuation w v ∨ w (v 1) = maxCoordValuation w v) ∧
      LocalConfiguration D w (v ∘ ⇑(Equiv.swap 0 2 * Equiv.swap 1 3 : Perm (Fin 4))) ∧
      pairValuationMax D w (v ∘ ⇑(Equiv.swap 0 2 * Equiv.swap 1 3 : Perm (Fin 4))) = pairValuationMax D w v := by
  have hs : v 0 + v 1 + (v 2 + v 3) = 0 := by
    have := hWitness.eq
    simp only [Fin.sum_univ_four] at this
    linear_combination this
  obtain ⟨hnn, h1, h3⟩ := hN
  have e0 : w (v 0) = w (v 1) := by
    have := Valuation.map_sub_eq_of_lt_right w h1
    rwa [add_sub_cancel_right] at this
  have hLtMax2 : w (-(v 0 + v 1)) < w (v 3) := by rwa [Valuation.map_neg]
  have e2 : w (v 2) = w (v 3) := by
    have := Valuation.map_sub_eq_of_lt_right w hLtMax2
    have hSumRel4 : -(v 0 + v 1) - v 3 = v 2 := by linear_combination -hs
    rwa [hSumRel4] at this
  have hA : maxCoordValuation w v = max (w (v 1)) (w (v 3)) := by
    apply le_antisymm
    · refine Finset.sup_le fun i _ => ?_
      fin_cases i
      · exact (show w (v 0) ≤ _ from e0.le.trans (le_max_left _ _))
      · exact (show w (v 1) ≤ _ from le_max_left _ _)
      · exact (show w (v 2) ≤ _ from e2.le.trans (le_max_right _ _))
      · exact (show w (v 3) ≤ _ from le_max_right _ _)
    · exact max_le (Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 1))
        (Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 3))
  have s0 : (Equiv.swap 0 2 * Equiv.swap 1 3 : Perm (Fin 4)) 0 = 2 := by decide
  have s1 : (Equiv.swap 0 2 * Equiv.swap 1 3 : Perm (Fin 4)) 1 = 3 := by decide
  have s2 : (Equiv.swap 0 2 * Equiv.swap 1 3 : Perm (Fin 4)) 2 = 0 := by decide
  have hBound161 : (Equiv.swap 0 2 * Equiv.swap 1 3 : Perm (Fin 4)) 3 = 1 := by decide
  have hp : ∀ (σ : Perm (Fin 4)) i j, pp D w (v ∘ ⇑σ) i j = pp D w v (σ i) (σ j) := by
    intro σ i j; unfold pp; rw [coord_max_comp_perm4]; rfl
  have hn : pairValuationMax D w (v ∘ ⇑(Equiv.swap 0 2 * Equiv.swap 1 3 : Perm (Fin 4))) = pairValuationMax D w v := by
    unfold pairValuationMax
    rw [hp, hp, s0, s1, s2, hBound161, max_comm]
  have hb : v 2 + v 3 = -(v 0 + v 1) := by linear_combination hs
  refine ⟨e0, e2, ?_, ⟨?_, ?_, ?_⟩, hn⟩
  · rcases le_total (w (v 1)) (w (v 3)) with h | h
    · left; rw [hA, max_eq_right h]
    · right; rw [hA, max_eq_left h]
  · rw [hn, derivation_comp_perm]; exact hnn
  · simp only [Function.comp_apply, s0, s1]
    rw [hb, Valuation.map_neg]; exact h3
  · simp only [Function.comp_apply, s0, s1, hBound161]
    rw [hb, Valuation.map_neg]; exact h1

theorem dim_le_of_ne_zero_of_le2 {a b : Γ} (ha : a ≠ 0) (hab : a ≤ b) : size2 a ≤ size2 b := by
  have hb : b ≠ 0 := by
    intro hb; rw [hb] at hab; exact ha (le_antisymm hab zero_le')
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  unfold size2
  rw [dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero]
  simp only [WithZero.unzero_coe]
  have h1 : x ≤ y := WithZero.coe_le_coe.mp hab
  have h2 : toLex (ofLex (Multiplicative.toAdd x)) ≤ toLex (ofLex (Multiplicative.toAdd y)) := h1
  rcases Prod.Lex.toLex_le_toLex.mp h2 with h | h
  · exact h.le
  · exact h.1.le

theorem dim_pow_of_base_ne_zero {a : Γ} (ha : a ≠ 0) (n : ℕ) : size2 (a ^ n) = n * size2 a := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  unfold size2
  rw [← WithZero.coe_pow, dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero]
  simp only [WithZero.unzero_coe, toAdd_pow]
  rw [← nsmul_eq_mul]
  rfl

theorem derivation_power_dim_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (x : Fin 4 → F) (hx : ArithmeticCore.DiophantineExamples.NondegenerateSolution D x) : pairValuationSup D w x ≠ 0 := by
  obtain ⟨i, j, hij⟩ := hx.exists_nondegenerate_index
  have hn : maxCoordValuation w x ≠ 0 := by
    intro h
    have h0 : w (x 0) ≤ maxCoordValuation w x :=
      Finset.le_sup (f := fun i => w (x i)) (Finset.mem_univ 0)
    rw [h] at h0
    exact ((Valuation.ne_zero_iff w).mpr (hx.ne 0)) (le_antisymm h0 zero_le')
  have hpp : pp D w x i j ≠ 0 := by
    unfold pp
    refine div_ne_zero ?_ (pow_ne_zero _ hn)
    rw [Valuation.ne_zero_iff]
    refine mul_ne_zero (mul_ne_zero (hx.ne i) (hx.ne j)) (pow_ne_zero _ ?_)
    unfold logDeriv2
    exact div_ne_zero hij (div_ne_zero (hx.ne i) (hx.ne j))
  intro h
  apply hpp
  apply le_antisymm _ zero_le'
  rw [← h]
  exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w x c.1 c.2) (Finset.mem_univ (i, j))

theorem coordinate_sup_factor_comparison (e0 e1 : Γ) (leftFamily f1 : Fin 4 → Γ) (he : e1 ≠ 0)
    (h : ∀ k, size2 (max e0 (leftFamily k)) = size2 (max e1 (f1 k))) :
    size2 (max e0 (Finset.univ.sup leftFamily)) ≤ size2 (max e1 (Finset.univ.sup f1)) := by
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty leftFamily
  rw [hk, h k]
  refine dim_le_of_ne_zero_of_le2 ?_ (max_le_max le_rfl (Finset.le_sup (Finset.mem_univ k)))
  intro h0
  exact he (le_antisymm (h0 ▸ le_max_left e1 (f1 k)) zero_le')

theorem derivation_coordinate_sup_estimate (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (x : Fin 4 → F) (hx : ArithmeticCore.DiophantineExamples.NondegenerateSolution D x) :
    size2 (max (pairValuationSup D (S.w d) x) (Finset.univ.sup fun k => normalizedRankWeight D (S.w d) (S.δ d) (x ∘ Equiv.swap 0 k)) ^ 14) =
      size2 (max (pairValuationSup D S.projectedUnitValuation x) (Finset.univ.sup fun k => normalizedRankWeight D S.projectedUnitValuation S.δ0 (x ∘ Equiv.swap 0 k)) ^ 14) := by
  have hC : ∀ k, size2 (max (pairValuationSup D (S.w d) x) (normalizedRankWeight D (S.w d) (S.δ d) (x ∘ Equiv.swap 0 k))) =
      size2 (max (pairValuationSup D S.projectedUnitValuation x) (normalizedRankWeight D S.projectedUnitValuation S.δ0 (x ∘ Equiv.swap 0 k))) := by
    intro k
    have := dim_max_pair_rank_eq_base K F D S d (x ∘ Equiv.swap 0 k)
    rwa [derivation_comp_perm, derivation_comp_perm] at this
  have hd := derivation_power_dim_bound D (S.w d) x hx
  have h0 := derivation_power_dim_bound D S.projectedUnitValuation x hx
  have hM : ∀ (e : Γ) (f : Fin 4 → Γ), e ≠ 0 → max e (Finset.univ.sup f) ≠ 0 := by
    intro e f he h
    exact he (le_antisymm (h ▸ le_max_left e (Finset.univ.sup f)) zero_le')
  rw [dim_pow_of_base_ne_zero (hM _ _ hd), dim_pow_of_base_ne_zero (hM _ _ h0)]
  congr 1
  exact le_antisymm (coordinate_sup_factor_comparison _ _ _ _ h0 hC)
    (coordinate_sup_factor_comparison _ _ _ _ hd fun k => (hC k).symm)

theorem derivation_case_combination {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : IsApproximateDerivation2 2 w δ) (h2 : (2 : F) ≠ 0) (v : Fin 4 → F)
    (hWitness : ArithmeticCore.DiophantineExamples.NondegenerateSolution D v) (hN : LocalConfiguration D w v) (h3 : w (v 3) = maxCoordValuation w v) :
    max (pairValuationSup D w v) (symbolOrMinorSize D w δ v) =
      max (pairValuationSup D w v) (Finset.univ.sup fun k => normalizedRankWeight D w δ (v ∘ Equiv.swap 0 k)) := by
  have hD := derivation_seventh_power_comparison D w δ hδ h2 v hWitness hN h3
  have hENonneg := derivation_error_case_estimate D w δ hδ h2 v hWitness hN h3
  have hBound2 := derivation_quotient_difference_bound D w δ hδ h2 v hWitness hN h3
  have hF := derivation_normalized_product_bound D w δ hδ h2 v hWitness
  have hSwapBound : normalizedRankWeight D w δ (v ∘ Equiv.swap 0 2) ≤ max (pairValuationSup D w v) (symbolOrMinorSize D w δ v) := by
    rw [← hD]; exact le_max_right _ _
  apply le_antisymm
  · rw [← hD]
    exact max_le_max le_rfl
      (Finset.le_sup (f := fun k => normalizedRankWeight D w δ (v ∘ Equiv.swap 0 k)) (Finset.mem_univ 2))
  · refine max_le (le_max_left _ _) (Finset.sup_le fun k _ => ?_)
    fin_cases k
    · show normalizedRankWeight D w δ (v ∘ ⇑(Equiv.swap (0 : Fin 4) 0)) ≤ _
      rw [Equiv.swap_self, Equiv.coe_refl, Function.comp_id]
      exact hENonneg
    · exact hBound2
    · exact hSwapBound
    · exact hF.trans (max_le (le_max_left _ _) (max_le hENonneg (max_le hBound2 hSwapBound)))

end repaired_dim_eq_of_controlled_approx

theorem repaired_dim_eq_of_controlled_approx (hA : LocalSymbolBounds) (hS : RadiusProperties) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (S : DirectionalValuationSystem 2 K F D)
    (q0 : F → F) (q : S.Dir → F → F) (hB : ∃ t, IsDerivativeControlParameter2 S t) (hLevel34 : QuadraticCorrectionBounds S.projectedUnitValuation S.δ0 q0)
    (hq : ∀ d, QuadraticCorrectionBounds (S.w d) (S.δ d) (q d)) (d : S.Dir)
    (i : Fin 3) (hi : pairValuationMax D (S.w d) (permutePairing i u) < pairValuationSup D (S.w d) u) (h0 : ¬ HasSubmaximalPairing D S.projectedUnitValuation u) (hN : LocalConfiguration D (S.w d) (permutePairing i u)) :
    size2 (localValuationBound D (S.w d) (S.δ d) (permutePairing i u)) = size2 (pairingGrowth D S.projectedUnitValuation S.δ0 u) := by
  obtain ⟨hDirSpec2, hSecondNe5, -⟩ := two_lt_one_and_strict_gap_transfer K F D S d
  have h2 : (2 : F) ≠ 0 := by
    intro h
    apply (two_ne_zero : (2 : K) ≠ 0)
    apply (algebraMap K F).injective
    rw [map_ofNat, map_zero]
    exact h
  have hS0 := hS K F D u hu S.projectedUnitValuation S.δ0 q0 hSecondNe5 S.generatorPencil2 hLevel34
  have key : ∀ (x : Fin 4 → F) (π : Perm (Fin 4)), x = u ∘ π → ArithmeticCore.DiophantineExamples.NondegenerateSolution D x →
      LocalConfiguration D (S.w d) x → S.w d (x 3) = maxCoordValuation (S.w d) x → pairValuationMax D (S.w d) x ≠ 0 →
      size2 (pairValuationMax D (S.w d) x) = size2 (pairValuationSup D (S.w d) x) →
      size2 (localValuationBound D (S.w d) (S.δ d) x) = size2 (pairingGrowth D S.projectedUnitValuation S.δ0 u) := by
    intro x π hPerm hx hX2 h3 hn hl
    rw [repaired_dim_eq_of_controlled_approx.derivation_dim_comparison2 D (S.w d) (S.δ d) x hx hX2 hn hl,
      repaired_dim_eq_of_controlled_approx.derivation_case_combination D (S.w d) (S.δ d) (S.ap d) h2 x hx hX2 h3,
      repaired_dim_eq_of_controlled_approx.derivation_coordinate_sup_estimate K F D S d x hx, ← hS0.2.1 π, ← hPerm, pairingGrowth, dif_neg]
    rw [hPerm]
    exact repaired_dim_eq_of_controlled_approx.derivation_permuted_sup_bound D S.projectedUnitValuation u h0 π
  have hWitness : ArithmeticCore.DiophantineExamples.NondegenerateSolution D (permutePairing i u) := repaired_dim_eq_of_controlled_approx.matched_basic_comp_perm5 hu (Equiv.swap 1 i.succ)
  obtain ⟨hn, hl⟩ := repaired_dim_eq_of_controlled_approx.projected_derivation_estimate K F D S d u hu i h0
  obtain ⟨-, -, h31, hCoordProp, hPairConclusion⟩ := repaired_dim_eq_of_controlled_approx.derivation_distinct_case_estimate D (S.w d) (permutePairing i u) hWitness hN
  rcases h31 with h3 | h1
  · exact key (permutePairing i u) (Equiv.swap 1 i.succ) rfl hWitness hN h3 hn hl
  · have hSwapInv := repaired_dim_eq_of_controlled_approx.matched_basic_comp_perm5 hWitness (Equiv.swap 0 2 * Equiv.swap 1 3 : Perm (Fin 4))
    have hSpec := hS K F D _ hWitness (S.w d) (S.δ d) (q d) hDirSpec2 (S.ap d) (hq d)
    have hSpecializeS := hS K F D _ hSwapInv (S.w d) (S.δ d) (q d) hDirSpec2 (S.ap d) (hq d)
    have hMatrixSwap : localValuationBound D (S.w d) (S.δ d) (permutePairing i u ∘ ⇑(Equiv.swap 0 2 * Equiv.swap 1 3 : Perm (Fin 4))) =
        localValuationBound D (S.w d) (S.δ d) (permutePairing i u) := by
      rw [← hSpecializeS.2.2 hCoordProp.1, hSpec.2.1, hSpec.2.2 hN.1]
    rw [← hMatrixSwap]
    refine key _ ((Equiv.swap 0 2 * Equiv.swap 1 3 : Perm (Fin 4)).trans (Equiv.swap 1 i.succ)) rfl hSwapInv hCoordProp ?_
      (by rwa [hPairConclusion]) (by rw [hPairConclusion, repaired_dim_eq_of_controlled_approx.derivation_comp_perm]; exact hl)
    rw [repaired_dim_eq_of_controlled_approx.coord_max_comp_perm4]
    have hPerm3 : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)) 3 = 1 := by decide
    show S.w d (permutePairing i u ((Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)) 3)) = _
    rw [hPerm3]
    exact h1

theorem dim_coe8 (x : Multiplicative (ℝ ×ₗ ℤ)) :
    size2 (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by
  simp [size2]

theorem dim_mul5 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : size2 (a * b) = size2 a + size2 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul, dim_coe8, dim_coe8, dim_coe8]
  rfl

theorem dim_le_of_le8 {a b : Γ} (ha : a ≠ 0) (h : a ≤ b) : size2 a ≤ size2 b := by
  have hb : b ≠ 0 := fun hb => ha (le_antisymm (hb ▸ h) zero_le)
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [WithZero.coe_le_coe] at h
  rw [dim_coe8, dim_coe8]
  have h' : Multiplicative.toAdd x ≤ Multiplicative.toAdd y := h
  rcases (Prod.Lex.le_iff).mp h' with h1 | ⟨h1, _⟩
  · exact h1.le
  · exact h1.le

theorem dim_comparison_of_order_eq {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (hOrderA5 : secondaryOrder a = 0) (hOrderB5 : secondaryOrder b = 0)
    (h : size2 a ≤ size2 b) : a ≤ b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [secondaryOrder, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero] at hOrderA5 hOrderB5
  rw [dim_coe8, dim_coe8] at h
  rw [WithZero.coe_le_coe]
  show Multiplicative.toAdd x ≤ Multiplicative.toAdd y
  rw [Prod.Lex.le_iff]
  rcases h.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, by rw [hOrderA5, hOrderB5]⟩

theorem dim_one4 : size2 (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, dim_coe8]
  rfl

theorem dim_pow5 {a : Γ} (ha : a ≠ 0) (n : ℕ) : size2 (a ^ n) = n * size2 a := by
  induction n with
  | zero => simp [dim_one4]
  | succ n ih =>
    rw [pow_succ, dim_mul5 (pow_ne_zero _ ha) ha, ih]
    push_cast; ring

theorem dim_inv6 {a : Γ} (ha : a ≠ 0) : size2 a⁻¹ = - size2 a := by
  have h := dim_mul5 ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha] at h
  have h1 := dim_one4
  linarith

theorem dim_max2 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    size2 (max a b) = max (size2 a) (size2 b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (dim_le_of_le8 ha h)]
  · rw [max_eq_left h, max_eq_left (dim_le_of_le8 hb h)]

theorem zero_and_dim_mul_congr {a b a' b' : Γ} (h : (a = 0 ↔ a' = 0) ∧ size2 a = size2 a')
    (h' : (b = 0 ↔ b' = 0) ∧ size2 b = size2 b') :
    (a * b = 0 ↔ a' * b' = 0) ∧ size2 (a * b) = size2 (a' * b') := by
  by_cases ha : a = 0
  · have : a' = 0 := h.1.mp ha
    simp [ha, this]
  by_cases hb : b = 0
  · have : b' = 0 := h'.1.mp hb
    simp [hb, this]
  have ha' : a' ≠ 0 := fun e => ha (h.1.mpr e)
  have hb' : b' ≠ 0 := fun e => hb (h'.1.mpr e)
  refine ⟨by simp [ha, hb, ha', hb'], ?_⟩
  rw [dim_mul5 ha hb, dim_mul5 ha' hb', h.2, h'.2]

theorem zero_and_dim_inv_congr {a a' : Γ} (h : (a = 0 ↔ a' = 0) ∧ size2 a = size2 a') :
    (a⁻¹ = 0 ↔ a'⁻¹ = 0) ∧ size2 a⁻¹ = size2 a'⁻¹ := by
  by_cases ha : a = 0
  · have : a' = 0 := h.1.mp ha
    simp [ha, this]
  have ha' : a' ≠ 0 := fun e => ha (h.1.mpr e)
  refine ⟨by simp [ha, ha'], ?_⟩
  rw [dim_inv6 ha, dim_inv6 ha', h.2]

theorem zero_and_dim_pow_congr {a a' : Γ} (h : (a = 0 ↔ a' = 0) ∧ size2 a = size2 a') (n : ℕ) :
    (a ^ n = 0 ↔ a' ^ n = 0) ∧ size2 (a ^ n) = size2 (a' ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ]; exact zero_and_dim_mul_congr ih h

theorem zero_and_dim_max_congr {a b a' b' : Γ} (h : (a = 0 ↔ a' = 0) ∧ size2 a = size2 a')
    (h' : (b = 0 ↔ b' = 0) ∧ size2 b = size2 b') :
    (max a b = 0 ↔ max a' b' = 0) ∧ size2 (max a b) = size2 (max a' b') := by
  by_cases ha : a = 0
  · have : a' = 0 := h.1.mp ha
    simpa [ha, this] using h'
  by_cases hb : b = 0
  · have : b' = 0 := h'.1.mp hb
    simpa [hb, this] using h
  have ha' : a' ≠ 0 := fun e => ha (h.1.mpr e)
  have hb' : b' ≠ 0 := fun e => hb (h'.1.mpr e)
  have hm : max a b ≠ 0 := fun e => ha (le_antisymm (e ▸ le_max_left a b) zero_le)
  have hm' : max a' b' ≠ 0 := fun e => ha' (le_antisymm (e ▸ le_max_left a' b') zero_le)
  refine ⟨by simp [hm, hm'], ?_⟩
  rw [dim_max2 ha hb, dim_max2 ha' hb', h.2, h'.2]

theorem zero_and_dim_sup_congr {ι : Type} (s : Finset ι) (f f' : ι → Γ)
    (h : ∀ i, (f i = 0 ↔ f' i = 0) ∧ size2 (f i) = size2 (f' i)) :
    (s.sup f = 0 ↔ s.sup f' = 0) ∧ size2 (s.sup f) = size2 (s.sup f') := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert]
    exact zero_and_dim_max_congr (h a) ih

def halfLogDerivative {F : Type} [Field F] (δ : F → F) (g : F) : F := δ g / (2 * g)

def derivationHalfLog {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (x y c : F) : F :=
  (halfLogDerivative δ x - halfLogDerivative δ c) * (logDeriv2 D y - logDeriv2 D c) -
    (halfLogDerivative δ y - halfLogDerivative δ c) * (logDeriv2 D x - logDeriv2 D c)

def coordinateError {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (γ : Γ) : Γ :=
  w (∏ i, u i) * γ ^ 7 / maxCoordValuation w u ^ 4

theorem coordinate_error_bound {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    Monotone (coordinateError w u) := by
  intro a b h
  unfold coordinateError
  gcongr
  exact zero_le

theorem derivation_half_log_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (h2 : (2 : F) ≠ 0) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    halfSymbol D δ g h = halfLogDerivative δ g * logDeriv2 D h - halfLogDerivative δ h * logDeriv2 D g := by
  unfold halfSymbol symbol logDeriv2 halfLogDerivative
  field_simp

theorem derivation_half_log_identity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x c : F} (hx : x ≠ 0) (hc : c ≠ 0) : logDeriv2 D (x / c) = logDeriv2 D x - logDeriv2 D c := by
  unfold logDeriv2
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem half_log_derivative_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hδ : IsApproximateDerivation2 2 w δ)
    (h2 : (2 : F) ≠ 0) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    w (halfLogDerivative δ (g * h) - halfLogDerivative δ g - halfLogDerivative δ h) ≤ 1 := by
  have e : halfLogDerivative δ (g * h) - halfLogDerivative δ g - halfLogDerivative δ h =
      (δ (g * h) - g * δ h - h * δ g) / (2 * (g * h)) := by
    unfold halfLogDerivative
    field_simp
    ring
  have hm := hδ.mul g h
  simp only [Nat.cast_ofNat] at hm
  rw [e, map_div₀, map_mul, map_mul]
  have hpos : w 2 * (w g * w h) ≠ 0 := by simp [h2, hg, hh]
  rw [div_le_one₀ (zero_lt_iff.mpr hpos)]
  exact hm

theorem half_log_derivative_product_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hδ : IsApproximateDerivation2 2 w δ)
    (h2 : (2 : F) ≠ 0) : w (halfLogDerivative δ 1) ≤ 1 := by
  have hm := hδ.mul 1 1
  simp only [Nat.cast_ofNat, one_mul, mul_one, map_one] at hm
  have e : δ 1 - δ 1 - δ 1 = - δ 1 := by ring
  rw [e, Valuation.map_neg] at hm
  unfold halfLogDerivative
  rw [mul_one, map_div₀, div_le_one₀ (zero_lt_iff.mpr (by simp [h2]))]
  exact hm

theorem half_log_derivative_sub_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hδ : IsApproximateDerivation2 2 w δ)
    (h2 : (2 : F) ≠ 0) {x c : F} (hx : x ≠ 0) (hc : c ≠ 0) :
    w (halfLogDerivative δ (x / c) - (halfLogDerivative δ x - halfLogDerivative δ c)) ≤ 1 := by
  have h1 := half_log_derivative_bound w δ hδ h2 hx (inv_ne_zero hc)
  have h3 := half_log_derivative_bound w δ hδ h2 hc (inv_ne_zero hc)
  have h4 := half_log_derivative_product_bound w δ hδ h2
  rw [mul_inv_cancel₀ hc] at h3
  have e : halfLogDerivative δ (x / c) - (halfLogDerivative δ x - halfLogDerivative δ c) =
      (halfLogDerivative δ (x * c⁻¹) - halfLogDerivative δ x - halfLogDerivative δ c⁻¹) -
        (halfLogDerivative δ 1 - halfLogDerivative δ c - halfLogDerivative δ c⁻¹) + halfLogDerivative δ 1 := by
    rw [div_eq_mul_inv]; ring
  rw [e]
  exact Valuation.map_add_le _ (Valuation.map_sub_le _ h1 h3) h4

theorem derivation_half_log_comparison {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : IsApproximateDerivation2 2 w δ) (h2 : (2 : F) ≠ 0) {x y c : F}
    (hx : x ≠ 0) (hy : y ≠ 0) (hc : c ≠ 0) :
    w (halfSymbol D δ (x / c) (y / c) - derivationHalfLog D δ x y c) ≤
      max (w (logDeriv2 D (x / c))) (w (logDeriv2 D (y / c))) := by
  have e : halfSymbol D δ (x / c) (y / c) - derivationHalfLog D δ x y c =
      (halfLogDerivative δ (x / c) - (halfLogDerivative δ x - halfLogDerivative δ c)) * logDeriv2 D (y / c) -
        (halfLogDerivative δ (y / c) - (halfLogDerivative δ y - halfLogDerivative δ c)) * logDeriv2 D (x / c) := by
    rw [derivation_half_log_bound D δ h2 (div_ne_zero hx hc) (div_ne_zero hy hc), derivationHalfLog,
      derivation_half_log_identity D hx hc, derivation_half_log_identity D hy hc]
    ring
  rw [e]
  refine Valuation.map_sub_le _ ?_ ?_
  · rw [map_mul]
    refine le_max_of_le_right ?_
    calc _ ≤ 1 * w (logDeriv2 D (y / c)) := mul_le_mul_left (half_log_derivative_sub_bound w δ hδ h2 hx hc) _
      _ = _ := one_mul _
  · rw [map_mul]
    refine le_max_of_le_left ?_
    calc _ ≤ 1 * w (logDeriv2 D (x / c)) := mul_le_mul_left (half_log_derivative_sub_bound w δ hδ h2 hy hc) _
      _ = _ := one_mul _

theorem matched_half_log_estimate {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (σ : Perm (Fin 4)) : ArithmeticCore.DiophantineExamples.NondegenerateSolution D (u ∘ σ) where
  eq := by simpa [Function.comp] using (Equiv.sum_comp σ u).trans hu.eq
  ne := fun i => hu.ne (σ i)
  off := fun i j hij => hu.off (σ i) (σ j) (σ.injective.ne hij)
  exists_nondegenerate_index := by
    obtain ⟨i, j, h⟩ := hu.exists_nondegenerate_index
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem coordinate_error_sup_bound {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) : maxCoordValuation w (u ∘ σ) = maxCoordValuation w u := by
  unfold maxCoordValuation
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem derivation_coordinate_error_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) : pairValuationSup D w (u ∘ σ) = pairValuationSup D w u := by
  have hp : ∀ i j, pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
    intro i j; unfold pp; rw [coordinate_error_sup_bound]; rfl
  unfold pairValuationSup
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [hp]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa [hp] using this

theorem coordinate_error_comparison {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (i : Fin 4) :
    w (u i) ≤ maxCoordValuation w u :=
  Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)

theorem le_max_trans_same_right {a b c e : Γ} (h1 : a ≤ max b e) (h2 : b ≤ max c e) : a ≤ max c e :=
  h1.trans (max_le h2 (le_max_right _ _))

theorem coordinate_error_max_bound {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) {γ α m e : Γ}
    (h : γ ≤ max α m) (hm : coordinateError w u m ≤ e) :
    coordinateError w u γ ≤ max (coordinateError w u α) e := by
  refine (coordinate_error_bound w u h).trans ?_
  rw [(coordinate_error_bound w u).map_max]
  exact max_le_max le_rfl hm

theorem derivation_error_propagation {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) {x y : Fin 4} (hxy : x ≠ y) :
    coordinateError w u (w (logDeriv2 D (u x / u y))) ≤ pairValuationSup D w u := by
  have hN : maxCoordValuation w u ≠ 0 := fun h => hu 0 ((map_eq_zero w).mp
    (le_antisymm (h ▸ coordinate_error_comparison w u 0) zero_le))
  have hy : y ∈ Finset.univ.erase x := Finset.mem_erase.2 ⟨hxy.symm, Finset.mem_univ y⟩
  have hProdLe : w (∏ i ∈ (Finset.univ.erase x).erase y, u i) ≤ maxCoordValuation w u ^ 2 := by
    rw [map_prod]
    have hc : ((Finset.univ.erase x).erase y).card = 2 := by
      rw [Finset.card_erase_of_mem hy, Finset.card_erase_of_mem (Finset.mem_univ x)]
      simp
    rw [← hc]
    exact Finset.prod_le_pow_card _ _ _ fun i _ => coordinate_error_comparison w u i
  have hProdPerm3 : ∏ i, u i = u x * (u y * ∏ i ∈ (Finset.univ.erase x).erase y, u i) := by
    rw [Finset.mul_prod_erase _ u hy, Finset.mul_prod_erase _ u (Finset.mem_univ x)]
  have h4 : maxCoordValuation w u ^ 4 = maxCoordValuation w u ^ 2 * maxCoordValuation w u ^ 2 := by rw [← pow_add]
  calc coordinateError w u (w (logDeriv2 D (u x / u y)))
      ≤ w (u x) * w (u y) * w (logDeriv2 D (u x / u y)) ^ 7 * maxCoordValuation w u ^ 2 / (maxCoordValuation w u ^ 2 * maxCoordValuation w u ^ 2) := by
        unfold coordinateError
        rw [hProdPerm3, map_mul, map_mul, ← h4]
        refine div_le_div_of_nonneg_right ?_ zero_le
        calc w (u x) * (w (u y) * w (∏ i ∈ (Finset.univ.erase x).erase y, u i)) *
              w (logDeriv2 D (u x / u y)) ^ 7
            ≤ w (u x) * (w (u y) * maxCoordValuation w u ^ 2) * w (logDeriv2 D (u x / u y)) ^ 7 :=
              mul_le_mul_left (mul_le_mul_right (mul_le_mul_right hProdLe _) _) _
          _ = _ := by ac_rfl
    _ = pp D w u x y := by
        rw [mul_div_mul_right _ _ (pow_ne_zero 2 hN)]
        unfold pp
        rw [map_mul, map_mul, map_pow]
    _ ≤ pairValuationSup D w u :=
        Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (x, y))

theorem derivation_half_log_error_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    normalizedRankWeight D w δ (u ∘ σ) =
      coordinateError w u (w (halfSymbol D δ (u (σ 1) / u (σ 3)) (u (σ 2) / u (σ 3)))) := by
  unfold normalizedRankWeight coordinateError
  rw [coordinate_error_sup_bound, map_mul, map_pow]
  have hp : ∏ i, (u ∘ σ) i = ∏ i, u i := Equiv.prod_comp σ u
  rw [hp]
  rfl

theorem derivation_coordinate_comparison {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : IsApproximateDerivation2 2 w δ) (h2 : (2 : F) ≠ 0) (u : Fin 4 → F)
    (hu : ∀ i, u i ≠ 0) {x y c : Fin 4} (hxc : x ≠ c) (hyc : y ≠ c) :
    coordinateError w u (w (halfSymbol D δ (u x / u c) (u y / u c))) ≤
        max (coordinateError w u (w (derivationHalfLog D δ (u x) (u y) (u c)))) (pairValuationSup D w u) ∧
      coordinateError w u (w (derivationHalfLog D δ (u x) (u y) (u c))) ≤
        max (coordinateError w u (w (halfSymbol D δ (u x / u c) (u y / u c)))) (pairValuationSup D w u) := by
  have h := derivation_half_log_comparison D w δ hδ h2 (hu x) (hu y) (hu c)
  have hm : coordinateError w u (max (w (logDeriv2 D (u x / u c))) (w (logDeriv2 D (u y / u c)))) ≤ pairValuationSup D w u := by
    rw [(coordinate_error_bound w u).map_max]
    exact max_le (derivation_error_propagation D w u hu hxc) (derivation_error_propagation D w u hu hyc)
  constructor
  · refine coordinate_error_max_bound w u ?_ hm
    have e : halfSymbol D δ (u x / u c) (u y / u c) = derivationHalfLog D δ (u x) (u y) (u c) +
        (halfSymbol D δ (u x / u c) (u y / u c) - derivationHalfLog D δ (u x) (u y) (u c)) := by ring
    rw [e]
    exact (Valuation.map_add _ _ _).trans (max_le_max le_rfl h)
  · refine coordinate_error_max_bound w u ?_ hm
    have e : derivationHalfLog D δ (u x) (u y) (u c) = halfSymbol D δ (u x / u c) (u y / u c) -
        (halfSymbol D δ (u x / u c) (u y / u c) - derivationHalfLog D δ (u x) (u y) (u c)) := by ring
    rw [e]
    exact (Valuation.map_sub _ _ _).trans (max_le_max le_rfl h)

theorem alg_closed_derivation_estimate {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (hK : WeightedSymbolSumBounds) (D : Derivation K F F) (u : Fin 4 → F) (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u)
    (w : Valuation F Γ) (δ q : F → F) (hwTwoLtOne : w 2 < 1) (hδ : IsApproximateDerivation2 2 w δ) (hq : QuadraticCorrectionBounds w δ q)
    (h2 : (2 : F) ≠ 0) (σ : Perm (Fin 4)) {a e c : Fin 4} (ha : σ 0 = a) (h1 : σ 1 = 0)
    (he : σ 2 = e) (hc : σ 3 = c) (hu0 : w (u 0) = maxCoordValuation w u) (huc : w (u c) = maxCoordValuation w u) :
    coordinateError w u (w (derivationHalfLog D δ (u 0) (u e) (u c))) ≤
      max (coordinateError w u (w (derivationHalfLog D δ (u a) (u e) (u c)))) (pairValuationSup D w u) := by
  have hc3 : w ((u ∘ σ) 3) = maxCoordValuation w (u ∘ σ) := by
    rw [coordinate_error_sup_bound]
    show w (u (σ 3)) = _
    rw [hc]
    exact huc
  have hk := (hK K F D (u ∘ σ) (matched_half_log_estimate hu σ) w δ q hwTwoLtOne hδ hq hc3).1
  simp only [Function.comp_apply, ha, h1, he, hc] at hk
  have hNonzero := hu.ne
  have hac : a ≠ c := by rw [← ha, ← hc]; exact σ.injective.ne (by decide)
  have hENeC : e ≠ c := by rw [← he, ← hc]; exact σ.injective.ne (by decide)
  have hZeroNeC : (0 : Fin 4) ≠ c := by rw [← h1, ← hc]; exact σ.injective.ne (by decide)
  have hA := derivation_half_log_comparison D w δ hδ h2 (hNonzero 0) (hNonzero e) (hNonzero c)
  have hB := derivation_half_log_comparison D w δ hδ h2 (hNonzero a) (hNonzero e) (hNonzero c)
  have e1 : u 0 * derivationHalfLog D δ (u 0) (u e) (u c) =
      (u 0 * halfSymbol D δ (u 0 / u c) (u e / u c) + u a * halfSymbol D δ (u a / u c) (u e / u c)) -
        u a * derivationHalfLog D δ (u a) (u e) (u c) -
        u a * (halfSymbol D δ (u a / u c) (u e / u c) - derivationHalfLog D δ (u a) (u e) (u c)) -
        u 0 * (halfSymbol D δ (u 0 / u c) (u e / u c) - derivationHalfLog D δ (u 0) (u e) (u c)) := by ring
  have hN : maxCoordValuation w u ≠ 0 := by rw [← hu0]; exact (map_ne_zero w).mpr (hNonzero 0)
  have hUaLe : w (u a) ≤ maxCoordValuation w u := coordinate_error_comparison w u a
  have key : maxCoordValuation w u * w (derivationHalfLog D δ (u 0) (u e) (u c)) ≤
      maxCoordValuation w u * max (w (derivationHalfLog D δ (u a) (u e) (u c)))
        (max (max (w (logDeriv2 D (u 0 / u c))) (w (logDeriv2 D (u e / u c)))) (w (logDeriv2 D (u a / u c)))) := by
    rw [← hu0, ← map_mul, e1, hu0]
    refine Valuation.map_sub_le _ (Valuation.map_sub_le _ (Valuation.map_sub_le _ ?_ ?_) ?_) ?_
    · refine hk.trans ?_
      rw [map_mul, huc]
      exact mul_le_mul_right (le_max_of_le_right (le_max_of_le_left (le_max_right _ _))) _
    · rw [map_mul]
      exact (mul_le_mul_left hUaLe _).trans (mul_le_mul_right (le_max_left _ _) _)
    · rw [map_mul]
      refine (mul_le_mul_left hUaLe _).trans (mul_le_mul_right ?_ _)
      refine hB.trans (max_le ?_ ?_)
      · exact le_max_of_le_right (le_max_right _ _)
      · exact le_max_of_le_right (le_max_of_le_left (le_max_right _ _))
    · rw [map_mul, hu0]
      exact mul_le_mul_right (hA.trans (le_max_of_le_right (le_max_left _ _))) _
  have hCancelled := (mul_le_mul_iff_of_pos_left (zero_lt_iff.mpr hN)).mp key
  refine coordinate_error_max_bound w u hCancelled ?_
  rw [(coordinate_error_bound w u).map_max, (coordinate_error_bound w u).map_max]
  exact max_le (max_le (derivation_error_propagation D w u hNonzero hZeroNeC) (derivation_error_propagation D w u hNonzero hENeC))
    (derivation_error_propagation D w u hNonzero hac)

theorem derivation_error_product_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (x y c : F) : derivationHalfLog D δ y c x = derivationHalfLog D δ x y c := by
  unfold derivationHalfLog; ring

theorem matched_derivation_error_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (hu0 : w (u 0) = maxCoordValuation w u) :
    ∃ c, c ≠ 0 ∧ w (u c) = maxCoordValuation w u := by
  by_contra hcon
  push_neg at hcon
  have hlt : ∀ c, c ≠ 0 → w (u c) < maxCoordValuation w u :=
    fun c hc => lt_of_le_of_ne (coordinate_error_comparison w u c) (hcon c hc)
  have hs := hu.eq
  rw [Fin.sum_univ_four] at hs
  have e : u 0 = -(u 1 + u 2 + u 3) := by linear_combination hs
  have h' : w (u 0) < maxCoordValuation w u := by
    rw [e, Valuation.map_neg]
    exact Valuation.map_add_lt _ (Valuation.map_add_lt _ (hlt 1 (by decide)) (hlt 2 (by decide)))
      (hlt 3 (by decide))
  exact h'.ne hu0

theorem coordinate_error_product_bound {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) {e : Γ}
    {P X Y Z : F} (h : P = X + Y + Z) (hP : coordinateError w u (w P) ≤ e)
    (hX : coordinateError w u (w X) ≤ e) (hY : coordinateError w u (w Y) ≤ e) :
    coordinateError w u (w Z) ≤ e := by
  have hZDef : Z = P - X - Y := by rw [h]; ring
  have hw : w Z ≤ max (max (w P) (w X)) (w Y) := by
    rw [hZDef]
    exact (Valuation.map_sub _ _ _).trans (max_le_max (Valuation.map_sub _ _ _) le_rfl)
  refine (coordinate_error_bound w u hw).trans ?_
  rw [(coordinate_error_bound w u).map_max, (coordinate_error_bound w u).map_max]
  exact max_le (max_le hP hX) hY

theorem alg_closed_derivation_error_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (hK : WeightedSymbolSumBounds) (D : Derivation K F F) (u : Fin 4 → F) (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u)
    (w : Valuation F Γ) (δ q : F → F) (hwTwoLtOne : w 2 < 1) (hδ : IsApproximateDerivation2 2 w δ) (hq : QuadraticCorrectionBounds w δ q)
    (h2 : (2 : F) ≠ 0) (hu0 : w (u 0) = maxCoordValuation w u) :
    coordinateError w u (w (derivationHalfLog D δ (u 0) (u 2) (u 3))) ≤
        max (coordinateError w u (w (derivationHalfLog D δ (u 1) (u 2) (u 3)))) (pairValuationSup D w u) ∧
      coordinateError w u (w (derivationHalfLog D δ (u 1) (u 0) (u 3))) ≤
        max (coordinateError w u (w (derivationHalfLog D δ (u 1) (u 2) (u 3)))) (pairValuationSup D w u) ∧
      coordinateError w u (w (derivationHalfLog D δ (u 1) (u 2) (u 0))) ≤
        max (coordinateError w u (w (derivationHalfLog D δ (u 1) (u 2) (u 3)))) (pairValuationSup D w u) := by
  have hsum : derivationHalfLog D δ (u 1) (u 2) (u 3) = derivationHalfLog D δ (u 0) (u 2) (u 3) +
      derivationHalfLog D δ (u 1) (u 0) (u 3) + derivationHalfLog D δ (u 1) (u 2) (u 0) := by
    unfold derivationHalfLog; ring
  have hP : coordinateError w u (w (derivationHalfLog D δ (u 1) (u 2) (u 3))) ≤
      max (coordinateError w u (w (derivationHalfLog D δ (u 1) (u 2) (u 3)))) (pairValuationSup D w u) :=
    le_max_left _ _
  obtain ⟨c, hc0, huc⟩ := matched_derivation_error_bound w u hu hu0
  fin_cases c
  · exact absurd rfl hc0
  · have hEst8 := alg_closed_derivation_estimate hK D u hu w δ q hwTwoLtOne hδ hq h2
      (Equiv.ofBijective ![2, 0, 3, 1] (by decide)) (a := 2) (e := 3) (c := 1)
      rfl rfl rfl rfl hu0 huc
    have hEst7 := alg_closed_derivation_estimate hK D u hu w δ q hwTwoLtOne hδ hq h2
      (Equiv.ofBijective ![3, 0, 2, 1] (by decide)) (a := 3) (e := 2) (c := 1)
      rfl rfl rfl rfl hu0 huc
    have e1 : derivationHalfLog D δ (u 0) (u 3) (u 1) = derivationHalfLog D δ (u 1) (u 0) (u 3) := by
      unfold derivationHalfLog; ring
    have e2 : derivationHalfLog D δ (u 2) (u 3) (u 1) = derivationHalfLog D δ (u 1) (u 2) (u 3) := by
      unfold derivationHalfLog; ring
    have hSimplify5 : derivationHalfLog D δ (u 0) (u 2) (u 1) = - derivationHalfLog D δ (u 1) (u 2) (u 0) := by
      unfold derivationHalfLog; ring
    have hProdEq58 : derivationHalfLog D δ (u 3) (u 2) (u 1) = - derivationHalfLog D δ (u 1) (u 2) (u 3) := by
      unfold derivationHalfLog; ring
    rw [e1, e2] at hEst8
    rw [hSimplify5, hProdEq58] at hEst7
    simp only [Valuation.map_neg] at hEst7
    exact ⟨coordinate_error_product_bound w u (by linear_combination hsum) hP hEst8 hEst7, hEst8, hEst7⟩
  · have hPowBound49 := alg_closed_derivation_estimate hK D u hu w δ q hwTwoLtOne hδ hq h2
      (Equiv.ofBijective ![1, 0, 3, 2] (by decide)) (a := 1) (e := 3) (c := 2)
      rfl rfl rfl rfl hu0 huc
    have hEst7 := alg_closed_derivation_estimate hK D u hu w δ q hwTwoLtOne hδ hq h2
      (Equiv.ofBijective ![3, 0, 1, 2] (by decide)) (a := 3) (e := 1) (c := 2)
      rfl rfl rfl rfl hu0 huc
    have e1 : derivationHalfLog D δ (u 0) (u 3) (u 2) = - derivationHalfLog D δ (u 0) (u 2) (u 3) := by
      unfold derivationHalfLog; ring
    have e2 : derivationHalfLog D δ (u 1) (u 3) (u 2) = - derivationHalfLog D δ (u 1) (u 2) (u 3) := by
      unfold derivationHalfLog; ring
    have hSimplify5 : derivationHalfLog D δ (u 0) (u 1) (u 2) = derivationHalfLog D δ (u 1) (u 2) (u 0) := by
      unfold derivationHalfLog; ring
    have hProdEq58 : derivationHalfLog D δ (u 3) (u 1) (u 2) = derivationHalfLog D δ (u 1) (u 2) (u 3) := by
      unfold derivationHalfLog; ring
    rw [e1, e2] at hPowBound49
    rw [hSimplify5, hProdEq58] at hEst7
    simp only [Valuation.map_neg] at hPowBound49
    exact ⟨hPowBound49, coordinate_error_product_bound w u (by linear_combination hsum) hP hPowBound49 hEst7, hEst7⟩
  · have hPowBound49 := alg_closed_derivation_estimate hK D u hu w δ q hwTwoLtOne hδ hq h2
      (Equiv.ofBijective ![1, 0, 2, 3] (by decide)) (a := 1) (e := 2) (c := 3)
      rfl rfl rfl rfl hu0 huc
    have hEst8 := alg_closed_derivation_estimate hK D u hu w δ q hwTwoLtOne hδ hq h2
      (Equiv.ofBijective ![2, 0, 1, 3] (by decide)) (a := 2) (e := 1) (c := 3)
      rfl rfl rfl rfl hu0 huc
    have e1 : derivationHalfLog D δ (u 0) (u 1) (u 3) = - derivationHalfLog D δ (u 1) (u 0) (u 3) := by
      unfold derivationHalfLog; ring
    have e2 : derivationHalfLog D δ (u 2) (u 1) (u 3) = - derivationHalfLog D δ (u 1) (u 2) (u 3) := by
      unfold derivationHalfLog; ring
    rw [e1, e2] at hEst8
    simp only [Valuation.map_neg] at hEst8
    exact ⟨hPowBound49, hEst8, coordinate_error_product_bound w u (by linear_combination hsum) hP hPowBound49 hEst8⟩

theorem alg_closed_derivation_case_estimate {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (hK : WeightedSymbolSumBounds) (D : Derivation K F F) (u : Fin 4 → F) (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u)
    (w : Valuation F Γ) (δ q : F → F) (hwTwoLtOne : w 2 < 1) (hδ : IsApproximateDerivation2 2 w δ) (hq : QuadraticCorrectionBounds w δ q)
    (h2 : (2 : F) ≠ 0) (hu0 : w (u 0) = maxCoordValuation w u) (i : Fin 3) :
    max (pairValuationSup D w u) (Finset.univ.sup fun k => normalizedRankWeight D w δ (u ∘ Equiv.swap 0 k)) =
      max (pairValuationSup D w u) (normalizedRankWeight D w δ (permutePairing i u)) := by
  obtain ⟨p1, p2, hBound⟩ := alg_closed_derivation_error_bound hK D u hu w δ q hwTwoLtOne hδ hq h2 hu0
  have hNonzero := hu.ne
  set B := coordinateError w u (w (derivationHalfLog D δ (u 1) (u 2) (u 3))) with hBDef
  set E := pairValuationSup D w u
  have hIndexJ : normalizedRankWeight D w δ (permutePairing i u) ≤ max B E ∧ B ≤ max (normalizedRankWeight D w δ (permutePairing i u)) E := by
    have ht : permutePairing i u = u ∘ Equiv.swap 1 i.succ := rfl
    rw [ht, derivation_half_log_error_bound]
    fin_cases i
    · have e1 : (Equiv.swap (1 : Fin 4) 1) 1 = 1 := rfl
      have e2 : (Equiv.swap (1 : Fin 4) 1) 2 = 2 := rfl
      have hSimplify5 : (Equiv.swap (1 : Fin 4) 1) 3 = 3 := rfl
      show coordinateError w u (w (halfSymbol D δ (u ((Equiv.swap (1 : Fin 4) 1) 1) /
          u ((Equiv.swap (1 : Fin 4) 1) 3))
        (u ((Equiv.swap (1 : Fin 4) 1) 2) / u ((Equiv.swap (1 : Fin 4) 1) 3)))) ≤ max B E ∧ _
      rw [e1, e2, hSimplify5]
      have := derivation_coordinate_comparison D w δ hδ h2 u hNonzero (x := 1) (y := 2) (c := 3) (by decide) (by decide)
      exact this
    · have e1 : (Equiv.swap (1 : Fin 4) 2) 1 = 2 := rfl
      have e2 : (Equiv.swap (1 : Fin 4) 2) 2 = 1 := rfl
      have hSimplify5 : (Equiv.swap (1 : Fin 4) 2) 3 = 3 := rfl
      show coordinateError w u (w (halfSymbol D δ (u ((Equiv.swap (1 : Fin 4) 2) 1) /
          u ((Equiv.swap (1 : Fin 4) 2) 3))
        (u ((Equiv.swap (1 : Fin 4) 2) 2) / u ((Equiv.swap (1 : Fin 4) 2) 3)))) ≤ max B E ∧ _
      rw [e1, e2, hSimplify5]
      have := derivation_coordinate_comparison D w δ hδ h2 u hNonzero (x := 2) (y := 1) (c := 3) (by decide) (by decide)
      have e : derivationHalfLog D δ (u 2) (u 1) (u 3) = - derivationHalfLog D δ (u 1) (u 2) (u 3) := by
        unfold derivationHalfLog; ring
      rw [e, Valuation.map_neg] at this
      exact this
    · have e1 : (Equiv.swap (1 : Fin 4) 3) 1 = 3 := rfl
      have e2 : (Equiv.swap (1 : Fin 4) 3) 2 = 2 := rfl
      have hSimplify5 : (Equiv.swap (1 : Fin 4) 3) 3 = 1 := rfl
      show coordinateError w u (w (halfSymbol D δ (u ((Equiv.swap (1 : Fin 4) 3) 1) /
          u ((Equiv.swap (1 : Fin 4) 3) 3))
        (u ((Equiv.swap (1 : Fin 4) 3) 2) / u ((Equiv.swap (1 : Fin 4) 3) 3)))) ≤ max B E ∧ _
      rw [e1, e2, hSimplify5]
      have := derivation_coordinate_comparison D w δ hδ h2 u hNonzero (x := 3) (y := 2) (c := 1) (by decide) (by decide)
      have e : derivationHalfLog D δ (u 3) (u 2) (u 1) = - derivationHalfLog D δ (u 1) (u 2) (u 3) := by
        unfold derivationHalfLog; ring
      rw [e, Valuation.map_neg] at this
      exact this
  have hT : ∀ k, normalizedRankWeight D w δ (u ∘ Equiv.swap 0 k) ≤ max B E := by
    intro k
    rw [derivation_half_log_error_bound]
    fin_cases k
    · have e1 : (Equiv.swap (0 : Fin 4) 0) 1 = 1 := rfl
      have e2 : (Equiv.swap (0 : Fin 4) 0) 2 = 2 := rfl
      have hSimplify5 : (Equiv.swap (0 : Fin 4) 0) 3 = 3 := rfl
      show coordinateError w u (w (halfSymbol D δ (u ((Equiv.swap (0 : Fin 4) 0) 1) /
          u ((Equiv.swap (0 : Fin 4) 0) 3))
        (u ((Equiv.swap (0 : Fin 4) 0) 2) / u ((Equiv.swap (0 : Fin 4) 0) 3)))) ≤ max B E
      rw [e1, e2, hSimplify5]
      exact (derivation_coordinate_comparison D w δ hδ h2 u hNonzero (x := 1) (y := 2) (c := 3) (by decide) (by decide)).1
    · have e1 : (Equiv.swap (0 : Fin 4) 1) 1 = 0 := rfl
      have e2 : (Equiv.swap (0 : Fin 4) 1) 2 = 2 := rfl
      have hSimplify5 : (Equiv.swap (0 : Fin 4) 1) 3 = 3 := rfl
      show coordinateError w u (w (halfSymbol D δ (u ((Equiv.swap (0 : Fin 4) 1) 1) /
          u ((Equiv.swap (0 : Fin 4) 1) 3))
        (u ((Equiv.swap (0 : Fin 4) 1) 2) / u ((Equiv.swap (0 : Fin 4) 1) 3)))) ≤ max B E
      rw [e1, e2, hSimplify5]
      exact le_max_trans_same_right
        (derivation_coordinate_comparison D w δ hδ h2 u hNonzero (x := 0) (y := 2) (c := 3) (by decide) (by decide)).1 p1
    · have e1 : (Equiv.swap (0 : Fin 4) 2) 1 = 1 := rfl
      have e2 : (Equiv.swap (0 : Fin 4) 2) 2 = 0 := rfl
      have hSimplify5 : (Equiv.swap (0 : Fin 4) 2) 3 = 3 := rfl
      show coordinateError w u (w (halfSymbol D δ (u ((Equiv.swap (0 : Fin 4) 2) 1) /
          u ((Equiv.swap (0 : Fin 4) 2) 3))
        (u ((Equiv.swap (0 : Fin 4) 2) 2) / u ((Equiv.swap (0 : Fin 4) 2) 3)))) ≤ max B E
      rw [e1, e2, hSimplify5]
      exact le_max_trans_same_right
        (derivation_coordinate_comparison D w δ hδ h2 u hNonzero (x := 1) (y := 0) (c := 3) (by decide) (by decide)).1 p2
    · have e1 : (Equiv.swap (0 : Fin 4) 3) 1 = 1 := rfl
      have e2 : (Equiv.swap (0 : Fin 4) 3) 2 = 2 := rfl
      have hSimplify5 : (Equiv.swap (0 : Fin 4) 3) 3 = 0 := rfl
      show coordinateError w u (w (halfSymbol D δ (u ((Equiv.swap (0 : Fin 4) 3) 1) /
          u ((Equiv.swap (0 : Fin 4) 3) 3))
        (u ((Equiv.swap (0 : Fin 4) 3) 2) / u ((Equiv.swap (0 : Fin 4) 3) 3)))) ≤ max B E
      rw [e1, e2, hSimplify5]
      exact le_max_trans_same_right
        (derivation_coordinate_comparison D w δ hδ h2 u hNonzero (x := 1) (y := 2) (c := 0) (by decide) (by decide)).1 hBound
  have hBLeMax : B ≤ max (normalizedRankWeight D w δ (u ∘ Equiv.swap 0 0)) E := by
    rw [derivation_half_log_error_bound]
    have e1 : (Equiv.swap (0 : Fin 4) 0) 1 = 1 := rfl
    have e2 : (Equiv.swap (0 : Fin 4) 0) 2 = 2 := rfl
    have hSimplify5 : (Equiv.swap (0 : Fin 4) 0) 3 = 3 := rfl
    show B ≤ max (coordinateError w u (w (halfSymbol D δ (u ((Equiv.swap (0 : Fin 4) 0) 1) /
        u ((Equiv.swap (0 : Fin 4) 0) 3))
      (u ((Equiv.swap (0 : Fin 4) 0) 2) / u ((Equiv.swap (0 : Fin 4) 0) 3))))) E
    rw [e1, e2, hSimplify5]
    exact (derivation_coordinate_comparison D w δ hδ h2 u hNonzero (x := 1) (y := 2) (c := 3) (by decide) (by decide)).2
  apply le_antisymm
  · refine max_le (le_max_left _ _) (Finset.sup_le fun k _ => ?_)
    rw [max_comm]
    exact le_max_trans_same_right (hT k) hIndexJ.2
  · refine max_le (le_max_left _ _) ?_
    have h1 := le_max_trans_same_right hIndexJ.1 hBLeMax
    refine h1.trans (max_le ?_ (le_max_left _ _))
    exact le_max_of_le_right (Finset.le_sup (f := fun k => normalizedRankWeight D w δ (u ∘ Equiv.swap 0 k))
      (Finset.mem_univ 0))

theorem zero_and_dim_div_congr {a b a' b' : Γ} (h : (a = 0 ↔ a' = 0) ∧ size2 a = size2 a')
    (h' : (b = 0 ↔ b' = 0) ∧ size2 b = size2 b') :
    (a / b = 0 ↔ a' / b' = 0) ∧ size2 (a / b) = size2 (a' / b') := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact zero_and_dim_mul_congr h (zero_and_dim_inv_congr h')

theorem matched_derivation_dim_congr {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (g : F) :
    (S.w d g = 0 ↔ S.projectedUnitValuation g = 0) ∧ size2 (S.w d g) = size2 (S.projectedUnitValuation g) :=
  ⟨by simp only [map_eq_zero], S.size d g⟩

theorem derivation_error_dim_congr {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (u : Fin 4 → F) :
    ((pairValuationSup D (S.w d) u = 0 ↔ pairValuationSup D S.projectedUnitValuation u = 0) ∧ size2 (pairValuationSup D (S.w d) u) = size2 (pairValuationSup D S.projectedUnitValuation u)) ∧
      ((pairValuationMax D (S.w d) u = 0 ↔ pairValuationMax D S.projectedUnitValuation u = 0) ∧ size2 (pairValuationMax D (S.w d) u) = size2 (pairValuationMax D S.projectedUnitValuation u)) := by
  have hA : (maxCoordValuation (S.w d) u = 0 ↔ maxCoordValuation S.projectedUnitValuation u = 0) ∧ size2 (maxCoordValuation (S.w d) u) = size2 (maxCoordValuation S.projectedUnitValuation u) :=
    zero_and_dim_sup_congr _ _ _ fun i => matched_derivation_dim_congr S d (u i)
  have hp : ∀ i j, (pp D (S.w d) u i j = 0 ↔ pp D S.projectedUnitValuation u i j = 0) ∧
      size2 (pp D (S.w d) u i j) = size2 (pp D S.projectedUnitValuation u i j) := by
    intro i j
    unfold pp
    exact zero_and_dim_div_congr (matched_derivation_dim_congr S d _) (zero_and_dim_pow_congr hA 2)
  unfold pairValuationSup pairValuationMax
  exact ⟨zero_and_dim_sup_congr _ _ _ fun c => hp c.1 c.2, zero_and_dim_max_congr (hp 0 1) (hp 2 3)⟩

theorem derivation_product_dim_congr {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) : pairValuationMax D w u ≤ pairValuationSup D w u := by
  unfold pairValuationMax
  exact max_le
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (0, 1)))
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (2, 3)))

theorem derivation_threshold_dim_congr {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) : pairValuationSup D w u ≠ 0 := by
  obtain ⟨a, b, hab⟩ := hu.exists_nondegenerate_index
  have hNonzero := hu.ne
  have hN : maxCoordValuation w u ≠ 0 := fun h => hNonzero 0 ((map_eq_zero w).mp
    (le_antisymm (h ▸ coordinate_error_comparison w u 0) zero_le))
  intro h
  have hle : pp D w u a b ≤ pairValuationSup D w u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (a, b))
  rw [h] at hle
  have h0 : pp D w u a b = 0 := le_antisymm hle zero_le
  unfold pp at h0
  rcases div_eq_zero_iff.mp h0 with h1 | h1
  · rw [map_eq_zero] at h1
    have hom : logDeriv2 D (u a / u b) ≠ 0 := div_ne_zero hab (div_ne_zero (hNonzero a) (hNonzero b))
    exact mul_ne_zero (mul_ne_zero (hNonzero a) (hNonzero b)) (pow_ne_zero 7 hom) h1
  · exact pow_ne_zero 2 hN h1

theorem valuation_dim_case_assembly (hA : LocalSymbolBounds) (hS : RadiusProperties) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (S : DirectionalValuationSystem 2 K F D)
    (q0 : F → F) (q : S.Dir → F → F) (hB : ∃ t, IsDerivativeControlParameter2 S t) (hLevel34 : QuadraticCorrectionBounds S.projectedUnitValuation S.δ0 q0)
    (hq : ∀ d, QuadraticCorrectionBounds (S.w d) (S.δ d) (q d)) (d : S.Dir)
    (i : Fin 3) (hi : pairValuationMax D (S.w d) (permutePairing i u) < pairValuationSup D (S.w d) u) (h0 : ¬ HasSubmaximalPairing D S.projectedUnitValuation u) (hN : ¬ LocalConfiguration D (S.w d) (permutePairing i u))
    (hd : S.w d (permutePairing i u 0) = maxCoordValuation (S.w d) (permutePairing i u)) :
    size2 (localValuationBound D (S.w d) (S.δ d) (permutePairing i u)) = size2 (pairingGrowth D S.projectedUnitValuation S.δ0 u) := by
  classical
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have hK : WeightedSymbolSumBounds := hA.2.2.1
  have hNonzero := hu.ne
  have hBaseTwoLtOne : S.projectedUnitValuation 2 < 1 := by simpa using S.small
  have hSwapFirst : permutePairing i u 0 = u 0 := by
    show u (Equiv.swap 1 i.succ 0) = u 0
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero i).symm]
  have hFInvariant : ∀ w : Valuation F Γ, pairValuationSup D w (permutePairing i u) = pairValuationSup D w u :=
    fun w => derivation_coordinate_error_bound D w u _
  have hNInvariant : ∀ w : Valuation F Γ, maxCoordValuation w (permutePairing i u) = maxCoordValuation w u := fun w => coordinate_error_sup_bound w u _
  have hd' : S.w d (u 0) = maxCoordValuation (S.w d) u := by rw [← hNInvariant, ← hd, hSwapFirst]
  have hu0 : S.projectedUnitValuation (u 0) = maxCoordValuation S.projectedUnitValuation u := by
    apply le_antisymm (coordinate_error_comparison _ u 0)
    refine Finset.sup_le fun j _ => ?_
    have hj : S.w d (u j) ≤ S.w d (u 0) := (coordinate_error_comparison _ u j).trans hd'.ge
    have hl := dim_le_of_le8 ((_root_.map_ne_zero _).mpr (hNonzero j)) hj
    rw [S.size, S.size] at hl
    exact dim_comparison_of_order_eq ((_root_.map_ne_zero _).mpr (hNonzero j))
      ((_root_.map_ne_zero _).mpr (hNonzero 0))
      (S.real2 _) (S.real2 _) hl
  have hP := alg_closed_derivation_case_estimate hK D u hu S.projectedUnitValuation S.δ0 q0 hBaseTwoLtOne S.generatorPencil2 hLevel34 h2 hu0 i
  have hTotal4 : pairingGrowth D S.projectedUnitValuation S.δ0 u =
      max (pairValuationSup D S.projectedUnitValuation (permutePairing i u)) (normalizedRankWeight D S.projectedUnitValuation S.δ0 (permutePairing i u)) ^ 14 := by
    unfold pairingGrowth
    rw [dif_neg h0, hP, hFInvariant]
  have hMatched18 : ArithmeticCore.DiophantineExamples.NondegenerateSolution D (permutePairing i u) := matched_half_log_estimate hu _
  have hENonneg : pairValuationSup D S.projectedUnitValuation (permutePairing i u) ≠ 0 := derivation_threshold_dim_congr D S.projectedUnitValuation _ hMatched18
  have hNormEqMax : pairValuationMax D S.projectedUnitValuation (permutePairing i u) = pairValuationSup D S.projectedUnitValuation (permutePairing i u) := by
    refine le_antisymm (derivation_product_dim_congr D _ _) ?_
    rw [hFInvariant]
    exact not_lt.mp fun h => h0 ⟨i, h⟩
  obtain ⟨hIff, hNe⟩ := derivation_error_dim_congr D S d (permutePairing i u)
  have hFNe : pairValuationSup D (S.w d) (permutePairing i u) ≠ 0 := fun h => hENonneg (hIff.1.mp h)
  have hApprox75 : pairValuationMax D (S.w d) (permutePairing i u) ≠ 0 := fun h => hENonneg (hNormEqMax ▸ hNe.1.mp h)
  have hDimEq : size2 (pairValuationMax D (S.w d) (permutePairing i u)) = size2 (pairValuationSup D (S.w d) (permutePairing i u)) := by
    rw [hNe.2, hIff.2, hNormEqMax]
  have hC := dim_max_pair_rank_eq_base K F D S d (permutePairing i u)
  have hjs : symbolOrMinorSize D (S.w d) (S.δ d) (permutePairing i u) = normalizedRankWeight D (S.w d) (S.δ d) (permutePairing i u) := by
    unfold symbolOrMinorSize
    rw [if_neg hN, if_pos hd]
  set v := permutePairing i u with hvDef
  set E := pairValuationSup D (S.w d) v with hEEq
  set J := normalizedRankWeight D (S.w d) (S.δ d) v with hJDef2
  set M := max E J with hMDef
  set s := pairMaxRatio (S.w d) v with hsDef
  have hNormEq46 : maxCoordValuation (S.w d) v ≠ 0 := by
    rw [hNInvariant, ← hd']; exact (_root_.map_ne_zero _).mpr (hNonzero 0)
  have hs1 : s ≤ 1 := by
    rw [hsDef, pairMaxRatio, div_le_one₀ (zero_lt_iff.mpr hNormEq46)]
    exact min_le_left _ _ |>.trans (max_le (coordinate_error_comparison _ v 0) (coordinate_error_comparison _ v 1))
  have hs0 : s ≠ 0 := by
    rw [hsDef, pairMaxRatio]
    refine div_ne_zero ?_ hNormEq46
    refine ne_of_gt (lt_min ?_ ?_)
    · exact lt_max_of_lt_left (zero_lt_iff.mpr ((_root_.map_ne_zero _).mpr (hMatched18.ne 0)))
    · exact lt_max_of_lt_left (zero_lt_iff.mpr ((_root_.map_ne_zero _).mpr (hMatched18.ne 2)))
  have hx : S.w d (v 0 + v 1) / maxCoordValuation (S.w d) v ≤ s := by
    rw [hsDef, pairMaxRatio]
    refine div_le_div_of_nonneg_right (le_min (Valuation.map_add _ _ _) ?_) zero_le
    have hs := hMatched18.eq
    rw [Fin.sum_univ_four] at hs
    have e : v 0 + v 1 = -(v 2 + v 3) := by linear_combination hs
    rw [e, Valuation.map_neg]
    exact Valuation.map_add _ _ _
  have hELeM2 : E ≤ M := le_max_left _ _
  have hJLeM : J ≤ M := le_max_right _ _
  have hMatrixLe : localValuationBound D (S.w d) (S.δ d) v ≤ M ^ 14 := by
    unfold localValuationBound
    rw [hjs]
    refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
    · calc (pairValuationSup D (S.w d) v * pairValuationMax D (S.w d) v) ^ 7 ≤ (M * M) ^ 7 :=
            pow_le_pow_left' (mul_le_mul' hELeM2 ((derivation_product_dim_congr D _ v).trans hELeM2)) 7
        _ = M ^ 14 := by rw [← pow_two, ← pow_mul]
    · have h1 : (S.w d (v 0 + v 1) / maxCoordValuation (S.w d) v) ^ 7 ≤ s ^ 5 := by
        calc (S.w d (v 0 + v 1) / maxCoordValuation (S.w d) v) ^ 7 ≤ s ^ 7 := pow_le_pow_left' hx 7
          _ = s ^ 5 * s ^ 2 := by rw [← pow_add]
          _ ≤ s ^ 5 := mul_le_of_le_one_right' (pow_le_one' hs1 2)
      have h2' : (S.w d (v 0 + v 1) / maxCoordValuation (S.w d) v) ^ 7 * E ^ 2 / s ^ 5 ≤ M ^ 2 := by
        rw [div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero 5 hs0)), mul_comm (M ^ 2)]
        exact mul_le_mul' h1 (pow_le_pow_left' hELeM2 2)
      calc ((S.w d (v 0 + v 1) / maxCoordValuation (S.w d) v) ^ 7 * pairValuationSup D (S.w d) v ^ 2 / s ^ 5) ^ 7
          ≤ (M ^ 2) ^ 7 := pow_le_pow_left' h2' 7
        _ = M ^ 14 := by rw [← pow_mul]
    · calc (s * pairValuationSup D (S.w d) v) ^ 6 * J ^ 8 ≤ M ^ 6 * M ^ 8 :=
            mul_le_mul' (pow_le_pow_left' ((mul_le_of_le_one_left' hs1).trans hELeM2) 6)
              (pow_le_pow_left' hJLeM 8)
        _ = M ^ 14 := by rw [← pow_add]
    · exact pow_le_pow_left' hJLeM 14
  have hProdPowLe : (E * pairValuationMax D (S.w d) v) ^ 7 ≤ localValuationBound D (S.w d) (S.δ d) v := by
    unfold localValuationBound
    exact le_max_of_le_left (le_max_left _ _)
  have hJPowLe : J ^ 14 ≤ localValuationBound D (S.w d) (S.δ d) v := by
    unfold localValuationBound
    rw [hjs]
    exact le_max_of_le_right (le_max_right _ _)
  have hProdNe2 : E * pairValuationMax D (S.w d) v ≠ 0 := mul_ne_zero hFNe hApprox75
  have hNotLt17 : localValuationBound D (S.w d) (S.δ d) v ≠ 0 := fun h =>
    pow_ne_zero 7 hProdNe2 (le_antisymm (h ▸ hProdPowLe) zero_le)
  have hMaxNe16 : M ≠ 0 := fun h => hFNe (le_antisymm (h ▸ hELeM2) zero_le)
  have hDimMatrix : size2 (localValuationBound D (S.w d) (S.δ d) v) = 14 * size2 M := by
    have hu1 := dim_le_of_le8 hNotLt17 hMatrixLe
    have hDimEqPow := dim_le_of_le8 (pow_ne_zero 7 hProdNe2) hProdPowLe
    rw [dim_pow5 hMaxNe16] at hu1
    rw [dim_pow5 hProdNe2, dim_mul5 hFNe hApprox75, hDimEq] at hDimEqPow
    push_cast at hu1 hDimEqPow
    by_cases hIndexJ : J = 0
    · have hMEqE : M = E := by rw [hMDef, hIndexJ]; exact max_eq_left zero_le
      rw [hMEqE] at hu1 ⊢
      linarith
    · have hDimPow14 := dim_le_of_le8 (pow_ne_zero 14 hIndexJ) hJPowLe
      rw [dim_pow5 hIndexJ] at hDimPow14
      push_cast at hDimPow14
      rw [hMDef, dim_max2 hFNe hIndexJ] at hu1 ⊢
      rcases le_total (size2 E) (size2 J) with h | h
      · rw [max_eq_right h] at hu1 ⊢; linarith
      · rw [max_eq_left h] at hu1 ⊢; linarith
  have hMaxNe : max (pairValuationSup D S.projectedUnitValuation v) (normalizedRankWeight D S.projectedUnitValuation S.δ0 v) ≠ 0 := fun h =>
    hENonneg (le_antisymm (h ▸ le_max_left _ _) zero_le)
  rw [hDimMatrix, hTotal4, dim_pow5 hMaxNe, ← hC]
  push_cast
  ring


def liftDim (r : ℝ) : Γ :=
  ((Multiplicative.ofAdd (toLex (r, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

def flatten2 (γ : Γ) : Γ := if γ = 0 then 0 else liftDim (size2 γ)

theorem dim_coe_lex3 (x : Multiplicative (ℝ ×ₗ ℤ)) :
    size2 (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by
  simp [size2]

theorem valuation_order_coe_lex3 (x : Multiplicative (ℝ ×ₗ ℤ)) :
    secondaryOrder (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by
  simp [secondaryOrder]

theorem dim_lift_dim (r : ℝ) : size2 (liftDim r) = r := by
  simp [liftDim, dim_coe_lex3]

theorem lift_dim_ne_zero (r : ℝ) : liftDim r ≠ 0 := by
  simp [liftDim]

theorem lift_dim_add (r s : ℝ) :
    liftDim (r + s) = liftDim r * liftDim s := by
  simp only [liftDim, ← WithZero.coe_mul, ← ofAdd_add]
  congr 2

theorem lift_dim_mono {r s : ℝ} (h : r ≤ s) : liftDim r ≤ liftDim s := by
  simp only [liftDim, WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  rcases h.lt_or_eq with h | h
  · exact (Prod.Lex.lt_iff.2 (Or.inl (by simpa using h))).le
  · subst h; exact le_rfl

theorem dim_mul_of_ne_zero6 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : size2 (a * b) = size2 a + size2 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  rw [← WithZero.coe_mul]
  simp only [dim_coe_lex3, toAdd_mul]
  rfl

theorem dim_le_of_le_of_ne_zero {a b : Γ} (ha : a ≠ 0) (h : a ≤ b) : size2 a ≤ size2 b := by
  have hb : b ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ha) h)
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [dim_coe_lex3]
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le] at h
  rcases Prod.Lex.le_iff.1 h with h | ⟨h, _⟩
  · exact h.le
  · exact h.le

theorem eq_lift_dim_of_order_zero {a : Γ} (ha : a ≠ 0) (h0 : secondaryOrder a = 0) : a = liftDim (size2 a) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  rw [valuation_order_coe_lex3] at h0
  simp only [liftDim, dim_coe_lex3, WithZero.coe_inj]
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  simp only [toAdd_ofAdd, ofLex_toLex]
  ext
  · rfl
  · simp; omega

theorem flatten_zero : flatten2 0 = 0 := by simp [flatten2]

theorem flatten_of_ne_zero {a : Γ} (ha : a ≠ 0) : flatten2 a = liftDim (size2 a) := by
  simp [flatten2, ha]

theorem dim_flatten (a : Γ) : size2 (flatten2 a) = size2 a := by
  by_cases ha : a = 0
  · simp [ha, flatten_zero]
  · rw [flatten_of_ne_zero ha, dim_lift_dim]

theorem flatten_eq_self_of_order_zero {a : Γ} (h0 : secondaryOrder a = 0) : flatten2 a = a := by
  by_cases ha : a = 0
  · simp [ha, flatten_zero]
  · rw [flatten_of_ne_zero ha, ← eq_lift_dim_of_order_zero ha h0]

def flattenHom : Γ →*₀ Γ where
  toFun := flatten2
  map_zero' := flatten_zero
  map_one' := by
    rw [flatten_of_ne_zero one_ne_zero]
    have : size2 (1 : Γ) = 0 := by
      have h := dim_mul_of_ne_zero6 (one_ne_zero : (1 : Γ) ≠ 0) one_ne_zero
      rw [one_mul] at h; linarith
    rw [this]; rfl
  map_mul' a b := by
    by_cases ha : a = 0
    · simp [ha, flatten_zero]
    by_cases hb : b = 0
    · simp [hb, flatten_zero]
    rw [flatten_of_ne_zero ha, flatten_of_ne_zero hb, flatten_of_ne_zero (mul_ne_zero ha hb),
      dim_mul_of_ne_zero6 ha hb, lift_dim_add]

theorem flatten_hom_apply (a : Γ) : flattenHom a = flatten2 a := rfl

theorem flatten_monotone : Monotone flatten2 := by
  intro a b h
  by_cases ha : a = 0
  · simp [ha, flatten_zero]
  have hb : b ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ha) h)
  rw [flatten_of_ne_zero ha, flatten_of_ne_zero hb]
  exact lift_dim_mono (dim_le_of_le_of_ne_zero ha h)

theorem flatten_max (a b : Γ) :
    flatten2 (max a b) = max (flatten2 a) (flatten2 b) :=
  flatten_monotone.map_max

theorem flatten_min (a b : Γ) :
    flatten2 (min a b) = min (flatten2 a) (flatten2 b) :=
  flatten_monotone.map_min

theorem flatten_div (a b : Γ) :
    flatten2 (a / b) = flatten2 a / flatten2 b :=
  map_div₀ flattenHom a b

theorem flatten_mul (a b : Γ) :
    flatten2 (a * b) = flatten2 a * flatten2 b :=
  map_mul flattenHom a b

theorem flatten_pow (a : Γ) (n : ℕ) : flatten2 (a ^ n) = flatten2 a ^ n :=
  map_pow flattenHom a n

theorem flatten_sup {ι : Type} (s : Finset ι) (f : ι → Γ) :
    flatten2 (s.sup f) = s.sup fun i => flatten2 (f i) :=
  Finset.apply_sup_eq_sup_comp_of_linearOrder _ flatten_monotone (by
    show flatten2 ⊥ = ⊥
    exact flatten_zero)

theorem flatten_eq_of_dim_eq {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : size2 a = size2 b) :
    flatten2 a = flatten2 b := by
  rw [flatten_of_ne_zero ha, flatten_of_ne_zero hb, h]

theorem matched_derivation_flatten_eq {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (g : F) : flatten2 (S.w d g) = S.projectedUnitValuation g := by
  by_cases hg : g = 0
  · simp [hg, flatten_zero]
  have h1 : S.w d g ≠ 0 := by simpa using hg
  have h2 : S.projectedUnitValuation g ≠ 0 := by simpa using hg
  rw [flatten_of_ne_zero h1, S.size d g, ← eq_lift_dim_of_order_zero h2 (S.real2 g)]

theorem matched_generator_flatten_eq {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (g : F) : flatten2 (S.projectedUnitValuation g) = S.projectedUnitValuation g :=
  flatten_eq_self_of_order_zero (S.real2 g)

theorem coordinate_sup_flatten_eq {F : Type} [Field F] {w' w : Valuation F Γ}
    (hw : ∀ g, flatten2 (w' g) = w g) (v : Fin 4 → F) : flatten2 (maxCoordValuation w' v) = maxCoordValuation w v := by
  unfold maxCoordValuation; rw [flatten_sup]; simp only [hw]

theorem derivation_flatten_eq {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w' w : Valuation F Γ} (hw : ∀ g, flatten2 (w' g) = w g) (v : Fin 4 → F) (i j : Fin 4) :
    flatten2 (pp D w' v i j) = pp D w v i j := by
  unfold pp; rw [flatten_div, flatten_pow, hw, coordinate_sup_flatten_eq hw]

theorem generator_flatten_eq {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w' w : Valuation F Γ} (hw : ∀ g, flatten2 (w' g) = w g) (v : Fin 4 → F) :
    flatten2 (pairValuationSup D w' v) = pairValuationSup D w v := by
  unfold pairValuationSup; rw [flatten_sup]; simp only [derivation_flatten_eq D hw]

theorem derivation_ratio_flatten_eq {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w' w : Valuation F Γ} (hw : ∀ g, flatten2 (w' g) = w g) (v : Fin 4 → F) :
    flatten2 (pairValuationMax D w' v) = pairValuationMax D w v := by
  unfold pairValuationMax; rw [flatten_max, derivation_flatten_eq D hw, derivation_flatten_eq D hw]

theorem coordinate_product_flatten_eq {F : Type} [Field F] {w' w : Valuation F Γ}
    (hw : ∀ g, flatten2 (w' g) = w g) (v : Fin 4 → F) : flatten2 (pairMaxRatio w' v) = pairMaxRatio w v := by
  unfold pairMaxRatio
  rw [flatten_div, flatten_min, flatten_max, flatten_max,
    coordinate_sup_flatten_eq hw]
  simp only [hw]

theorem derivation_product_flatten_eq {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w' w : Valuation F Γ} (hw : ∀ g, flatten2 (w' g) = w g) (δ : F → F) (v : Fin 4 → F) :
    flatten2 (normalizedRankWeight D w' δ v) = normalizedRankWeight D w δ v := by
  unfold normalizedRankWeight; rw [flatten_div, flatten_pow, hw, coordinate_sup_flatten_eq hw]

theorem derivation_threshold_flatten_eq {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w' w : Valuation F Γ} (hw : ∀ g, flatten2 (w' g) = w g) (δ : F → F) (v : Fin 4 → F) :
    flatten2 (localValuationBound D w' δ v) = max (max ((pairValuationSup D w v * pairValuationMax D w v) ^ 7)
      (((w (v 0 + v 1) / maxCoordValuation w v) ^ 7 * pairValuationSup D w v ^ 2 / pairMaxRatio w v ^ 5) ^ 7))
      (max ((pairMaxRatio w v * pairValuationSup D w v) ^ 6 * flatten2 (symbolOrMinorSize D w' δ v) ^ 8)
        (flatten2 (symbolOrMinorSize D w' δ v) ^ 14)) := by
  unfold localValuationBound
  simp only [flatten_max, flatten_pow, flatten_mul, flatten_div,
    generator_flatten_eq D hw, derivation_ratio_flatten_eq D hw, coordinate_product_flatten_eq hw, coordinate_sup_flatten_eq hw, hw]

theorem mul_le_mul_left2 {a b c : Γ} (h : b ≤ c) : a * b ≤ a * c := by gcongr

theorem mul_le_mul_right2 {a b c : Γ} (h : b ≤ c) : b * a ≤ c * a := by gcongr

theorem derivation_flatten_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : logDeriv2 D (x / y) = logDeriv2 D x - logDeriv2 D y := by
  unfold logDeriv2
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

def evenDerivationTerm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ : F → F)
    (x y : F) : F := δ x / x * (D y / y) - δ y / y * (D x / x)

def oddDerivationTerm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ : F → F)
    (x y z : F) : F :=
  (evenDerivationTerm D δ x y + evenDerivationTerm D δ y z + evenDerivationTerm D δ z x) / 2

theorem valuation_even_term_bound {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (ha : IsApproximateDerivation2 2 w δ) {x z : F} (hz : z ≠ 0) :
    w (δ x - x / z * δ z - z * δ (x / z)) ≤ w 2 * w x := by
  have h := ha.mul (x / z) z
  rw [div_mul_cancel₀ x hz, ← map_mul, div_mul_cancel₀ x hz, Nat.cast_ofNat] at h
  exact h

theorem derivation_even_term_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (ha : IsApproximateDerivation2 2 w δ) (h2 : (2 : F) ≠ 0) {x y z : F}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    w (halfSymbol D δ (x / z) (y / z) - oddDerivationTerm D δ x y z) ≤
      max (w (logDeriv2 D (x / z))) (w (logDeriv2 D (y / z))) := by
  set ex := δ x - x / z * δ z - z * δ (x / z) with hex
  set quotDefect := δ y - y / z * δ z - z * δ (y / z) with hLoc5
  have key : halfSymbol D δ (x / z) (y / z) - oddDerivationTerm D δ x y z =
      (quotDefect / y * logDeriv2 D (x / z) - ex / x * logDeriv2 D (y / z)) / 2 := by
    rw [derivation_flatten_bound D hx hz, derivation_flatten_bound D hy hz, hex, hLoc5]
    unfold halfSymbol symbol oddDerivationTerm evenDerivationTerm logDeriv2
    rw [Derivation.leibniz_div, Derivation.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
    ring
  have hTwoPos7 : w 2 ≠ 0 := by simpa using h2
  have hRatioLe : w (ex / x) ≤ w 2 := by
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 (by simpa using hx))]; exact valuation_even_term_bound ha hz
  have hRatioLeY : w (quotDefect / y) ≤ w 2 := by
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 (by simpa using hy))]; exact valuation_even_term_bound ha hz
  rw [key, map_div₀, div_le_iff₀ (zero_lt_iff.2 hTwoPos7)]
  refine (Valuation.map_sub _ _ _).trans ?_
  rw [map_mul, map_mul]
  refine max_le ?_ ?_
  · calc w (quotDefect / y) * w (logDeriv2 D (x / z)) ≤ w 2 * w (logDeriv2 D (x / z)) := mul_le_mul_right2 hRatioLeY
      _ ≤ max (w (logDeriv2 D (x / z))) (w (logDeriv2 D (y / z))) * w 2 := by
        rw [mul_comm]; exact mul_le_mul_right2 (le_max_left _ _)
  · calc w (ex / x) * w (logDeriv2 D (y / z)) ≤ w 2 * w (logDeriv2 D (y / z)) := mul_le_mul_right2 hRatioLe
      _ ≤ max (w (logDeriv2 D (x / z))) (w (logDeriv2 D (y / z))) * w 2 := by
        rw [mul_comm]; exact mul_le_mul_right2 (le_max_right _ _)

theorem valuation_odd_term_bound {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (ha : IsApproximateDerivation2 2 w δ) : δ 0 = 0 := by
  have h := ha.add 0 0
  simp only [add_zero, map_zero, max_self, mul_zero, sub_self, zero_sub] at h
  simpa using h

theorem valuation_mixed_term_bound2 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (ha : IsApproximateDerivation2 2 w δ) (a0 a1 a2 a3 : F) (hs : a0 + a1 + a2 + a3 = 0) (N : Γ)
    (h0 : w a0 ≤ N) (h1 : w a1 ≤ N) (h2 : w a2 ≤ N) (h3 : w a3 ≤ N) :
    w (δ a0 + δ a1 + δ a2 + δ a3) ≤ w 2 * N := by
  have e1 := ha.add a0 a1
  have e2 := ha.add (a0 + a1) a2
  have hSimplify5 := ha.add (a0 + a1 + a2) a3
  rw [hs, valuation_odd_term_bound ha] at hSimplify5
  have s1 : w (a0 + a1) ≤ N := Valuation.map_add_le _ h0 h1
  have s2 : w (a0 + a1 + a2) ≤ N := Valuation.map_add_le _ s1 h2
  have hDefect01 : w (δ (a0 + a1) - δ a0 - δ a1) ≤ w 2 * N := e1.trans (mul_le_mul_left2 (max_le h0 h1))
  have hDefect012 : w (δ (a0 + a1 + a2) - δ (a0 + a1) - δ a2) ≤ w 2 * N :=
    e2.trans (mul_le_mul_left2 (max_le s1 h2))
  have hDefect0123 : w (0 - δ (a0 + a1 + a2) - δ a3) ≤ w 2 * N := hSimplify5.trans (mul_le_mul_left2 (max_le s2 h3))
  have : δ a0 + δ a1 + δ a2 + δ a3 = -((0 - δ (a0 + a1 + a2) - δ a3) +
      (δ (a0 + a1 + a2) - δ (a0 + a1) - δ a2) + (δ (a0 + a1) - δ a0 - δ a1)) := by ring
  rw [this, Valuation.map_neg]
  exact Valuation.map_add_le _ (Valuation.map_add_le _ hDefect0123 hDefect012) hDefect01

def mixedTriple {F : Type} [Field F] (e o : Fin 4 → F) (p q r : Fin 4) : F :=
  ((e p * o q - e q * o p) + (e q * o r - e r * o q) + (e r * o p - e p * o r)) / 2

theorem derivation_mixed_triple_identity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (p q r : Fin 4) :
    oddDerivationTerm D δ (a p) (a q) (a r) =
      mixedTriple (fun i => δ (a i) / a i) (fun i => D (a i) / a i) p q r := rfl

theorem mixed_triple_of_sum_eq_zero {F : Type} [Field F] (a e o : Fin 4 → F)
    (hS : a 0 + a 1 + a 2 + a 3 = 0) (hO : a 0 * o 0 + a 1 * o 1 + a 2 * o 2 + a 3 * o 3 = 0) :
    let s := a 0 * e 0 + a 1 * e 1 + a 2 * e 2 + a 3 * e 3
    let T := mixedTriple e o
    a 0 * T 0 2 3 + a 1 * T 1 2 3 = s * (o 2 - o 3) / 2 ∧
    a 0 * T 1 0 3 + a 2 * T 1 2 3 = s * (o 3 - o 1) / 2 ∧
    a 2 * T 0 2 3 - a 1 * T 1 0 3 = s * (o 3 - o 0) / 2 ∧
    a 3 * T 0 2 3 - a 1 * T 1 2 0 = s * (o 0 - o 2) / 2 ∧
    a 3 * T 1 0 3 - a 2 * T 1 2 0 = s * (o 1 - o 0) / 2 := by
  intro s T
  simp only [s, T, mixedTriple]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (e 2 * o 3 - e 3 * o 2) / 2 * hS - (e 2 - e 3) / 2 * hO
  · linear_combination (e 3 * o 1 - e 1 * o 3) / 2 * hS - (e 3 - e 1) / 2 * hO
  · linear_combination (e 3 * o 0 - e 0 * o 3) / 2 * hS - (e 3 - e 0) / 2 * hO
  · linear_combination (e 0 * o 2 - e 2 * o 0) / 2 * hS - (e 0 - e 2) / 2 * hO
  · linear_combination (e 1 * o 0 - e 0 * o 1) / 2 * hS - (e 1 - e 0) / 2 * hO

theorem valuation_mixed_triple_bound {F : Type} [Field F] {w : Valuation F Γ} (h2 : (2 : F) ≠ 0)
    {am b firstTriple secondTriple s c : F} {N Ω : Γ} (hN : N ≠ 0) (hm : w am = N) (hb : w b ≤ N)
    (hs : w s ≤ w 2 * N) (hc : w c ≤ Ω) (h : am * firstTriple = b * secondTriple + s * c / 2) :
    w firstTriple ≤ max (w secondTriple) Ω := by
  have hTwoPos7 : w 2 ≠ 0 := by simpa using h2
  have e1 : w (s * c / 2) ≤ N * Ω := by
    rw [map_div₀, map_mul, div_le_iff₀ (zero_lt_iff.2 hTwoPos7)]
    calc w s * w c ≤ (w 2 * N) * Ω := by gcongr
      _ = N * Ω * w 2 := by rw [mul_assoc, mul_comm]
  have e2 : N * w firstTriple ≤ N * max (w secondTriple) Ω := by
    rw [← hm, ← map_mul, h, hm]
    refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
    · rw [map_mul]; exact (mul_le_mul_right2 hb).trans (mul_le_mul_left2 (le_max_left _ _))
    · exact e1.trans (mul_le_mul_left2 (le_max_right _ _))
  calc w firstTriple = N⁻¹ * (N * w firstTriple) := by rw [inv_mul_cancel_left₀ hN]
    _ ≤ N⁻¹ * (N * max (w secondTriple) Ω) := mul_le_mul_left2 e2
    _ = max (w secondTriple) Ω := by rw [inv_mul_cancel_left₀ hN]

theorem seventh_power_le_of_le_max {P N E Ω x y : Γ} (hBoundE4 : P * Ω ^ 7 / N ≤ E) (h : x ≤ max y Ω) :
    P * x ^ 7 / N ≤ max (P * y ^ 7 / N) E := by
  have hm : Monotone fun t : Γ => P * t ^ 7 / N := by
    intro a b hab
    simp only
    gcongr <;> simp
  calc P * x ^ 7 / N ≤ P * (max y Ω) ^ 7 / N := hm h
    _ = max (P * y ^ 7 / N) (P * Ω ^ 7 / N) := hm.map_max
    _ ≤ max (P * y ^ 7 / N) E := max_le_max le_rfl hBoundE4

theorem sup_seventh_power_le_of_le_max {P N E Ω maxJet : Γ} (j : Fin 4 → Γ) (hBoundE4 : P * Ω ^ 7 / N ≤ E)
    (h1 : ∀ k, j k ≤ max maxJet Ω) (h2 : ∃ m, maxJet ≤ max (j m) Ω) :
    max E (P * maxJet ^ 7 / N) = max E (Finset.univ.sup fun k => P * j k ^ 7 / N) := by
  obtain ⟨m, hm⟩ := h2
  apply le_antisymm
  · refine max_le (le_max_left _ _) ?_
    refine (seventh_power_le_of_le_max hBoundE4 hm).trans (max_le ?_ (le_max_left _ _))
    exact le_max_of_le_right (Finset.le_sup (f := fun k => P * j k ^ 7 / N) (Finset.mem_univ m))
  · refine max_le (le_max_left _ _) (Finset.sup_le fun k _ => ?_)
    refine (seventh_power_le_of_le_max hBoundE4 (h1 k)).trans (max_le (le_max_right _ _) (le_max_left _ _))

theorem le_max_trans_common_threshold {a b c Ω : Γ} (h1 : a ≤ max b Ω) (h2 : b ≤ max c Ω) : a ≤ max c Ω :=
  h1.trans (max_le h2 (le_max_right _ _))

theorem coordinate_threshold_max_bound {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) : maxCoordValuation w (u ∘ σ) = maxCoordValuation w u := by
  unfold maxCoordValuation
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem derivation_mixed_triple_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    normalizedRankWeight D w δ (u ∘ σ) = w (∏ i, u i) * w (halfSymbol D δ (u (σ 1) / u (σ 3)) (u (σ 2) / u (σ 3))) ^ 7 /
      maxCoordValuation w u ^ 4 := by
  unfold normalizedRankWeight
  rw [coordinate_threshold_max_bound, map_mul, map_pow]
  simp only [Function.comp, Equiv.prod_comp σ u]

theorem coordinate_threshold_product_bound {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hNonzero : ∀ i, u i ≠ 0) : maxCoordValuation w u ≠ 0 := by
  have h : w (u 0) ≤ maxCoordValuation w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)
  intro h0; rw [h0] at h
  exact (by simpa using hNonzero 0 : w (u 0) ≠ 0) (le_antisymm h (by simp))

theorem coordinate_threshold_power_bound {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (i : Fin 4) :
    w (u i) ≤ maxCoordValuation w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)

theorem derivation_even_odd_comparison {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hNonzero : ∀ i, u i ≠ 0) :
    w (∏ i, u i) * (Finset.univ.sup fun c : Fin 4 × Fin 4 => w (logDeriv2 D (u c.1 / u c.2))) ^ 7 /
      maxCoordValuation w u ^ 4 ≤ pairValuationSup D w u := by
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty fun c : Fin 4 × Fin 4 => w (logDeriv2 D (u c.1 / u c.2))
  rw [hc]
  obtain ⟨x, y⟩ := c
  simp only
  by_cases hxy : x = y
  · subst hxy
    simp [logDeriv2, div_self (hNonzero x)]
  have hN := coordinate_threshold_product_bound w u hNonzero
  have hpp : pp D w u x y ≤ pairValuationSup D w u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (x, y))
  refine le_trans ?_ hpp
  unfold pp
  have hProdPerm3 : w (∏ i, u i) ≤ w (u x) * w (u y) * maxCoordValuation w u ^ 2 := by
    rw [← Finset.mul_prod_erase Finset.univ u (Finset.mem_univ x),
      ← Finset.mul_prod_erase (Finset.univ.erase x) u
        (Finset.mem_erase.2 ⟨Ne.symm hxy, Finset.mem_univ y⟩),
      map_mul, map_mul, ← mul_assoc]
    refine mul_le_mul_left2 ?_
    rw [map_prod]
    have hc : ((Finset.univ.erase x).erase y).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨Ne.symm hxy, Finset.mem_univ y⟩),
        Finset.card_erase_of_mem (Finset.mem_univ x)]
      simp
    rw [← hc]
    exact Finset.prod_le_pow_card _ _ _ fun i _ => coordinate_threshold_power_bound w u i
  have hN2 : maxCoordValuation w u ^ 2 ≠ 0 := pow_ne_zero _ hN
  rw [map_mul, map_mul, map_pow,
    div_le_div_iff₀ (zero_lt_iff.2 (pow_ne_zero _ hN)) (zero_lt_iff.2 hN2)]
  calc w (∏ i, u i) * w (logDeriv2 D (u x / u y)) ^ 7 * maxCoordValuation w u ^ 2
      ≤ w (u x) * w (u y) * maxCoordValuation w u ^ 2 * w (logDeriv2 D (u x / u y)) ^ 7 * maxCoordValuation w u ^ 2 := by
        gcongr
    _ = w (u x) * w (u y) * w (logDeriv2 D (u x / u y)) ^ 7 * maxCoordValuation w u ^ 4 := by
        rw [show maxCoordValuation w u ^ 4 = maxCoordValuation w u ^ 2 * maxCoordValuation w u ^ 2 by rw [← pow_add]]
        ac_rfl

theorem derivation_mixed_product_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (ha : IsApproximateDerivation2 2 w δ) (h2 : (2 : F) ≠ 0) (u : Fin 4 → F)
    (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (i : Fin 3) (hm : w (permutePairing i u 2) = maxCoordValuation w u) :
    max (pairValuationSup D w u) (normalizedRankWeight D w δ (swapPairs3 (permutePairing i u))) =
      max (pairValuationSup D w u) (Finset.univ.sup fun k => normalizedRankWeight D w δ (u ∘ Equiv.swap 0 k)) := by
  have hNonzero := hu.ne
  have hN := coordinate_threshold_product_bound w u hNonzero
  set Ω := Finset.univ.sup fun c : Fin 4 × Fin 4 => w (logDeriv2 D (u c.1 / u c.2)) with hBoundE4
  have hPairingRel := derivation_even_odd_comparison D w u hNonzero
  rw [← hBoundE4] at hPairingRel
  have hS : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq; rwa [Fin.sum_univ_four] at this
  have hDs : D (u 0) + D (u 1) + D (u 2) + D (u 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, hS, map_zero]
  set e : Fin 4 → F := fun i => δ (u i) / u i with he
  set o : Fin 4 → F := fun i => D (u i) / u i with ho
  have hO : u 0 * o 0 + u 1 * o 1 + u 2 * o 2 + u 3 * o 3 = 0 := by
    simp only [ho, mul_div_cancel₀ _ (hNonzero _)]; exact hDs
  have hs : w (u 0 * e 0 + u 1 * e 1 + u 2 * e 2 + u 3 * e 3) ≤ w 2 * maxCoordValuation w u := by
    simp only [he, mul_div_cancel₀ _ (hNonzero _)]
    exact valuation_mixed_term_bound2 ha _ _ _ _ hS _ (coordinate_threshold_power_bound w u 0) (coordinate_threshold_power_bound w u 1)
      (coordinate_threshold_power_bound w u 2) (coordinate_threshold_power_bound w u 3)
  have hc := mixed_triple_of_sum_eq_zero u e o hS hO
  simp only at hc
  obtain ⟨c1, c2, hFineThree, hCoeff4, hCoeff5⟩ := hc
  have hDiffLeOmega : ∀ p q, w (o p - o q) ≤ Ω := fun p q => by
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w (logDeriv2 D (u c.1 / u c.2)))
      (Finset.mem_univ (p, q))
    rw [derivation_flatten_bound D (hNonzero p) (hNonzero q)] at this
    exact this
  have key : ∀ p q r, w (halfSymbol D δ (u p / u r) (u q / u r)) ≤ max (w (mixedTriple e o p q r)) Ω ∧
      w (mixedTriple e o p q r) ≤ max (w (halfSymbol D δ (u p / u r) (u q / u r))) Ω := by
    intro p q r
    have hb : w (halfSymbol D δ (u p / u r) (u q / u r) - mixedTriple e o p q r) ≤ Ω :=
      (derivation_even_term_bound D ha h2 (hNonzero p) (hNonzero q) (hNonzero r)).trans (max_le
        (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w (logDeriv2 D (u c.1 / u c.2)))
          (Finset.mem_univ (p, r)))
        (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w (logDeriv2 D (u c.1 / u c.2)))
          (Finset.mem_univ (q, r))))
    constructor
    · calc w (halfSymbol D δ (u p / u r) (u q / u r))
          = w (mixedTriple e o p q r +
              (halfSymbol D δ (u p / u r) (u q / u r) - mixedTriple e o p q r)) := by
            rw [add_sub_cancel]
        _ ≤ _ := (Valuation.map_add _ _ _).trans (max_le_max le_rfl hb)
    · calc w (mixedTriple e o p q r)
          = w (halfSymbol D δ (u p / u r) (u q / u r) -
              (halfSymbol D δ (u p / u r) (u q / u r) - mixedTriple e o p q r)) := by
            rw [sub_sub_cancel]
        _ ≤ _ := (Valuation.map_sub _ _ _).trans (max_le_max le_rfl hb)
  have hl : ∀ k, w (u k) ≤ maxCoordValuation w u := coordinate_threshold_power_bound w u
  have hln : ∀ k, w (-u k) ≤ maxCoordValuation w u := fun k => by rw [Valuation.map_neg]; exact hl k
  set j : Fin 4 → Γ := fun k => w (halfSymbol D δ (u ((Equiv.swap 0 k) 1) / u ((Equiv.swap 0 k) 3))
    (u ((Equiv.swap 0 k) 2) / u ((Equiv.swap 0 k) 3))) with hj
  have hsup : (Finset.univ.sup fun k => normalizedRankWeight D w δ (u ∘ Equiv.swap 0 k)) =
      Finset.univ.sup fun k => w (∏ i, u i) * j k ^ 7 / maxCoordValuation w u ^ 4 := by
    congr 1; funext k; rw [derivation_mixed_triple_bound]
  rw [hsup]
  have jetVal : j 0 = w (halfSymbol D δ (u 1 / u 3) (u 2 / u 3)) := by simp [hj]
  have hJOne : j 1 = w (halfSymbol D δ (u 0 / u 3) (u 2 / u 3)) := by simp [hj, Equiv.swap_apply_of_ne_of_ne]
  have hJTwo : j 2 = w (halfSymbol D δ (u 1 / u 3) (u 0 / u 3)) := by simp [hj, Equiv.swap_apply_of_ne_of_ne]
  have hJThree : j 3 = w (halfSymbol D δ (u 1 / u 0) (u 2 / u 0)) := by simp [hj, Equiv.swap_apply_of_ne_of_ne]
  have norm_le_max : mixedTriple e o 3 0 1 = -mixedTriple e o 1 0 3 := by
    unfold mixedTriple; ring
  have hTripleSymm : mixedTriple e o 3 0 2 = mixedTriple e o 0 2 3 := by
    unfold mixedTriple; ring
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  · have hm' : w (u 2) = maxCoordValuation w u := by simpa [permutePairing] using hm
    have hA : swapPairs3 (permutePairing 0 u) =
        u ∘ ⇑((Equiv.swap (0 : Fin 4) 2     * Equiv.swap (1 : Fin 4) 3 : Perm (Fin 4))) := by
      funext x; fin_cases x <;> simp [swapPairs3, permutePairing, Equiv.swap_apply_of_ne_of_ne]
    have hBlockEq9 : normalizedRankWeight D w δ (swapPairs3 (permutePairing 0 u)) =
        w (∏ i, u i) * w (halfSymbol D δ (u 3 / u 1) (u 0 / u 1)) ^ 7 / maxCoordValuation w u ^ 4 := by
      rw [hA, derivation_mixed_triple_bound]; rfl
    rw [hBlockEq9]
    have t0 := valuation_mixed_triple_bound (firstTriple := mixedTriple  e o 1 2 3) (secondTriple := mixedTriple e o 1 0 3)
      h2 hN hm' (hln 0) hs (hDiffLeOmega 3 1) (by linear_combination c2)
    have t1 := valuation_mixed_triple_bound (firstTriple := mixedTriple  e o 0 2 3) (secondTriple := mixedTriple e o 1 0 3)
      h2 hN hm' (hl 1) hs (hDiffLeOmega 3 0) (by linear_combination hFineThree)
    have hEst9 := valuation_mixed_triple_bound (firstTriple := mixedTriple e o 1 2 0) (secondTriple := mixedTriple e o 1 0 3)
      h2 hN hm' (hl 3) hs (hDiffLeOmega 0 1) (by linear_combination -hCoeff5)
    have hKey32 := key 3 0 1
    rw [norm_le_max, Valuation.map_neg] at hKey32
    have h1 : ∀ k, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 →
        j k ≤ max (w (halfSymbol D δ (u 3 / u 1) (u 0 / u 1))) Ω := by
      rintro k (rfl | rfl | rfl | rfl)
      · rw [jetVal]; exact le_max_trans_common_threshold (le_max_trans_common_threshold (key 1 2 3).1 t0) hKey32.2
      · rw [hJOne]; exact le_max_trans_common_threshold (le_max_trans_common_threshold (key 0 2 3).1 t1) hKey32.2
      · rw [hJTwo]; exact le_max_trans_common_threshold (key 1 0 3).1 hKey32.2
      · rw [hJThree]; exact le_max_trans_common_threshold (le_max_trans_common_threshold (key 1 2 0).1 hEst9) hKey32.2
    refine sup_seventh_power_le_of_le_max j hPairingRel (fun k => h1 k (by fin_cases k <;> simp)) ⟨2, ?_⟩
    · rw [hJTwo]; exact le_max_trans_common_threshold hKey32.1 (key 1 0 3).2
  · have hm' : w (u 1) = maxCoordValuation w u := by simpa [permutePairing] using hm
    have hA : swapPairs3 (permutePairing 1 u) = u ∘ ⇑((Equiv.swap (0 : Fin 4) 1 * Equiv.swap (1 : Fin 4) 3 *
        Equiv.swap (3 : Fin 4) 2 : Perm     (Fin 4))) := by
      funext x; fin_cases x <;> simp [swapPairs3, permutePairing, Equiv.swap_apply_of_ne_of_ne]
    have hBlockEq9 : normalizedRankWeight D w δ (swapPairs3 (permutePairing 1 u)) =
        w (∏ i, u i) * w (halfSymbol D δ (u 3 / u 2) (u 0 / u 2)) ^ 7 / maxCoordValuation w u ^ 4 := by
      rw [hA, derivation_mixed_triple_bound]; rfl
    rw [hBlockEq9]
    have t0 := valuation_mixed_triple_bound (firstTriple := mixedTriple  e o 1 2 3) (secondTriple := mixedTriple e o 0 2 3)
      h2 hN hm' (hln 0) hs (hDiffLeOmega 2 3) (by linear_combination c1)
    have t2 := valuation_mixed_triple_bound (firstTriple := mixedTriple  e o 1 0 3) (secondTriple := mixedTriple e o 0 2 3)
      h2 hN hm' (hl 2) hs (hDiffLeOmega 0 3) (by linear_combination -hFineThree)
    have hEst9 := valuation_mixed_triple_bound (firstTriple := mixedTriple e o 1 2 0) (secondTriple := mixedTriple e o 0 2 3)
      h2 hN hm' (hl 3) hs (hDiffLeOmega 2 0) (by linear_combination -hCoeff4)
    have hKey32 := key 3 0 2
    rw [hTripleSymm] at hKey32
    have h1 : ∀ k, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 →
        j k ≤ max (w (halfSymbol D δ (u 3 / u 2) (u 0 / u 2))) Ω := by
      rintro k (rfl | rfl | rfl | rfl)
      · rw [jetVal]; exact le_max_trans_common_threshold (le_max_trans_common_threshold (key 1 2 3).1 t0) hKey32.2
      · rw [hJOne]; exact le_max_trans_common_threshold (key 0 2 3).1 hKey32.2
      · rw [hJTwo]; exact le_max_trans_common_threshold (le_max_trans_common_threshold (key 1 0 3).1 t2) hKey32.2
      · rw [hJThree]; exact le_max_trans_common_threshold (le_max_trans_common_threshold (key 1 2 0).1 hEst9) hKey32.2
    refine sup_seventh_power_le_of_le_max j hPairingRel (fun k => h1 k (by fin_cases k <;> simp)) ⟨1, ?_⟩
    rw [hJOne]; exact le_max_trans_common_threshold hKey32.1 (key 0 2 3).2
  · have hm' : w (u 2) = maxCoordValuation w u := by simpa [permutePairing, Equiv.swap_apply_of_ne_of_ne] using hm
    have hA : swapPairs3 (permutePairing 2 u) = u ∘ ⇑(Equiv.swap (0 : Fin 4) 2) := by
      funext x; fin_cases x <;> simp [swapPairs3, permutePairing, Equiv.swap_apply_of_ne_of_ne]
    have hBlockEq9 : normalizedRankWeight D w δ (swapPairs3 (permutePairing 2 u)) =
        w (∏ i, u i) * w (halfSymbol D δ (u 1 / u 3) (u 0 / u 3)) ^ 7 / maxCoordValuation w u ^ 4 := by
      rw [hA, derivation_mixed_triple_bound]; rfl
    rw [hBlockEq9]
    have t0 := valuation_mixed_triple_bound (firstTriple := mixedTriple  e o 1 2 3) (secondTriple := mixedTriple e o 1 0 3)
      h2 hN hm' (hln 0) hs (hDiffLeOmega 3 1) (by linear_combination c2)
    have t1 := valuation_mixed_triple_bound (firstTriple := mixedTriple  e o 0 2 3) (secondTriple := mixedTriple e o 1 0 3)
      h2 hN hm' (hl 1) hs (hDiffLeOmega 3 0) (by linear_combination hFineThree)
    have hEst9 := valuation_mixed_triple_bound (firstTriple := mixedTriple e o 1 2 0) (secondTriple := mixedTriple e o 1 0 3)
      h2 hN hm' (hl 3) hs (hDiffLeOmega 0 1) (by linear_combination -hCoeff5)
    have hKey32 := key 1 0 3
    have h1 : ∀ k, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 →
        j k ≤ max (w (halfSymbol D δ (u 1 / u 3) (u 0 / u 3))) Ω := by
      rintro k (rfl | rfl | rfl | rfl)
      · rw [jetVal]; exact le_max_trans_common_threshold (le_max_trans_common_threshold (key 1 2 3).1 t0) hKey32.2
      · rw [hJOne]; exact le_max_trans_common_threshold (le_max_trans_common_threshold (key 0 2 3).1 t1) hKey32.2
      · rw [hJTwo]; exact le_max_left _ _
      · rw [hJThree]; exact le_max_trans_common_threshold (le_max_trans_common_threshold (key 1 2 0).1 hEst9) hKey32.2
    refine sup_seventh_power_le_of_le_max j hPairingRel (fun k => h1 k (by fin_cases k <;> simp)) ⟨2, ?_⟩
    rw [hJTwo]; exact le_max_left _ _

theorem derivation_mixed_sup_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    w (y * x * logDeriv2 D (y / x) ^ 7) = w (x * y * logDeriv2 D (x / y) ^ 7) := by
  rw [derivation_flatten_bound D hy hx, derivation_flatten_bound D hx hy,
    show logDeriv2 D y - logDeriv2 D x = -(logDeriv2 D x - logDeriv2 D y) by ring, mul_comm y x, neg_pow,
    show (-1 : F) ^ 7 = -1 by norm_num]
  simp only [neg_one_mul, mul_neg, Valuation.map_neg]

theorem derivation_mixed_power_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (x0 x1 xThird4 xFourth2 : F) (h0 : x0 ≠ 0) (h1 : x1 ≠ 0) (h2 : xThird4 ≠ 0) (h3 : xFourth2 ≠ 0)
    (hs : x0 + x1 + xThird4 + xFourth2 = 0) (hD : D x0 + D x1 + D xThird4 + D xFourth2 = 0) (N : Γ) (hN : N ≠ 0)
    (hb : w (x0 + x1) = N) (l1 : w x1 ≤ N) (hThirdLe4 : w xThird4 ≤ N) (hFourthLe3 : w xFourth2 ≤ N) :
    w (x0 * xThird4 * logDeriv2 D (x0 / xThird4) ^ 7) ≤
      max (w (x0 * x1 * logDeriv2 D (x0 / x1) ^ 7)) (w (xThird4 * xFourth2 * logDeriv2 D (xThird4 / xFourth2) ^ 7)) := by
  rw [derivation_flatten_bound D h0 h2, derivation_flatten_bound D h0 h1, derivation_flatten_bound D h2 h3]
  have key : (x0 + x1) * (logDeriv2 D x0 - logDeriv2 D xThird4) =
      x1 * (logDeriv2 D x0 - logDeriv2 D x1) + xFourth2 * (logDeriv2 D xThird4 - logDeriv2 D xFourth2) := by
    unfold logDeriv2
    have hSimplify5 : xFourth2 = -(x0 + x1 + xThird4) := by linear_combination hs
    have hDerivSum2 : D xFourth2 = -(D x0 + D x1 + D xThird4) := by linear_combination hD
    rw [hDerivSum2]
    field_simp
    rw [hSimplify5]
    ring
  set A := w x1 * w (logDeriv2 D x0 - logDeriv2 D x1)
  set B := w xFourth2 * w (logDeriv2 D xThird4 - logDeriv2 D xFourth2)
  have hk : N * w (logDeriv2 D x0 - logDeriv2 D xThird4) ≤ max A B := by
    rw [← hb, ← map_mul, key]
    refine (Valuation.map_add _ _ _).trans ?_
    rw [map_mul, map_mul]
  have hPowDiffLe : N ^ 7 * w (logDeriv2 D x0 - logDeriv2 D xThird4) ^ 7 ≤ max (A ^ 7) (B ^ 7) := by
    rw [← mul_pow, ← (pow_left_mono 7).map_max]
    exact pow_le_pow_left' hk 7
  have hA : w x0 * w xThird4 * A ^ 7 ≤ N ^ 7 * (w x0 * w x1 * w (logDeriv2 D x0 - logDeriv2 D x1) ^ 7) := by
    have : w xThird4 * w x1 ^ 6 ≤ N ^ 7 := by
      calc w xThird4 * w x1 ^ 6 ≤ N * N ^ 6 := by gcongr
        _ = N ^ 7 := by rw [← pow_succ']
    calc w x0 * w xThird4 * A ^ 7 = (w xThird4 * w x1 ^ 6) * (w x0 * w x1 * w (logDeriv2 D x0 - logDeriv2 D x1) ^ 7) := by
          simp only [A, mul_pow]; rw [show w x1 ^ 7 = w x1 ^ 6 * w x1 from pow_succ _ _]
          simp only [mul_comm, mul_left_comm, mul_assoc]
      _ ≤ _ := by gcongr
  have hB : w x0 * w xThird4 * B ^ 7 ≤ N ^ 7 * (w xThird4 * w xFourth2 * w (logDeriv2 D xThird4 - logDeriv2 D xFourth2) ^ 7) := by
    have : w x0 * w xFourth2 ^ 6 ≤ N ^ 7 := by
      have hX0Le : w x0 ≤ N := by
        have : x0 = (x0 + x1) - x1 := by ring
        rw [this]; exact Valuation.map_sub_le _ hb.le l1
      calc w x0 * w xFourth2 ^ 6 ≤ N * N ^ 6 := by gcongr
        _ = N ^ 7 := by rw [← pow_succ']
    calc w x0 * w xThird4 * B ^ 7 = (w x0 * w xFourth2 ^ 6) * (w xThird4 * w xFourth2 * w (logDeriv2 D xThird4 - logDeriv2 D xFourth2) ^ 7) := by
          simp only [B, mul_pow]; rw [show w xFourth2 ^ 7 = w xFourth2 ^ 6 * w xFourth2 from pow_succ _ _]
          simp only [mul_comm, mul_left_comm, mul_assoc]
      _ ≤ _ := by gcongr
  have hNPowNe : N ^ 7 ≠ 0 := pow_ne_zero _ hN
  simp only [map_mul, map_pow]
  have main : N ^ 7 * (w x0 * w xThird4 * w (logDeriv2 D x0 - logDeriv2 D xThird4) ^ 7) ≤
      N ^ 7 * max (w x0 * w x1 * w (logDeriv2 D x0 - logDeriv2 D x1) ^ 7)
        (w xThird4 * w xFourth2 * w (logDeriv2 D xThird4 - logDeriv2 D xFourth2) ^ 7) := by
    calc N ^ 7 * (w x0 * w xThird4 * w (logDeriv2 D x0 - logDeriv2 D xThird4) ^ 7)
        = w x0 * w xThird4 * (N ^ 7 * w (logDeriv2 D x0 - logDeriv2 D xThird4) ^ 7) := by ac_rfl
      _ ≤ w x0 * w xThird4 * max (A ^ 7) (B ^ 7) := mul_le_mul_left2 hPowDiffLe
      _ = max (w x0 * w xThird4 * A ^ 7) (w x0 * w xThird4 * B ^ 7) :=
          (show Monotone fun t : Γ => w x0 * w xThird4 * t from fun a b h => mul_le_mul_left2 h).map_max
      _ ≤ _ := by
        rw [(show Monotone fun t : Γ => N ^ 7 * t from fun a b h => mul_le_mul_left2 h).map_max]
        exact max_le_max hA hB
  calc _ = (N ^ 7)⁻¹ * (N ^ 7 * (w x0 * w xThird4 * w (logDeriv2 D x0 - logDeriv2 D xThird4) ^ 7)) := by
        rw [inv_mul_cancel_left₀ hNPowNe]
    _ ≤ (N ^ 7)⁻¹ * (N ^ 7 * max (w x0 * w x1 * w (logDeriv2 D x0 - logDeriv2 D x1) ^ 7)
          (w xThird4 * w xFourth2 * w (logDeriv2 D xThird4 - logDeriv2 D xFourth2) ^ 7)) := mul_le_mul_left2 main
    _ = _ := by rw [inv_mul_cancel_left₀ hNPowNe]

theorem derivation_mixed_case_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (hWitness : ArithmeticCore.DiophantineExamples.NondegenerateSolution D v) (h : pairValuationMax D w v < pairValuationSup D w v) :
    w (v 0 + v 1) < maxCoordValuation w v := by
  by_contra hc
  rw [not_lt] at hc
  have hNonzero := hWitness.ne
  have hN := coordinate_threshold_product_bound w v hNonzero
  have hb : w (v 0 + v 1) = maxCoordValuation w v :=
    le_antisymm (Valuation.map_add_le _ (coordinate_threshold_power_bound w v 0) (coordinate_threshold_power_bound w v 1)) hc
  have hS : v 0 + v 1 + v 2 + v 3 = 0 := by
    have := hWitness.eq; rwa [Fin.sum_univ_four] at this
  have hDs : D (v 0) + D (v 1) + D (v 2) + D (v 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, hS, map_zero]
  have hl := coordinate_threshold_power_bound w v
  set W : Fin 4 → Fin 4 → Γ := fun i j => w (v i * v j * logDeriv2 D (v i / v j) ^ 7) with hW
  set M := max (W 0 1) (W 2 3) with hM
  have hWSymm : ∀ i j, W j i = W i j := fun i j => derivation_mixed_sup_bound D w (hNonzero i) (hNonzero j)
  have hd : ∀ i, W i i ≤ M := fun i => by
    simp [W, div_self (hNonzero i), logDeriv2]
  have hValFirst2 : W 0 1 ≤ M := le_max_left _ _
  have hValPair : W 2 3 ≤ M := le_max_right _ _
  have hW02Le : W 0 2 ≤ M :=
    derivation_mixed_power_bound D w _ _ _ _ (hNonzero 0) (hNonzero 1) (hNonzero 2) (hNonzero 3) hS hDs _ hN hb
    (hl 1) (hl 2) (hl 3)
  have hW03Le : W 0 3 ≤ M := by
    have := derivation_mixed_power_bound D w _ _ _ _ (hNonzero 0) (hNonzero 1) (hNonzero 3) (hNonzero 2) (by linear_combination hS)
      (by linear_combination hDs) _ hN hb (hl 1) (hl 3) (hl 2)
    rwa [show w (v 3 * v 2 * logDeriv2 D (v 3 / v 2) ^ 7) = W 2 3 from hWSymm 2 3] at this
  have hb' : w (v 1 + v 0) = maxCoordValuation w v := by rw [add_comm]; exact hb
  have hW12Le : W 1 2 ≤ M := by
    have := derivation_mixed_power_bound D w _ _ _ _ (hNonzero 1) (hNonzero 0) (hNonzero 2) (hNonzero 3) (by linear_combination hS)
      (by linear_combination hDs) _ hN hb' (hl 0) (hl 2) (hl 3)
    rwa [show w (v 1 * v 0 * logDeriv2 D (v 1 / v 0) ^ 7) = W 0 1 from hWSymm 0 1] at this
  have hW13Le : W 1 3 ≤ M := by
    have := derivation_mixed_power_bound D w _ _ _ _ (hNonzero 1) (hNonzero 0) (hNonzero 3) (hNonzero 2) (by linear_combination hS)
      (by linear_combination hDs) _ hN hb' (hl 0) (hl 3) (hl 2)
    rwa [show w (v 1 * v 0 * logDeriv2 D (v 1 / v 0) ^ 7) = W 0 1 from hWSymm 0 1,
      show w (v 3 * v 2 * logDeriv2 D (v 3 / v 2) ^ 7) = W 2 3 from hWSymm 2 3] at this
  have all : ∀ i j, W i j ≤ M := by
    intro i j
    have hFinFourCases : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
    obtain rfl | rfl | rfl | rfl := hFinFourCases i
    all_goals obtain rfl | rfl | rfl | rfl := hFinFourCases j
    exacts [hd 0, hValFirst2, hW02Le, hW03Le, (hWSymm 0 1).symm ▸ hValFirst2, hd 1, hW12Le, hW13Le, (hWSymm 0 2) ▸ hW02Le,
      (hWSymm 1 2) ▸ hW12Le, hd 2, hValPair, (hWSymm 0 3) ▸ hW03Le, (hWSymm 1 3) ▸ hW13Le, (hWSymm 2 3).symm ▸ hValPair, hd 3]
  have hep : pairValuationSup D w v ≤ pairValuationMax D w v := by
    unfold pairValuationSup
    refine Finset.sup_le fun c _ => ?_
    unfold pairValuationMax pp
    have hmono : Monotone fun t : Γ => t / maxCoordValuation w v ^ 2 := fun a b h => by
      simp only; gcongr <;> simp
    rw [← hmono.map_max]
    exact hmono (all c.1 c.2)
  exact lt_irrefl _ (h.trans_le hep)

theorem normalized_bound_of_le_intermediate {N m x a c : Γ} (hN : N ≠ 0) (hmN : m ≤ N) (hx : x ≤ m)
    (hc : N * c ≤ x * a) : N * (N * N * c ^ 7) ≤ m * (x * N * a ^ 7) := by
  have e1 : N * (N * N * c ^ 7) = N ^ 3 * c ^ 7 := by
    simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  have e2 : (N * c) ^ 7 = N ^ 4 * (N ^ 3 * c ^ 7) := by rw [mul_pow, ← mul_assoc, ← pow_add]
  have hSimplify5 : (x * a) ^ 7 = x ^ 6 * (x * a ^ 7) := by rw [mul_pow, ← mul_assoc, ← pow_succ]
  have hProdEq58 : N ^ 5 * m * (x * a ^ 7) = N ^ 4 * (m * (x * N * a ^ 7)) := by
    rw [show N ^ 5 = N ^ 4 * N from pow_succ _ _]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  have hPowBound44 : x ^ 6 ≤ N ^ 5 * m := by
    refine (pow_le_pow_left' hx 6).trans ?_
    rw [pow_succ]
    exact mul_le_mul_right2 (pow_le_pow_left' hmN 5)
  have key : N ^ 4 * (N ^ 3 * c ^ 7) ≤ N ^ 4 * (m * (x * N * a ^ 7)) := by
    rw [← e2, ← hProdEq58]
    exact (pow_le_pow_left' hc 7).trans (hSimplify5.le.trans (mul_le_mul_right2 hPowBound44))
  have hPowSplit21 : N ^ 4 ≠ 0 := pow_ne_zero _ hN
  rw [e1]
  calc N ^ 3 * c ^ 7 = (N ^ 4)⁻¹ * (N ^ 4 * (N ^ 3 * c ^ 7)) := by rw [inv_mul_cancel_left₀ hPowSplit21]
    _ ≤ (N ^ 4)⁻¹ * (N ^ 4 * (m * (x * N * a ^ 7))) := mul_le_mul_left2      key
    _ = m * (x * N * a ^ 7) := by rw [inv_mul_cancel_left₀ hPowSplit21]

theorem derivation_intermediate_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (hWitness : ArithmeticCore.DiophantineExamples.NondegenerateSolution D v) (h2 : w (v 2) = maxCoordValuation w v)
    (h3 : w (v 3) = maxCoordValuation w v) (hep : pairValuationSup D w v ≠ 0) (hz : ¬ pairValuationMax D w v < pairValuationSup D w v) : pairMaxRatio w v = 1 := by
  have hNonzero := hWitness.ne
  have hN := coordinate_threshold_product_bound w v hNonzero
  set N := maxCoordValuation w v with hNSpec
  have hl := coordinate_threshold_power_bound w v
  have hS : v 0 + v 1 + v 2 + v 3 = 0 := by
    have := hWitness.eq; rwa [Fin.sum_univ_four] at this
  have hDs : D (v 0) + D (v 1) + D (v 2) + D (v 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, hS, map_zero]
  have hSumNe12 : max (w (v 0)) (w (v 1)) = N := by
    by_contra hm
    set m := max (w (v 0)) (w (v 1)) with hmDef
    have hMLtN : m < N := lt_of_le_of_ne (max_le (hl 0) (hl 1)) hm
    have m0 : w (v 0) ≤ m := le_max_left _ _
    have m1 : w (v 1) ≤ m := le_max_right _ _
    set a := w (logDeriv2 D (v 0) - logDeriv2 D (v 3))
    set b := w (logDeriv2 D (v 1) - logDeriv2 D (v 3))
    set c := w (logDeriv2 D (v 2) - logDeriv2 D (v 3))
    have hPair01Bound : w (v 0 * v 1 * logDeriv2 D (v 0 / v 1) ^ 7) ≤ w (v 0) * w (v 1) * max a b ^ 7 := by
      rw [derivation_flatten_bound D (hNonzero 0) (hNonzero 1), map_mul, map_mul, map_pow,
        show logDeriv2 D (v 0) - logDeriv2 D (v 1) = (logDeriv2 D (v 0) - logDeriv2 D (v 3)) - (logDeriv2 D (v 1) - logDeriv2 D (v 3)) by
          ring]
      gcongr
      exact Valuation.map_sub _ _ _
    have hPair03Eq : w (v 0 * v 3 * logDeriv2 D (v 0 / v 3) ^ 7) = w (v 0) * N * a ^ 7 := by
      rw [derivation_flatten_bound D (hNonzero 0) (hNonzero 3), map_mul, map_mul, map_pow, h3]
    have hPair13Eq2 : w (v 1 * v 3 * logDeriv2 D (v 1 / v 3) ^ 7) = w (v 1) * N * b ^ 7 := by
      rw [derivation_flatten_bound D (hNonzero 1) (hNonzero 3), map_mul, map_mul, map_pow, h3]
    have hPair23Eq2 : w (v 2 * v 3 * logDeriv2 D (v 2 / v 3) ^ 7) = N * N * c ^ 7 := by
      rw [derivation_flatten_bound D (hNonzero 2) (hNonzero 3), map_mul, map_mul, map_pow, h2, h3]
    have id_comp_algebra_map : v 2 * (logDeriv2 D (v 2) - logDeriv2 D (v 3)) =
        -(v 0 * (logDeriv2 D (v 0) - logDeriv2 D (v 3))) - v 1 * (logDeriv2 D (v 1) - logDeriv2 D (v 3)) := by
      unfold logDeriv2
      have hMulDivCancel : v 3 * (D (v 3) / v 3) = D (v 3) := mul_div_cancel₀ _ (hNonzero 3)
      rw [mul_sub, mul_sub, mul_sub, mul_div_cancel₀ _ (hNonzero 2), mul_div_cancel₀ _ (hNonzero 0),
        mul_div_cancel₀ _ (hNonzero 1)]
      linear_combination hDs - (D (v 3) / v 3) * hS + hMulDivCancel
    have hc : N * c ≤ max (w (v 0) * a) (w (v 1) * b) := by
      rw [← h2, ← map_mul, id_comp_algebra_map]
      refine (Valuation.map_sub _ _ _).trans ?_
      rw [Valuation.map_neg, map_mul, map_mul]
    set X := max (w (v 0 * v 3 * logDeriv2 D (v 0 / v 3) ^ 7)) (w (v 1 * v 3 * logDeriv2 D (v 1 / v 3) ^ 7))
    have A : N * w (v 0 * v 1 * logDeriv2 D (v 0 / v 1) ^ 7) ≤ m * X := by
      refine (mul_le_mul_left2 hPair01Bound).trans ?_
      rw [(pow_left_mono 7).map_max, (show Monotone fun t : Γ => w (v 0) * w (v 1) * t from
        fun x y h => mul_le_mul_left2 h).map_max,
        (show Monotone fun t : Γ => N * t from fun x y h => mul_le_mul_left2 h).map_max,
        (show Monotone fun t : Γ => m * t from fun x y h => mul_le_mul_left2 h).map_max, hPair03Eq, hPair13Eq2]
      refine max_le_max ?_ ?_
      · calc N * (w (v 0) * w (v 1) * a ^ 7) = w (v 1) * (w (v 0) * N * a ^ 7) := by
              simp only [mul_comm, mul_left_comm, mul_assoc]
          _ ≤ m * (w (v 0) * N * a ^ 7) := mul_le_mul_right2 m1
      · calc N * (w (v 0) * w (v 1) * b ^ 7) = w (v 0) * (w (v 1) * N * b ^ 7) := by
              simp only [mul_comm, mul_left_comm, mul_assoc]
          _ ≤ m * (w (v 1) * N * b ^ 7) := mul_le_mul_right2 m0
    have B : N * w (v 2 * v 3 * logDeriv2 D (v 2 / v 3) ^ 7) ≤ m * X := by
      rw [hPair23Eq2]
      rcases le_max_iff.1 hc with h | h
      · refine (normalized_bound_of_le_intermediate hN hMLtN.le m0 h).trans (mul_le_mul_left2 ?_)
        rw [← hPair03Eq]; exact le_max_left _ _
      · refine (normalized_bound_of_le_intermediate hN hMLtN.le m1 h).trans (mul_le_mul_left2 ?_)
        rw [← hPair13Eq2]; exact le_max_right _ _
    have hX : X ≤ pairValuationSup D w v * N ^ 2 := by
      have hPP03Le : pp D w v 0 3 ≤ pairValuationSup D w v :=
        Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (0, 3))
      have hPP13Le : pp D w v 1 3 ≤ pairValuationSup D w v :=
        Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (1, 3))
      unfold pp at hPP03Le hPP13Le
      rw [div_le_iff₀ (zero_lt_iff.2 (pow_ne_zero _ hN))] at hPP03Le hPP13Le
      exact max_le hPP03Le hPP13Le
    have hnn : N * (pairValuationMax D w v * N ^ 2) ≤ m * (pairValuationSup D w v * N ^ 2) := by
      unfold pairValuationMax pp
      rw [show max (w (v 0 * v 1 * logDeriv2 D (v 0 / v 1) ^ 7) / maxCoordValuation w v ^ 2)
          (w (v 2 * v 3 * logDeriv2 D (v 2 / v 3) ^ 7) / maxCoordValuation w v ^ 2) * N ^ 2 =
          max (w (v 0 * v 1 * logDeriv2 D (v 0 / v 1) ^ 7)) (w (v 2 * v 3 * logDeriv2 D (v 2 / v 3) ^ 7)) by
        rw [(show Monotone fun t : Γ => t * N ^ 2 from fun x y h => mul_le_mul_right2 h).map_max,
          div_mul_cancel₀ _ (pow_ne_zero _ hN), div_mul_cancel₀ _ (pow_ne_zero _ hN)]]
      rw [(show Monotone fun t : Γ => N * t from fun x y h => mul_le_mul_left2 h).map_max]
      exact (max_le A B).trans (mul_le_mul_left2 hX)
    have hle : pairValuationSup D w v ≤ pairValuationMax D w v := not_lt.1 hz
    have hProdNe : pairValuationSup D w v * N ^ 2 ≠ 0 := mul_ne_zero hep (pow_ne_zero _ hN)
    have : N * (pairValuationSup D w v * N ^ 2) ≤ m * (pairValuationSup D w v * N ^ 2) :=
      (mul_le_mul_left2 (mul_le_mul_right2 hle)).trans hnn
    have hNLeM : N ≤ m := by
      calc N = N * (pairValuationSup D w v * N ^ 2) * (pairValuationSup D w v * N ^ 2)⁻¹ := by rw [mul_inv_cancel_right₀ hProdNe]
        _ ≤ m * (pairValuationSup D w v * N ^ 2) * (pairValuationSup D w v * N ^ 2)⁻¹ := mul_le_mul_right2 this
        _ = m := by rw [mul_inv_cancel_right₀ hProdNe]
    exact absurd hMLtN (not_lt.2 hNLeM)
  unfold pairMaxRatio
  rw [hSumNe12, h2, h3, max_self, min_self, div_self hN]

theorem matched_derivation_threshold_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (σ : Perm (Fin 4)) : ArithmeticCore.DiophantineExamples.NondegenerateSolution D (u ∘ σ) where
  eq := by simpa [Function.comp] using (Equiv.sum_comp σ u).trans hu.eq
  ne := fun i => hu.ne (σ i)
  off := fun i j hij => hu.off (σ i) (σ j) (σ.injective.ne hij)
  exists_nondegenerate_index := by
    obtain ⟨i, j, h⟩ := hu.exists_nondegenerate_index
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem derivation_mixed_threshold_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) : pairValuationSup D w (u ∘ σ) = pairValuationSup D w u := by
  have hp : ∀ i j, pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
    intro i j; unfold pp; rw [coordinate_threshold_max_bound]; rfl
  unfold pairValuationSup
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [hp]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa [hp] using this

theorem swap_halves_eq_comp_swaps {F : Type} (x : Fin 4 → F) :
    swapPairs3 x = x ∘ ⇑((Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3 : Perm (Fin 4))) := by
  funext j; fin_cases j <;> simp [swapPairs3, Equiv.swap_apply_of_ne_of_ne]

theorem derivation_swap_halves_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) : pairValuationSup D w u ≠ 0 := by
  obtain ⟨i, j, h⟩ := hu.exists_nondegenerate_index
  have hNonzero := hu.ne
  have hp : pp D w u i j ≠ 0 := by
    unfold pp
    have hom : logDeriv2 D (u i / u j) ≠ 0 := by
      unfold logDeriv2; exact div_ne_zero h (div_ne_zero (hNonzero i) (hNonzero j))
    have : w (u i * u j * logDeriv2 D (u i / u j) ^ 7) ≠ 0 := by
      simpa using mul_ne_zero (mul_ne_zero (hNonzero i) (hNonzero j)) (pow_ne_zero 7 hom)
    exact div_ne_zero this (pow_ne_zero _ (coordinate_threshold_product_bound w u hNonzero))
  have hle : pp D w u i j ≤ pairValuationSup D w u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  intro h0; rw [h0] at hle; exact hp (le_antisymm hle (by simp))

theorem coordinate_sup_swap_halves {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) :
    ∃ k, w (v k) = maxCoordValuation w v := by
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4)) Finset.univ_nonempty
    fun i => w (v i)
  exact ⟨k, hk.symm⟩

theorem val_eq_of_le_of_val_add_lt {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {N : Γ}
    (hx : w x = N) (hy : w y ≤ N) (hs : w (x + y) < N) : w y = N := by
  by_contra h
  have hlt : w y < w x := hx ▸ lt_of_le_of_ne hy h
  rw [add_comm, Valuation.map_add_eq_of_lt_right w hlt, hx] at hs
  exact lt_irrefl _ hs

theorem flatten_idempotent (a : Γ) : flatten2 (flatten2 a) = flatten2 a := by
  by_cases ha : a = 0
  · simp [ha, flatten_zero]
  rw [flatten_of_ne_zero ha, flatten_of_ne_zero (lift_dim_ne_zero _), dim_lift_dim]

theorem seventh_power_max_of_ratio_le_one (E X B A : Γ) (hBA : B / A ≤ 1) :
    max (max ((E * E) ^ 7) (((B / A) ^ 7 * E ^ 2 / 1 ^ 5) ^ 7))
      (max ((1 * E) ^ 6 * X ^ 8) (X ^ 14)) =
      max E X ^ 14 := by
  have hm : max E X ^ 14 = max (E ^ 14) (X ^ 14) := (pow_left_mono 14).map_max
  have e1 : (E * E) ^ 7 = E ^ 14 := by rw [← pow_two, ← pow_mul]
  have t1 : ((B / A) ^ 7 * E ^ 2 / 1 ^ 5) ^ 7 ≤ E ^ 14 := by
    rw [one_pow, div_one, show E ^ 14 = (E ^ 2) ^ 7 by rw [← pow_mul]]
    refine pow_le_pow_left' ?_ 7
    calc (B / A) ^ 7 * E ^ 2 ≤ 1 * E ^ 2 := mul_le_mul_right2 (pow_le_one' hBA 7)
      _ = E ^ 2 := one_mul _
  have t2 : (1 * E) ^ 6 * X ^ 8 ≤ max E X ^ 14 := by
    rw [one_mul, show max E X ^ 14 = max E X ^ 6 * max E X ^ 8 by rw [← pow_add]]
    exact mul_le_mul' (pow_le_pow_left' (le_max_left _ _) 6) (pow_le_pow_left' (le_max_right _ _) 8)
  rw [e1]
  apply le_antisymm
  · rw [hm] at t2 ⊢
    exact max_le (max_le (le_max_left _ _) (t1.trans (le_max_left _ _)))
      (max_le t2 (le_max_right _ _))
  · rw [hm]
    exact max_le (le_max_of_le_left (le_max_left _ _)) (le_max_of_le_right (le_max_right _ _))

theorem valuation_selection_case_assembly (hA : LocalSymbolBounds) (hS : RadiusProperties) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (S : DirectionalValuationSystem 2 K F D)
    (q0 : F → F) (q : S.Dir → F → F) (hB : ∃ t, IsDerivativeControlParameter2 S t) (hLevel34 : QuadraticCorrectionBounds S.projectedUnitValuation S.δ0 q0)
    (hq : ∀ d, QuadraticCorrectionBounds (S.w d) (S.δ d) (q d)) (d : S.Dir)
    (i : Fin 3) (hi : pairValuationMax D (S.w d) (permutePairing i u) < pairValuationSup D (S.w d) u) (h0 : ¬ HasSubmaximalPairing D S.projectedUnitValuation u) (hN : ¬ LocalConfiguration D (S.w d) (permutePairing i u))
    (hd : S.w d (permutePairing i u 0) ≠ maxCoordValuation (S.w d) (permutePairing i u)) :
    size2 (localValuationBound D (S.w d) (S.δ d) (permutePairing i u)) = size2 (pairingGrowth D S.projectedUnitValuation S.δ0 u) := by
  set v := permutePairing i u with hvDef
  have hσ : v = u ∘ ⇑(Equiv.swap (1 : Fin 4) i.succ) := rfl
  have hMatched18 : ArithmeticCore.DiophantineExamples.NondegenerateSolution D v := matched_derivation_threshold_bound hu _
  have hTwoNe : (2 : F) ≠ 0 := by
    have := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rwa [map_ofNat, map_zero] at this
  have hValSpec := matched_derivation_flatten_eq S d
  have hw0 := matched_generator_flatten_eq S
  have hFEq : ∀ w : Valuation F Γ, pairValuationSup D w v = pairValuationSup D w u := fun w => by
    rw [hσ, derivation_mixed_threshold_estimate]
  have hMaxInvariant : ∀ w : Valuation F Γ, maxCoordValuation w v = maxCoordValuation w u := fun w => by
    rw [hσ, coordinate_threshold_max_bound]
  have hE : pairValuationSup D S.projectedUnitValuation u ≠ 0 := derivation_swap_halves_estimate D S.projectedUnitValuation u hu
  have hjs : symbolOrMinorSize D (S.w d) (S.δ d) v = normalizedRankWeight D (S.w d) (S.δ d) (swapPairs3 v) := by
    unfold symbolOrMinorSize; simp only [hN, hd, ite_false]
  have hNotLt17 : ¬ pairValuationMax D S.projectedUnitValuation v < pairValuationSup D S.projectedUnitValuation v := by
    rw [hFEq]; exact fun h => h0 ⟨i, h⟩
  have hLt38 : pairValuationMax D (S.w d) v < pairValuationSup D (S.w d) v := by rw [hFEq]; exact hi
  have hNormLeF : pairValuationMax D S.projectedUnitValuation v ≤ pairValuationSup D S.projectedUnitValuation v := by
    rw [← derivation_ratio_flatten_eq D hValSpec, ← generator_flatten_eq D hValSpec]
    exact flatten_monotone hLt38.le
  have hNormEqF : pairValuationMax D S.projectedUnitValuation v = pairValuationSup D S.projectedUnitValuation v := le_antisymm hNormLeF (not_lt.1 hNotLt17)
  have hb := derivation_mixed_case_estimate D (S.w d) v hMatched18 hLt38
  have hl := coordinate_threshold_power_bound (S.w d) v
  have hSwapFirst : S.w d (v 0) < maxCoordValuation (S.w d) v := lt_of_le_of_ne (hl 0) hd
  have hv1 : S.w d (v 1) < maxCoordValuation (S.w d) v := by
    rw [show v 1 = (v 0 + v 1) - v 0 by ring]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hb hSwapFirst)
  have hS : v 0 + v 1 + v 2 + v 3 = 0 := by
    have := hMatched18.eq; rwa [Fin.sum_univ_four] at this
  have h23 : S.w d (v 2 + v 3) < maxCoordValuation (S.w d) v := by
    rw [show v 2 + v 3 = -(v 0 + v 1) by linear_combination hS, Valuation.map_neg]; exact hb
  have hV23Max : S.w d (v 2) = maxCoordValuation (S.w d) v ∧ S.w d (v 3) = maxCoordValuation (S.w d) v := by
    obtain ⟨k, hk⟩ := coordinate_sup_swap_halves (S.w d) v
    obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
    · exact absurd hk (ne_of_lt hSwapFirst)
    · exact absurd hk (ne_of_lt hv1)
    · exact ⟨hk, val_eq_of_le_of_val_add_lt _ hk (hl 3) h23⟩
    · exact ⟨val_eq_of_le_of_val_add_lt _ hk (hl 2) (by rwa [add_comm] at h23), hk⟩
  have hSumRel4 : S.projectedUnitValuation (v 2) = maxCoordValuation S.projectedUnitValuation v := by rw [← hValSpec, hV23Max.1, coordinate_sup_flatten_eq hValSpec]
  have hThirdPos2 : S.projectedUnitValuation (v 3) = maxCoordValuation S.projectedUnitValuation v := by rw [← hValSpec, hV23Max.2, coordinate_sup_flatten_eq hValSpec]
  have hScaleEq36 : pairMaxRatio S.projectedUnitValuation v = 1 :=
    derivation_intermediate_bound D S.projectedUnitValuation v hMatched18 hSumRel4 hThirdPos2 (by rw [hFEq]; exact hE) hNotLt17
  have hBA : S.projectedUnitValuation (v 0 + v 1) / maxCoordValuation S.projectedUnitValuation v ≤ 1 := by
    rw [div_le_iff₀ (zero_lt_iff.2 (coordinate_threshold_product_bound _ v hMatched18.ne)), one_mul]
    exact Valuation.map_add_le _ (coordinate_threshold_power_bound _ v 0) (coordinate_threshold_power_bound _ v 1)
  have hDataZ : flatten2 (localValuationBound D (S.w d) (S.δ d) v) =
      max (pairValuationSup D S.projectedUnitValuation u) (flatten2 (normalizedRankWeight D (S.w d) (S.δ d) (swapPairs3 v))) ^ 14 := by
    rw [derivation_threshold_flatten_eq D hValSpec, hjs, hScaleEq36, hNormEqF, hFEq S.projectedUnitValuation]
    exact seventh_power_max_of_ratio_le_one _ _ _ _ hBA
  have hFSwapEq : ∀ w : Valuation F Γ, pairValuationSup D w (swapPairs3 v) = pairValuationSup D w u := fun w => by
    rw [swap_halves_eq_comp_swaps, derivation_mixed_threshold_estimate, hFEq]
  have hC := dim_max_pair_rank_eq_base K F D S d (swapPairs3 v)
  rw [hFSwapEq, hFSwapEq] at hC
  have hMaxEq : max (pairValuationSup D S.projectedUnitValuation u) (flatten2 (normalizedRankWeight D (S.w d) (S.δ d) (swapPairs3 v))) =
      max (pairValuationSup D S.projectedUnitValuation u) (normalizedRankWeight D S.projectedUnitValuation S.δ0 (swapPairs3 v)) := by
    have l : flatten2 (max (pairValuationSup D (S.w d) u) (normalizedRankWeight D (S.w d) (S.δ d) (swapPairs3 v))) =
        max (pairValuationSup D S.projectedUnitValuation u) (flatten2 (normalizedRankWeight D (S.w d) (S.δ d) (swapPairs3 v))) := by
      rw [flatten_max, generator_flatten_eq D hValSpec]
    have r : flatten2 (max (pairValuationSup D S.projectedUnitValuation u) (normalizedRankWeight D S.projectedUnitValuation S.δ0 (swapPairs3 v))) =
        max (pairValuationSup D S.projectedUnitValuation u) (normalizedRankWeight D S.projectedUnitValuation S.δ0 (swapPairs3 v)) := by
      rw [flatten_max, generator_flatten_eq D hw0, derivation_product_flatten_eq D hw0]
    rw [← l, ← r]
    refine flatten_eq_of_dim_eq ?_ ?_ hC
    · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (derivation_swap_halves_estimate D _ u hu)) (le_max_left _ _))
    · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hE) (le_max_left _ _))
  have hCoord2Max : S.projectedUnitValuation (permutePairing i u 2) = maxCoordValuation S.projectedUnitValuation u := by rw [← hMaxInvariant]; exact hSumRel4
  have hIndexJ := derivation_mixed_product_bound D S.generatorPencil2 hTwoNe u hu i hCoord2Max
  have hTotal4 : pairingGrowth D S.projectedUnitValuation S.δ0 u =
      max (pairValuationSup D S.projectedUnitValuation u) (Finset.univ.sup fun k => normalizedRankWeight D S.projectedUnitValuation S.δ0 (u ∘ Equiv.swap 0 k)) ^ 14 := by
    unfold pairingGrowth; simp only [h0, dif_neg, not_false_eq_true]
  rw [← dim_flatten (localValuationBound D (S.w d) (S.δ d) v), hDataZ, hMaxEq, hvDef, hIndexJ, hTotal4]

theorem matched_basic_swap_halves {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (σ : Perm (Fin 4)) : ArithmeticCore.DiophantineExamples.NondegenerateSolution D (u ∘ σ) where
  eq := by simpa [Function.comp] using (Equiv.sum_comp σ u).trans hu.eq
  ne := fun i => hu.ne (σ i)
  off := fun i j hij => hu.off (σ i) (σ j) (σ.injective.ne hij)
  exists_nondegenerate_index := by
    obtain ⟨i, j, h⟩ := hu.exists_nondegenerate_index
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem coord_max_comp_perm3 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    maxCoordValuation w (u ∘ σ) = maxCoordValuation w u := by
  unfold maxCoordValuation
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem pair_max_comp_perm3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) : pairValuationSup D w (u ∘ σ) = pairValuationSup D w u := by
  have hp : ∀ i j, pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
    intro i j; unfold pp; rw [coord_max_comp_perm3]; rfl
  unfold pairValuationSup
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [hp]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa [hp] using this

end LexicographicValuations

theorem translation_selection : RadiusDimInvarianceReduction := by
  intro hA hS K F _ _ _ _ _ D u hu S q0 q hB hLevel34 hq d
  obtain ⟨hDirSpec2, hSecondNe5, hnn⟩ := LexicographicValuations.two_lt_one_and_strict_gap_transfer K F D S d
  have hSd := hS K F D u hu (S.w d) (S.δ d) (q d) hDirSpec2 (S.ap d) (hq d)
  have hS0 := hS K F D u hu S.projectedUnitValuation S.δ0 q0 hSecondNe5 S.generatorPencil2 hLevel34
  by_cases hSubmax : HasSubmaximalPairing D S.projectedUnitValuation u
  · obtain ⟨i, hi⟩ := hSubmax
    have hMatched18 := LexicographicValuations.matched_basic_swap_halves hu (Equiv.swap 1 i.succ)
    have hNotLt17 : pairValuationMax D S.projectedUnitValuation (permutePairing i u) < pairValuationSup D S.projectedUnitValuation (permutePairing i u) := by
      rw [show permutePairing i u = u ∘ Equiv.swap 1 i.succ from rfl, LexicographicValuations.pair_max_comp_perm3]; exact hi
    have hLt38 := hnn _ hNotLt17
    have hTotalEq2 : pairingGrowth D (S.w d) (S.δ d) u = localValuationBound D (S.w d) (S.δ d) (permutePairing i u) := by
      rw [← hSd.2.1 (Equiv.swap 1 i.succ)]
      exact (hS K F D _ hMatched18 (S.w d) (S.δ d) (q d) hDirSpec2 (S.ap d) (hq d)).2.2 hLt38
    have hBlockEq : pairingGrowth D S.projectedUnitValuation S.δ0 u = localValuationBound D S.projectedUnitValuation S.δ0 (permutePairing i u) := by
      rw [← hS0.2.1 (Equiv.swap 1 i.succ)]
      exact (hS K F D _ hMatched18 S.projectedUnitValuation S.δ0 q0 hSecondNe5 S.generatorPencil2 hLevel34).2.2 hNotLt17
    rw [hTotalEq2, hBlockEq]
    by_cases hMaxNe15 : LocalConfiguration D S.projectedUnitValuation (permutePairing i u)
    · exact LexicographicValuations.dim_eq_of_strict_gap_controlled_base hA hS K F D _ hMatched18 S q0 q hB hLevel34 hq d hNotLt17 hLt38 hMaxNe15
    by_cases hApprox75 : LocalConfiguration D (S.w d) (permutePairing i u)
    · exact LexicographicValuations.dim_eq_of_controlled_direction_only hA hS K F D _ hMatched18 S q0 q hB hLevel34 hq d hNotLt17 hLt38 hApprox75 hMaxNe15
    by_cases hd : S.w d (permutePairing i u 0) = maxCoordValuation (S.w d) (permutePairing i u)
    · exact LexicographicValuations.dim_eq_of_uncontrolled_direction_max hA hS K F D _ hMatched18 S q0 q hB hLevel34 hq d hNotLt17 hLt38 hApprox75 hd
    by_cases h0 : S.projectedUnitValuation (permutePairing i u 0) = maxCoordValuation S.projectedUnitValuation (permutePairing i u)
    · exact LexicographicValuations.dim_eq_of_base_max_direction_nonmax hA hS K F D _ hMatched18 S q0 q hB hLevel34 hq d hNotLt17 hLt38 hApprox75 h0 hd
    · exact LexicographicValuations.dim_eq_of_uncontrolled_base_nonmax hA hS K F D _ hMatched18 S q0 q hB hLevel34 hq d hNotLt17 hLt38 hApprox75 h0
  · by_cases hSubmax2 : HasSubmaximalPairing D (S.w d) u
    · obtain ⟨i, hi⟩ := hSubmax2
      have hMatched18 := LexicographicValuations.matched_basic_swap_halves hu (Equiv.swap 1 i.succ)
      have hLt38 : pairValuationMax D (S.w d) (permutePairing i u) < pairValuationSup D (S.w d) (permutePairing i u) := by
        rw [show permutePairing i u = u ∘ Equiv.swap 1 i.succ from rfl, LexicographicValuations.pair_max_comp_perm3]; exact hi
      have hTotalEq2 : pairingGrowth D (S.w d) (S.δ d) u = localValuationBound D (S.w d) (S.δ d) (permutePairing i u) := by
        rw [← hSd.2.1 (Equiv.swap 1 i.succ)]
        exact (hS K F D _ hMatched18 (S.w d) (S.δ d) (q d) hDirSpec2 (S.ap d) (hq d)).2.2 hLt38
      rw [hTotalEq2]
      by_cases hN : LocalConfiguration D (S.w d) (permutePairing i u)
      · exact LexicographicValuations.repaired_dim_eq_of_controlled_approx hA hS K F D u hu S q0 q hB hLevel34 hq d i hi hSubmax hN
      by_cases hd : S.w d (permutePairing i u 0) = maxCoordValuation (S.w d) (permutePairing i u)
      · exact LexicographicValuations.valuation_dim_case_assembly hA hS K F D u hu S q0 q hB hLevel34 hq d i hi hSubmax hN hd
      · exact LexicographicValuations.valuation_selection_case_assembly hA hS K F D u hu S q0 q hB hLevel34 hq d i hi hSubmax hN hd
    · exact LexicographicValuations.dim_eq_of_no_submaximal_pairing hA hS K F D u hu S q0 q hB hLevel34 hq d hSubmax2

end ArithmeticCore.DiophantineExamples
