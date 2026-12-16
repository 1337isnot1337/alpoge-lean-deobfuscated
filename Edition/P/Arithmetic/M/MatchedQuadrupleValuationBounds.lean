/- Reading edition
Combines annihilating polynomial hypotheses, permutation invariance and valuation
estimates for matched quadruples to derive the required comparison of admissible errors
along square steps.
-/

import P.Arithmetic.F.FourPolynomialDegreeAndPlaceReductions

noncomputable section

namespace ArithmeticCore.DiophantineExamples

open ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth Polynomial Equiv
open Classical

namespace MatchedErrorComparison

theorem nu_add_le_max {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (x y : F) :
    nu2 w u (x + y) ≤ max (nu2 w u x) (nu2 w u y) := by
  have key : ∀ a b : F, w a ≤ w b → nu2 w u a ≤ nu2 w u b := by
    intro a b h
    simp only [nu2, map_pow, map_div₀, map_mul]
    gcongr
    all_goals exact zero_le
  rcases le_total (w x) (w y) with h | h
  · exact (key _ _ ((w.map_add x y).trans (max_le h le_rfl))).trans (le_max_right _ _)
  · exact (key _ _ ((w.map_add x y).trans (max_le le_rfl h))).trans (le_max_left _ _)

def eraseLexOrder : ℝ ×ₗ ℤ →+ ℝ ×ₗ ℤ where
  toFun x := toLex ((ofLex x).1, 0)
  map_zero' := rfl
  map_add' x y := by
    apply ofLex.injective
    ext <;> simp

theorem erase_lex_order_apply (x : ℝ ×ₗ ℤ) : eraseLexOrder x = toLex ((ofLex x).1, 0) := rfl

def eraseValuationOrder : Γ →*₀ Γ := WithZero.map' (AddMonoidHom.toMultiplicative eraseLexOrder)

theorem erase_valuation_order_monotone3 : Monotone eraseValuationOrder := by
  intro x y h
  induction x using WithZero.recZeroCoe with
  | zero => simp
  | coe a =>
    induction y using WithZero.recZeroCoe with
    | zero => exact absurd h (by simp)
    | coe b =>
      rw [eraseValuationOrder, WithZero.map'_coe, WithZero.map'_coe, WithZero.coe_le_coe]
      rw [WithZero.coe_le_coe] at h
      have h' : Multiplicative.toAdd a ≤ Multiplicative.toAdd b := h
      show eraseLexOrder (Multiplicative.toAdd a) ≤ eraseLexOrder (Multiplicative.toAdd b)
      rw [Prod.Lex.le_iff] at h' ⊢
      simp only [erase_lex_order_apply, ofLex_toLex]
      rcases h' with h' | ⟨h', -⟩
      · exact Or.inl h'
      · exact Or.inr ⟨h', le_rfl⟩

theorem erase_order_eq_of_dim_eq2 (x y : Γ) (h0 : x = 0 ↔ y = 0) (hl : size2 x = size2 y) (ho : secondaryOrder y = 0) :
    eraseValuationOrder x = y := by
  induction x using WithZero.recZeroCoe with
  | zero => rw [map_zero]; exact (h0.mp rfl).symm
  | coe a =>
    induction y using WithZero.recZeroCoe with
    | zero => exact absurd (h0.mpr rfl) (by simp)
    | coe b =>
      rw [eraseValuationOrder, WithZero.map'_coe, WithZero.coe_inj]
      simp only [size2, secondaryOrder, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe,
        neg_eq_zero] at hl ho
      apply Multiplicative.toAdd.injective
      apply ofLex.injective
      show ofLex (eraseLexOrder (Multiplicative.toAdd a)) = ofLex (Multiplicative.toAdd b)
      rw [erase_lex_order_apply, ofLex_toLex]
      ext
      · exact hl
      · exact ho.symm

theorem square_step_direction_projection {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (g : F) : eraseValuationOrder (S.w d g) = S.projectedUnitValuation g :=
  erase_order_eq_of_dim_eq2 _ _ (by simp) (S.size d g) (S.real2 g)

theorem square_step_direction_order_zero {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D)
    (d : S.Dir) (v : Fin 4 → F) : LocalConfiguration D S.projectedUnitValuation v → LocalConfiguration D (S.w d) v := by
  have hWitness : ∀ g, eraseValuationOrder (S.w d g) = S.projectedUnitValuation g := square_step_direction_projection S d
  have hm : Monotone eraseValuationOrder := erase_valuation_order_monotone3
  have hA : eraseValuationOrder (maxCoordValuation (S.w d) v) = maxCoordValuation S.projectedUnitValuation v := by
    unfold maxCoordValuation
    rw [Finset.apply_sup_eq_sup_comp_of_linearOrder _ hm (map_zero _)]
    simp only [Function.comp_def, hWitness]
  have hp : ∀ i j, eraseValuationOrder (ArithmeticCore.DiophantineExamples.pp D (S.w d) v i j) =
      ArithmeticCore.DiophantineExamples.pp D S.projectedUnitValuation v i j := by
    intro i j
    simp only [ArithmeticCore.DiophantineExamples.pp, map_div₀, map_pow, hWitness, hA]
  have he : eraseValuationOrder (ArithmeticCore.DiophantineExamples.pairValuationSup D (S.w d) v) = ArithmeticCore.DiophantineExamples.pairValuationSup D S.projectedUnitValuation v := by
    unfold ArithmeticCore.DiophantineExamples.pairValuationSup
    rw [Finset.apply_sup_eq_sup_comp_of_linearOrder _ hm (map_zero _)]
    simp only [Function.comp_def, hp]
  have hn : eraseValuationOrder (ArithmeticCore.DiophantineExamples.pairValuationMax D (S.w d) v) = ArithmeticCore.DiophantineExamples.pairValuationMax D S.projectedUnitValuation v := by
    simp only [ArithmeticCore.DiophantineExamples.pairValuationMax, hm.map_max, hp]
  have lt : ∀ a b : Γ, eraseValuationOrder a < eraseValuationOrder b → a < b :=
    fun a b h => lt_of_not_ge fun h' => h.not_ge (hm h')
  rintro ⟨h1, h2, h3⟩
  refine ⟨lt _ _ ?_, lt _ _ ?_, lt _ _ ?_⟩
  · rw [hn, he]; exact h1
  · rw [hWitness, hWitness]; exact h2
  · rw [hWitness, hWitness]; exact h3

theorem exists_lex_coordinates_of_ne_zero (γ : Γ) (hγ : γ ≠ 0) :
    ∃ x : Multiplicative (ℝ ×ₗ ℤ), γ = (x : Γ) ∧ size2 γ = (ofLex (Multiplicative.toAdd x)).1 ∧
      secondaryOrder γ = -(ofLex (Multiplicative.toAdd x)).2 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  refine ⟨x, rfl, ?_, ?_⟩
  · simp [size2, WithZero.coe_ne_zero]
  · simp [secondaryOrder, WithZero.coe_ne_zero]

theorem dim_le_of_le_nonzero2 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) (h : γ ≤ δ) : size2 γ ≤ size2 δ := by
  obtain ⟨x, rfl, hx, -⟩ := exists_lex_coordinates_of_ne_zero γ hγ
  obtain ⟨y, rfl, hy, -⟩ := exists_lex_coordinates_of_ne_zero δ hδ
  rw [hx, hy]
  have h1 : x ≤ y := WithZero.coe_le_coe.mp h
  have h2 : Multiplicative.toAdd x ≤ Multiplicative.toAdd y := Multiplicative.toAdd_le.mpr h1
  rcases Prod.Lex.le_iff.mp h2 with h3 | ⟨h3, -⟩
  · exact h3.le
  · exact h3.le

theorem le_of_dim_le_of_orders_zero {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) (h : size2 γ ≤ size2 δ)
    (hValZero3 : secondaryOrder γ = 0) (hDeltaScale : secondaryOrder δ = 0) : γ ≤ δ := by
  obtain ⟨x, rfl, hx, hxo⟩ := exists_lex_coordinates_of_ne_zero γ hγ
  obtain ⟨y, rfl, hy, hyo⟩ := exists_lex_coordinates_of_ne_zero δ hδ
  rw [hx, hy] at h
  rw [hxo] at hValZero3
  rw [hyo] at hDeltaScale
  apply WithZero.coe_le_coe.mpr
  apply Multiplicative.toAdd_le.mp
  apply Prod.Lex.le_iff.mpr
  rcases h.lt_or_eq with h3 | h3
  · exact Or.inl h3
  · exact Or.inr ⟨h3, by omega⟩

theorem square_step_direction_dim_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D)
    (d : S.Dir) (v : Fin 4 → F) (i : Fin 4) : S.w d (v i) = maxCoordValuation (S.w d) v → S.projectedUnitValuation (v i) = maxCoordValuation S.projectedUnitValuation v := by
  intro h
  apply le_antisymm
  · exact Finset.le_sup (f := fun j => S.projectedUnitValuation (v j)) (Finset.mem_univ i)
  · apply Finset.sup_le
    intro j _
    have hj : S.w d (v j) ≤ maxCoordValuation (S.w d) v :=
      Finset.le_sup (f := fun j => S.w d (v j)) (Finset.mem_univ j)
    rw [← h] at hj
    by_cases hVjZero : v j = 0
    · simp [hVjZero]
    have hvNeZero : v i ≠ 0 := by
      intro h0
      apply hVjZero
      rw [h0, map_zero] at hj
      exact (S.w d).zero_iff.mp (le_antisymm hj zero_le)
    have hdj : S.w d (v j) ≠ 0 := (S.w d).ne_zero_iff.mpr hVjZero
    have hdi : S.w d (v i) ≠ 0 := (S.w d).ne_zero_iff.mpr hvNeZero
    have hl := dim_le_of_le_nonzero2 hdj hdi hj
    rw [S.size, S.size] at hl
    exact le_of_dim_le_of_orders_zero ((S.projectedUnitValuation).ne_zero_iff.mpr hVjZero) ((S.projectedUnitValuation).ne_zero_iff.mpr hvNeZero) hl
      (S.real2 _) (S.real2 _)

theorem tuple_size_comp_perm {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (τ : Perm (Fin 4)) : maxCoordValuation w (u ∘ τ) = maxCoordValuation w u := by
  unfold maxCoordValuation
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (τ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ τ) i)) (Finset.mem_univ (τ.symm i))
    simpa using this

theorem block_bound_of_tuple_size {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (τ : Perm (Fin 4)) (i j : Fin 4) :
    pp D w (u ∘ τ) i j = pp D w u (τ i) (τ j) := by
  simp only [pp, tuple_size_comp_perm, Function.comp]

theorem block_bound_of_perm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (τ : Perm (Fin 4)) :
    ArithmeticCore.DiophantineExamples.pairValuationSup D w (u ∘ τ) = ArithmeticCore.DiophantineExamples.pairValuationSup D w u := by
  unfold ArithmeticCore.DiophantineExamples.pairValuationSup
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [block_bound_of_tuple_size]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (τ c.1, τ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ τ) c.1 c.2)
      (Finset.mem_univ (τ.symm c.1, τ.symm c.2))
    simpa [block_bound_of_tuple_size] using this

theorem block_vector_inv3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : F) : logDeriv2 D x⁻¹ = -logDeriv2 D x := by
  by_cases hx : x = 0
  · simp [logDeriv2, hx]
  · simp only [logDeriv2, Derivation.leibniz_inv, smul_eq_mul]
    field_simp

theorem block_bound_of_inv {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) :
    pp D w u i j = pp D w u j i := by
  unfold pp
  rw [show u j / u i = (u i / u j)⁻¹ by rw [inv_div], block_vector_inv3,
    Odd.neg_pow (by decide), mul_neg, Valuation.map_neg, mul_comm (u j) (u i)]

theorem nonzero_fin_four_pair_cases (a b c : Fin 4) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) :
    (b = swap 1 a 2 ∧ c = swap 1 a 3) ∨ (b = swap 1 a 3 ∧ c = swap 1 a 2) := by
  revert a b c
  decide

theorem block_bound_of_pair_cases {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (τ : Perm (Fin 4)) (hτ : τ 0 = 0) :
    HasSubmaximalPairing D w (u ∘ τ) → HasSubmaximalPairing D w u := by
  rintro ⟨i, hi⟩
  set ρ : Perm (Fin 4) := (swap 1 i.succ).trans τ with hRhoDef
  have hρ : permutePairing i (u ∘ τ) = u ∘ ρ := by
    ext k; simp [permutePairing, ρ]
  have hRhoZero7 : ρ 0 = 0 := by
    simp only [hRhoDef, Equiv.trans_apply]
    rw [swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero i).symm, hτ]
  have hNonzero : ∀ a b : Fin 4, a ≠ b → ρ a ≠ ρ b := fun a b h e => h (ρ.injective e)
  have h1 : ρ 1 ≠ 0 := hRhoZero7 ▸ hNonzero 1 0 (by decide)
  obtain ⟨j, hj⟩ : ∃ j : Fin 3, j.succ = ρ 1 := ⟨(ρ 1).pred h1, Fin.succ_pred _ _⟩
  refine ⟨j, ?_⟩
  rw [hρ, block_bound_of_perm] at hi
  have e1 : ArithmeticCore.DiophantineExamples.pairValuationMax D w (u ∘ ρ) = max (pp D w u 0 (ρ 1)) (pp D w u (ρ 2) (ρ 3)) := by
    simp only [ArithmeticCore.DiophantineExamples.pairValuationMax, block_bound_of_tuple_size, hRhoZero7]
  have e2 : ArithmeticCore.DiophantineExamples.pairValuationMax D w (permutePairing j u) =
      max (pp D w u 0 (ρ 1)) (pp D w u (swap 1 (ρ 1) 2) (swap 1 (ρ 1) 3)) := by
    have : permutePairing j u = u ∘ (swap 1 j.succ : Perm (Fin 4)) := rfl
    rw [this]
    simp only [ArithmeticCore.DiophantineExamples.pairValuationMax, block_bound_of_tuple_size, hj]
    rw [swap_apply_of_ne_of_ne (by decide) (hj ▸ Fin.succ_ne_zero j).symm, swap_apply_left]
  have tripleFormPairSumDefect : ArithmeticCore.DiophantineExamples.pairValuationMax D w (permutePairing j u) = ArithmeticCore.DiophantineExamples.pairValuationMax D w (u ∘ ρ) := by
    rw [e1, e2]
    rcases nonzero_fin_four_pair_cases (ρ 1) (ρ 2) (ρ 3) h1 (hRhoZero7 ▸ hNonzero 2 0 (by decide))
      (hRhoZero7 ▸ hNonzero 3 0 (by decide)) (hNonzero 1 2 (by decide)) (hNonzero 1 3 (by decide))
      (hNonzero 2 3 (by decide)) with ⟨hb, hc⟩ | ⟨hb, hc⟩
    · rw [hb, hc]
    · rw [hb, hc, block_bound_of_inv D w u (swap 1 (ρ 1) 3)]
  rw [tripleFormPairSumDefect]
  exact hi

theorem path_block_permutation_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hδ : IsApproximateDerivation2 2 w δ) (two : (2 : F) ≠ 0)
    (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    w (halfSymbol D δ (-x) (-y)) ≤ max (w (halfSymbol D δ x y)) (max (w (logDeriv2 D x)) (w (logDeriv2 D y))) := by
  have h2 : w 2 ≠ 0 := by simpa using two
  have hDeltaZero7 : δ 0 = 0 := by
    have := hδ.add 0 0
    simpa using this
  have hneg : ∀ z : F, w (δ (-z) + δ z) ≤ w 2 * w z := by
    intro z
    have := hδ.add z (-z)
    rw [add_neg_cancel, hDeltaZero7, Valuation.map_neg, max_self, ← Valuation.map_neg] at this
    simpa [add_comm] using this
  set e1 := δ (-x) + δ x with he1
  set e2 := δ (-y) + δ y with he2Def
  have key : halfSymbol D δ (-x) (-y) = halfSymbol D δ x y + ((e2 / y) * logDeriv2 D x - (e1 / x) * logDeriv2 D y) / 2 := by
    have a1 : δ (-x) = e1 - δ x := by rw [he1]; ring
    have a2 : δ (-y) = e2 - δ y := by rw [he2Def]; ring
    simp only [halfSymbol, symbol, logDeriv2, map_neg, a1, a2]
    field_simp
    ring
  have b : ∀ (e z t : F), z ≠ 0 → w e ≤ w 2 * w z → w (e / z * t) ≤ w 2 * w t := by
    intro e z t hz he
    have hz' : w z ≠ 0 := by simpa using hz
    rw [map_mul, Valuation.map_div, div_eq_mul_inv]
    calc w e * (w z)⁻¹ * w t ≤ w 2 * w z * (w z)⁻¹ * w t := by gcongr
      _ = w 2 * w t := by rw [mul_assoc (w 2), mul_inv_cancel₀ hz', mul_one]
  rw [key]
  refine (Valuation.map_add _ _ _).trans (max_le_max le_rfl ?_)
  rw [Valuation.map_div, div_le_iff₀ (zero_lt_iff.mpr h2)]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · calc _ ≤ w 2 * w (logDeriv2 D x) := b _ _ _ hy (hneg y)
      _ ≤ _ := by rw [mul_comm]; gcongr; exact le_max_left _ _
  · calc _ ≤ w 2 * w (logDeriv2 D y) := b _ _ _ hx (hneg x)
      _ ≤ _ := by rw [mul_comm]; gcongr; exact le_max_right _ _

theorem matched_block_bound_of_hypotheses (hA : LocalSymbolBounds) (hS : RadiusProperties) (hN : AdmissibleValueEstimates) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : NondegenerateSolution D u) (S : DirectionalValuationSystem 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, IsDerivativeControlParameter2 S t) (hQuadBounds2 : QuadraticCorrectionBounds S.projectedUnitValuation S.δ0 q0) (hq : ∀ d, QuadraticCorrectionBounds (S.w d) (S.δ d) (q d))
    (d : S.Dir) (σ : Perm (Fin 4)) (hσ : σ 0 = 0)
    (h1 : (∀ i, ¬ LocalConfiguration D (S.w d) (permutePairing i (u ∘ σ)))) (h2 : (S.w d) ((u ∘ σ) 0) = maxCoordValuation (S.w d) (u ∘ σ))
    (hControlled11 : (∀ i, ¬ LocalConfiguration D S.projectedUnitValuation (permutePairing i (u ∘ σ)))) (h2' : S.projectedUnitValuation ((u ∘ σ) 0) = maxCoordValuation S.projectedUnitValuation (u ∘ σ))
    (hz : ¬ HasSubmaximalPairing D S.projectedUnitValuation u) :
    nu2 S.projectedUnitValuation u ((auxiliaryExpression D S.δ0 q0 (u ∘ σ) / (u ∘ σ) 0) - (auxiliaryExpression D (S.δ d) (q d) (u ∘ σ) / (u ∘ σ) 0)) ≤ S.projectedUnitValuation 2 ^ 49 * pairingGrowth D S.projectedUnitValuation S.δ0 u := by
  have h2 : S.projectedUnitValuation 2 < 1 := by simpa using S.small
  have two : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero : (2 : K) ≠ 0)
    rw [map_ofNat, map_zero] at h
    exact h
  have hSpec108 := hS K F D u hu S.projectedUnitValuation S.δ0 q0 h2 S.generatorPencil2 hQuadBounds2
  have hNormPerm : maxCoordValuation S.projectedUnitValuation (u ∘ σ) = maxCoordValuation S.projectedUnitValuation u := tuple_size_comp_perm _ _ _
  have hNotSubmax : ¬ HasSubmaximalPairing D S.projectedUnitValuation (u ∘ σ) := fun h => hz (block_bound_of_pair_cases D S.projectedUnitValuation u σ hσ h)
  have hBudgetPerm : ArithmeticCore.DiophantineExamples.pairingGrowth D S.projectedUnitValuation S.δ0 u = (max (ArithmeticCore.DiophantineExamples.pairValuationSup D S.projectedUnitValuation (u ∘ σ))
      (Finset.univ.sup fun k => normalizedRankWeight D S.projectedUnitValuation S.δ0 ((u ∘ σ) ∘ swap 0 k))) ^ 14 := by
    rw [← hSpec108.2.1 σ]
    simp only [ArithmeticCore.DiophantineExamples.pairingGrowth, hNotSubmax, ↓reduceDIte]
  set v := u ∘ σ with hWitness
  set M := max (ArithmeticCore.DiophantineExamples.pairValuationSup D S.projectedUnitValuation v) (Finset.univ.sup fun k => normalizedRankWeight D S.projectedUnitValuation S.δ0 (v ∘ swap 0 k))
    with hM
  set w := S.projectedUnitValuation with hw
  set N := maxCoordValuation w u with hN
  have hVNeZero4 : ∀ i, v i ≠ 0 := fun i => hu.ne (σ i)
  have hVZeroEq2 : v 0 = u 0 := by simp [hWitness, hσ]
  have hw0 : w (v 0) = N := h2'.trans hNormPerm
  have hNormNeZero7 : N ≠ 0 := by rw [← hw0]; simpa using hVNeZero4 0
  have hNormPos24 : 0 < N := zero_lt_iff.mpr hNormNeZero7
  have hle : ∀ i, w (v i) ≤ N := fun i =>
    hNormPerm ▸ Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
  have hProdPerm2 : ∏ i, u i = ∏ i, v i := (Equiv.prod_comp σ u).symm
  set P := w (∏ i, v i) with hP
  have hPEq3 : P = N * w (v 1) * w (v 2) * w (v 3) := by
    rw [hP, Fin.prod_univ_four, map_mul, map_mul, map_mul, hw0]
  set x := v 1 / v 3 with hx
  set y := v 2 / v 3 with hy
  have hx0 : x ≠ 0 := div_ne_zero (hVNeZero4 1) (hVNeZero4 3)
  have hy0 : y ≠ 0 := div_ne_zero (hVNeZero4 2) (hVNeZero4 3)
  set s := max (w (halfSymbol D S.δ0 x y)) (max (w (logDeriv2 D x)) (w (logDeriv2 D y))) with hs
  have hJetTerm : P * w (halfSymbol D S.δ0 x y) ^ 7 / N ^ 4 ≤ M := by
    have e : normalizedRankWeight D w S.δ0 v = P * w (halfSymbol D S.δ0 x y) ^ 7 / N ^ 4 := by
      simp only [normalizedRankWeight, map_mul, map_pow, hNormPerm, hP, hx, hy]
    rw [← e]
    refine le_trans ?_ (le_max_right _ _)
    have := Finset.le_sup (f := fun k => normalizedRankWeight D w S.δ0 (v ∘ swap 0 k)) (Finset.mem_univ 0)
    simpa using this
  have tom : ∀ a b : Fin 4, (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) →
      P * w (logDeriv2 D (v a / v 3)) ^ 7 / N ^ 4 ≤ M := by
    intro a b hab
    have hep : pp D w v a 3 ≤ M := by
      refine le_trans ?_ (le_max_left _ _)
      exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (a, 3))
    refine le_trans ?_ hep
    have hPpExpand : pp D w v a 3 = w (v a) * w (v 3) * w (logDeriv2 D (v a / v 3)) ^ 7 / N ^ 2 := by
      simp only [pp, map_mul, map_pow, hNormPerm]
    rw [hPpExpand, hPEq3]
    have e : N * w (v 1) * w (v 2) * w (v 3) = N * w (v a) * w (v b) * w (v 3) := by
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · rw [mul_assoc N, mul_comm (w (v 1)), ← mul_assoc N]
    rw [e]
    have e2 : N * w (v a) * w (v b) * w (v 3) * w (logDeriv2 D (v a / v 3)) ^ 7 / N ^ 4 =
        w (v a) * w (v 3) * w (logDeriv2 D (v a / v 3)) ^ 7 / N ^ 2 * (w (v b) / N) := by
      field_simp
    rw [e2]
    calc _ ≤ w (v a) * w (v 3) * w (logDeriv2 D (v a / v 3)) ^ 7 / N ^ 2 * 1 := by
          gcongr
          exact (div_le_iff₀ hNormPos24).2 (by simpa using hle b)
      _ = _ := mul_one _
  have hBlockTerm : P * w (logDeriv2 D x) ^ 7 / N ^ 4 ≤ M := tom 1 2 (Or.inl ⟨rfl, rfl⟩)
  have ty : P * w (logDeriv2 D y) ^ 7 / N ^ 4 ≤ M := tom 2 1 (Or.inr ⟨rfl, rfl⟩)
  have hScaledLe21 : P * s ^ 7 / N ^ 4 ≤ M := by
    have hc : s = w (halfSymbol D S.δ0 x y) ∨ s = w (logDeriv2 D x) ∨ s = w (logDeriv2 D y) := by
      rcases max_choice (w (halfSymbol D S.δ0 x y)) (max (w (logDeriv2 D x)) (w (logDeriv2 D y))) with h | h
      · exact Or.inl (hs.trans h)
      · rcases max_choice (w (logDeriv2 D x)) (w (logDeriv2 D y)) with h' | h'
        · exact Or.inr (Or.inl ((hs.trans h).trans h'))
        · exact Or.inr (Or.inr ((hs.trans h).trans h'))
    rcases hc with e | e | e <;> rw [e] <;> assumption
  have hSizeLe35 : size D w S.δ0 (-v 1 / v 3) (-v 2 / v 3) ≤ s := by
    have hBlockNeg : ∀ z : F, logDeriv2 D (-z) = logDeriv2 D z := fun z => by simp [logDeriv2, neg_div_neg_eq]
    rw [neg_div, neg_div]
    unfold size
    rw [hBlockNeg, hBlockNeg]
    exact max_le (path_block_permutation_bound D w S.δ0 (by simpa using S.generatorPencil2) two x y hx0 hy0)
      (max_le (le_max_of_le_right (le_max_left _ _)) (le_max_of_le_right (le_max_right _ _)))
  have hU := hA.2.2.2 K F D u hu S q0 q hB hQuadBounds2 hq d (-v 1 / v 3) (-v 2 / v 3)
    (div_ne_zero (neg_ne_zero.mpr (hVNeZero4 1)) (hVNeZero4 3))
    (div_ne_zero (neg_ne_zero.mpr (hVNeZero4 2)) (hVNeZero4 3))
  have hXY : w (auxiliaryExpression D S.δ0 q0 v - auxiliaryExpression D (S.δ d) (q d) v) ≤ w 2 * s ^ 2 := by
    rw [Valuation.map_sub_swap]
    exact hU.trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hSizeLe35 2))
  rw [hBudgetPerm]
  unfold nu2
  rw [← sub_div, hVZeroEq2, hProdPerm2]
  have tripleFormPairSumDefect : w ((∏ i, v i) ^ 2 * ((auxiliaryExpression D S.δ0 q0 v - auxiliaryExpression D (S.δ d) (q d) v) / u 0) ^ 7 / u 0) =
      P ^ 2 * w (auxiliaryExpression D S.δ0 q0 v - auxiliaryExpression D (S.δ d) (q d) v) ^ 7 / N ^ 8 := by
    rw [← hVZeroEq2]
    simp only [map_mul, map_pow, Valuation.map_div, hw0, hP]
    field_simp
  rw [tripleFormPairSumDefect]
  have hPowRewrite2 : P ^ 2 * (w 2 * s ^ 2) ^ 7 / N ^ 8 = w 2 ^ 7 * (P * s ^ 7 / N ^ 4) ^ 2 := by
    field_simp
  calc (P ^ 2 * w (auxiliaryExpression D S.δ0 q0 v - auxiliaryExpression D (S.δ d) (q d) v) ^ 7 / N ^ 8) ^ 7
      ≤ (P ^ 2 * (w 2 * s ^ 2) ^ 7 / N ^ 8) ^ 7 :=
        pow_le_pow_left₀ zero_le (div_le_div_of_nonneg_right
          (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hXY 7)) zero_le) 7
    _ = w 2 ^ 49 * (P * s ^ 7 / N ^ 4) ^ 14 := by rw [hPowRewrite2, mul_pow, ← pow_mul, ← pow_mul]
    _ ≤ w 2 ^ 49 * M ^ 14 := mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hScaledLe21 14)

theorem block_vector_div2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) : logDeriv2 D (g * h) = logDeriv2 D g + logDeriv2 D h := by
  simp only [logDeriv2, Derivation.leibniz, smul_eq_mul]
  field_simp
  ring

theorem block_vector_neg {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) : logDeriv2 D (-g) = logDeriv2 D g := by
  simp only [logDeriv2, Derivation.map_neg, neg_div_neg_eq]

theorem valuation_block_vector_div {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    w (logDeriv2 D (b / a)) = w (logDeriv2 D (a / b)) := by
  have e := block_vector_div2 D (div_ne_zero ha hb) (div_ne_zero hb ha)
  rw [show a / b * (b / a) = 1 by field_simp] at e
  have e1 : logDeriv2 D (1 : F) = 0 := by simp [logDeriv2]
  rw [e1] at e
  have : logDeriv2 D (b / a) = - logDeriv2 D (a / b) := by linear_combination -e
  rw [this, Valuation.map_neg]

theorem block_vector_ratio_chain {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x y z : F} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    logDeriv2 D (x / y) = logDeriv2 D (x / z) - logDeriv2 D (y / z) := by
  have e := block_vector_div2 D (div_ne_zero hx hy) (div_ne_zero hy hz)
  rw [show x / y * (y / z) = x / z by field_simp] at e
  rw [e]; ring

theorem valuation_four_term_bound_two {F : Type} [Field F] (w : Valuation F Γ) (h2 : (2 : F) ≠ 0)
    (a b c d : F) (ha : w a ≤ w 2) (hb : w b ≤ w 2) :
    w ((a * c + b * d) / 2) ≤ max (w c) (w d) := by
  have hTwoPos5 : 0 < w 2 := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 h2)
  rw [map_div₀, div_le_iff₀ hTwoPos5]
  refine (Valuation.map_add w _ _).trans (max_le ?_ ?_)
  · rw [Valuation.map_mul, mul_comm]
    exact mul_le_mul' (le_max_left _ _) ha
  · rw [Valuation.map_mul, mul_comm]
    exact mul_le_mul' (le_max_right _ _) hb

theorem path_approximation_zero {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsApproximateDerivation2 2 w δ) : δ 0 = 0 := by
  have h := hap.add 0 0
  simp only [add_zero, map_zero, max_self, mul_zero, le_zero_iff, Valuation.zero_iff] at h
  linear_combination -h

theorem path_normalized_error_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsApproximateDerivation2 2 w δ) {A : F} (hA : A ≠ 0) : w ((δ (-A) + δ A) / A) ≤ w 2 := by
  have h := hap.add A (-A)
  rw [add_neg_cancel, path_approximation_zero w δ hap, Valuation.map_neg, max_self,
    Nat.cast_ofNat] at h
  have hA' : 0 < w A := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hA)
  rw [map_div₀, div_le_iff₀ hA']
  rw [show (0 : F) - δ A - δ (-A) = -(δ (-A) + δ A) by ring, Valuation.map_neg] at h
  exact h

theorem path_block_ratio_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : IsApproximateDerivation2 2 w δ) (h2 : (2 : F) ≠ 0) {A B : F}
    (hA : A ≠ 0) (hB : B ≠ 0) :
    w (halfSymbol D δ (-A) (-B)) ≤ max (w (halfSymbol D δ A B)) (max (w (logDeriv2 D A)) (w (logDeriv2 D B))) := by
  have key : halfSymbol D δ (-A) (-B) = halfSymbol D δ A B +
      ((-((δ (-A) + δ A) / A)) * logDeriv2 D B + ((δ (-B) + δ B) / B) * logDeriv2 D A) / 2 := by
    simp only [halfSymbol, symbol, logDeriv2, Derivation.map_neg]
    field_simp
    ring
  rw [key]
  refine (Valuation.map_add w _ _).trans (max_le_max le_rfl ?_)
  refine (valuation_four_term_bound_two w h2 _ _ _ _ ?_ (path_normalized_error_bound w δ hap hB)).trans ?_
  · rw [Valuation.map_neg]; exact path_normalized_error_bound w δ hap hA
  · rw [max_comm]

theorem rank_index_expand {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (A B : F) : halfSymbol D δ B A = - halfSymbol D δ A B := by
  simp only [halfSymbol, symbol]
  ring

theorem path_rank_index_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : IsApproximateDerivation2 2 w δ) (h2 : (2 : F) ≠ 0)
    {A B : F} (hA : A ≠ 0) (hB : B ≠ 0) :
    w (halfSymbol D δ (A / B) B⁻¹ + halfSymbol D δ A B) ≤ max (w (logDeriv2 D B)) (w (logDeriv2 D (A / B))) := by
  have key : halfSymbol D δ (A / B) B⁻¹ + halfSymbol D δ A B =
      (((δ A - A / B * δ B - B * δ (A / B)) / A) * logDeriv2 D B +
        (-(B * δ B⁻¹ + B⁻¹ * δ B)) * logDeriv2 D (A / B)) / 2 := by
    simp only [halfSymbol, symbol, logDeriv2, Derivation.leibniz_div, Derivation.leibniz_inv, smul_eq_mul]
    field_simp
    ring
  rw [key]
  have hA' : 0 < w A := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hA)
  refine valuation_four_term_bound_two w h2 _ _ _ _ ?_ ?_
  · have h := hap.mul (A / B) B
    rw [div_mul_cancel₀ A hB, Nat.cast_ofNat, ← Valuation.map_mul, div_mul_cancel₀ A hB] at h
    rw [map_div₀, div_le_iff₀ hA']
    exact h
  · have h := hap.mul B B⁻¹
    rw [mul_inv_cancel₀ hB, Nat.cast_ofNat, ← Valuation.map_mul, mul_inv_cancel₀ hB,
      Valuation.map_one, mul_one] at h
    have h1 := hap.mul 1 1
    rw [mul_one, Nat.cast_ofNat, Valuation.map_one, mul_one, mul_one, one_mul] at h1
    rw [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at h1
    rw [Valuation.map_neg, show B * δ B⁻¹ + B⁻¹ * δ B = δ 1 - (δ 1 - B * δ B⁻¹ - B⁻¹ * δ B) by ring]
    exact (Valuation.map_sub w _ _).trans (max_le h1 h)

theorem path_rank_index_ratio_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : IsApproximateDerivation2 2 w δ) (h2 : (2 : F) ≠ 0)
    {x y z : F} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    w (halfSymbol D δ (x / y) (z / y)) ≤
      max (w (halfSymbol D δ (x / z) (y / z))) (max (w (logDeriv2 D (y / z))) (w (logDeriv2 D (x / y)))) := by
  have h := path_rank_index_bound D w δ hap h2 (div_ne_zero hx hz) (div_ne_zero hy hz)
  rw [show x / z / (y / z) = x / y by field_simp, inv_div] at h
  rw [show halfSymbol D δ (x / y) (z / y) = (halfSymbol D δ (x / y) (z / y) + halfSymbol D δ (x / z) (y / z)) -
    halfSymbol D δ (x / z) (y / z) by ring]
  refine (Valuation.map_sub w _ _).trans ?_
  rw [max_comm]
  exact max_le_max le_rfl h

theorem nonzero_fin_four_triple_cases : ∀ a b c : Fin 4, a ≠ 0 → b ≠ 0 → c ≠ 0 → a ≠ b → a ≠ c → b ≠ c →
    (a = 1 ∧ b = 2 ∧ c = 3) ∨ (a = 2 ∧ b = 1 ∧ c = 3) ∨ (a = 1 ∧ b = 3 ∧ c = 2) ∨
    (a = 3 ∧ b = 1 ∧ c = 2) ∨ (a = 2 ∧ b = 3 ∧ c = 1) ∨ (a = 3 ∧ b = 2 ∧ c = 1) := by
  intro a b c
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp

theorem path_rank_index_perm_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : IsApproximateDerivation2 2 w δ) (h2 : (2 : F) ≠ 0)
    (t : Fin 4 → F) (hNonzero : ∀ i, t i ≠ 0) (a b c : Fin 4)
    (habc : (a = 1 ∧ b = 2 ∧ c = 3) ∨ (a = 2 ∧ b = 1 ∧ c = 3) ∨ (a = 1 ∧ b = 3 ∧ c = 2) ∨
      (a = 3 ∧ b = 1 ∧ c = 2) ∨ (a = 2 ∧ b = 3 ∧ c = 1) ∨ (a = 3 ∧ b = 2 ∧ c = 1)) :
    size D w δ (-t a / t c) (-t b / t c) ≤ max (w (halfSymbol D δ (t 1 / t 3) (t 2 / t 3)))
      (max (max (w (logDeriv2 D (t 1 / t 2))) (w (logDeriv2 D (t 1 / t 3)))) (w (logDeriv2 D (t 2 / t 3)))) := by
  have hn := path_block_ratio_bound D w δ hap h2 (div_ne_zero (hNonzero a) (hNonzero c))
    (div_ne_zero (hNonzero b) (hNonzero c))
  have hs : size D w δ (-t a / t c) (-t b / t c) ≤ max (w (halfSymbol D δ (t a / t c) (t b / t c)))
      (max (w (logDeriv2 D (t a / t c))) (w (logDeriv2 D (t b / t c)))) := by
    unfold size
    rw [neg_div, neg_div, block_vector_neg, block_vector_neg]
    exact max_le hn (le_max_right _ _)
  refine hs.trans ?_
  have hDivOneTwo := valuation_block_vector_div D w (hNonzero 1) (hNonzero 2)
  have hDivOneThree := valuation_block_vector_div D w (hNonzero 1) (hNonzero 3)
  have hDivTwoThree := valuation_block_vector_div D w (hNonzero 2) (hNonzero 3)
  have s := fun i j => congrArg w (rank_index_expand D δ (t i / t 3) (t j / t 3))
  have s2 := fun i j => congrArg w (rank_index_expand D δ (t i / t 2) (t j / t 2))
  have s1 := fun i j => congrArg w (rank_index_expand D δ (t i / t 1) (t j / t 1))
  have hPath123 := path_rank_index_ratio_bound D w δ hap h2 (hNonzero 1) (hNonzero 2) (hNonzero 3)
  have hPath213 := path_rank_index_ratio_bound D w δ hap h2 (hNonzero 2) (hNonzero 1) (hNonzero 3)
  simp only [Valuation.map_neg] at s s2 s1
  rcases habc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · (try simp only [max_le_iff]); (repeat' apply And.intro)
    all_goals simp only [le_max_iff, le_refl, true_or, or_true]
  · rw [s 1 2]
    (try simp only [max_le_iff]); (repeat' apply And.intro)
    all_goals simp only [le_max_iff, le_refl, true_or, or_true]
  · rw [hDivTwoThree]
    refine max_le (hPath123.trans ?_) ?_
    all_goals
      (try simp only [max_le_iff]); (repeat' apply And.intro)
      all_goals simp only [le_max_iff, le_refl, true_or, or_true]
  · rw [s2 1 3, hDivTwoThree]
    refine max_le (hPath123.trans ?_) ?_
    all_goals
      (try simp only [max_le_iff]); (repeat' apply And.intro)
      all_goals simp only [le_max_iff, le_refl, true_or, or_true]
  · rw [s 1 2] at hPath213
    rw [hDivOneTwo] at hPath213
    rw [hDivOneTwo, hDivOneThree]
    refine max_le (hPath213.trans ?_) ?_
    all_goals
      (try simp only [max_le_iff]); (repeat' apply And.intro)
      all_goals simp only [le_max_iff, le_refl, true_or, or_true]
  · rw [s 1 2] at hPath213
    rw [hDivOneTwo] at hPath213
    rw [s1 2 3, hDivOneTwo, hDivOneThree]
    refine max_le (hPath213.trans ?_) ?_
    all_goals
      (try simp only [max_le_iff]); (repeat' apply And.intro)
      all_goals simp only [le_max_iff, le_refl, true_or, or_true]

theorem tuple_size_perm {F : Type} [Field F] (w : Valuation F Γ) (t : Fin 4 → F)
    (π : Equiv.Perm (Fin 4)) : maxCoordValuation w (t ∘ π) = maxCoordValuation w t := by
  unfold maxCoordValuation
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (t i)) (Finset.mem_univ (π i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((t ∘ π) i)) (Finset.mem_univ (π.symm i))
    simpa using this

theorem tuple_block_valuation_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (t : Fin 4 → F) (π : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    pp D w (t ∘ π) i j = pp D w t (π i) (π j) := by
  unfold pp
  rw [tuple_size_perm]
  rfl

theorem tuple_ratio_valuation_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (t : Fin 4 → F) (π : Equiv.Perm (Fin 4)) :
    ArithmeticCore.DiophantineExamples.pairValuationSup D w (t ∘ π) = ArithmeticCore.DiophantineExamples.pairValuationSup D w t := by
  unfold ArithmeticCore.DiophantineExamples.pairValuationSup
  simp only [tuple_block_valuation_bound]
  apply le_antisymm
  · exact Finset.sup_le fun c _ => Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w t c.1 c.2)
      (Finset.mem_univ (π c.1, π c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w t (π c.1) (π c.2))
      (Finset.mem_univ (π.symm c.1, π.symm c.2))
    simpa using this

theorem tuple_pair_block_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (t : Fin 4 → F) {i j : Fin 4} (hi : t i ≠ 0) (hj : t j ≠ 0) :
    pp D w t i j = pp D w t j i := by
  unfold pp
  rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_mul,
    Valuation.map_mul, Valuation.map_pow, valuation_block_vector_div D w hj hi, mul_comm (w (t i))]

theorem tuple_permuted_block_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (t : Fin 4 → F) (hs : ∑ i, t i = 0) (hNonzero : ∀ i, t i ≠ 0)
    (π : Equiv.Perm (Fin 4)) (h0 : π 0 = 0) (h1 : π 1 = 1)
    (h23 : (π 2 = 2 ∧ π 3 = 3) ∨ (π 2 = 3 ∧ π 3 = 2)) : LocalConfiguration D w t → LocalConfiguration D w (t ∘ π) := by
  rintro ⟨hn, hb1, hLogBound⟩
  have hnn : pairValuationMax D w (t ∘ π) = pairValuationMax D w t := by
    unfold pairValuationMax
    rw [tuple_block_valuation_bound, tuple_block_valuation_bound, h0, h1]
    rcases h23 with ⟨e2, tripleFormPairSumDefect⟩ | ⟨e2, tripleFormPairSumDefect⟩
    · rw [e2, tripleFormPairSumDefect]
    · rw [e2, tripleFormPairSumDefect, tuple_pair_block_bound D w t (hNonzero 3) (hNonzero 2)]
  refine ⟨?_, ?_, ?_⟩
  · rw [hnn, tuple_ratio_valuation_bound]; exact hn
  · simp only [Function.comp_apply, h0, h1]; exact hb1
  · simp only [Function.comp_apply, h0, h1]
    rcases h23 with ⟨_, tripleFormPairSumDefect⟩ | ⟨_, tripleFormPairSumDefect⟩
    · rw [tripleFormPairSumDefect]; exact hLogBound
    · rw [tripleFormPairSumDefect]
      rw [Fin.sum_univ_four] at hs
      have e : t 2 = -((t 0 + t 1) + t 3) := by linear_combination hs
      rw [e, Valuation.map_neg, Valuation.map_add_eq_of_lt_right w hLogBound]
      exact hLogBound

theorem tuple_block_comparison {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (t : Fin 4 → F) (hs : ∑ i, t i = 0) (hNonzero : ∀ i, t i ≠ 0)
    (h0 : w (t 0) = maxCoordValuation w t) (hNotControlled : ¬ LocalConfiguration D w t) (hMaxLtFine2 : pairValuationMax D w t < ArithmeticCore.DiophantineExamples.pairValuationSup D w t) :
    pairMaxRatio w t ≤ w (t 0 + t 1) / maxCoordValuation w t ∧ pairMaxRatio w t ≠ 0 := by
  have pos : ∀ i, 0 < w (t i) := fun i => (Valuation.pos_iff w).2 (hNonzero i)
  have hn : 0 < maxCoordValuation w t := h0 ▸ pos 0
  have le : ∀ i, w (t i) ≤ maxCoordValuation w t := fun i =>
    Finset.le_sup (f := fun i => w (t i)) (Finset.mem_univ i)
  unfold pairMaxRatio
  refine ⟨?_, div_ne_zero ?_ hn.ne'⟩
  · apply div_le_div_of_nonneg_right _ zero_le
    have hc : w (t 1) ≤ w (t 0 + t 1) ∨ w (t 3) ≤ w (t 0 + t 1) := by
      by_contra hc
      simp only [not_or, not_le] at hc
      exact hNotControlled ⟨hMaxLtFine2, hc.1, hc.2⟩
    rcases hc with hc | hc
    · refine (min_le_left _ _).trans ((max_le (le 0) (le 1)).trans ?_)
      rw [← h0]
      have e : t 0 = (t 0 + t 1) - t 1 := by ring
      rw [e]
      exact (Valuation.map_sub w _ _).trans (max_le le_rfl hc) |>.trans_eq (by rw [← e])
    · refine (min_le_right _ _).trans (max_le ?_ hc)
      rw [Fin.sum_univ_four] at hs
      have e : t 2 = -((t 0 + t 1) + t 3) := by linear_combination hs
      rw [e, Valuation.map_neg]
      exact (Valuation.map_add w _ _).trans (max_le le_rfl hc)
  · exact (lt_min (lt_max_of_lt_left (pos 0)) (lt_max_of_lt_left (pos 2))).ne'

theorem tuple_path_comparison {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (t : Fin 4 → F) (X : F) (hs : ∑ i, t i = 0)
    (hNonzero : ∀ i, t i ≠ 0) (h0 : w (t 0) = maxCoordValuation w t) (hNotControlled : ¬ LocalConfiguration D w t)
    (hMaxLtFine2 : pairValuationMax D w t < ArithmeticCore.DiophantineExamples.pairValuationSup D w t)
    (hX : w X ≤ w 2 * max (w (halfSymbol D δ (t 1 / t 3) (t 2 / t 3)))
      (max (max (w (logDeriv2 D (t 1 / t 2))) (w (logDeriv2 D (t 1 / t 3)))) (w (logDeriv2 D (t 2 / t 3)))) ^ 2) :
    w ((∏ i, t i) ^ 2 * (X / t 0) ^ 7 / t 0) ^ 7 ≤ w 2 ^ 49 * ArithmeticCore.DiophantineExamples.localValuationBound D w δ t := by
  have hT : t 0 ≠ 0 := hNonzero 0
  have hn : 0 < w (t 0) := (Valuation.pos_iff w).2 hT
  have le : ∀ i, w (t i) ≤ w (t 0) := fun i =>
    (Finset.le_sup (f := fun i => w (t i)) (Finset.mem_univ i)).trans_eq h0.symm
  have gen : ∀ f : F, w X ≤ w 2 * w f ^ 2 →
      w ((∏ i, t i) ^ 2 * (f ^ 2 / t 0) ^ 7 / t 0) ^ 7 ≤ ArithmeticCore.DiophantineExamples.localValuationBound D w δ t →
      w ((∏ i, t i) ^ 2 * (X / t 0) ^ 7 / t 0) ^ 7 ≤ w 2 ^ 49 * ArithmeticCore.DiophantineExamples.localValuationBound D w δ t := by
    intro f hf hz
    have e : w ((∏ i, t i) ^ 2 * (X / t 0) ^ 7 / t 0) ≤
        w (2 ^ 7 * ((∏ i, t i) ^ 2 * (f ^ 2 / t 0) ^ 7 / t 0)) := by
      rw [show (2 : F) ^ 7 * ((∏ i, t i) ^ 2 * (f ^ 2 / t 0) ^ 7 / t 0) =
        (∏ i, t i) ^ 2 * (2 * f ^ 2 / t 0) ^ 7 / t 0 by ring]
      simp only [map_mul, map_div₀, map_pow]
      gcongr
    calc _ ≤ w (2 ^ 7 * ((∏ i, t i) ^ 2 * (f ^ 2 / t 0) ^ 7 / t 0)) ^ 7 :=
          pow_le_pow_left₀ zero_le e 7
      _ = w 2 ^ 49 * w ((∏ i, t i) ^ 2 * (f ^ 2 / t 0) ^ 7 / t 0) ^ 7 := by
          rw [map_mul, map_pow, mul_pow, ← pow_mul]
      _ ≤ _ := mul_le_mul' le_rfl hz
  obtain ⟨hDegreeEq24, hDegreeNeZero4⟩ := tuple_block_comparison D w t hs hNonzero h0 hNotControlled hMaxLtFine2
  have hScalePowPos2 : 0 < pairMaxRatio w t ^ 5 := pow_pos (zero_lt_iff.2 hDegreeNeZero4) 5
  have hProdLeMatrix : (ArithmeticCore.DiophantineExamples.pairValuationSup D w t * pairValuationMax D w t) ^ 7 ≤ ArithmeticCore.DiophantineExamples.localValuationBound D w δ t := by
    unfold ArithmeticCore.DiophantineExamples.localValuationBound; exact le_max_of_le_left (le_max_left _ _)
  have hSumLeMatrix : ((w (t 0 + t 1) / maxCoordValuation w t) ^ 7 * ArithmeticCore.DiophantineExamples.pairValuationSup D w t ^ 2 / pairMaxRatio w t ^ 5) ^ 7 ≤
      ArithmeticCore.DiophantineExamples.localValuationBound D w δ t := by
    unfold ArithmeticCore.DiophantineExamples.localValuationBound; exact le_max_of_le_left (le_max_right _ _)
  have ExponentialChartBounds : ArithmeticCore.DiophantineExamples.symbolOrMinorSize D w δ t ^ 14 ≤ ArithmeticCore.DiophantineExamples.localValuationBound D w δ t := by
    unfold ArithmeticCore.DiophantineExamples.localValuationBound; exact le_max_of_le_right (le_max_right _ _)
  have A2 : ArithmeticCore.DiophantineExamples.pairValuationSup D w t ^ 2 * pairMaxRatio w t ^ 2 ≤
      (w (t 0 + t 1) / maxCoordValuation w t) ^ 7 * ArithmeticCore.DiophantineExamples.pairValuationSup D w t ^ 2 / pairMaxRatio w t ^ 5 := by
    rw [le_div_iff₀ hScalePowPos2]
    calc ArithmeticCore.DiophantineExamples.pairValuationSup D w t ^ 2 * pairMaxRatio w t ^ 2 * pairMaxRatio w t ^ 5
        = ArithmeticCore.DiophantineExamples.pairValuationSup D w t ^ 2 * pairMaxRatio w t ^ 7 := by rw [mul_assoc, ← pow_add]
      _ ≤ ArithmeticCore.DiophantineExamples.pairValuationSup D w t ^ 2 * (w (t 0 + t 1) / maxCoordValuation w t) ^ 7 :=
          mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hDegreeEq24 7)
      _ = _ := mul_comm _ _
  have hPpValEq : ∀ i j, pp D w t i j = w (t i * t j * logDeriv2 D (t i / t j) ^ 7 / t 0 ^ 2) := by
    intro i j
    unfold pp
    rw [← h0, map_div₀, map_pow]
  have hpp : ∀ i j, w (t i * t j * logDeriv2 D (t i / t j) ^ 7 / t 0 ^ 2) ≤ ArithmeticCore.DiophantineExamples.pairValuationSup D w t := by
    intro i j
    rw [← hPpValEq]
    unfold ArithmeticCore.DiophantineExamples.pairValuationSup
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w t c.1 c.2) (Finset.mem_univ (i, j))
  have hTailRatioLe : ∀ i, i = 2 ∨ i = 3 → w (t i) / w (t 0) ≤ pairMaxRatio w t := by
    intro i hi
    unfold pairMaxRatio
    rw [← h0]
    refine div_le_div_of_nonneg_right (le_min ((le i).trans (le_max_left _ _)) ?_) zero_le
    rcases hi with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have cross : ∀ i j k, i ≠ 0 → (k = 2 ∨ k = 3) →
      (∏ i, t i) ^ 2 * (logDeriv2 D (t i / t j) ^ 2 / t 0) ^ 7 / t 0 =
        (t i * t j * logDeriv2 D (t i / t j) ^ 7 / t 0 ^ 2) ^ 2 * (t k / t 0) ^ 2 →
      w ((∏ i, t i) ^ 2 * (logDeriv2 D (t i / t j) ^ 2 / t 0) ^ 7 / t 0) ^ 7 ≤
        ArithmeticCore.DiophantineExamples.localValuationBound D w δ t := by
    intro i j k _ hk e
    refine le_trans ?_ hSumLeMatrix
    apply pow_le_pow_left₀ zero_le _ 7
    rw [e, map_mul, map_pow, map_pow, map_div₀ w (t k)]
    exact (mul_le_mul' (pow_le_pow_left₀ zero_le (hpp i j) 2)
      (pow_le_pow_left₀ zero_le (hTailRatioLe k hk) 2)).trans A2
  rcases max_choice (w (halfSymbol D δ (t 1 / t 3) (t 2 / t 3)))
    (max (max (w (logDeriv2 D (t 1 / t 2))) (w (logDeriv2 D (t 1 / t 3)))) (w (logDeriv2 D (t 2 / t 3))))
    with hm | hm <;> rw [hm] at hX
  · refine gen _ hX (le_trans (le_of_eq ?_) ExponentialChartBounds)
    unfold ArithmeticCore.DiophantineExamples.symbolOrMinorSize at ⊢
    simp only [hNotControlled, h0, ↓reduceIte]
    unfold normalizedRankWeight
    rw [← h0, show (∏ i, t i) ^ 2 * (halfSymbol D δ (t 1 / t 3) (t 2 / t 3) ^ 2 / t 0) ^ 7 / t 0 =
      ((∏ i, t i) * halfSymbol D δ (t 1 / t 3) (t 2 / t 3) ^ 7 / t 0 ^ 4) ^ 2 by field_simp]
    simp only [map_pow, map_div₀, map_mul, ← pow_mul, Nat.reduceMul]
  rcases max_choice (max (w (logDeriv2 D (t 1 / t 2))) (w (logDeriv2 D (t 1 / t 3)))) (w (logDeriv2 D (t 2 / t 3)))
    with hMaxCase2 | hMaxCase2 <;> rw [hMaxCase2] at hX
  · rcases max_choice (w (logDeriv2 D (t 1 / t 2))) (w (logDeriv2 D (t 1 / t 3))) with hMaxChoice2 | hMaxChoice2 <;>
      rw [hMaxChoice2] at hX
    · refine gen _ hX (cross 1 2 3 (by decide) (Or.inr rfl) ?_)
      rw [Fin.prod_univ_four]; field_simp
    · refine gen _ hX (cross 1 3 2 (by decide) (Or.inl rfl) ?_)
      rw [Fin.prod_univ_four]; field_simp
  · refine gen _ hX (le_trans ?_ hProdLeMatrix)
    apply pow_le_pow_left₀ zero_le _ 7
    rw [show (∏ i, t i) ^ 2 * (logDeriv2 D (t 2 / t 3) ^ 2 / t 0) ^ 7 / t 0 =
      (t 2 * t 3 * logDeriv2 D (t 2 / t 3) ^ 7 / t 0 ^ 2) ^ 2 * (t 1 / t 0) ^ 2 by
        rw [Fin.prod_univ_four]; field_simp]
    rw [map_mul, map_pow, map_pow, map_div₀ w (t 1)]
    have h1 : (w (t 1) / w (t 0)) ^ 2 ≤ 1 := pow_le_one₀ zero_le ((div_le_one₀ hn).2 (le 1))
    have hnn : w (t 2 * t 3 * logDeriv2 D (t 2 / t 3) ^ 7 / t 0 ^ 2) ≤ pairValuationMax D w t := by
      rw [← hPpValEq]
      unfold pairValuationMax
      exact le_max_right _ _
    calc _ ≤ w (t 2 * t 3 * logDeriv2 D (t 2 / t 3) ^ 7 / t 0 ^ 2) ^ 2 * 1 := mul_le_mul' le_rfl h1
      _ = w (t 2 * t 3 * logDeriv2 D (t 2 / t 3) ^ 7 / t 0 ^ 2) *
          w (t 2 * t 3 * logDeriv2 D (t 2 / t 3) ^ 7 / t 0 ^ 2) := by rw [mul_one, sq]
      _ ≤ _ := mul_le_mul' (hpp 2 3) hnn

theorem matched_tuple_comparison (hA : LocalSymbolBounds) (hS : RadiusProperties) (hN : AdmissibleValueEstimates) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : NondegenerateSolution D u) (S : DirectionalValuationSystem 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, IsDerivativeControlParameter2 S t) (hQuadBounds2 : QuadraticCorrectionBounds S.projectedUnitValuation S.δ0 q0) (hq : ∀ d, QuadraticCorrectionBounds (S.w d) (S.δ d) (q d))
    (d : S.Dir) (σ : Perm (Fin 4)) (hσ : σ 0 = 0)
    (h1 : (∀ i, ¬ LocalConfiguration D (S.w d) (permutePairing i (u ∘ σ)))) (h2 : (S.w d) ((u ∘ σ) 0) = maxCoordValuation (S.w d) (u ∘ σ))
    (hControlled11 : (∀ i, ¬ LocalConfiguration D S.projectedUnitValuation (permutePairing i (u ∘ σ)))) (h2' : S.projectedUnitValuation ((u ∘ σ) 0) = maxCoordValuation S.projectedUnitValuation (u ∘ σ))
    (hz : HasSubmaximalPairing D S.projectedUnitValuation u) :
    nu2 S.projectedUnitValuation u ((auxiliaryExpression D S.δ0 q0 (u ∘ σ) / (u ∘ σ) 0) - (auxiliaryExpression D (S.δ d) (q d) (u ∘ σ) / (u ∘ σ) 0)) ≤ S.projectedUnitValuation 2 ^ 49 * pairingGrowth D S.projectedUnitValuation S.δ0 u := by
  have hTwoNeZero9 : (2 : F) ≠ 0 := by
    have e : (algebraMap K F) 2 = 2 := map_ofNat _ 2
    rw [← e]
    exact (map_ne_zero (algebraMap K F)).2 two_ne_zero
  have hap := S.generatorPencil2
  unfold ArithmeticCore.DiophantineExamples.pairingGrowth
  rw [dite_cond_eq_true (eq_true hz)]
  obtain ⟨t, ht⟩ : ∃ t, t = permutePairing hz.choose u := ⟨_, rfl⟩
  have hspec : pairValuationMax D S.projectedUnitValuation t < ArithmeticCore.DiophantineExamples.pairValuationSup D S.projectedUnitValuation u := ht ▸ hz.choose_spec
  rw [← ht]
  set τ := Equiv.swap (1 : Fin 4) hz.choose.succ with hτ
  have htu : t = u ∘ τ := ht
  have hTauZero : τ 0 = 0 :=
    Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero hz.choose).symm
  have hTZeroEq : t 0 = u 0 := by rw [htu, Function.comp_apply, hTauZero]
  have hProdPerm2 : ∏ i, t i = ∏ i, u i := by rw [htu]; exact Equiv.prod_comp τ u
  have hsum : ∑ i, t i = 0 := by
    rw [htu]
    exact (Equiv.sum_comp τ u).trans hu.eq
  have htne : ∀ j, t j ≠ 0 := fun j => by rw [htu]; exact hu.ne _
  have h0t : S.projectedUnitValuation (t 0) = maxCoordValuation S.projectedUnitValuation t := by
    rw [htu, tuple_size_perm, Function.comp_apply, hTauZero]
    simpa [hσ, tuple_size_perm] using h2'
  have hMaxLtFine2 : pairValuationMax D S.projectedUnitValuation t < ArithmeticCore.DiophantineExamples.pairValuationSup D S.projectedUnitValuation t := by
    rw [htu, tuple_ratio_valuation_bound]
    rw [htu] at hspec
    exact hspec
  set ρ := σ.trans τ with hρ
  have hWitness : u ∘ σ = t ∘ ρ := by
    funext k
    simp [htu, hρ, hτ, Equiv.swap_apply_self]
  have hRhoZero7 : ρ 0 = 0 := by simp [hρ, hσ, hTauZero]
  have hinj : ∀ a b : Fin 4, a ≠ b → ρ a ≠ ρ b := fun a b h e => h (ρ.injective e)
  have hcases := nonzero_fin_four_triple_cases (ρ 1) (ρ 2) (ρ 3)
    (fun e => absurd (hRhoZero7.trans e.symm) (hinj 0 1 (by decide)))
    (fun e => absurd (hRhoZero7.trans e.symm) (hinj 0 2 (by decide)))
    (fun e => absurd (hRhoZero7.trans e.symm) (hinj 0 3 (by decide)))
    (hinj 1 2 (by decide)) (hinj 1 3 (by decide)) (hinj 2 3 (by decide))
  have hNotControlled : ¬ LocalConfiguration D S.projectedUnitValuation t := by
    intro hN
    have key : ∀ j : Fin 3, (ρ (Equiv.swap 1 j.succ 1) = 1) →
        ((ρ (Equiv.swap 1 j.succ 2) = 2 ∧ ρ (Equiv.swap 1 j.succ 3) = 3) ∨
          (ρ (Equiv.swap 1 j.succ 2) = 3 ∧ ρ (Equiv.swap 1 j.succ 3) = 2)) → False := by
      intro j e1 hPairTwoThree4
      apply hControlled11 j
      have e : permutePairing j (u ∘ σ) = t ∘ ((Equiv.swap 1 j.succ).trans ρ) := by
        rw [hWitness]; rfl
      rw [e]
      refine tuple_permuted_block_bound D S.projectedUnitValuation t hsum htne _ ?_ e1 hPairTwoThree4 hN
      show ρ (Equiv.swap 1 j.succ 0) = 0
      rw [Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero j).symm, hRhoZero7]
    rcases hcases with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
    · exact key 0 (by simpa using a) (Or.inl ⟨by simpa using b, by simpa using c⟩)
    · exact key 1 (by simpa [Equiv.swap_apply_left] using b)
        (Or.inl ⟨by simpa [Equiv.swap_apply_right] using a,
          by simpa [Equiv.swap_apply_of_ne_of_ne] using c⟩)
    · exact key 0 (by simpa using a) (Or.inr ⟨by simpa using b, by simpa using c⟩)
    · exact key 1 (by simpa [Equiv.swap_apply_left] using b)
        (Or.inr ⟨by simpa [Equiv.swap_apply_right] using a,
          by simpa [Equiv.swap_apply_of_ne_of_ne] using c⟩)
    · exact key 2 (by simpa [Equiv.swap_apply_left] using c)
        (Or.inr ⟨by simpa [Equiv.swap_apply_of_ne_of_ne] using b,
          by simpa [Equiv.swap_apply_right] using a⟩)
    · exact key 2 (by simpa [Equiv.swap_apply_left] using c)
        (Or.inl ⟨by simpa [Equiv.swap_apply_of_ne_of_ne] using b,
          by simpa [Equiv.swap_apply_right] using a⟩)
  have hsize := path_rank_index_perm_bound D S.projectedUnitValuation S.δ0 hap hTwoNeZero9 t htne (ρ 1) (ρ 2) (ρ 3) hcases
  have hg : -(u ∘ σ) 1 / (u ∘ σ) 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 (hu.ne _)) (hu.ne _)
  have hh' : -(u ∘ σ) 2 / (u ∘ σ) 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 (hu.ne _)) (hu.ne _)
  have hU := hA.2.2.2 K F D u hu S q0 q hB hQuadBounds2 hq d _ _ hg hh'
  have hX : S.projectedUnitValuation (auxiliaryExpression D S.δ0 q0 (u ∘ σ) - auxiliaryExpression D (S.δ d) (q d) (u ∘ σ)) ≤ S.projectedUnitValuation 2 *
      max (S.projectedUnitValuation (halfSymbol D S.δ0 (t 1 / t 3) (t 2 / t 3))) (max (max (S.projectedUnitValuation (logDeriv2 D (t 1 / t 2)))
        (S.projectedUnitValuation (logDeriv2 D (t 1 / t 3)))) (S.projectedUnitValuation (logDeriv2 D (t 2 / t 3)))) ^ 2 := by
    unfold auxiliaryExpression
    rw [Valuation.map_sub_swap]
    refine hU.trans ?_
    rw [hWitness]
    gcongr
    exact hsize
  have hs := tuple_path_comparison D S.projectedUnitValuation S.δ0 t _ hsum htne h0t hNotControlled hMaxLtFine2 hX
  rw [hProdPerm2, hTZeroEq] at hs
  have e : (u ∘ σ) 0 = u 0 := by simp [hσ]
  unfold nu2
  rw [e, ← sub_div]
  exact hs

theorem tuple_size_reindex {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (τ : Perm (Fin 4)) : maxCoordValuation w (a ∘ τ) = maxCoordValuation w a := by
  unfold maxCoordValuation
  apply le_antisymm
  · exact Finset.sup_le fun i _ =>
      Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ (τ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((a ∘ τ) i)) (Finset.mem_univ (τ.symm i))
    simpa using this

theorem block_vector_div_of_ne_zero2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) :
    logDeriv2 D (b / a) = -logDeriv2 D (a / b) := by
  have hx : a / b ≠ 0 := div_ne_zero ha hb
  have hy : b / a ≠ 0 := div_ne_zero hb ha
  have hxy : a / b * (b / a) = 1 := by field_simp
  have h := D.leibniz (a / b) (b / a)
  rw [hxy, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h
  unfold logDeriv2
  generalize a / b = x at *
  generalize b / a = y at *
  calc D y / y = x * D y := by rw [div_eq_iff hy]; linear_combination (-D y) * hxy
    _ = -(y * D x) := by linear_combination -h
    _ = -(D x / x) := by rw [neg_inj, eq_div_iff hx]; linear_combination (D x) * hxy

theorem ratio_block_valuation_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (i j : Fin 4) : pp D w a i j = pp D w a j i := by
  unfold pp
  rw [block_vector_div_of_ne_zero2 D (a i) (a j) (ha i) (ha j), Odd.neg_pow (by decide), mul_neg,
    Valuation.map_neg, mul_comm (a j) (a i)]

theorem ratio_block_perm_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (τ : Perm (Fin 4))
    (i j : Fin 4) : pp D w (a ∘ τ) i j = pp D w a (τ i) (τ j) := by
  simp only [pp, Function.comp_apply, tuple_size_reindex]

theorem ratio_block_swap_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (τ : Perm (Fin 4)) :
    ArithmeticCore.DiophantineExamples.pairValuationSup D w (a ∘ τ) = ArithmeticCore.DiophantineExamples.pairValuationSup D w a := by
  unfold ArithmeticCore.DiophantineExamples.pairValuationSup
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [ratio_block_perm_bound]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w a c.1 c.2)
      (Finset.mem_univ (τ c.1, τ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (a ∘ τ) c.1 c.2)
      (Finset.mem_univ (τ.symm c.1, τ.symm c.2))
    simpa [ratio_block_perm_bound] using this

theorem nonzero_triple_swap_indices :
    ∀ a b c : Fin 4, a ≠ 0 → b ≠ 0 → c ≠ 0 → a ≠ b → a ≠ c → b ≠ c →
    ∀ i : Fin 3,
      ((![0, a, b, c] (swap 1 i.succ 0) = swap 1 (0 : Fin 3).succ 0 ∧
        ![0, a, b, c] (swap 1 i.succ 1) = swap 1 (0 : Fin 3).succ 1) ∧
      ((![0, a, b, c] (swap 1 i.succ 2) = swap 1 (0 : Fin 3).succ 2 ∧
        ![0, a, b, c] (swap 1 i.succ 3) = swap 1 (0 : Fin 3).succ 3) ∨
       (![0, a, b, c] (swap 1 i.succ 2) = swap 1 (0 : Fin 3).succ 3 ∧
        ![0, a, b, c] (swap 1 i.succ 3) = swap 1 (0 : Fin 3).succ 2))) ∨
      ((![0, a, b, c] (swap 1 i.succ 0) = swap 1 (1 : Fin 3).succ 0 ∧
        ![0, a, b, c] (swap 1 i.succ 1) = swap 1 (1 : Fin 3).succ 1) ∧
      ((![0, a, b, c] (swap 1 i.succ 2) = swap 1 (1 : Fin 3).succ 2 ∧
        ![0, a, b, c] (swap 1 i.succ 3) = swap 1 (1 : Fin 3).succ 3) ∨
       (![0, a, b, c] (swap 1 i.succ 2) = swap 1 (1 : Fin 3).succ 3 ∧
        ![0, a, b, c] (swap 1 i.succ 3) = swap 1 (1 : Fin 3).succ 2))) ∨
      ((![0, a, b, c] (swap 1 i.succ 0) = swap 1 (2 : Fin 3).succ 0 ∧
        ![0, a, b, c] (swap 1 i.succ 1) = swap 1 (2 : Fin 3).succ 1) ∧
      ((![0, a, b, c] (swap 1 i.succ 2) = swap 1 (2 : Fin 3).succ 2 ∧
        ![0, a, b, c] (swap 1 i.succ 3) = swap 1 (2 : Fin 3).succ 3) ∨
       (![0, a, b, c] (swap 1 i.succ 2) = swap 1 (2 : Fin 3).succ 3 ∧
        ![0, a, b, c] (swap 1 i.succ 3) = swap 1 (2 : Fin 3).succ 2))) := by
  decide

theorem block_bound_of_nonzero_triple {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu0 : ∀ i, u i ≠ 0)
    (σ : Perm (Fin 4)) (hσ : σ 0 = 0) (hz : ¬ HasSubmaximalPairing D w u) : ¬ HasSubmaximalPairing D w (u ∘ σ) := by
  rintro ⟨i, hi⟩
  apply hz
  have hSigmaVec : ∀ k, σ k = ![0, σ 1, σ 2, σ 3] k := by
    intro k; fin_cases k <;> simp [hσ]
  have hNonzero : ∀ k, k ≠ 0 → σ k ≠ 0 := fun k hk h => hk (σ.injective (h.trans hσ.symm))
  have hdi : ∀ k l : Fin 4, k ≠ l → σ k ≠ σ l := fun k l hklNe h => hklNe (σ.injective h)
  rw [ratio_block_swap_bound] at hi
  have key := nonzero_triple_swap_indices (σ 1) (σ 2) (σ 3) (hNonzero 1 (by decide)) (hNonzero 2 (by decide))
    (hNonzero 3 (by decide)) (hdi 1 2 (by decide)) (hdi 1 3 (by decide)) (hdi 2 3 (by decide)) i
  simp only [← hSigmaVec] at key
  rcases key with ⟨⟨e0, e1⟩, he⟩ | ⟨⟨e0, e1⟩, he⟩ | ⟨⟨e0, e1⟩, he⟩ <;>
  [refine ⟨0, lt_of_eq_of_lt ?_ hi⟩; refine ⟨1, lt_of_eq_of_lt ?_ hi⟩;
    refine ⟨2, lt_of_eq_of_lt ?_ hi⟩] <;>
  · simp only [ArithmeticCore.DiophantineExamples.pairValuationMax, permutePairing]
    rw [ratio_block_perm_bound D w (u ∘ σ), ratio_block_perm_bound D w (u ∘ σ),
      ratio_block_perm_bound D w u σ, ratio_block_perm_bound D w u σ, ratio_block_perm_bound D w u,
      ratio_block_perm_bound D w u]
    rw [e0, e1]
    rcases he with ⟨e2, tripleFormPairSumDefect⟩ | ⟨e2, tripleFormPairSumDefect⟩
    · rw [e2, tripleFormPairSumDefect]
    · rw [e2, tripleFormPairSumDefect]
      congr 1
      exact ratio_block_valuation_bound D w u hu0 _ _

theorem path_bound_of_nonzero_triple {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hδ : IsApproximateDerivation2 2 w δ) (a b : F)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    size D w δ (-a) (-b) ≤ max (w (halfSymbol D δ a b)) (max (w (logDeriv2 D a)) (w (logDeriv2 D b))) := by
  have hom : ∀ x : F, logDeriv2 D (-x) = logDeriv2 D x := fun x => by simp [logDeriv2, neg_div_neg_eq]
  have h0 : δ 0 = 0 := by
    have := hδ.mul 0 0
    simp only [mul_zero, zero_mul, sub_zero, map_zero] at this
    exact (Valuation.zero_iff w).1 (le_antisymm this zero_le)
  have he : ∀ x : F, x ≠ 0 → w ((δ (-x) + δ x) / x) ≤ w 2 := fun x hx => by
    have := hδ.add x (-x)
    rw [add_neg_cancel, h0, Valuation.map_neg, max_self] at this
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hx))]
    have e : δ (-x) + δ x = -(0 - δ x - δ (-x)) := by ring
    rwa [e, Valuation.map_neg]
  unfold size
  rw [hom, hom]
  refine max_le ?_ (le_max_right _ _)
  by_cases h2 : (2 : F) = 0
  · simp [halfSymbol, h2]
  have key : halfSymbol D δ (-a) (-b) = halfSymbol D δ a b +
      ((δ (-b) + δ b) / b * logDeriv2 D a - (δ (-a) + δ a) / a * logDeriv2 D b) / 2 := by
    simp only [halfSymbol, symbol, logDeriv2, map_neg]
    field_simp
    ring
  rw [key]
  refine (Valuation.map_add w _ _).trans (max_le_max le_rfl ?_)
  have hTwoPos5 : w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 h2
  rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 hTwoPos5)]
  refine (Valuation.map_sub w _ _).trans (max_le ?_ ?_)
  · rw [map_mul]
    calc _ ≤ w 2 * w (logDeriv2 D a) := by gcongr; exact he b hb
      _ ≤ _ := by rw [mul_comm]; gcongr;  exact le_max_left _ _
  · rw [map_mul]
    calc _ ≤ w 2 * w (logDeriv2 D b) := by gcongr; exact he a ha
      _ ≤ _ := by rw [mul_comm]; gcongr;  exact le_max_right _ _

theorem matched_ratio_bound_of_hypotheses (hA : LocalSymbolBounds) (hS : RadiusProperties) (hN : AdmissibleValueEstimates) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : NondegenerateSolution D u) (S : DirectionalValuationSystem 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, IsDerivativeControlParameter2 S t) (hQuadBounds2 : QuadraticCorrectionBounds S.projectedUnitValuation S.δ0 q0) (hq : ∀ d, QuadraticCorrectionBounds (S.w d) (S.δ d) (q d))
    (d : S.Dir) (σ : Perm (Fin 4)) (hσ : σ 0 = 0)
    (h1 : (∀ i, ¬ LocalConfiguration D (S.w d) (permutePairing i (u ∘ σ)))) (h0 : (S.w d) ((u ∘ σ) 0) < maxCoordValuation (S.w d) (u ∘ σ)) (h2 : (S.w d) ((u ∘ σ) 2) = maxCoordValuation (S.w d) (u ∘ σ)) (h3 : (S.w d) ((u ∘ σ) 3) = maxCoordValuation (S.w d) (u ∘ σ))
    (hControlled11 : (∀ i, ¬ LocalConfiguration D S.projectedUnitValuation (permutePairing i (u ∘ σ)))) (hRatioNeZero7 : S.projectedUnitValuation ((u ∘ σ) 0) < maxCoordValuation S.projectedUnitValuation (u ∘ σ)) (h2' : S.projectedUnitValuation ((u ∘ σ) 2) = maxCoordValuation S.projectedUnitValuation (u ∘ σ)) (hValThreeEqNorm : S.projectedUnitValuation ((u ∘ σ) 3) = maxCoordValuation S.projectedUnitValuation (u ∘ σ))
    (hz : ¬ HasSubmaximalPairing D S.projectedUnitValuation u) :
    nu2 S.projectedUnitValuation u (((u ∘ σ) 0 * auxiliaryExpression D S.δ0 q0 ((u ∘ σ) ∘ Equiv.swap 0 2) / (u ∘ σ) 2 ^ 2 +
      logDeriv2 D ((u ∘ σ) 1 / (u ∘ σ) 3) * sumLogDerivRatios D (u ∘ σ) / (u ∘ σ) 2) -
      ((u ∘ σ) 0 * auxiliaryExpression D (S.δ d) (q d) ((u ∘ σ) ∘ Equiv.swap 0 2) / (u ∘ σ) 2 ^ 2 +
      logDeriv2 D ((u ∘ σ) 1 / (u ∘ σ) 3) * sumLogDerivRatios D (u ∘ σ) / (u ∘ σ) 2)) ≤ S.projectedUnitValuation 2 ^ 49 * pairingGrowth D S.projectedUnitValuation S.δ0 u := by
  have h2 : S.projectedUnitValuation 2 < 1 := by simpa using S.small
  have hNonzero : ∀ i, u i ≠ 0 := hu.ne
  have hVZeroEq2 : (u ∘ σ) 0 = u 0 := by simp [hσ]
  have hBaseSigmaZero : S.projectedUnitValuation ((u ∘ σ) 0) = S.projectedUnitValuation (u 0) := by rw [hVZeroEq2]
  have hN : maxCoordValuation S.projectedUnitValuation (u ∘ σ) = maxCoordValuation S.projectedUnitValuation u := tuple_size_reindex _ _ _
  rw [hN] at hRatioNeZero7 h2' hValThreeEqNorm
  have hValZeroNeZero : S.projectedUnitValuation (u 0) ≠ 0 := (Valuation.ne_zero_iff _).2 (hNonzero 0)
  have hNormNeZero7 : maxCoordValuation S.projectedUnitValuation u ≠ 0 := by rw [← hValThreeEqNorm]; exact (Valuation.ne_zero_iff _).2 (hNonzero _)
  have hAN : S.projectedUnitValuation (u 0) ≤ maxCoordValuation S.projectedUnitValuation u := by rw [← hBaseSigmaZero]; exact hRatioNeZero7.le
  have hV1 : S.projectedUnitValuation ((u ∘ σ) 1) ≤ maxCoordValuation S.projectedUnitValuation u := by
    rw [← hN]; exact Finset.le_sup (f := fun i => S.projectedUnitValuation ((u ∘ σ) i)) (Finset.mem_univ 1)
  have hx1 : (u ∘ σ) 1 / (u ∘ σ) 3 ≠ 0 := div_ne_zero (hNonzero _) (hNonzero _)
  have hx0 : (u ∘ σ) 0 / (u ∘ σ) 3 ≠ 0 := div_ne_zero (hNonzero _) (hNonzero _)
  have c1 : ((u ∘ σ) ∘ Equiv.swap 0 2) 1 = (u ∘ σ) 1 := by
    simp [swap_apply_of_ne_of_ne]
  have c2 : ((u ∘ σ) ∘ Equiv.swap 0 2) 2 = (u ∘ σ) 0 := by simp
  have hFineThree : ((u ∘ σ) ∘ Equiv.swap 0 2) 3 = (u ∘ σ) 3 := by
    simp [swap_apply_of_ne_of_ne]
  have hLogHeightSwap : ∀ δ qq : F → F, auxiliaryExpression D δ qq ((u ∘ σ) ∘ Equiv.swap 0 2) =
      quadraticSymbol D δ qq (-((u ∘ σ) 1 / (u ∘ σ) 3)) (-((u ∘ σ) 0 / (u ∘ σ) 3)) := by
    intro δ qq
    simp only [auxiliaryExpression]
    rw [c1, c2, hFineThree, neg_div, neg_div]
  have hU := hA.2.2.2 K F D u hu S q0 q hB hQuadBounds2 hq d (-((u ∘ σ) 1 / (u ∘ σ) 3))
    (-((u ∘ σ) 0 / (u ∘ σ) 3)) (neg_ne_zero.2 hx1) (neg_ne_zero.2 hx0)
  have hSizeLe35 := path_bound_of_nonzero_triple D S.projectedUnitValuation S.δ0 S.generatorPencil2 _ _ hx1 hx0
  rw [hLogHeightSwap, hLogHeightSwap]
  have e : ∀ X Y C : F,
      ((u ∘ σ) 0 * X / (u ∘ σ) 2 ^ 2 + C) - ((u ∘ σ) 0 * Y / (u ∘ σ) 2 ^ 2 + C)
      = (u ∘ σ) 0 * (-(Y - X)) / (u ∘ σ) 2 ^ 2 := by intros; ring
  rw [e]
  have hBudgetPerm : pairingGrowth D S.projectedUnitValuation S.δ0 u = pairingGrowth D S.projectedUnitValuation S.δ0 (u ∘ σ) :=
    ((hS K F D u hu S.projectedUnitValuation S.δ0 q0 h2 S.generatorPencil2 hQuadBounds2).2.1 σ).symm
  have hNotSubmax := block_bound_of_nonzero_triple D S.projectedUnitValuation u hNonzero σ hσ hz
  rw [hBudgetPerm]
  unfold ArithmeticCore.DiophantineExamples.pairingGrowth
  simp only [hNotSubmax, ↓reduceDIte]
  have hProdPerm2 : ∏ i, u i = ∏ i, (u ∘ σ) i := (Equiv.prod_comp σ u).symm
  have hP : S.projectedUnitValuation (∏ i, u i) = S.projectedUnitValuation (u 0) * S.projectedUnitValuation ((u ∘ σ) 1) * maxCoordValuation S.projectedUnitValuation u * maxCoordValuation S.projectedUnitValuation u := by
    rw [hProdPerm2, map_prod]
    simp only [Fin.prod_univ_four]
    rw [hBaseSigmaZero, h2', hValThreeEqNorm]
  have hjk : normalizedRankWeight D S.projectedUnitValuation S.δ0 ((u ∘ σ) ∘ Equiv.swap 0 2) = S.projectedUnitValuation (∏ i, u i) *
      S.projectedUnitValuation (halfSymbol D S.δ0 ((u ∘ σ) 1 / (u ∘ σ) 3) ((u ∘ σ) 0 / (u ∘ σ) 3)) ^ 7 /
      maxCoordValuation S.projectedUnitValuation u ^ 4 := by
    unfold normalizedRankWeight
    have hp2 : ∏ i, ((u ∘ σ) ∘ Equiv.swap 0 2) i = ∏ i, u i :=
      (Equiv.prod_comp _ _).trans (Equiv.prod_comp _ _)
    rw [hp2, tuple_size_reindex, hN, map_mul, map_pow, c1, c2, hFineThree]
  have hPpPerm13 : pp D S.projectedUnitValuation (u ∘ σ) 1 3 = S.projectedUnitValuation ((u ∘ σ) 1) * maxCoordValuation S.projectedUnitValuation u *
      S.projectedUnitValuation (logDeriv2 D ((u ∘ σ) 1 / (u ∘ σ) 3)) ^ 7 / maxCoordValuation S.projectedUnitValuation u ^ 2 := by
    unfold pp
    rw [map_mul, map_mul, map_pow, hValThreeEqNorm, hN]
  have hPairZeroThreeEq : pp D S.projectedUnitValuation (u ∘ σ) 0 3 = S.projectedUnitValuation (u 0) * maxCoordValuation S.projectedUnitValuation u *
      S.projectedUnitValuation (logDeriv2 D ((u ∘ σ) 0 / (u ∘ σ) 3)) ^ 7 / maxCoordValuation S.projectedUnitValuation u ^ 2 := by
    unfold pp
    rw [map_mul, map_mul, map_pow, hValThreeEqNorm, hN, hBaseSigmaZero]
  unfold nu2
  simp only [map_pow, map_mul, map_div₀, Valuation.map_neg]
  rw [hBaseSigmaZero, h2']
  set M := max (ArithmeticCore.DiophantineExamples.pairValuationSup D S.projectedUnitValuation (u ∘ σ))
    (Finset.univ.sup fun k => normalizedRankWeight D S.projectedUnitValuation S.δ0 ((u ∘ σ) ∘ Equiv.swap 0 k)) with hM
  set A := S.projectedUnitValuation (u 0) with hA'
  set N := maxCoordValuation S.projectedUnitValuation u with hN'
  set P := S.projectedUnitValuation (∏ i, u i) with hP'
  set s := size D S.projectedUnitValuation S.δ0 (-((u ∘ σ) 1 / (u ∘ σ) 3)) (-((u ∘ σ) 0 / (u ∘ σ) 3))
    with hs'
  set valSigmaOne := S.projectedUnitValuation ((u ∘ σ) 1) with hV1'
  have hNormPos24 : (0 : Γ) < N := zero_lt_iff.2 hNormNeZero7
  have hADivLe : A / N ≤ 1 := (div_le_one₀ hNormPos24).2 hAN
  have hVDivNLeOne : valSigmaOne / N ≤ 1 := (div_le_one₀ hNormPos24).2 hV1
  have hK : P * A ^ 3 * s ^ 7 / N ^ 7 ≤ M := by
    rcases le_max_iff.1 hSizeLe35 with hs | hs
    · calc P * A ^ 3 * s ^ 7 / N ^ 7
          ≤ P * A ^ 3 * S.projectedUnitValuation (halfSymbol D S.δ0 ((u ∘ σ) 1 / (u ∘ σ) 3) ((u ∘ σ) 0 / (u ∘ σ) 3)) ^ 7
            / N ^ 7 := by
            gcongr; all_goals exact zero_le
        _ = (P * S.projectedUnitValuation (halfSymbol D S.δ0 ((u ∘ σ) 1 / (u ∘ σ) 3) ((u ∘ σ) 0 / (u ∘ σ) 3)) ^ 7 / N ^ 4)
            * (A / N) ^ 3 := by field_simp
        _ ≤ P * S.projectedUnitValuation (halfSymbol D S.δ0 ((u ∘ σ) 1 / (u ∘ σ) 3) ((u ∘ σ) 0 / (u ∘ σ) 3)) ^ 7 / N ^ 4 :=
            mul_le_of_le_one_right' (pow_le_one₀ zero_le hADivLe)
        _ = normalizedRankWeight D S.projectedUnitValuation S.δ0 ((u ∘ σ) ∘ Equiv.swap 0 2) := hjk.symm
        _ ≤ M := le_max_of_le_right (Finset.le_sup
            (f := fun k => normalizedRankWeight D S.projectedUnitValuation S.δ0 ((u ∘ σ) ∘ Equiv.swap 0 k)) (Finset.mem_univ 2))
    rcases le_max_iff.1 hs with hs | hs
    · calc P * A ^ 3 * s ^ 7 / N ^ 7
          ≤ P * A ^ 3 * S.projectedUnitValuation (logDeriv2 D ((u ∘ σ) 1 / (u ∘ σ) 3)) ^ 7 / N ^ 7 := by
            gcongr; all_goals exact zero_le
        _ = (valSigmaOne * N * S.projectedUnitValuation (logDeriv2 D ((u ∘ σ) 1 / (u ∘ σ) 3)) ^ 7 / N ^ 2) * (A / N) ^ 4 := by
            rw [hP]; field_simp
        _ ≤ valSigmaOne * N * S.projectedUnitValuation (logDeriv2 D ((u ∘ σ) 1 / (u ∘ σ) 3)) ^ 7 / N ^ 2 :=
            mul_le_of_le_one_right' (pow_le_one₀ zero_le hADivLe)
        _ = pp D S.projectedUnitValuation (u ∘ σ) 1 3 := hPpPerm13.symm
        _ ≤ M := le_max_of_le_left (Finset.le_sup
            (f := fun c : Fin 4 × Fin 4 => pp D S.projectedUnitValuation (u ∘ σ) c.1 c.2) (Finset.mem_univ (1, 3)))
    · calc P * A ^ 3 * s ^ 7 / N ^ 7
          ≤ P * A ^ 3 * S.projectedUnitValuation (logDeriv2 D ((u ∘ σ) 0 / (u ∘ σ) 3)) ^ 7 / N ^ 7 := by
            gcongr; all_goals exact zero_le
        _ = (A * N * S.projectedUnitValuation (logDeriv2 D ((u ∘ σ) 0 / (u ∘ σ) 3)) ^ 7 / N ^ 2) *
            ((A / N) ^ 3 * (valSigmaOne / N)) := by
            rw [hP]; field_simp
        _ ≤ A * N * S.projectedUnitValuation (logDeriv2 D ((u ∘ σ) 0 / (u ∘ σ) 3)) ^ 7 / N ^ 2 :=
            mul_le_of_le_one_right' (mul_le_one' (pow_le_one₀ zero_le hADivLe) hVDivNLeOne)
        _ = pp D S.projectedUnitValuation (u ∘ σ) 0 3 := hPairZeroThreeEq.symm
        _ ≤ M := le_max_of_le_left (Finset.le_sup
            (f := fun c : Fin 4 × Fin 4 => pp D S.projectedUnitValuation (u ∘ σ) c.1 c.2) (Finset.mem_univ (0, 3)))
  calc (P ^ 2 * (A * S.projectedUnitValuation (quadraticSymbol D (S.δ d) (q d) (-((u ∘ σ) 1 / (u ∘ σ) 3))
          (-((u ∘ σ) 0 / (u ∘ σ) 3)) - quadraticSymbol D S.δ0 q0 (-((u ∘ σ) 1 / (u ∘ σ) 3))
          (-((u ∘ σ) 0 / (u ∘ σ) 3))) / N ^ 2) ^ 7 / A) ^ 7
      ≤ (P ^ 2 * (A * (S.projectedUnitValuation 2 * s ^ 2) / N ^ 2) ^ 7 / A) ^ 7 := by
            gcongr; all_goals exact zero_le
    _ = (S.projectedUnitValuation 2 ^ 7 * (P * A ^ 3 * s ^ 7 / N ^ 7) ^ 2) ^ 7 := by
        congr 1; field_simp
    _ ≤ (S.projectedUnitValuation 2 ^ 7 * M ^ 2) ^ 7 := by gcongr
    _ = S.projectedUnitValuation 2 ^ 49 * M ^ 14 := by rw [mul_pow, ← pow_mul, ← pow_mul]

theorem tuple_size_perm_eq {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (π : Perm (Fin 4)) : maxCoordValuation w (a ∘ π) = maxCoordValuation w a := by
  unfold maxCoordValuation
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ (π i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun i => w ((a ∘ π) i)) (Finset.mem_univ (π.symm i))
    simpa using h

theorem pair_block_valuation_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (π : Perm (Fin 4)) (i j : Fin 4) :
    ArithmeticCore.DiophantineExamples.pp D w (a ∘ π) i j = ArithmeticCore.DiophantineExamples.pp D w a (π i) (π j) := by
  unfold ArithmeticCore.DiophantineExamples.pp
  rw [tuple_size_perm_eq]
  rfl

theorem pair_block_perm_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (π : Perm (Fin 4)) :
    ArithmeticCore.DiophantineExamples.pairValuationSup D w (a ∘ π) = ArithmeticCore.DiophantineExamples.pairValuationSup D w a := by
  unfold ArithmeticCore.DiophantineExamples.pairValuationSup
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [pair_block_valuation_bound]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => ArithmeticCore.DiophantineExamples.pp D w a c.1 c.2)
      (Finset.mem_univ (π c.1, π c.2))
  · refine Finset.sup_le fun c _ => ?_
    have e : ArithmeticCore.DiophantineExamples.pp D w a c.1 c.2 =
        ArithmeticCore.DiophantineExamples.pp D w (a ∘ π) (π.symm c.1) (π.symm c.2) := by
      rw [pair_block_valuation_bound, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rw [e]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => ArithmeticCore.DiophantineExamples.pp D w (a ∘ π) c.1 c.2)
      (Finset.mem_univ (π.symm c.1, π.symm c.2))

theorem block_vector_inv_of_ne_zero {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) (hg : g ≠ 0) : logDeriv2 D g⁻¹ = -logDeriv2 D g := by
  unfold logDeriv2
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp

theorem block_vector_neg_eq2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) : logDeriv2 D (-g) = logDeriv2 D g := by
  unfold logDeriv2
  rw [map_neg, neg_div_neg_eq]

theorem pair_block_inv_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) (i j : Fin 4) :
    ArithmeticCore.DiophantineExamples.pp D w a i j = ArithmeticCore.DiophantineExamples.pp D w a j i := by
  unfold ArithmeticCore.DiophantineExamples.pp
  have e : a j / a i = (a i / a j)⁻¹ := (inv_div _ _).symm
  rw [e, block_vector_inv_of_ne_zero D _ (div_ne_zero (ha i) (ha j)), Odd.neg_pow (by decide), mul_neg,
    Valuation.map_neg, mul_comm (a j) (a i)]

theorem matched_basic_perm {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {a : Fin 4 → F} (h : ArithmeticCore.DiophantineExamples.NondegenerateSolution D a) (π : Perm (Fin 4)) : ArithmeticCore.DiophantineExamples.NondegenerateSolution D (a ∘ π) :=
  ⟨by rw [← h.eq]; exact Equiv.sum_comp π a, fun i => h.ne _,
    fun i j hij => h.off _ _ (π.injective.ne hij),
    by obtain ⟨i, j, hij⟩ := h.exists_nondegenerate_index; exact ⟨π.symm i, π.symm j, by simpa using hij⟩⟩

theorem symmetric_pair_max_perm_le (P : Fin 4 → Fin 4 → Γ) (hP : ∀ i j, P i j = P j i)
    (ρ : Perm (Fin 4)) (h0 : ρ 0 = 0) (E : Γ) (h : max (P (ρ 0) (ρ 1)) (P (ρ 2) (ρ 3)) < E) :
    max (P 0 1) (P 2 3) < E ∨ max (P 2 0) (P 1 3) < E ∨ max (P 0 3) (P 2 1) < E := by
  have d1 : ρ 1 ≠ 0 := by rw [← h0]; exact ρ.injective.ne (by decide)
  have d2 : ρ 2 ≠ 0 := by rw [← h0]; exact ρ.injective.ne (by decide)
  have d3 : ρ 3 ≠ 0 := by rw [← h0]; exact ρ.injective.ne (by decide)
  have hRhoOneTwoNe : ρ 1 ≠ ρ 2 := ρ.injective.ne (by decide)
  have hRhoOneThreeNe : ρ 1 ≠ ρ 3 := ρ.injective.ne (by decide)
  have hRhoTwoThreeNe : ρ 2 ≠ ρ 3 := ρ.injective.ne (by decide)
  rw [h0, max_lt_iff] at h
  obtain ⟨ha, hb⟩ := h
  simp only [max_lt_iff]
  generalize ρ 1 = x at *
  generalize ρ 2 = y at *
  generalize ρ 3 = z at *
  fin_cases x <;> fin_cases y <;> fin_cases z <;>
    simp_all [hP 1 0, hP 2 0, hP 3 2, hP 3 1, hP 2 1]

theorem path_zero_and_unit_bounds {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hδ : IsApproximateDerivation2 2 w δ) : δ 0 = 0 ∧ w (δ 1) ≤ w 2 ∧ w (δ (-1)) ≤ w 2 := by
  have h0 : δ 0 = 0 := by
    have h := hδ.add 0 0
    simp only [add_zero, map_zero, max_self, mul_zero, sub_self, zero_sub,
      Valuation.map_neg] at h
    exact (Valuation.zero_iff w).1 (le_antisymm h zero_le)
  have h1 : w (δ 1) ≤ w 2 := by
    have h := hδ.mul 1 1
    simp only [mul_one, one_mul, map_one, sub_self, zero_sub, Valuation.map_neg,
      Nat.cast_ofNat] at h
    exact h
  refine ⟨h0, h1, ?_⟩
  have h := hδ.add 1 (-1)
  simp only [add_neg_cancel, h0, map_one, Valuation.map_neg, max_self, mul_one, zero_sub,
    Nat.cast_ofNat] at h
  have e : δ (-1) = -(-δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ h1)
  rw [Valuation.map_neg]
  exact h

theorem path_neg_error_le2 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hδ : IsApproximateDerivation2 2 w δ) (a : F) : w (δ (-a) + δ a) ≤ w 2 * w a := by
  have hm := (path_zero_and_unit_bounds hδ).2.2
  have h : w (δ (-a) + δ a - a * δ (-1)) ≤ w 2 * w a := by
    have h' := hδ.mul (-1) a
    simp only [neg_one_mul, Valuation.map_neg, map_one, one_mul, sub_neg_eq_add,
      Nat.cast_ofNat] at h'
    exact h'
  have e : δ (-a) + δ a = (δ (-a) + δ a - a * δ (-1)) + a * δ (-1) := by ring
  rw [e]
  refine (Valuation.map_add _ _ _).trans (max_le h ?_)
  rw [Valuation.map_mul, mul_comm]
  exact mul_le_mul_left hm _

theorem path_inv_error_le {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hδ : IsApproximateDerivation2 2 w δ) (a : F) (ha : a ≠ 0) : w (a⁻¹ * δ a + a * δ a⁻¹) ≤ w 2 := by
  have h1 := (path_zero_and_unit_bounds hδ).2.1
  have hw : w a ≠ 0 := (Valuation.ne_zero_iff w).2 ha
  have h : w (δ 1 - a⁻¹ * δ a - a * δ a⁻¹) ≤ w 2 := by
    have h' := hδ.mul a⁻¹ a
    simp only [inv_mul_cancel₀ ha, map_inv₀, inv_mul_cancel₀ hw, mul_one, Nat.cast_ofNat] at h'
    exact h'
  have e : a⁻¹ * δ a + a * δ a⁻¹ = δ 1 - (δ 1 - a⁻¹ * δ a - a * δ a⁻¹) := by ring
  rw [e]
  exact (Valuation.map_sub _ _ _).trans (max_le h1 h)

theorem path_div_error_le {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hδ : IsApproximateDerivation2 2 w δ) (a b : F) (ha : a ≠ 0) :
    w (δ b - b / a * δ a - a * δ (b / a)) ≤ w 2 * w b := by
  have h' := hδ.mul (b / a) a
  rw [← Valuation.map_mul, div_mul_cancel₀ b ha] at h'
  simp only [Nat.cast_ofNat] at h'
  exact h'

theorem rank_index_eq_half_symbol {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g h : F) : halfSymbol D δ g h = -halfSymbol D δ h g := by
  unfold halfSymbol symbol
  ring

theorem rank_index_inv_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : IsApproximateDerivation2 2 w δ) (a b : F) (ha : a ≠ 0) (hb : b ≠ 0)
    (h2 : (2 : F) ≠ 0) :
    w (halfSymbol D δ (-a) (-b) - halfSymbol D δ a b) ≤ max (w (logDeriv2 D a)) (w (logDeriv2 D b)) := by
  have hwa : w a ≠ 0 := (Valuation.ne_zero_iff w).2 ha
  have hwb : w b ≠ 0 := (Valuation.ne_zero_iff w).2 hb
  have hTwoPos5 : w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 h2
  have e1 : w ((δ (-a) + δ a) / a) ≤ w 2 := by
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 hwa)]; exact path_neg_error_le2 hδ a
  have e2 : w ((δ (-b) + δ b) / b) ≤ w 2 := by
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 hwb)]; exact path_neg_error_le2 hδ b
  have key : halfSymbol D δ (-a) (-b) - halfSymbol D δ a b =
      ((δ (-b) + δ b) / b * logDeriv2 D a - (δ (-a) + δ a) / a * logDeriv2 D b) / 2 := by
    unfold halfSymbol symbol logDeriv2
    simp only [map_neg]
    field_simp
    ring
  rw [key, map_div₀, div_le_iff₀ (zero_lt_iff.2 hTwoPos5)]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · rw [map_mul, mul_comm (max _ _)]; exact mul_le_mul' e2 (le_max_left _ _)
  · rw [map_mul, mul_comm (max _ _)]; exact mul_le_mul' e1 (le_max_right _ _)

theorem rank_index_div_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : IsApproximateDerivation2 2 w δ) (a b : F) (ha : a ≠ 0) (hb : b ≠ 0)
    (h2 : (2 : F) ≠ 0) :
    w (halfSymbol D δ a⁻¹ (b / a) + halfSymbol D δ a b) ≤ max (w (logDeriv2 D a)) (w (logDeriv2 D b)) := by
  have hwb : w b ≠ 0 := (Valuation.ne_zero_iff w).2 hb
  have hTwoPos5 : w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 h2
  have e1 := path_inv_error_le hδ a ha
  have e2 : w ((δ b - b / a * δ a - a * δ (b / a)) / b) ≤ w 2 := by
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 hwb)]; exact path_div_error_le hδ a b ha
  have key : halfSymbol D δ a⁻¹ (b / a) + halfSymbol D δ a b =
      ((a⁻¹ * δ a + a * δ a⁻¹) * (logDeriv2 D b - logDeriv2 D a) -
        (δ b - b / a * δ a - a * δ (b / a)) / b * logDeriv2 D a) / 2 := by
    unfold halfSymbol symbol logDeriv2
    rw [Derivation.leibniz_inv, Derivation.leibniz_div]
    simp only [smul_eq_mul]
    generalize δ (b / a) = t1
    generalize δ a⁻¹ = t2
    field_simp
    ring
  rw [key, map_div₀, div_le_iff₀ (zero_lt_iff.2 hTwoPos5)]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · rw [map_mul, mul_comm (max _ _)]
    exact mul_le_mul' e1 ((Valuation.map_sub _ _ _).trans (max_comm _ _).le)
  · rw [map_mul, mul_comm (max _ _)]; exact mul_le_mul' e2 (le_max_left _ _)

theorem div_mono_numerator {x y n : Γ} (h : x ≤ y) : x / n ≤ y / n := by
  rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_left h _

theorem valuation_mul_ratio_of_eq {F : Type} [Field F] (w : Valuation F Γ) (a1 a2 a3 Z : F)
    (h2 : a2 ≠ 0) (h32 : w a3 = w a2) : w (a1 * a3 * Z) / w a2 ^ 2 = w (a1 / a2) * w Z := by
  have hw : w a2 ≠ 0 := (Valuation.ne_zero_iff w).2 h2
  rw [← map_pow, ← map_div₀, show a1 * a3 * Z / a2 ^ 2 = a1 / a2 * (a3 / a2) * Z by
    ring, map_mul, map_mul, map_div₀ w a3 a2, h32, div_self hw, mul_one]

theorem valuation_product_ratio_of_eq {F : Type} [Field F] (w : Valuation F Γ) (a0 a1 a2 a3 Z : F)
    (h2 : a2 ≠ 0) (h32 : w a3 = w a2) :
    w (a0 * a1 * a2 * a3 * Z) / w a2 ^ 4 = w (a0 / a2) * w (a1 / a2) * w Z := by
  have hw : w a2 ≠ 0 := (Valuation.ne_zero_iff w).2 h2
  rw [← map_pow, ← map_div₀, show a0 * a1 * a2 * a3 * Z / a2 ^ 4 =
    a0 / a2 * (a1 / a2) * (a3 / a2) * Z by field_simp, map_mul, map_mul, map_mul,
    map_div₀ w a3 a2, h32, div_self hw, mul_one]

theorem path_bound_for_swapped_pairs {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (a0 a1 a2 a3 : F)
    (hb : ∏ i, b i = a0 * a1 * a2 * a3) (hn : maxCoordValuation w b = w a2) (h2 : a2 ≠ 0) (h32 : w a3 = w a2) :
    normalizedRankWeight D w δ b = w (a0 / a2) * w (a1 / a2) * w (halfSymbol D δ (b 1 / b 3) (b 2 / b 3)) ^ 7 := by
  unfold normalizedRankWeight
  rw [hb, hn, valuation_product_ratio_of_eq w _ _ _ _ _ h2 h32, map_pow]

theorem exchange_pairs_eq_comp_swaps {F : Type} (b : Fin 4 → F) :
    swapPairs3 b = b ∘ ⇑((Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4))) := by
  funext k
  fin_cases k <;> rfl

theorem path_bound_of_pair_exchange {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) :
    ((w (a 0 + a 1) / maxCoordValuation w a) ^ 7 * ArithmeticCore.DiophantineExamples.pairValuationSup D w a ^ 2 / pairMaxRatio w a ^ 5) ^ 7 ≤
      ArithmeticCore.DiophantineExamples.localValuationBound D w δ a ∧ ArithmeticCore.DiophantineExamples.symbolOrMinorSize D w δ a ^ 14 ≤ ArithmeticCore.DiophantineExamples.localValuationBound D w δ a := by
  unfold ArithmeticCore.DiophantineExamples.localValuationBound
  exact ⟨le_max_of_le_left (le_max_right _ _), le_max_of_le_right (le_max_right _ _)⟩

theorem two_ratio_max_bound (radiusZero r1 μ β E A B jBound J R : Γ) (hμ : μ ≠ 0)
    (h0 : radiusZero ≤ 1) (h1 : r1 ≤ 1) (hZeroNeMu : radiusZero ≤ μ) (hROneLeMu : r1 ≤ μ) (hβ : μ ≤ β)
    (hA : r1 * A ^ 7 ≤ E) (hB : radiusZero * B ^ 7 ≤ E) (hIndexJ : J ≤ max jBound (max A B))
    (hR1 : (β ^ 7 * E ^ 2 / μ ^ 5) ^ 7 ≤ R) (hFourteenthBound : (radiusZero * r1 * jBound ^ 7) ^ 14 ≤ R) :
    (radiusZero ^ 8 * r1 ^ 2 * max J (max A B) ^ 14) ^ 7 ≤ R := by
  have hp : ∀ x : Γ, (x ^ 7) ^ 2 = x ^ 14 := fun x => by rw [← pow_mul]
  have hPowLe : radiusZero ^ 8 ≤ radiusZero ^ 2 := by
    rw [show radiusZero ^ 8 = radiusZero ^ 2 * radiusZero ^ 6 by rw [← pow_add]]
    exact mul_le_of_le_one_right' (pow_le_one' h0 6)
  have hDataZ : max J (max A B) ≤ max jBound (max A B) := max_le hIndexJ (le_max_right _ _)
  have hMuSqLe : μ ^ 2 * E ^ 2 ≤ β ^ 7 * E ^ 2 / μ ^ 5 := by
    rw [le_div_iff₀ (zero_lt_iff.2 (pow_ne_zero 5 hμ)), mul_right_comm, ← pow_add]
    exact mul_le_mul_left (pow_le_pow_left' hβ 7) _
  have key : radiusZero ^ 8 * r1 ^ 2 * max J (max A B) ^ 14 ≤
      max (β ^ 7 * E ^ 2 / μ ^ 5) ((radiusZero * r1 * jBound ^ 7) ^ 2) := by
    refine (mul_le_mul_right (pow_le_pow_left' hDataZ 14) _).trans ?_
    rcases max_choice jBound (max A B) with h | h <;> rw [h]
    · refine le_max_of_le_right ?_
      rw [mul_pow, mul_pow, hp]
      exact mul_le_mul_left (mul_le_mul_left hPowLe _) _
    · refine le_max_of_le_left (le_trans ?_ hMuSqLe)
      rcases max_choice A B with h' | h' <;> rw [h']
      · calc radiusZero ^ 8 * r1 ^ 2 * A ^ 14 = radiusZero ^ 8 * (r1 * A ^ 7) ^ 2 := by
              rw [mul_assoc, mul_pow, hp]
          _ ≤ μ ^ 2 * E ^ 2 :=
              mul_le_mul' (hPowLe.trans (pow_le_pow_left' hZeroNeMu 2)) (pow_le_pow_left' hA 2)
      · calc radiusZero ^ 8 * r1 ^ 2 * B ^ 14 = (radiusZero ^ 6 * r1 ^ 2) * (radiusZero * B ^ 7) ^ 2 := by
              rw [mul_pow, hp, show radiusZero ^ 8 = radiusZero ^ 6 * radiusZero ^ 2 by rw [← pow_add]]; ac_rfl
          _ ≤ μ ^ 2 * E ^ 2 := by
              refine mul_le_mul' ?_ (pow_le_pow_left' hB 2)
              exact (mul_le_of_le_one_left' (pow_le_one' h0 6)).trans (pow_le_pow_left' hROneLeMu 2)
  rcases max_choice (β ^ 7 * E ^ 2 / μ ^ 5) ((radiusZero * r1 * jBound ^ 7) ^ 2) with h | h <;> rw [h] at key
  · exact (pow_le_pow_left' key 7).trans hR1
  · calc _ ≤ ((radiusZero * r1 * jBound ^ 7) ^ 2) ^ 7 := pow_le_pow_left' key 7
      _ = (radiusZero * r1 * jBound ^ 7) ^ 14 := by rw [← pow_mul]
      _ ≤ R := hFourteenthBound

theorem path_bound_of_two_ratios {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (v a : Fin 4 → F) (R jBound J : Γ)
    (hWitness : ∀ i, v i ≠ 0) (hValZeroLeTwo : w (v 0) ≤ w (v 2)) (hValOneLeTwo : w (v 1) ≤ w (v 2))
    (hValThreeEqTwo : w (v 3) = w (v 2)) (hna : maxCoordValuation w a = w (v 2))
    (hep : ArithmeticCore.DiophantineExamples.pairValuationSup D w a = ArithmeticCore.DiophantineExamples.pairValuationSup D w v) (hNormEqTwo : maxCoordValuation w v = w (v 2))
    (hm0 : w (v 0) ≤ min (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))))
    (hm1 : w (v 1) ≤ min (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))))
    (hbe : min (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) ≤ w (a 0 + a 1))
    (hjs : ArithmeticCore.DiophantineExamples.symbolOrMinorSize D w δ a = w (v 0 / v 2) * w (v 1 / v 2) * jBound ^ 7)
    (hIndexJ : J ≤ max jBound (max (w (logDeriv2 D (v 1 / v 3))) (w (logDeriv2 D (v 0 / v 3)))))
    (hR : R = ArithmeticCore.DiophantineExamples.localValuationBound D w δ a) :
    (w (v 0 / v 2) ^ 8 * w (v 1 / v 2) ^ 2 *
      max J (max (w (logDeriv2 D (v 1 / v 3))) (w (logDeriv2 D (v 0 / v 3)))) ^ 14) ^ 7 ≤ R := by
  have hnz : w (v 2) ≠ 0 := (Valuation.ne_zero_iff w).2 (hWitness 2)
  have hMinNeZero : min (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) ≠ 0 := by
    intro h; rw [h] at hm0
    exact (Valuation.ne_zero_iff w).2 (hWitness 0) (le_antisymm hm0 zero_le)
  have hDegreeEq24 : pairMaxRatio w a = min (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) / w (v 2) := by
    rw [pairMaxRatio, hna]
  have hr0 : w (v 0 / v 2) = w (v 0) / w (v 2) := map_div₀ _ _ _
  have hr1 : w (v 1 / v 2) = w (v 1) / w (v 2) := map_div₀ _ _ _
  have hPairOneThreeEq : ArithmeticCore.DiophantineExamples.pp D w v 1 3 = w (v 1 / v 2) * w (logDeriv2 D (v 1 / v 3)) ^ 7 := by
    unfold ArithmeticCore.DiophantineExamples.pp; rw [hNormEqTwo, valuation_mul_ratio_of_eq w _ _ _ _ (hWitness 2) hValThreeEqTwo, map_pow]
  have hPairZeroThreeEq2 : ArithmeticCore.DiophantineExamples.pp D w v 0 3 = w (v 0 / v 2) * w (logDeriv2 D (v 0 / v 3)) ^ 7 := by
    unfold ArithmeticCore.DiophantineExamples.pp; rw [hNormEqTwo, valuation_mul_ratio_of_eq w _ _ _ _ (hWitness 2) hValThreeEqTwo, map_pow]
  have hE : ∀ i j, ArithmeticCore.DiophantineExamples.pp D w v i j ≤ ArithmeticCore.DiophantineExamples.pairValuationSup D w a := fun i j => by
    rw [hep]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => ArithmeticCore.DiophantineExamples.pp D w v c.1 c.2)
      (Finset.mem_univ (i, j))
  have hz := path_bound_of_pair_exchange D w δ a
  refine two_ratio_max_bound _ _ (pairMaxRatio w a) (w (a 0 + a 1) / maxCoordValuation w a) (ArithmeticCore.DiophantineExamples.pairValuationSup D w a) _ _ jBound J R
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hIndexJ ?_ ?_
  · rw [hDegreeEq24]; exact div_ne_zero hMinNeZero hnz
  · rw [hr0, div_le_iff₀ (zero_lt_iff.2 hnz), one_mul]; exact hValZeroLeTwo
  · rw [hr1, div_le_iff₀ (zero_lt_iff.2 hnz), one_mul]; exact hValOneLeTwo
  · rw [hr0, hDegreeEq24]; exact div_mono_numerator hm0
  · rw [hr1, hDegreeEq24]; exact div_mono_numerator hm1
  · rw [hDegreeEq24, hna]; exact div_mono_numerator hbe
  · rw [← hPairOneThreeEq]; exact hE 1 3
  · rw [← hPairZeroThreeEq2]; exact hE 0 3
  · rw [hR]; exact hz.1
  · rw [hR, ← hjs]; exact hz.2

theorem matched_pair_exchange_bound (hA : LocalSymbolBounds) (hS : RadiusProperties) (hN : AdmissibleValueEstimates) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : NondegenerateSolution D u) (S : DirectionalValuationSystem 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, IsDerivativeControlParameter2 S t) (hQuadBounds2 : QuadraticCorrectionBounds S.projectedUnitValuation S.δ0 q0) (hq : ∀ d, QuadraticCorrectionBounds (S.w d) (S.δ d) (q d))
    (d : S.Dir) (σ : Perm (Fin 4)) (hσ : σ 0 = 0)
    (h1 : (∀ i, ¬ LocalConfiguration D (S.w d) (permutePairing i (u ∘ σ)))) (h0 : (S.w d) ((u ∘ σ) 0) < maxCoordValuation (S.w d) (u ∘ σ)) (h2 : (S.w d) ((u ∘ σ) 2) = maxCoordValuation (S.w d) (u ∘ σ)) (h3 : (S.w d) ((u ∘ σ) 3) = maxCoordValuation (S.w d) (u ∘ σ))
    (hControlled11 : (∀ i, ¬ LocalConfiguration D S.projectedUnitValuation (permutePairing i (u ∘ σ)))) (hRatioNeZero7 : S.projectedUnitValuation ((u ∘ σ) 0) < maxCoordValuation S.projectedUnitValuation (u ∘ σ)) (h2' : S.projectedUnitValuation ((u ∘ σ) 2) = maxCoordValuation S.projectedUnitValuation (u ∘ σ)) (hValThreeEqNorm : S.projectedUnitValuation ((u ∘ σ) 3) = maxCoordValuation S.projectedUnitValuation (u ∘ σ))
    (hz : HasSubmaximalPairing D S.projectedUnitValuation u) :
    nu2 S.projectedUnitValuation u (((u ∘ σ) 0 * auxiliaryExpression D S.δ0 q0 ((u ∘ σ) ∘ Equiv.swap 0 2) / (u ∘ σ) 2 ^ 2 +
      logDeriv2 D ((u ∘ σ) 1 / (u ∘ σ) 3) * sumLogDerivRatios D (u ∘ σ) / (u ∘ σ) 2) -
      ((u ∘ σ) 0 * auxiliaryExpression D (S.δ d) (q d) ((u ∘ σ) ∘ Equiv.swap 0 2) / (u ∘ σ) 2 ^ 2 +
      logDeriv2 D ((u ∘ σ) 1 / (u ∘ σ) 3) * sumLogDerivRatios D (u ∘ σ) / (u ∘ σ) 2)) ≤ S.projectedUnitValuation 2 ^ 49 * pairingGrowth D S.projectedUnitValuation S.δ0 u := by
  have hBaseTwoLt : S.projectedUnitValuation 2 < 1 := by simpa using S.small
  have hWitness : ArithmeticCore.DiophantineExamples.NondegenerateSolution D (u ∘ σ) := matched_basic_perm hu σ
  have hSpecializedBound := (hS K F D u hu S.projectedUnitValuation S.δ0 q0 hBaseTwoLt S.generatorPencil2 hQuadBounds2).2.1
  have hTotalRadiusEq3 : pairingGrowth D S.projectedUnitValuation S.δ0 (u ∘ σ) = pairingGrowth D S.projectedUnitValuation S.δ0 u := hSpecializedBound σ
  have hBudgetPerm : ∀ τ : Perm (Fin 4), pairingGrowth D S.projectedUnitValuation S.δ0 ((u ∘ σ) ∘ τ) = pairingGrowth D S.projectedUnitValuation S.δ0 u :=
    fun τ => hSpecializedBound (τ.trans σ)
  have hPairMaxPerm : ArithmeticCore.DiophantineExamples.pairValuationSup D S.projectedUnitValuation u = ArithmeticCore.DiophantineExamples.pairValuationSup D S.projectedUnitValuation (u ∘ σ) :=
    (pair_block_perm_bound D S.projectedUnitValuation u σ).symm
  have hProdPerm2 : ∏ i, u i = (u ∘ σ) 0 * (u ∘ σ) 1 * (u ∘ σ) 2 * (u ∘ σ) 3 := by
    rw [← Equiv.prod_comp σ u]; exact Fin.prod_univ_four _
  have hu0 : u 0 = (u ∘ σ) 0 := by simp [hσ]
  obtain ⟨i, hi⟩ := hz
  have hFineEq2 : permutePairing i u = (u ∘ σ) ∘ ⇑((Equiv.swap 1 i.succ).trans σ.symm) := by
    funext x; simp [permutePairing]
  rw [hFineEq2, hPairMaxPerm] at hi
  unfold ArithmeticCore.DiophantineExamples.pairValuationMax at hi
  simp only [pair_block_valuation_bound D S.projectedUnitValuation (u ∘ σ) ((Equiv.swap 1 i.succ).trans σ.symm)] at hi
  have hRhoZero7 : ((Equiv.swap 1 i.succ).trans σ.symm) 0 = 0 := by
    rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero i).symm,
      Equiv.symm_apply_eq, hσ]
  have hcases := symmetric_pair_max_perm_le (ArithmeticCore.DiophantineExamples.pp D S.projectedUnitValuation (u ∘ σ))
    (pair_block_inv_bound D S.projectedUnitValuation (u ∘ σ) hWitness.ne) _ hRhoZero7 _ hi
  clear hi hFineEq2 hRhoZero7
  generalize u ∘ σ = v at *
  have hNonzero := hWitness.ne
  have hTwoNeZero9 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]; exact (_root_.map_ne_zero _).2 two_ne_zero
  have hNormEqTwo : maxCoordValuation S.projectedUnitValuation v = S.projectedUnitValuation (v 2) := h2'.symm
  have hValThreeEqTwo : S.projectedUnitValuation (v 3) = S.projectedUnitValuation (v 2) := hValThreeEqNorm.trans h2'.symm
  have hnz : S.projectedUnitValuation (v 2) ≠ 0 := (Valuation.ne_zero_iff _).2 (hNonzero 2)
  have hle : ∀ k, S.projectedUnitValuation (v k) ≤ S.projectedUnitValuation (v 2) := fun k => by
    rw [← hNormEqTwo]; exact Finset.le_sup (f := fun i => S.projectedUnitValuation (v i)) (Finset.mem_univ k)
  have hx0 : S.projectedUnitValuation (v 0) < S.projectedUnitValuation (v 2) := by rw [← hNormEqTwo]; exact hRatioNeZero7
  have s1 : (Equiv.swap (0 : Fin 4) 2) 1 = 1 := by decide
  have s2 : (Equiv.swap (0 : Fin 4) 2) 2 = 0 := by decide
  have hSwapThree5 : (Equiv.swap (0 : Fin 4) 2) 3 = 3 := by decide
  have hhf : ∀ δ qq, auxiliaryExpression D δ qq (v ∘ Equiv.swap 0 2) =
      quadraticSymbol D δ qq (-(v 1 / v 3)) (-(v 0 / v 3)) := by
    intro δ qq; simp only [auxiliaryExpression, Function.comp_apply, s1, s2, hSwapThree5, neg_div]
  have hVRatio13Ne : v 1 / v 3 ≠ 0 := div_ne_zero (hNonzero 1) (hNonzero 3)
  have hVRatio03Ne : v 0 / v 3 ≠ 0 := div_ne_zero (hNonzero 0) (hNonzero 3)
  have hDirSpec := hA.2.2.2 K F D u hu S q0 q hB hQuadBounds2 hq d (-(v 1 / v 3)) (-(v 0 / v 3))
    (neg_ne_zero.2 hVRatio13Ne) (neg_ne_zero.2 hVRatio03Ne)
  rw [hhf, hhf]
  generalize quadraticSymbol D S.δ0 q0 (-(v 1 / v 3)) (-(v 0 / v 3)) = H0 at hDirSpec ⊢
  generalize quadraticSymbol D (S.δ d) (q d) (-(v 1 / v 3)) (-(v 0 / v 3)) = auxValue4 at hDirSpec ⊢
  generalize logDeriv2 D (v 1 / v 3) * sumLogDerivRatios D v / v 2 = c
  have hSizeLe35 : size D S.projectedUnitValuation S.δ0 (-(v 1 / v 3)) (-(v 0 / v 3)) =
      max (S.projectedUnitValuation (halfSymbol D S.δ0 (-(v 1 / v 3)) (-(v 0 / v 3))))
        (max (S.projectedUnitValuation (logDeriv2 D (v 1 / v 3))) (S.projectedUnitValuation (logDeriv2 D (v 0 / v 3)))) := by
    simp only [size, block_vector_neg_eq2]
  have hY : S.projectedUnitValuation (H0 - auxValue4) ≤ S.projectedUnitValuation 2 * (max (S.projectedUnitValuation (halfSymbol D S.δ0 (-(v 1 / v 3)) (-(v 0 / v 3))))
      (max (S.projectedUnitValuation (logDeriv2 D (v 1 / v 3))) (S.projectedUnitValuation (logDeriv2 D (v 0 / v 3))))) ^ 2 := by
    rw [Valuation.map_sub_swap, ← hSizeLe35]; exact hDirSpec
  obtain ⟨Z, hDataZ⟩ : ∃ Z, Z = max (S.projectedUnitValuation (halfSymbol D S.δ0 (-(v 1 / v 3)) (-(v 0 / v 3))))
      (max (S.projectedUnitValuation (logDeriv2 D (v 1 / v 3))) (S.projectedUnitValuation (logDeriv2 D (v 0 / v 3)))) := ⟨_, rfl⟩
  rw [← hDataZ] at hY
  have hX : (∏ i, u i) ^ 2 * ((v 0 * H0 / v 2 ^ 2 + c) - (v 0 * auxValue4 / v 2 ^ 2 + c)) ^ 7 / u 0 =
      (v 0 / v 2) ^ 8 * (v 1 / v 2) ^ 2 * (v 3 / v 2) ^ 2 * (H0 - auxValue4) ^ 7 := by
    have := hNonzero 0; have := hNonzero 1; have := hNonzero 2; have := hNonzero 3
    rw [hProdPerm2, hu0, show (v 0 * H0 / v 2 ^ 2 + c) - (v 0 * auxValue4 / v 2 ^ 2 + c) =
      v 0 * (H0 - auxValue4) / v 2 ^ 2 by ring]
    field_simp
  have hRatioThreeTwoOne : S.projectedUnitValuation (v 3 / v 2) = 1 := by rw [map_div₀, hValThreeEqTwo, div_self hnz]
  have hNuEq11 : nu2 S.projectedUnitValuation u ((v 0 * H0 / v 2 ^ 2 + c) - (v 0 * auxValue4 / v 2 ^ 2 + c)) ≤
      S.projectedUnitValuation 2 ^ 49 * (S.projectedUnitValuation (v 0 / v 2) ^ 8 * S.projectedUnitValuation (v 1 / v 2) ^ 2 * Z ^ 14) ^ 7 := by
    unfold nu2
    rw [hX, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, hRatioThreeTwoOne, one_pow,
      mul_one]
    calc _ ≤ (S.projectedUnitValuation (v 0 / v 2) ^ 8 * S.projectedUnitValuation (v 1 / v 2) ^ 2 * (S.projectedUnitValuation 2 * Z ^ 2) ^ 7) ^ 7 := by
          gcongr
      _ = _ := by simp only [mul_pow, ← pow_mul, Nat.reduceMul]; ac_rfl
  refine hNuEq11.trans (mul_le_mul_right ?_ _)
  rw [hDataZ]
  have hJetBound : S.projectedUnitValuation (halfSymbol D S.δ0 (-(v 1 / v 3)) (-(v 0 / v 3))) ≤
      max (S.projectedUnitValuation (halfSymbol D S.δ0 (v 1 / v 3) (v 0 / v 3)))
        (max (S.projectedUnitValuation (logDeriv2 D (v 1 / v 3))) (S.projectedUnitValuation (logDeriv2 D (v 0 / v 3)))) := by
    have e := rank_index_inv_bound D S.generatorPencil2 (v 1 / v 3) (v 0 / v 3) hVRatio13Ne hVRatio03Ne hTwoNeZero9
    rw [show halfSymbol D S.δ0 (-(v 1 / v 3)) (-(v 0 / v 3)) =
      (halfSymbol D S.δ0 (-(v 1 / v 3)) (-(v 0 / v 3)) - halfSymbol D S.δ0 (v 1 / v 3) (v 0 / v 3)) +
        halfSymbol D S.δ0 (v 1 / v 3) (v 0 / v 3) by ring]
    exact (Valuation.map_add _ _ _).trans (max_le (e.trans (le_max_right _ _)) (le_max_left _ _))
  rcases hcases with hc | hc | hc
  ·
    have hNotControlled2 : ¬ ArithmeticCore.DiophantineExamples.LocalConfiguration D S.projectedUnitValuation v := by
      have h := hControlled11 0
      rwa [show permutePairing 0 v = v by funext x; simp [permutePairing]] at h
    have hnn : ArithmeticCore.DiophantineExamples.pairValuationMax D S.projectedUnitValuation v < ArithmeticCore.DiophantineExamples.pairValuationSup D S.projectedUnitValuation v := hc
    have hR := (hS K F D v hWitness S.projectedUnitValuation S.δ0 q0 hBaseTwoLt S.generatorPencil2 hQuadBounds2).2.2 hnn
    have hjs : ArithmeticCore.DiophantineExamples.symbolOrMinorSize D S.projectedUnitValuation S.δ0 v = S.projectedUnitValuation (v 0 / v 2) * S.projectedUnitValuation (v 1 / v 2) *
        S.projectedUnitValuation (halfSymbol D S.δ0 (v 3 / v 1) (v 0 / v 1)) ^ 7 := by
      rw [ArithmeticCore.DiophantineExamples.symbolOrMinorSize, if_neg hNotControlled2, if_neg (ne_of_lt hRatioNeZero7),
        path_bound_for_swapped_pairs D S.projectedUnitValuation S.δ0 (swapPairs3 v) (v 0) (v 1) (v 2) (v 3) ?_ ?_ (hNonzero 2) hValThreeEqTwo]
      · rfl
      · rw [Fin.prod_univ_four]; show v 2 * v 3 * v 0 * v 1 = _; ring
      · rw [exchange_pairs_eq_comp_swaps, tuple_size_perm_eq, hNormEqTwo]
    have hIndexJ : S.projectedUnitValuation (halfSymbol D S.δ0 (-(v 1 / v 3)) (-(v 0 / v 3))) ≤
        max (S.projectedUnitValuation (halfSymbol D S.δ0 (v 3 / v 1) (v 0 / v 1)))
          (max (S.projectedUnitValuation (logDeriv2 D (v 1 / v 3))) (S.projectedUnitValuation (logDeriv2 D (v 0 / v 3)))) := by
      have e := rank_index_div_bound D S.generatorPencil2 (v 1 / v 3) (v 0 / v 3) hVRatio13Ne hVRatio03Ne hTwoNeZero9
      have e1 : (v 1 / v 3)⁻¹ = v 3 / v 1 := inv_div _ _
      have e2 : v 0 / v 3 / (v 1 / v 3) = v 0 / v 1 := by
        rw [div_div_div_cancel_right₀ (hNonzero 3)]
      rw [e1, e2] at e
      refine hJetBound.trans (max_le ?_ (le_max_right _ _))
      rw [show halfSymbol D S.δ0 (v 1 / v 3) (v 0 / v 3) =
        (halfSymbol D S.δ0 (v 3 / v 1) (v 0 / v 1) + halfSymbol D S.δ0 (v 1 / v 3) (v 0 / v 3)) -
          halfSymbol D S.δ0 (v 3 / v 1) (v 0 / v 1) by ring]
      refine (Valuation.map_sub _ _ _).trans (max_le (e.trans (le_max_right _ _)) (le_max_left _ _))
    have hbe : min (max (S.projectedUnitValuation (v 0)) (S.projectedUnitValuation (v 1))) (max (S.projectedUnitValuation (v 2)) (S.projectedUnitValuation (v 3))) ≤
        S.projectedUnitValuation (v 0 + v 1) := by
      refine (min_le_left _ _).trans ?_
      have hN : ¬ (S.projectedUnitValuation (v 0 + v 1) < S.projectedUnitValuation (v 1) ∧ S.projectedUnitValuation (v 0 + v 1) < S.projectedUnitValuation (v 3)) :=
        fun h => hNotControlled2 (by unfold ArithmeticCore.DiophantineExamples.LocalConfiguration; exact ⟨hnn, h⟩)
      rcases not_and_or.1 hN with h | h
      · rw [not_lt] at h
        refine max_le ?_ h
        have e : v 0 = (v 0 + v 1) - v 1 := by ring
        exact (congrArg S.projectedUnitValuation e).trans_le ((Valuation.map_sub _ _ _).trans (max_le le_rfl h))
      · rw [not_lt, hValThreeEqTwo] at h
        exact max_le ((hle 0).trans h) ((hle 1).trans h)
    rw [← hTotalRadiusEq3, hR]
    exact path_bound_of_two_ratios D S.projectedUnitValuation S.δ0 v v _ _ _ hNonzero hx0.le (hle 1) hValThreeEqTwo hNormEqTwo rfl hNormEqTwo
      (le_min (le_max_left _ _) ((hle 0).trans (le_max_left _ _)))
      (le_min (le_max_right _ _) ((hle 1).trans (le_max_left _ _))) hbe hjs hIndexJ rfl
  ·
    obtain ⟨τ, t0, t1, t2, hThreeFixed2⟩ : ∃ τ : Perm (Fin 4), τ 0 = 2 ∧ τ 1 = 0 ∧ τ 2 = 1 ∧ τ 3 = 3 :=
      ⟨Equiv.swap 0 2 * Equiv.swap 1 2, by decide, by decide, by decide, by decide⟩
    have a0 : (v ∘ τ) 0 = v 2 := by simp [t0]
    have a1 : (v ∘ τ) 1 = v 0 := by simp [t1]
    have a2 : (v ∘ τ) 2 = v 1 := by simp [t2]
    have a3 : (v ∘ τ) 3 = v 3 := by simp [hThreeFixed2]
    have hnn : ArithmeticCore.DiophantineExamples.pairValuationMax D S.projectedUnitValuation (v ∘ τ) < ArithmeticCore.DiophantineExamples.pairValuationSup D S.projectedUnitValuation (v ∘ τ) := by
      unfold ArithmeticCore.DiophantineExamples.pairValuationMax
      rw [pair_block_valuation_bound, pair_block_valuation_bound, pair_block_perm_bound, t0, t1, t2, hThreeFixed2]; exact hc
    have hR := (hS K F D (v ∘ τ) (matched_basic_perm hWitness τ) S.projectedUnitValuation S.δ0 q0 hBaseTwoLt S.generatorPencil2 hQuadBounds2).2.2 hnn
    have hsum : S.projectedUnitValuation ((v ∘ τ) 0 + (v ∘ τ) 1) = S.projectedUnitValuation (v 2) := by
      rw [a0, a1]; exact Valuation.map_add_eq_of_lt_left S.projectedUnitValuation hx0
    have hNotControlled2 : ¬ ArithmeticCore.DiophantineExamples.LocalConfiguration D S.projectedUnitValuation (v ∘ τ) := by
      intro hN
      unfold ArithmeticCore.DiophantineExamples.LocalConfiguration at hN
      have h := hN.2.1
      rw [hsum, a1] at h
      exact absurd h (not_lt.2 hx0.le)
    have hna : maxCoordValuation S.projectedUnitValuation (v ∘ τ) = S.projectedUnitValuation (v 2) := by rw [tuple_size_perm_eq, hNormEqTwo]
    have hjs : ArithmeticCore.DiophantineExamples.symbolOrMinorSize D S.projectedUnitValuation S.δ0 (v ∘ τ) = S.projectedUnitValuation (v 0 / v 2) * S.projectedUnitValuation (v 1 / v 2) *
        S.projectedUnitValuation (halfSymbol D S.δ0 (v 0 / v 3) (v 1 / v 3)) ^ 7 := by
      rw [ArithmeticCore.DiophantineExamples.symbolOrMinorSize, if_neg hNotControlled2, if_pos (by rw [a0, hna]),
        path_bound_for_swapped_pairs D S.projectedUnitValuation S.δ0 (v ∘ τ) (v 0) (v 1) (v 2) (v 3) ?_ hna (hNonzero 2) hValThreeEqTwo, a1, a2, a3]
      rw [show ∏ i, (v ∘ τ) i = ∏ i, v (τ i) from rfl, Equiv.prod_comp τ v, Fin.prod_univ_four]
    have hIndexJ : S.projectedUnitValuation (halfSymbol D S.δ0 (-(v 1 / v 3)) (-(v 0 / v 3))) ≤
        max (S.projectedUnitValuation (halfSymbol D S.δ0 (v 0 / v 3) (v 1 / v 3)))
          (max (S.projectedUnitValuation (logDeriv2 D (v 1 / v 3))) (S.projectedUnitValuation (logDeriv2 D (v 0 / v 3)))) := by
      rwa [rank_index_eq_half_symbol D S.δ0 (v 0 / v 3), Valuation.map_neg]
    rw [← hBudgetPerm τ, hR]
    refine path_bound_of_two_ratios D S.projectedUnitValuation S.δ0 v (v ∘ τ) _ _ _ hNonzero hx0.le (hle 1) hValThreeEqTwo hna
      (pair_block_perm_bound D S.projectedUnitValuation v τ) hNormEqTwo ?_ ?_ ?_ hjs hIndexJ rfl
    · rw [a0, a1, a2, a3]
      exact le_min (le_max_right _ _) ((hle 0).trans (hValThreeEqTwo ▸ le_max_right _ _))
    · rw [a0, a1, a2, a3]
      exact le_min ((hle 1).trans (le_max_left _ _)) (le_max_left _ _)
    · rw [hsum, a0, a1]
      exact (min_le_left _ _).trans (max_le le_rfl (hle 0))
  ·
    obtain ⟨τ, t0, t1, t2, hThreeFixed2⟩ : ∃ τ : Perm (Fin 4), τ 0 = 0 ∧ τ 1 = 3 ∧ τ 2 = 2 ∧ τ 3 = 1 :=
      ⟨Equiv.swap 1 3, by decide, by decide, by decide, by decide⟩
    have a0 : (v ∘ τ) 0 = v 0 := by simp [t0]
    have a1 : (v ∘ τ) 1 = v 3 := by simp [t1]
    have a2 : (v ∘ τ) 2 = v 2 := by simp [t2]
    have a3 : (v ∘ τ) 3 = v 1 := by simp [hThreeFixed2]
    have hnn : ArithmeticCore.DiophantineExamples.pairValuationMax D S.projectedUnitValuation (v ∘ τ) < ArithmeticCore.DiophantineExamples.pairValuationSup D S.projectedUnitValuation (v ∘ τ) := by
      unfold ArithmeticCore.DiophantineExamples.pairValuationMax
      rw [pair_block_valuation_bound, pair_block_valuation_bound, pair_block_perm_bound, t0, t1, t2, hThreeFixed2]; exact hc
    have hR := (hS K F D (v ∘ τ) (matched_basic_perm hWitness τ) S.projectedUnitValuation S.δ0 q0 hBaseTwoLt S.generatorPencil2 hQuadBounds2).2.2 hnn
    have hsum : S.projectedUnitValuation ((v ∘ τ) 0 + (v ∘ τ) 1) = S.projectedUnitValuation (v 2) := by
      rw [a0, a1, Valuation.map_add_eq_of_lt_right S.projectedUnitValuation
        (show S.projectedUnitValuation (v 0) < S.projectedUnitValuation (v 3) by rw [hValThreeEqTwo]; exact hx0), hValThreeEqTwo]
    have hNotControlled2 : ¬ ArithmeticCore.DiophantineExamples.LocalConfiguration D S.projectedUnitValuation (v ∘ τ) := by
      intro hN
      unfold ArithmeticCore.DiophantineExamples.LocalConfiguration at hN
      have h := hN.2.1
      rw [hsum, a1, hValThreeEqTwo] at h
      exact lt_irrefl _ h
    have hna : maxCoordValuation S.projectedUnitValuation (v ∘ τ) = S.projectedUnitValuation (v 2) := by rw [tuple_size_perm_eq, hNormEqTwo]
    have hjs : ArithmeticCore.DiophantineExamples.symbolOrMinorSize D S.projectedUnitValuation S.δ0 (v ∘ τ) = S.projectedUnitValuation (v 0 / v 2) * S.projectedUnitValuation (v 1 / v 2) *
        S.projectedUnitValuation (halfSymbol D S.δ0 (v 1 / v 3) (v 0 / v 3)) ^ 7 := by
      rw [ArithmeticCore.DiophantineExamples.symbolOrMinorSize, if_neg hNotControlled2, if_neg (by rw [a0, hna]; exact ne_of_lt hx0),
        path_bound_for_swapped_pairs D S.projectedUnitValuation S.δ0 (swapPairs3 (v ∘ τ)) (v 0) (v 1) (v 2) (v 3) ?_ ?_ (hNonzero 2) hValThreeEqTwo]
      · show _ * _ * S.projectedUnitValuation (halfSymbol D S.δ0 ((v ∘ τ) 3 / (v ∘ τ) 1) ((v ∘ τ) 0 / (v ∘ τ) 1)) ^ 7 = _
        rw [a0, a1, a3]
      · rw [Fin.prod_univ_four]
        show (v ∘ τ) 2 * (v ∘ τ) 3 * (v ∘ τ) 0 * (v ∘ τ) 1 = _
        rw [a0, a1, a2, a3]; ring
      · rw [exchange_pairs_eq_comp_swaps, tuple_size_perm_eq, hna]
    rw [← hBudgetPerm τ, hR]
    refine path_bound_of_two_ratios D S.projectedUnitValuation S.δ0 v (v ∘ τ) _ _ _ hNonzero hx0.le (hle 1) hValThreeEqTwo hna
      (pair_block_perm_bound D S.projectedUnitValuation v τ) hNormEqTwo ?_ ?_ ?_ hjs (hJetBound) rfl
    · rw [a0, a1, a2, a3]
      exact le_min (le_max_left _ _) ((hle 0).trans (le_max_left _ _))
    · rw [a0, a1, a2, a3]
      exact le_min ((hle 1).trans (hValThreeEqTwo ▸ le_max_right _ _)) (le_max_right _ _)
    · rw [hsum, a0, a1, hValThreeEqTwo]
      exact (min_le_left _ _).trans (max_le (hle 0) le_rfl)

theorem tuple_size_comp_equiv {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (τ : Perm (Fin 4)) : maxCoordValuation w (u ∘ τ) = maxCoordValuation w u := by
  unfold maxCoordValuation
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (τ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ τ) i)) (Finset.mem_univ (τ.symm i))
    simpa using this

theorem permuted_ratio_block_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (τ : Perm (Fin 4)) (i j : Fin 4) :
    pp D w (u ∘ τ) i j = pp D w u (τ i) (τ j) := by
  simp only [pp, tuple_size_comp_equiv, Function.comp]

theorem permuted_pair_block_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (τ : Perm (Fin 4)) :
    ArithmeticCore.DiophantineExamples.pairValuationSup D w (u ∘ τ) = ArithmeticCore.DiophantineExamples.pairValuationSup D w u := by
  unfold ArithmeticCore.DiophantineExamples.pairValuationSup
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [permuted_ratio_block_bound]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (τ c.1, τ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ τ) c.1 c.2)
      (Finset.mem_univ (τ.symm c.1, τ.symm c.2))
    simpa [permuted_ratio_block_bound] using this

theorem block_vector_inv_eq_neg {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : F) : logDeriv2 D x⁻¹ = -logDeriv2 D x := by
  by_cases hx : x = 0
  · simp [logDeriv2, hx]
  · simp only [logDeriv2, Derivation.leibniz_inv, smul_eq_mul]
    field_simp

theorem permuted_inverse_block_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) :
    pp D w u i j = pp D w u j i := by
  unfold pp
  rw [show u j / u i = (u i / u j)⁻¹ by rw [inv_div], block_vector_inv_eq_neg,
    Odd.neg_pow (by decide), mul_neg, Valuation.map_neg, mul_comm (u j) (u i)]

theorem distinct_fin_four_pair_cases (a b c : Fin 4) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) :
    (b = swap 1 a 2 ∧ c = swap 1 a 3) ∨ (b = swap 1 a 3 ∧ c = swap 1 a 2) := by
  revert a b c
  decide

theorem permuted_block_bound_of_cases {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (τ : Perm (Fin 4)) (hτ : τ 0 = 0) :
    HasSubmaximalPairing D w (u ∘ τ) → HasSubmaximalPairing D w u := by
  rintro ⟨i, hi⟩
  set ρ : Perm (Fin 4) := (swap 1 i.succ).trans τ with hRhoDef
  have hρ : permutePairing i (u ∘ τ) = u ∘ ρ := by
    ext k; simp [permutePairing, ρ]
  have hRhoZero7 : ρ 0 = 0 := by
    simp only [hRhoDef, Equiv.trans_apply]
    rw [swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero i).symm, hτ]
  have hNonzero : ∀ a b : Fin 4, a ≠ b → ρ a ≠ ρ b := fun a b h e => h (ρ.injective e)
  have h1 : ρ 1 ≠ 0 := hRhoZero7 ▸ hNonzero 1 0 (by decide)
  obtain ⟨j, hj⟩ : ∃ j : Fin 3, j.succ = ρ 1 := ⟨(ρ 1).pred h1, Fin.succ_pred _ _⟩
  refine ⟨j, ?_⟩
  rw [hρ, permuted_pair_block_bound] at hi
  have e1 : ArithmeticCore.DiophantineExamples.pairValuationMax D w (u ∘ ρ) = max (pp D w u 0 (ρ 1)) (pp D w u (ρ 2) (ρ 3)) := by
    simp only [ArithmeticCore.DiophantineExamples.pairValuationMax, permuted_ratio_block_bound, hRhoZero7]
  have e2 : ArithmeticCore.DiophantineExamples.pairValuationMax D w (permutePairing j u) =
      max (pp D w u 0 (ρ 1)) (pp D w u (swap 1 (ρ 1) 2) (swap 1 (ρ 1) 3)) := by
    have : permutePairing j u = u ∘ (swap 1 j.succ : Perm (Fin 4)) := rfl
    rw [this]
    simp only [ArithmeticCore.DiophantineExamples.pairValuationMax, permuted_ratio_block_bound, hj]
    rw [swap_apply_of_ne_of_ne (by decide) (hj ▸ Fin.succ_ne_zero j).symm, swap_apply_left]
  have tripleFormPairSumDefect : ArithmeticCore.DiophantineExamples.pairValuationMax D w (permutePairing j u) = ArithmeticCore.DiophantineExamples.pairValuationMax D w (u ∘ ρ) := by
    rw [e1, e2]
    rcases distinct_fin_four_pair_cases (ρ 1) (ρ 2) (ρ 3) h1 (hRhoZero7 ▸ hNonzero 2 0 (by decide))
      (hRhoZero7 ▸ hNonzero 3 0 (by decide)) (hNonzero 1 2 (by decide)) (hNonzero 1 3 (by decide))
      (hNonzero 2 3 (by decide)) with ⟨hb, hc⟩ | ⟨hb, hc⟩
    · rw [hb, hc]
    · rw [hb, hc, permuted_inverse_block_bound D w u (swap 1 (ρ 1) 3)]
  rw [tripleFormPairSumDefect]
  exact hi

theorem permuted_path_block_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hδ : IsApproximateDerivation2 2 w δ) (two : (2 : F) ≠ 0)
    (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    w (halfSymbol D δ (-x) (-y)) ≤ max (w (halfSymbol D δ x y)) (max (w (logDeriv2 D x)) (w (logDeriv2 D y))) := by
  have h2 : w 2 ≠ 0 := by simpa using two
  have hDeltaZero7 : δ 0 = 0 := by
    have := hδ.add 0 0
    simpa using this
  have hneg : ∀ z : F, w (δ (-z) + δ z) ≤ w 2 * w z := by
    intro z
    have := hδ.add z (-z)
    rw [add_neg_cancel, hDeltaZero7, Valuation.map_neg, max_self, ← Valuation.map_neg] at this
    simpa [add_comm] using this
  set e1 := δ (-x) + δ x with he1
  set e2 := δ (-y) + δ y with he2Def
  have key : halfSymbol D δ (-x) (-y) = halfSymbol D δ x y + ((e2 / y) * logDeriv2 D x - (e1 / x) * logDeriv2 D y) / 2 := by
    have a1 : δ (-x) = e1 - δ x := by rw [he1]; ring
    have a2 : δ (-y) = e2 - δ y := by rw [he2Def]; ring
    simp only [halfSymbol, symbol, logDeriv2, map_neg, a1, a2]
    field_simp
    ring
  have b : ∀ (e z t : F), z ≠ 0 → w e ≤ w 2 * w z → w (e / z * t) ≤ w 2 * w t := by
    intro e z t hz he
    have hz' : w z ≠ 0 := by simpa using hz
    rw [map_mul, Valuation.map_div, div_eq_mul_inv]
    calc w e * (w z)⁻¹ * w t ≤ w 2 * w z * (w z)⁻¹ * w t := by gcongr
      _ = w 2 * w t := by rw [mul_assoc (w 2), mul_inv_cancel₀ hz', mul_one]
  rw [key]
  refine (Valuation.map_add _ _ _).trans (max_le_max le_rfl ?_)
  rw [Valuation.map_div, div_le_iff₀ (zero_lt_iff.mpr h2)]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · calc _ ≤ w 2 * w (logDeriv2 D x) := b _ _ _ hy (hneg y)
      _ ≤ _ := by rw [mul_comm]; gcongr; exact le_max_left _ _
  · calc _ ≤ w 2 * w (logDeriv2 D y) := b _ _ _ hx (hneg x)
      _ ≤ _ := by rw [mul_comm]; gcongr; exact le_max_right _ _

theorem matched_basic_ratio_identity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : ArithmeticCore.DiophantineExamples.NondegenerateSolution D u) (π : Perm (Fin 4)) : ArithmeticCore.DiophantineExamples.NondegenerateSolution D (u ∘ π) where
  eq := by rw [← hu.eq]; exact Equiv.sum_comp π u
  ne i := hu.ne (π i)
  off i j hij := hu.off (π i) (π j) (π.injective.ne hij)
  exists_nondegenerate_index := by
    obtain ⟨i, j, h⟩ := hu.exists_nondegenerate_index
    exact ⟨π.symm i, π.symm j, by simpa using h⟩

theorem triple_form_expand {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (g h : F) : quadraticSymbol D δ q g h = quadraticSymbol D δ q h g := by
  unfold quadraticSymbol halfSymbol symbol
  ring

theorem rank_index_symbol_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g h : F) : halfSymbol D δ g h = -halfSymbol D δ h g := by
  unfold halfSymbol symbol
  ring

theorem block_vector_ratio_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    logDeriv2 D (x / y) = logDeriv2 D x - logDeriv2 D y := by
  simp only [logDeriv2, div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_inv, smul_eq_mul]
  field_simp
  ring

theorem triple_form_valuation_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hq : ∀ g, w (q g) ≤ w g ^ 2)
    (g h : F) : w (quadraticSymbol D δ q g h) ≤ size D w δ g h ^ 2 := by
  have hr : ∀ z : F, w (q z / z ^ 2) ≤ 1 := by
    intro z
    by_cases hz : z = 0
    · simp [hz]
    · have hz' : 0 < w z ^ 2 := by
        have : w z ≠ 0 := by simpa using hz
        exact pow_pos (zero_lt_iff.mpr this) 2
      rw [Valuation.map_div, map_pow, div_le_iff₀ hz', one_mul]
      exact hq z
  have sj : w (halfSymbol D δ g h) ≤ size D w δ g h := le_max_left _ _
  have sg : w (logDeriv2 D g) ≤ size D w δ g h := le_max_of_le_right (le_max_left _ _)
  have sh : w (logDeriv2 D h) ≤ size D w δ g h := le_max_of_le_right (le_max_right _ _)
  have t1 : w (halfSymbol D δ g h ^ 2) ≤ size D w δ g h ^ 2 := by
    rw [map_pow]; exact pow_le_pow_left₀ zero_le sj 2
  have t2 : ∀ a b : F, w (logDeriv2 D b) ≤ size D w δ g h →
      w (q a / a ^ 2 * logDeriv2 D b ^ 2) ≤ size D w δ g h ^ 2 := by
    intro a b hb
    rw [map_mul, map_pow]
    calc _ ≤ 1 * size D w δ g h ^ 2 := mul_le_mul' (hr a) (pow_le_pow_left₀ zero_le hb 2)
      _ = _ := one_mul _
  have hBlockProdLe : w (logDeriv2 D g * logDeriv2 D h) ≤ size D w δ g h ^ 2 := by
    rw [map_mul, sq]; exact mul_le_mul' sg sh
  unfold quadraticSymbol
  refine (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_add _ _ _).trans
    (max_le ((Valuation.map_add _ _ _).trans (max_le t1 (t2 g h sh))) (t2 h g sg))) hBlockProdLe)


theorem matched_triple_form_bound (hA : LocalSymbolBounds) (hS : RadiusProperties) (hN : AdmissibleValueEstimates) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : NondegenerateSolution D u) (S : DirectionalValuationSystem 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, IsDerivativeControlParameter2 S t) (hQuadBounds2 : QuadraticCorrectionBounds S.projectedUnitValuation S.δ0 q0) (hq : ∀ d, QuadraticCorrectionBounds (S.w d) (S.δ d) (q d))
    (d : S.Dir) (σ : Perm (Fin 4)) (hσ : σ 0 = 0)
    (h1 : (∀ i, ¬ LocalConfiguration D (S.w d) (permutePairing i (u ∘ σ)))) (h0 : (S.w d) ((u ∘ σ) 0) < maxCoordValuation (S.w d) (u ∘ σ)) (h2 : (S.w d) ((u ∘ σ) 2) = maxCoordValuation (S.w d) (u ∘ σ)) (h3 : (S.w d) ((u ∘ σ) 3) = maxCoordValuation (S.w d) (u ∘ σ))
    (hControlled11 : (∀ i, ¬ LocalConfiguration D S.projectedUnitValuation (permutePairing i (u ∘ σ)))) (hRatioNeZero7 : S.projectedUnitValuation ((u ∘ σ) 0) = maxCoordValuation S.projectedUnitValuation (u ∘ σ)) (h2' : S.projectedUnitValuation ((u ∘ σ) 2) = maxCoordValuation S.projectedUnitValuation (u ∘ σ)) (hValThreeEqNorm : S.projectedUnitValuation ((u ∘ σ) 3) = maxCoordValuation S.projectedUnitValuation (u ∘ σ))
    (hz : ¬ HasSubmaximalPairing D S.projectedUnitValuation u) :
    nu2 S.projectedUnitValuation u ((auxiliaryExpression D S.δ0 q0 (u ∘ σ) / (u ∘ σ) 0) -
      ((u ∘ σ) 0 * auxiliaryExpression D (S.δ d) (q d) ((u ∘ σ) ∘ Equiv.swap 0 2) / (u ∘ σ) 2 ^ 2 +
      logDeriv2 D ((u ∘ σ) 1 / (u ∘ σ) 3) * sumLogDerivRatios D (u ∘ σ) / (u ∘ σ) 2)) ≤ S.projectedUnitValuation 2 ^ 49 * pairingGrowth D S.projectedUnitValuation S.δ0 u := by
  have h2 : S.projectedUnitValuation 2 < 1 := by simpa using S.small
  have two : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero : (2 : K) ≠ 0)
    rw [map_ofNat, map_zero] at h
    exact h
  have hSpec108 := hS K F D u hu S.projectedUnitValuation S.δ0 q0 h2 S.generatorPencil2 hQuadBounds2
  have hNormPerm : maxCoordValuation S.projectedUnitValuation (u ∘ σ) = maxCoordValuation S.projectedUnitValuation u := tuple_size_comp_equiv _ _ _
  have hNotSubmax : ¬ HasSubmaximalPairing D S.projectedUnitValuation (u ∘ σ) := fun h => hz (permuted_block_bound_of_cases D S.projectedUnitValuation u σ hσ h)
  have hBudgetPerm : ArithmeticCore.DiophantineExamples.pairingGrowth D S.projectedUnitValuation S.δ0 u = (max (ArithmeticCore.DiophantineExamples.pairValuationSup D S.projectedUnitValuation (u ∘ σ))
      (Finset.univ.sup fun k => normalizedRankWeight D S.projectedUnitValuation S.δ0 ((u ∘ σ) ∘ swap 0 k))) ^ 14 := by
    rw [← hSpec108.2.1 σ]
    simp only [ArithmeticCore.DiophantineExamples.pairingGrowth, hNotSubmax, ↓reduceDIte]
  set τ : Perm (Fin 4) := (swap 0 2).trans ((swap 0 1).trans σ) with hτ
  have hMaxPermEq : maxCoordValuation S.projectedUnitValuation (u ∘ τ) = maxCoordValuation S.projectedUnitValuation u := tuple_size_comp_equiv _ _ _
  set v := u ∘ σ with hWitness
  have c0 : (u ∘ τ) 0 = v 2 := by simp [hτ, hWitness, swap_apply_def]
  have c1 : (u ∘ τ) 1 = v 0 := by simp [hτ, hWitness, swap_apply_def]
  have c2 : (u ∘ τ) 2 = v 1 := by simp [hτ, hWitness, swap_apply_def]
  have hFineThree : (u ∘ τ) 3 = v 3 := by simp [hτ, hWitness, swap_apply_def]
  set w := S.projectedUnitValuation with hw
  set N := maxCoordValuation w u with hN
  have hVNeZero4 : ∀ i, v i ≠ 0 := fun i => hu.ne (σ i)
  have hVZeroEq2 : v 0 = u 0 := by simp [hWitness, hσ]
  have hw0 : w (v 0) = N := hRatioNeZero7.trans hNormPerm
  have hTwoPos5 : w (v 2) = N := h2'.trans hNormPerm
  have hVThreeEqN : w (v 3) = N := hValThreeEqNorm.trans hNormPerm
  have hNormNeZero7 : N ≠ 0 := by rw [← hw0]; simpa using hVNeZero4 0
  have hNormPos24 : 0 < N := zero_lt_iff.mpr hNormNeZero7
  have hle : ∀ i, w (v i) ≤ N := fun i =>
    hNormPerm ▸ Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
  have hProdPerm2 : ∏ i, u i = ∏ i, v i := (Equiv.prod_comp σ u).symm
  set P := w (∏ i, v i) with hP
  have hPEq2 : P = N * w (v 1) * N * N := by
    rw [hP, Fin.prod_univ_four, map_mul, map_mul, map_mul, hw0, hTwoPos5, hVThreeEqN]
  have ha0 : v 1 / v 3 ≠ 0 := div_ne_zero (hVNeZero4 1) (hVNeZero4 3)
  have hRatioNeZero5 : v 0 / v 3 ≠ 0 := div_ne_zero (hVNeZero4 0) (hVNeZero4 3)
  set s := max (max (w (halfSymbol D S.δ0 (v 1 / v 3) (v 0 / v 3))) (w (halfSymbol D S.δ0 (v 1 / v 3) (v 2 / v 3))))
    (max (w (logDeriv2 D (v 1 / v 3))) (max (w (logDeriv2 D (v 0 / v 3))) (w (logDeriv2 D (v 2 / v 3))))) with hs
  set M := max (ArithmeticCore.DiophantineExamples.pairValuationSup D w v) (Finset.univ.sup fun k => normalizedRankWeight D w S.δ0 (v ∘ swap 0 k))
    with hM
  have hRank10Le : w (halfSymbol D S.δ0 (v 1 / v 3) (v 0 / v 3)) ≤ s := le_max_of_le_left (le_max_left _ _)
  have hRank12Le : w (halfSymbol D S.δ0 (v 1 / v 3) (v 2 / v 3)) ≤ s := le_max_of_le_left (le_max_right _ _)
  have hBlockOneThreeLe : w (logDeriv2 D (v 1 / v 3)) ≤ s := le_max_of_le_right (le_max_left _ _)
  have hBlockZeroThreeLe : w (logDeriv2 D (v 0 / v 3)) ≤ s := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have sc : w (logDeriv2 D (v 2 / v 3)) ≤ s := le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  have hValOneDivNLe : w (v 1) / N ≤ 1 := (div_le_iff₀ hNormPos24).2 (by simpa using hle 1)
  have exists_generator_in_valuation_ring : ∀ i j, pp D w v i j ≤ M := fun i j => le_trans
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (i, j)))
    (le_max_left _ _)
  have ta : P * w (logDeriv2 D (v 1 / v 3)) ^ 7 / N ^ 4 ≤ M := by
    have e : pp D w v 1 3 = P * w (logDeriv2 D (v 1 / v 3)) ^ 7 / N ^ 4 := by
      simp only [pp, map_mul, map_pow, hNormPerm, hVThreeEqN, hPEq2]
      field_simp
    exact e ▸ exists_generator_in_valuation_ring 1 3
  have hBlockBoundAll : ∀ i : Fin 4, w (v i) = N → P * w (logDeriv2 D (v i / v 3)) ^ 7 / N ^ 4 ≤ M := by
    intro i hi
    have e : P * w (logDeriv2 D (v i / v 3)) ^ 7 / N ^ 4 = pp D w v i 3 * (w (v 1) / N) := by
      simp only [pp, map_mul, map_pow, hNormPerm, hVThreeEqN, hi, hPEq2]
      field_simp
    rw [e]
    calc _ ≤ pp D w v i 3 * 1 := mul_le_mul' le_rfl hValOneDivNLe
      _ ≤ M := by rw [mul_one]; exact exists_generator_in_valuation_ring i 3
  have tb := hBlockBoundAll 0 hw0
  have hSwapReduction := hBlockBoundAll 2 hTwoPos5
  have s1 : (swap 0 2 : Perm (Fin 4)) 1 = 1 := by decide
  have s2 : (swap 0 2 : Perm (Fin 4)) 2 = 0 := by decide
  have hSwapThree5 : (swap 0 2 : Perm (Fin 4)) 3 = 3 := by decide
  have hScaledRank10Le : P * w (halfSymbol D S.δ0 (v 1 / v 3) (v 0 / v 3)) ^ 7 / N ^ 4 ≤ M := by
    have e : normalizedRankWeight D w S.δ0 (v ∘ swap 0 2) =
        P * w (halfSymbol D S.δ0 (v 1 / v 3) (v 0 / v 3)) ^ 7 / N ^ 4 := by
      simp only [normalizedRankWeight, map_mul, map_pow, tuple_size_comp_equiv, hNormPerm, Function.comp_apply, s1, s2, hSwapThree5,
        Equiv.prod_comp, hP]
    rw [← e]
    refine le_trans ?_ (le_max_right _ _)
    exact Finset.le_sup (f := fun k => normalizedRankWeight D w S.δ0 (v ∘ swap 0 k)) (Finset.mem_univ 2)
  have hScaledRank12Le : P * w (halfSymbol D S.δ0 (v 1 / v 3) (v 2 / v 3)) ^ 7 / N ^ 4 ≤ M := by
    have e : normalizedRankWeight D w S.δ0 v = P * w (halfSymbol D S.δ0 (v 1 / v 3) (v 2 / v 3)) ^ 7 / N ^ 4 := by
      simp only [normalizedRankWeight, map_mul, map_pow, hNormPerm, hP]
    rw [← e]
    refine le_trans ?_ (le_max_right _ _)
    have := Finset.le_sup (f := fun k => normalizedRankWeight D w S.δ0 (v ∘ swap 0 k)) (Finset.mem_univ 0)
    simpa using this
  have hmax : ∀ x y : Γ, P * x ^ 7 / N ^ 4 ≤ M → P * y ^ 7 / N ^ 4 ≤ M →
      P * (max x y) ^ 7 / N ^ 4 ≤ M := by
    intro x y hx hy
    rcases max_choice x y with h | h <;> rw [h] <;> assumption
  have hScaledLe21 : P * s ^ 7 / N ^ 4 ≤ M :=
    hmax _ _ (hmax _ _ hScaledRank10Le hScaledRank12Le) (hmax _ _ ta (hmax _ _ tb hSwapReduction))
  have hBlockNeg : ∀ z : F, logDeriv2 D (-z) = logDeriv2 D z := fun z => by simp [logDeriv2, neg_div_neg_eq]
  have hSizeNeg10Le : size D w S.δ0 (-(v 1 / v 3)) (-(v 0 / v 3)) ≤ s := by
    unfold size
    rw [hBlockNeg, hBlockNeg]
    exact max_le ((permuted_path_block_bound D w S.δ0 (by simpa using S.generatorPencil2) two _ _ ha0 hRatioNeZero5).trans
      (max_le hRank10Le (max_le hBlockOneThreeLe hBlockZeroThreeLe))) (max_le hBlockOneThreeLe hBlockZeroThreeLe)
  have hLogHeightEq : ∀ δ q, auxiliaryExpression D δ q v = quadraticSymbol D δ q (-(v 1 / v 3)) (-(v 2 / v 3)) := by
    intro δ q
    simp only [auxiliaryExpression, neg_div]
  have hLogHeightSwapEq : ∀ δ q, auxiliaryExpression D δ q (v ∘ swap 0 2) = quadraticSymbol D δ q (-(v 1 / v 3)) (-(v 0 / v 3)) := by
    intro δ q
    simp only [auxiliaryExpression, Function.comp_apply, s1, s2, hSwapThree5, neg_div]
  have hU := hA.2.2.2 K F D u hu S q0 q hB hQuadBounds2 hq d (-(v 1 / v 3)) (-(v 0 / v 3))
    (neg_ne_zero.mpr ha0) (neg_ne_zero.mpr hRatioNeZero5)
  have hLogHeightDiffBound : w (auxiliaryExpression D (S.δ d) (q d) (v ∘ swap 0 2) - auxiliaryExpression D S.δ0 q0 (v ∘ swap 0 2)) ≤ w 2 * s ^ 2 := by
    rw [hLogHeightSwapEq, hLogHeightSwapEq]
    exact hU.trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hSizeNeg10Le 2))
  have hB0 : w (auxiliaryExpression D S.δ0 q0 (v ∘ swap 0 2)) ≤ s ^ 2 := by
    rw [hLogHeightSwapEq]
    exact (triple_form_valuation_bound D w S.δ0 q0 hQuadBounds2.bound _ _).trans (pow_le_pow_left₀ zero_le hSizeNeg10Le 2)
  have t1 : ((swap 0 1 : Perm (Fin 4))) 1 = 0 := by decide
  have t2 : ((swap 0 1 : Perm (Fin 4))) 2 = 2 := by decide
  have hThreeFixed2 : ((swap 0 1 : Perm (Fin 4))) 3 = 3 := by decide
  have hLogHeightPermEq : auxiliaryExpression D S.δ0 q0 (u ∘ τ) = auxiliaryExpression D S.δ0 q0 (v ∘ swap 0 2) := by
    rw [hLogHeightSwapEq]
    unfold auxiliaryExpression
    rw [c1, c2, hFineThree, neg_div, neg_div]
    exact triple_form_expand D _ _ _ _
  have hLogHeightSwapBack : auxiliaryExpression D S.δ0 q0 ((u ∘ τ) ∘ swap 0 1) = auxiliaryExpression D S.δ0 q0 v := by
    rw [hLogHeightEq]
    unfold auxiliaryExpression
    simp only [Function.comp_apply, t1, t2, hThreeFixed2]
    rw [← Function.comp_apply (f := u) (g := τ), ← Function.comp_apply (f := u) (g := τ),
      ← Function.comp_apply (f := u) (g := τ), c0, c2, hFineThree, neg_div, neg_div]
    exact triple_form_expand D _ _ _ _
  have hK := hA.2.2.1 K F D (u ∘ τ) (matched_basic_ratio_identity D u hu τ) w S.δ0 q0 h2 S.generatorPencil2 hQuadBounds2
  have hTauThreeMax : w ((u ∘ τ) 3) = maxCoordValuation w (u ∘ τ) := by rw [hFineThree, hMaxPermEq, hVThreeEqN]
  have hK' := (hK hTauThreeMax).2
  rw [hLogHeightPermEq, hLogHeightSwapBack, c0, c1, c2, hFineThree] at hK'
  have hSize01Le : size D w S.δ0 (v 0 / v 3) (v 1 / v 3) ≤ s := by
    unfold size
    rw [rank_index_symbol_identity, Valuation.map_neg]
    exact max_le hRank10Le (max_le hBlockZeroThreeLe hBlockOneThreeLe)
  have hSize21Le : size D w S.δ0 (v 2 / v 3) (v 1 / v 3) ≤ s := by
    unfold size
    rw [rank_index_symbol_identity, Valuation.map_neg]
    exact max_le hRank12Le (max_le sc hBlockOneThreeLe)
  have hKs : max (max (w (v 0) * size D w S.δ0 (v 0 / v 3) (v 1 / v 3))
      (w (v 2) * size D w S.δ0 (v 2 / v 3) (v 1 / v 3))) (w (v 3 * logDeriv2 D (v 1 / v 3))) ≤ N * s := by
    refine max_le (max_le ?_ ?_) ?_
    · rw [hw0]; exact mul_le_mul' le_rfl hSize01Le
    · rw [hTwoPos5]; exact mul_le_mul' le_rfl hSize21Le
    · rw [map_mul, hVThreeEqN]; exact mul_le_mul' le_rfl hBlockOneThreeLe
  have hKBound := hK'.trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hKs 2))
  have hG : sumLogDerivRatios D (u ∘ τ) - sumLogDerivRatios D v = 2 * (logDeriv2 D (v 1) - logDeriv2 D (v 0)) := by
    unfold sumLogDerivRatios
    rw [c0, c1, c2, hFineThree, block_vector_ratio_identity D _ _ (hVNeZero4 2) (hVNeZero4 0),
      block_vector_ratio_identity D _ _ (hVNeZero4 1) (hVNeZero4 3), block_vector_ratio_identity D _ _ (hVNeZero4 0) (hVNeZero4 1),
      block_vector_ratio_identity D _ _ (hVNeZero4 2) (hVNeZero4 3)]
    ring
  have hL : w (logDeriv2 D (v 1) - logDeriv2 D (v 0)) ≤ s := by
    have e : logDeriv2 D (v 1) - logDeriv2 D (v 0) = logDeriv2 D (v 1 / v 3) - logDeriv2 D (v 0 / v 3) := by
      rw [block_vector_ratio_identity D _ _ (hVNeZero4 1) (hVNeZero4 3), block_vector_ratio_identity D _ _ (hVNeZero4 0) (hVNeZero4 3)]
      ring
    rw [e]
    exact (Valuation.map_sub _ _ _).trans (max_le hBlockOneThreeLe hBlockZeroThreeLe)
  have final : ∀ Y : F, w Y ≤ w 2 * s ^ 2 / N → nu2 w u Y ≤ w 2 ^ 49 * ArithmeticCore.DiophantineExamples.pairingGrowth D w S.δ0 u := by
    intro Y hY
    rw [hBudgetPerm]
    unfold nu2
    rw [hProdPerm2, ← hVZeroEq2]
    have tripleFormPairSumDefect : w ((∏ i, v i) ^ 2 * Y ^ 7 / v 0) = P ^ 2 * w Y ^ 7 / N := by
      simp only [map_mul, map_pow, Valuation.map_div, hw0, hP]
    rw [tripleFormPairSumDefect]
    have hPowRewrite2 : P ^ 2 * (w 2 * s ^ 2 / N) ^ 7 / N = w 2 ^ 7 * (P * s ^ 7 / N ^ 4) ^ 2 := by
      field_simp
    calc (P ^ 2 * w Y ^ 7 / N) ^ 7 ≤ (P ^ 2 * (w 2 * s ^ 2 / N) ^ 7 / N) ^ 7 :=
          pow_le_pow_left₀ zero_le (div_le_div_of_nonneg_right
            (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hY 7)) zero_le) 7
      _ = w 2 ^ 49 * (P * s ^ 7 / N ^ 4) ^ 14 := by rw [hPowRewrite2, mul_pow, ← pow_mul, ← pow_mul]
      _ ≤ w 2 ^ 49 * M ^ 14 := mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hScaledLe21 14)
  refine final _ ?_
  have hJetNegExpand : auxiliaryExpression D S.δ0 q0 v / v 0 - (v 0 * auxiliaryExpression D (S.δ d) (q d) (v ∘ swap 0 2) / v 2 ^ 2 +
      logDeriv2 D (v 1 / v 3) * sumLogDerivRatios D v / v 2) =
      (v 0 ^ 2 * auxiliaryExpression D S.δ0 q0 (v ∘ swap 0 2) + v 2 ^ 2 * auxiliaryExpression D S.δ0 q0 v -
        v 2 * v 0 * logDeriv2 D (v 1 / v 3) * sumLogDerivRatios D (u ∘ τ)) / (v 0 * v 2 ^ 2) -
      (auxiliaryExpression D (S.δ d) (q d) (v ∘ swap 0 2) - auxiliaryExpression D S.δ0 q0 (v ∘ swap 0 2)) * v 0 / v 2 ^ 2 -
      2 * v 0 * auxiliaryExpression D S.δ0 q0 (v ∘ swap 0 2) / v 2 ^ 2 +
      logDeriv2 D (v 1 / v 3) * (sumLogDerivRatios D (u ∘ τ) - sumLogDerivRatios D v) / v 2 := by
    have := hVNeZero4 0
    have := hVNeZero4 2
    field_simp
    ring
  rw [hJetNegExpand]
  have hJetBound4 : w ((v 0 ^ 2 * auxiliaryExpression D S.δ0 q0 (v ∘ swap 0 2) + v 2 ^ 2 * auxiliaryExpression D S.δ0 q0 v -
      v 2 * v 0 * logDeriv2 D (v 1 / v 3) * sumLogDerivRatios D (u ∘ τ)) / (v 0 * v 2 ^ 2)) ≤ w 2 * s ^ 2 / N := by
    rw [Valuation.map_div, map_mul, map_pow, hw0, hTwoPos5]
    calc _ ≤ w 2 * (N * s) ^ 2 / (N * N ^ 2) := div_le_div_of_nonneg_right hKBound zero_le
      _ = _ := by field_simp
  have hJetSwap : w ((auxiliaryExpression D (S.δ d) (q d) (v ∘ swap 0 2) - auxiliaryExpression D S.δ0 q0 (v ∘ swap 0 2)) * v 0 / v 2 ^ 2)
      ≤ w 2 * s ^ 2 / N := by
    rw [Valuation.map_div, map_mul, map_pow, hw0, hTwoPos5]
    calc _ ≤ w 2 * s ^ 2 * N / N ^ 2 := div_le_div_of_nonneg_right (mul_le_mul' hLogHeightDiffBound le_rfl) zero_le
      _ = _ := by field_simp
  have hScaledLogBound : w (2 * v 0 * auxiliaryExpression D S.δ0 q0 (v ∘ swap 0 2) / v 2 ^ 2) ≤ w 2 * s ^ 2 / N := by
    rw [Valuation.map_div, map_mul, map_mul, map_pow, hw0, hTwoPos5]
    calc _ ≤ w 2 * N * s ^ 2 / N ^ 2 := div_le_div_of_nonneg_right (mul_le_mul' le_rfl hB0) zero_le
      _ = _ := by field_simp
  have hTorusDiffBound : w (logDeriv2 D (v 1 / v 3) * (sumLogDerivRatios D (u ∘ τ) - sumLogDerivRatios D v) / v 2) ≤ w 2 * s ^ 2 / N := by
    rw [hG, Valuation.map_div, map_mul, map_mul, hTwoPos5]
    calc _ ≤ s * (w 2 * s) / N :=
          div_le_div_of_nonneg_right (mul_le_mul' hBlockOneThreeLe (mul_le_mul' le_rfl hL)) zero_le
      _ = _ := by field_simp
  exact (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_sub _ _ _).trans
    (max_le ((Valuation.map_sub _ _ _).trans (max_le hJetBound4 hJetSwap)) hScaledLogBound)) hTorusDiffBound)

theorem block_vector_quotient {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    logDeriv2 D (x / y) = logDeriv2 D x - logDeriv2 D y := by
  obtain ⟨z, rfl⟩ : ∃ z, x = z * y := ⟨x / y, by field_simp⟩
  have hz : z ≠ 0 := by rintro rfl; simp at hx
  rw [mul_div_cancel_right₀ z hy]
  unfold logDeriv2
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem block_vector_neg_invariant2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : F) : logDeriv2 D (-x) = logDeriv2 D x := by
  unfold logDeriv2
  rw [map_neg, neg_div_neg_eq]

theorem triple_form_symbol_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (g h : F) : quadraticSymbol D δ q g h = quadraticSymbol D δ q h g := by
  unfold quadraticSymbol halfSymbol symbol
  ring

theorem rank_index_expansion {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g h : F) : halfSymbol D δ h g = -halfSymbol D δ g h := by
  unfold halfSymbol symbol
  ring

theorem path_symbol_valuation_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hδ : IsApproximateDerivation2 2 w δ)
    (h2 : w 2 ≠ 0) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    w (halfSymbol D δ (-x) (-y)) ≤ max (w (halfSymbol D δ x y)) (max (w (logDeriv2 D x)) (w (logDeriv2 D y))) := by
  have h0 : δ 0 = 0 := by
    have h := hδ.add 0 0
    rw [add_zero, map_zero, max_self, mul_zero] at h
    have h' := (Valuation.zero_iff w).mp (le_antisymm h zero_le)
    linear_combination -h'
  have hex : ∀ g : F, g ≠ 0 → w ((δ (-g) + δ g) / (2 * g)) ≤ 1 := by
    intro g hg
    have h := hδ.add g (-g)
    rw [add_neg_cancel, h0, Valuation.map_neg, max_self] at h
    have hw : 0 < w 2 * w g :=
      lt_of_le_of_ne zero_le (Ne.symm (mul_ne_zero h2 ((Valuation.ne_zero_iff w).mpr hg)))
    rw [map_div₀, map_mul, div_le_one₀ hw]
    calc w (δ (-g) + δ g) = w (0 - δ g - δ (-g)) := by
          rw [← Valuation.map_neg]; congr 1; ring
      _ ≤ _ := by simpa using h
  have hJetNegExpand : halfSymbol D δ (-x) (-y) = halfSymbol D δ x y - (δ (-x) + δ x) / (2 * x) * logDeriv2 D y +
      (δ (-y) + δ y) / (2 * y) * logDeriv2 D x := by
    unfold halfSymbol symbol logDeriv2
    rw [map_neg D x, map_neg D y]
    field_simp
    ring
  rw [hJetNegExpand]
  refine (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_sub _ _ _).trans
    (max_le (le_max_left _ _) ?_)) ?_)
  · rw [map_mul]
    exact (mul_le_of_le_one_left' (hex x hx)).trans (le_max_of_le_right (le_max_right _ _))
  · rw [map_mul]
    exact (mul_le_of_le_one_left' (hex y hy)).trans (le_max_of_le_right (le_max_left _ _))

theorem triple_form_path_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hq : ∀ g, w (q g) ≤ w g ^ 2)
    {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) : w (quadraticSymbol D δ q g h) ≤ size D w δ g h ^ 2 := by
  have hQuotBound : ∀ x : F, x ≠ 0 → w (q x / x ^ 2) ≤ 1 := fun x hx => by
    rw [map_div₀, map_pow, div_le_one₀ (lt_of_le_of_ne zero_le
      (Ne.symm (pow_ne_zero 2 ((Valuation.ne_zero_iff w).mpr hx))))]
    exact hq x
  have a1 : w (halfSymbol D δ g h) ≤ size D w δ g h := le_max_left _ _
  have a2 : w (logDeriv2 D g) ≤ size D w δ g h := le_max_of_le_right (le_max_left _ _)
  have a3 : w (logDeriv2 D h) ≤ size D w δ g h := le_max_of_le_right (le_max_right _ _)
  unfold quadraticSymbol
  refine Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_) ?_
  · rw [map_pow]; exact pow_le_pow_left₀ zero_le a1 2
  · rw [map_mul, map_pow]
    exact (mul_le_of_le_one_left' (hQuotBound g hg)).trans (pow_le_pow_left₀ zero_le a3 2)
  · rw [map_mul, map_pow]
    exact (mul_le_of_le_one_left' (hQuotBound h hh)).trans (pow_le_pow_left₀ zero_le a2 2)
  · rw [map_mul, sq]; exact mul_le_mul' a2 a3

theorem tuple_size_invariant_under_perm {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (π : Perm (Fin 4)) : maxCoordValuation w (u ∘ π) = maxCoordValuation w u := by
  unfold maxCoordValuation
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (π i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ π) i)) (Finset.mem_univ (π.symm i))
    simpa using this

theorem tuple_ratio_block_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (π : Perm (Fin 4))
    (i j : Fin 4) : pp D w (u ∘ π) i j = pp D w u (π i) (π j) := by
  unfold pp
  rw [tuple_size_invariant_under_perm]
  rfl

theorem tuple_pair_ratio_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (π : Perm (Fin 4)) :
    pairValuationSup D w (u ∘ π) = pairValuationSup D w u := by
  unfold ArithmeticCore.DiophantineExamples.pairValuationSup
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [tuple_ratio_block_bound]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (π c.1, π c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ π) c.1 c.2)
      (Finset.mem_univ (π.symm c.1, π.symm c.2))
    simpa [tuple_ratio_block_bound] using this

theorem tuple_ratio_perm_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (i j : Fin 4) : pp D w u i j = pp D w u j i := by
  unfold pp
  rw [block_vector_quotient D (hu i) (hu j), block_vector_quotient D (hu j) (hu i),
    show u j * u i * (logDeriv2 D (u j) - logDeriv2 D (u i)) ^ 7 =
      -(u i * u j * (logDeriv2 D (u i) - logDeriv2 D (u j)) ^ 7) by ring, Valuation.map_neg]

theorem matched_basic_ratio_nonzero {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {u : Fin 4 → F} (hu : NondegenerateSolution D u) (π : Perm (Fin 4)) :
    NondegenerateSolution D (u ∘ π) where
  eq := (Equiv.sum_comp π u).trans hu.eq
  ne i := hu.ne _
  off i j h := hu.off _ _ (π.injective.ne h)
  exists_nondegenerate_index := by
    obtain ⟨i, j, h⟩ := hu.exists_nondegenerate_index
    exact ⟨π.symm i, π.symm j, by simpa using h⟩

theorem matched_tuple_block_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (hWitness : ∀ i, v i ≠ 0)
    (ρ : Perm (Fin 4)) (hρ : ρ 0 = 0) (X : Γ) (h : pairValuationMax D w (v ∘ ρ) < X) :
    (pp D w v 0 1 < X ∧ pp D w v 2 3 < X) ∨ (pp D w v 0 2 < X ∧ pp D w v 1 3 < X) ∨
      (pp D w v 0 3 < X ∧ pp D w v 1 2 < X) := by
  unfold ArithmeticCore.DiophantineExamples.pairValuationMax at h
  rw [max_lt_iff, tuple_ratio_block_bound, tuple_ratio_block_bound, hρ] at h
  have key : ∀ x y z : Fin 4, x ≠ 0 → y ≠ 0 → z ≠ 0 → x ≠ y → x ≠ z → y ≠ z →
      (x = 1 ∧ (y = 2 ∧ z = 3 ∨ y = 3 ∧ z = 2)) ∨ (x = 2 ∧ (y = 1 ∧ z = 3 ∨ y = 3 ∧ z = 1)) ∨
      (x = 3 ∧ (y = 1 ∧ z = 2 ∨ y = 2 ∧ z = 1)) := by
    intro x y z; fin_cases x <;> fin_cases y <;> fin_cases z <;> simp
  have hi : ∀ a b : Fin 4, a ≠ b → ρ a ≠ ρ b := fun a b hab => ρ.injective.ne hab
  have n0 : ∀ a : Fin 4, a ≠ 0 → ρ a ≠ 0 := fun a ha => by rw [← hρ]; exact hi a 0 ha
  have s := tuple_ratio_perm_bound D w v hWitness
  rcases key (ρ 1) (ρ 2) (ρ 3) (n0 1 (by simp)) (n0 2 (by simp)) (n0 3 (by simp))
    (hi 1 2 (by simp)) (hi 1 3 (by simp)) (hi 2 3 (by simp)) with
    ⟨e1, ⟨e2, tripleFormPairSumDefect⟩ | ⟨e2, tripleFormPairSumDefect⟩⟩ | ⟨e1, ⟨e2, tripleFormPairSumDefect⟩ | ⟨e2, tripleFormPairSumDefect⟩⟩ | ⟨e1, ⟨e2, tripleFormPairSumDefect⟩ | ⟨e2, tripleFormPairSumDefect⟩⟩ <;>
    rw [e1, e2, tripleFormPairSumDefect] at h
  · exact Or.inl h
  · exact Or.inl ⟨h.1, by rw [s]; exact h.2⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inl ⟨h.1, by rw [s]; exact h.2⟩)
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inr ⟨h.1, by rw [s]; exact h.2⟩)

theorem tuple_bound_of_scale_invariance (hS : RadiusProperties) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (b : Fin 4 → F) (hb : NondegenerateSolution D b)
    (w : Valuation F Γ) (δ q : F → F) (h2 : w 2 < 1) (hδ : IsApproximateDerivation2 2 w δ) (hq : QuadraticCorrectionBounds w δ q)
    (hz : pairValuationMax D w b < pairValuationSup D w b) (h0 : w (b 0) = maxCoordValuation w b) (hSumNeZero4 : w (b 0 + b 1) = maxCoordValuation w b)
    (h23 : max (w (b 2)) (w (b 3)) = maxCoordValuation w b) :
    pairValuationSup D w b ^ 14 ≤ pairingGrowth D w δ b ∧ normalizedRankWeight D w δ b ^ 14 ≤ pairingGrowth D w δ b := by
  have hNonzero : maxCoordValuation w b ≠ 0 := by rw [← h0]; exact (Valuation.ne_zero_iff w).mpr (hb.ne 0)
  have h1 : w (b 1) ≤ maxCoordValuation w b := Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 1)
  have hDegreeEq24 : pairMaxRatio w b = 1 := by
    unfold pairMaxRatio; rw [h0, max_eq_left h1, h23, min_self, div_self hNonzero]
  have hNotControlled : ¬ LocalConfiguration D w b := fun h => absurd h.2.1 (by rw [hSumNeZero4]; exact not_lt.mpr h1)
  have hjs : ArithmeticCore.DiophantineExamples.symbolOrMinorSize D w δ b = normalizedRankWeight D w δ b := by
    unfold ArithmeticCore.DiophantineExamples.symbolOrMinorSize; rw [if_neg hNotControlled, if_pos h0]
  rw [(hS K F D b hb w δ q h2 hδ hq).2.2 hz]
  unfold ArithmeticCore.DiophantineExamples.localValuationBound
  rw [hjs, hDegreeEq24, hSumNeZero4, div_self hNonzero]
  simp only [one_pow, one_mul, div_one]
  constructor
  · refine le_max_of_le_left (le_max_of_le_right (le_of_eq ?_))
    rw [← pow_mul]
  · exact le_max_of_le_right (le_max_right _ _)

theorem nu_bound_of_first_value {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (hVZeroEq2 : v 0 ≠ 0) (T : Γ) (hT : w (v 0) = T) (i j : Fin 4) (e c : F) (R : Γ)
    (hProdPerm2 : (∏ k, v k) ^ 2 = (v i * v j) ^ 2 * v 0 ^ 4 * c) (hc : w c ≤ 1)
    (hR : (w (v i * v j * e ^ 7) / T ^ 2) ^ 14 ≤ R) :
    (w (∏ k, v k) ^ 2 * (w e ^ 2 / T) ^ 7 / T) ^ 7 ≤ R := by
  rw [← hT] at hR ⊢
  have h1 : w (∏ k, v k) ^ 2 * (w e ^ 2 / w (v 0)) ^ 7 / w (v 0) =
      (w (v i * v j * e ^ 7) / w (v 0) ^ 2) ^ 2 * w c := by
    have : (∏ k, v k) ^ 2 * (e ^ 2 / v 0) ^ 7 / v 0 = (v i * v j * e ^ 7 / v 0 ^ 2) ^ 2 * c := by
      rw [hProdPerm2]; field_simp; try ring
    simpa only [map_mul, map_pow, map_div₀] using congrArg w this
  rw [h1]
  refine le_trans ?_ hR
  rw [show (14 : ℕ) = 2 * 7 from rfl, pow_mul]
  exact pow_le_pow_left₀ zero_le (mul_le_of_le_one_right' hc) 7

theorem nu_comparison_of_first_value {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (hVZeroEq2 : v 0 ≠ 0) (T : Γ) (hT : w (v 0) = T) (e : F) (R : Γ)
    (hR : (w ((∏ k, v k) * e ^ 7) / T ^ 4) ^ 14 ≤ R) :
    (w (∏ k, v k) ^ 2 * (w e ^ 2 / T) ^ 7 / T) ^ 7 ≤ R := by
  rw [← hT] at hR ⊢
  have h1 : w (∏ k, v k) ^ 2 * (w e ^ 2 / w (v 0)) ^ 7 / w (v 0) =
      (w ((∏ k, v k) * e ^ 7) / w (v 0) ^ 4) ^ 2 := by
    have : (∏ k, v k) ^ 2 * (e ^ 2 / v 0) ^ 7 / v 0 = ((∏ k, v k) * e ^ 7 / v 0 ^ 4) ^ 2 := by
      field_simp; try ring
    simpa only [map_mul, map_pow, map_div₀] using congrArg w this
  rw [h1, ← pow_mul]
  exact hR

theorem nested_seventh_bound_of_le (W T R a b : Γ) (hab : a ≤ b)
    (hb : (W ^ 2 * (b ^ 2 / T) ^ 7 / T) ^ 7 ≤ R) : (W ^ 2 * (a ^ 2 / T) ^ 7 / T) ^ 7 ≤ R := by
  refine le_trans ?_ hb
  refine pow_le_pow_left₀ zero_le (div_le_div_of_nonneg_right (mul_le_mul_right
    (pow_le_pow_left₀ zero_le (div_le_div_of_nonneg_right (pow_le_pow_left₀ zero_le hab 2)
    zero_le) 7) _) zero_le) 7

theorem nested_seventh_bound_max (W T R a b : Γ) (ha : (W ^ 2 * (a ^ 2 / T) ^ 7 / T) ^ 7 ≤ R)
    (hb : (W ^ 2 * (b ^ 2 / T) ^ 7 / T) ^ 7 ≤ R) :
    (W ^ 2 * (max a b ^ 2 / T) ^ 7 / T) ^ 7 ≤ R := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]; exact hb
  · rw [max_eq_left h]; exact ha

theorem matched_nu_bound_of_hypotheses (hA : LocalSymbolBounds) (hS : RadiusProperties) (hN : AdmissibleValueEstimates) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : NondegenerateSolution D u) (S : DirectionalValuationSystem 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, IsDerivativeControlParameter2 S t) (hQuadBounds2 : QuadraticCorrectionBounds S.projectedUnitValuation S.δ0 q0) (hq : ∀ d, QuadraticCorrectionBounds (S.w d) (S.δ d) (q d))
    (d : S.Dir) (σ : Perm (Fin 4)) (hσ : σ 0 = 0)
    (h1 : (∀ i, ¬ LocalConfiguration D (S.w d) (permutePairing i (u ∘ σ)))) (h0 : (S.w d) ((u ∘ σ) 0) < maxCoordValuation (S.w d) (u ∘ σ)) (h2 : (S.w d) ((u ∘ σ) 2) = maxCoordValuation (S.w d) (u ∘ σ)) (h3 : (S.w d) ((u ∘ σ) 3) = maxCoordValuation (S.w d) (u ∘ σ))
    (hControlled11 : (∀ i, ¬ LocalConfiguration D S.projectedUnitValuation (permutePairing i (u ∘ σ)))) (hRatioNeZero7 : S.projectedUnitValuation ((u ∘ σ) 0) = maxCoordValuation S.projectedUnitValuation (u ∘ σ)) (h2' : S.projectedUnitValuation ((u ∘ σ) 2) = maxCoordValuation S.projectedUnitValuation (u ∘ σ)) (hValThreeEqNorm : S.projectedUnitValuation ((u ∘ σ) 3) = maxCoordValuation S.projectedUnitValuation (u ∘ σ))
    (hz : HasSubmaximalPairing D S.projectedUnitValuation u) :
    nu2 S.projectedUnitValuation u ((auxiliaryExpression D S.δ0 q0 (u ∘ σ) / (u ∘ σ) 0) -
      ((u ∘ σ) 0 * auxiliaryExpression D (S.δ d) (q d) ((u ∘ σ) ∘ Equiv.swap 0 2) / (u ∘ σ) 2 ^ 2 +
      logDeriv2 D ((u ∘ σ) 1 / (u ∘ σ) 3) * sumLogDerivRatios D (u ∘ σ) / (u ∘ σ) 2)) ≤ S.projectedUnitValuation 2 ^ 49 * pairingGrowth D S.projectedUnitValuation S.δ0 u := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hTwoPos5 : S.projectedUnitValuation 2 < 1 := by simpa using S.small
  have hTwoValNeZero : S.projectedUnitValuation 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have hWitness : NondegenerateSolution D (u ∘ σ) := matched_basic_ratio_nonzero D hu σ
  have hReduction := hS K F D u hu S.projectedUnitValuation S.δ0 q0 hTwoPos5 S.generatorPencil2 hQuadBounds2
  have hTotalRadiusEq3 : pairingGrowth D S.projectedUnitValuation S.δ0 (u ∘ σ) = pairingGrowth D S.projectedUnitValuation S.δ0 u := hReduction.2.1 σ
  have hRadiusPermEq : pairValuationSup D S.projectedUnitValuation (u ∘ σ) = pairValuationSup D S.projectedUnitValuation u := tuple_pair_ratio_bound D S.projectedUnitValuation u σ
  have hNuEq11 : ∀ E, nu2 S.projectedUnitValuation u E =
      (S.projectedUnitValuation (∏ i, (u ∘ σ) i) ^ 2 * S.projectedUnitValuation E ^ 7 / S.projectedUnitValuation ((u ∘ σ) 0)) ^ 7 := by
    intro E
    have hp : ∏ i, (u ∘ σ) i = ∏ i, u i := Equiv.prod_comp σ u
    have h0 : (u ∘ σ) 0 = u 0 := by simp [hσ]
    unfold nu2
    rw [hp, h0, map_div₀, map_mul, map_pow, map_pow]
  have hExistsPermLt : ∃ ρ : Perm (Fin 4), ρ 0 = 0 ∧ pairValuationMax D S.projectedUnitValuation ((u ∘ σ) ∘ ρ) < pairValuationSup D S.projectedUnitValuation (u ∘ σ) := by
    obtain ⟨i, hi⟩ := hz
    refine ⟨σ.symm * Equiv.swap 1 i.succ, ?_, ?_⟩
    · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by simp)
        (Fin.succ_ne_zero i).symm, Equiv.symm_apply_eq, hσ]
    · have e : (u ∘ σ) ∘ ⇑(σ.symm * Equiv.swap 1 i.succ) = permutePairing i u := by
        funext j; simp [permutePairing]
      rw [e, hRadiusPermEq]; exact hi
  rw [hNuEq11, ← hTotalRadiusEq3]
  clear hNuEq11 hTotalRadiusEq3 hRadiusPermEq hz
  set v := u ∘ σ with hMulAux
  clear_value v
  have hVNeZero4 := hWitness.ne
  have hReductionV := hS K F D v hWitness S.projectedUnitValuation S.δ0 q0 hTwoPos5 S.generatorPencil2 hQuadBounds2
  have hSwap02FixOne : Equiv.swap (0 : Fin 4) 2 1 = 1 := by
    simp only [Equiv.swap_apply_def]; try simp
  have main_assembly3 : Equiv.swap (0 : Fin 4) 2 2 = 0 := by
    simp only [Equiv.swap_apply_def]; try simp
  have hSwapAtThree : Equiv.swap (0 : Fin 4) 2 3 = 3 := by
    simp only [Equiv.swap_apply_def]; try simp
  have hSwapAtZero : Equiv.swap (0 : Fin 4) 2 0 = 2 := by
    simp only [Equiv.swap_apply_def]; try simp
  simp only [auxiliaryExpression, sumLogDerivRatios, Function.comp_apply, hSwap02FixOne, main_assembly3, hSwapAtThree]
  set T := maxCoordValuation S.projectedUnitValuation v with hT
  have hTNeZero : T ≠ 0 := by rw [← hRatioNeZero7]; exact (Valuation.ne_zero_iff _).mpr (hVNeZero4 0)
  have hTPos : 0 < T := lt_of_le_of_ne zero_le (Ne.symm hTNeZero)
  have hv1 : S.projectedUnitValuation (v 1) ≤ T := Finset.le_sup (f := fun i => S.projectedUnitValuation (v i)) (Finset.mem_univ 1)
  have hsum : v 0 + v 1 + v 2 + v 3 = 0 := by have := hWitness.eq; rwa [Fin.sum_univ_four] at this
  set π : Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 0 2 with hπ
  have p0 : π 0 = 2 := by rw [hπ]; simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]; try simp
  have p1 : π 1 = 0 := by rw [hπ]; simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]; try simp
  have p2 : π 2 = 1 := by rw [hπ]; simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]; try simp
  have hPiThree : π 3 = 3 := by rw [hπ]; simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]; try simp
  have ha : NondegenerateSolution D (v ∘ π) := matched_basic_ratio_nonzero D hWitness π
  have hMaxAtThree : S.projectedUnitValuation ((v ∘ π) 3) = maxCoordValuation S.projectedUnitValuation (v ∘ π) := by
    rw [tuple_size_invariant_under_perm, Function.comp_apply, hPiThree]; exact hValThreeEqNorm
  have hSwap01Zero : Equiv.swap (0 : Fin 4) 1 0 = 1 := by
    simp only [Equiv.swap_apply_def]; try simp
  have hSwap01One : Equiv.swap (0 : Fin 4) 1 1 = 0 := by
    simp only [Equiv.swap_apply_def]; try simp
  have hSwap01FixTwo : Equiv.swap (0 : Fin 4) 1 2 = 2 := by
    simp only [Equiv.swap_apply_def]; try simp
  have hSwap01FixThree : Equiv.swap (0 : Fin 4) 1 3 = 3 := by
    simp only [Equiv.swap_apply_def]; try simp
  obtain ⟨hK0, hK1⟩ := hA.2.2.1 K F D (v ∘ π) ha S.projectedUnitValuation S.δ0 q0 hTwoPos5 S.generatorPencil2 hQuadBounds2 hMaxAtThree
  simp only [auxiliaryExpression, sumLogDerivRatios, Function.comp_apply, p0, p1, p2, hPiThree, hSwap01Zero, hSwap01One, hSwap01FixTwo, hSwap01FixThree] at hK0 hK1
  rw [triple_form_symbol_identity D S.δ0 q0 (-v 0 / v 3),
    triple_form_symbol_identity D S.δ0 q0 (-v 2 / v 3)] at hK1
  have hRatioNeZero6 : -v 1 / v 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hVNeZero4 1)) (hVNeZero4 3)
  have hNegRatioNeZero : -v 0 / v 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hVNeZero4 0)) (hVNeZero4 3)
  have hU := hA.2.2.2 K F D u hu S q0 q hB hQuadBounds2 hq d (-v 1 / v 3) (-v 0 / v 3) hRatioNeZero6 hNegRatioNeZero
  have hBs := triple_form_path_bound D S.projectedUnitValuation S.δ0 q0 hQuadBounds2.bound hRatioNeZero6 hNegRatioNeZero
  have hJetNegExpand : quadraticSymbol D S.δ0 q0 (-v 1 / v 3) (-v 2 / v 3) / v 0 -
      (v 0 * quadraticSymbol D (S.δ d) (q d) (-v 1 / v 3) (-v 0 / v 3) / v 2 ^ 2 +
        logDeriv2 D (v 1 / v 3) * (logDeriv2 D (v 0 / v 1) + logDeriv2 D (v 2 / v 3)) / v 2) =
      (v 0 ^ 2 * quadraticSymbol D S.δ0 q0 (-v 1 / v 3) (-v 0 / v 3) +
          v 2 ^ 2 * quadraticSymbol D S.δ0 q0 (-v 1 / v 3) (-v 2 / v 3) -
          v 2 * v 0 * logDeriv2 D (v 1 / v 3) * (logDeriv2 D (v 2 / v 0) + logDeriv2 D (v 1 / v 3))) /
        (v 0 * v 2 ^ 2) -
      v 0 * (quadraticSymbol D (S.δ d) (q d) (-v 1 / v 3) (-v 0 / v 3) -
        quadraticSymbol D S.δ0 q0 (-v 1 / v 3) (-v 0 / v 3)) / v 2 ^ 2 -
      2 * (v 0 * quadraticSymbol D S.δ0 q0 (-v 1 / v 3) (-v 0 / v 3) / v 2 ^ 2) +
      2 * (logDeriv2 D (v 1 / v 3) * logDeriv2 D (v 1 / v 0) / v 2) := by
    have hVZeroEq2 := hVNeZero4 0
    have hV1NeZero := hVNeZero4 1
    have hV2NeZero := hVNeZero4 2
    have hThreeNeZero2 := hVNeZero4 3
    rw [block_vector_quotient D (hVNeZero4 1) (hVNeZero4 3), block_vector_quotient D (hVNeZero4 0) (hVNeZero4 1),
      block_vector_quotient D (hVNeZero4 2) (hVNeZero4 3), block_vector_quotient D (hVNeZero4 2) (hVNeZero4 0),
      block_vector_quotient D (hVNeZero4 1) (hVNeZero4 0)]
    field_simp
    ring
  rw [hJetNegExpand, hRatioNeZero7]
  set s1 := size D S.projectedUnitValuation S.δ0 (v 0 / v 3) (v 1 / v 3) with hs1
  set s2 := size D S.projectedUnitValuation S.δ0 (v 2 / v 3) (v 1 / v 3) with hSizeLe36
  set sizeVal := size D S.projectedUnitValuation S.δ0 (-v 1 / v 3) (-v 0 / v 3) with hYPowBound
  set Y := max (max s1 s2) (max sizeVal (S.projectedUnitValuation (logDeriv2 D (v 1 / v 0)))) with hY
  have hBlockLeS1 : S.projectedUnitValuation (logDeriv2 D (v 1 / v 3)) ≤ s1 := le_max_of_le_right (le_max_right _ _)
  have hBlock13LeY : S.projectedUnitValuation (logDeriv2 D (v 1 / v 3)) ≤ Y := hBlockLeS1.trans (le_max_of_le_left (le_max_left _ _))
  have hComponentLeY : sizeVal ≤ Y := le_max_of_le_right (le_max_left _ _)
  have hBlock10LeY : S.projectedUnitValuation (logDeriv2 D (v 1 / v 0)) ≤ Y := le_max_of_le_right (le_max_right _ _)
  have hG : S.projectedUnitValuation ((v 0 ^ 2 * quadraticSymbol D S.δ0 q0 (-v 1 / v 3) (-v 0 / v 3) +
          v 2 ^ 2 * quadraticSymbol D S.δ0 q0 (-v 1 / v 3) (-v 2 / v 3) -
          v 2 * v 0 * logDeriv2 D (v 1 / v 3) * (logDeriv2 D (v 2 / v 0) + logDeriv2 D (v 1 / v 3))) /
        (v 0 * v 2 ^ 2) -
      v 0 * (quadraticSymbol D (S.δ d) (q d) (-v 1 / v 3) (-v 0 / v 3) -
        quadraticSymbol D S.δ0 q0 (-v 1 / v 3) (-v 0 / v 3)) / v 2 ^ 2 -
      2 * (v 0 * quadraticSymbol D S.δ0 q0 (-v 1 / v 3) (-v 0 / v 3) / v 2 ^ 2) +
      2 * (logDeriv2 D (v 1 / v 3) * logDeriv2 D (v 1 / v 0) / v 2)) ≤ S.projectedUnitValuation 2 * (Y ^ 2 / T) := by
    refine Valuation.map_add_le _ (Valuation.map_sub_le _ (Valuation.map_sub_le _ ?_ ?_) ?_) ?_
    · have hM : max (max (S.projectedUnitValuation (v 0) * s1) (S.projectedUnitValuation (v 2) * s2))
          (S.projectedUnitValuation (v 3 * logDeriv2 D (v 1 / v 3))) ≤ T * Y := by
        rw [map_mul, hRatioNeZero7, h2', hValThreeEqNorm]
        refine max_le (max_le ?_ ?_) ?_
        · exact mul_le_mul_right (le_max_of_le_left (le_max_left _ _)) T
        · exact mul_le_mul_right (le_max_of_le_left (le_max_right _ _)) T
        · exact mul_le_mul_right hBlock13LeY T
      rw [map_div₀, map_mul, map_pow, hRatioNeZero7, h2']
      calc _ ≤ S.projectedUnitValuation 2 * (T * Y) ^ 2 / (T * T ^ 2) :=
            div_le_div_of_nonneg_right (hK1.trans (mul_le_mul_right
              (pow_le_pow_left₀ zero_le hM 2) _)) zero_le
        _ = S.projectedUnitValuation 2 * (Y ^ 2 / T) := by field_simp; try ring
    · rw [map_div₀, map_mul, map_pow, hRatioNeZero7, h2']
      calc _ ≤ T * (S.projectedUnitValuation 2 * Y ^ 2) / T ^ 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_right (hU.trans (mul_le_mul_right
              (pow_le_pow_left₀ zero_le hComponentLeY 2) _)) T) zero_le
        _ = S.projectedUnitValuation 2 * (Y ^ 2 / T) := by field_simp; try ring
    · rw [map_mul, map_div₀, map_mul, map_pow, hRatioNeZero7, h2']
      calc _ ≤ S.projectedUnitValuation 2 * (T * Y ^ 2 / T ^ 2) :=
            mul_le_mul_right (div_le_div_of_nonneg_right (mul_le_mul_right
              (hBs.trans (pow_le_pow_left₀ zero_le hComponentLeY 2)) T) zero_le) _
        _ = S.projectedUnitValuation 2 * (Y ^ 2 / T) := by field_simp; try ring
    · rw [map_mul, map_div₀, map_mul, h2']
      calc _ ≤ S.projectedUnitValuation 2 * (Y * Y / T) :=
            mul_le_mul_right (div_le_div_of_nonneg_right (mul_le_mul' hBlock13LeY hBlock10LeY) zero_le) _
        _ = S.projectedUnitValuation 2 * (Y ^ 2 / T) := by rw [sq]
  refine le_trans (pow_le_pow_left₀ zero_le (div_le_div_of_nonneg_right
    (mul_le_mul_right (pow_le_pow_left₀ zero_le hG 7) _) zero_le) 7) ?_
  have hPowEq : (S.projectedUnitValuation (∏ i, v i) ^ 2 * (S.projectedUnitValuation 2 * (Y ^ 2 / T)) ^ 7 / T) ^ 7 =
      S.projectedUnitValuation 2 ^ 49 * (S.projectedUnitValuation (∏ i, v i) ^ 2 * (Y ^ 2 / T) ^ 7 / T) ^ 7 := by field_simp; try ring
  rw [hPowEq]
  refine mul_le_mul_right ?_ _
  set jetFirst := halfSymbol D S.δ0 (v 0 / v 3) (v 1 / v 3) with hJ1
  set jetSecond := halfSymbol D S.δ0 (v 2 / v 3) (v 1 / v 3) with hJ2
  have hpp := tuple_ratio_perm_bound D S.projectedUnitValuation v hVNeZero4
  obtain ⟨ρ, hρ, hPermLt⟩ := hExistsPermLt
  have hBlockBound := matched_tuple_block_bound D S.projectedUnitValuation v hVNeZero4 ρ hρ _ hPermLt
  have hTotalRadiusPerm : ∀ π' : Perm (Fin 4), pairingGrowth D S.projectedUnitValuation S.δ0 (v ∘ π') = pairingGrowth D S.projectedUnitValuation S.δ0 v := hReductionV.2.1
  have hNegPowSeven : ∀ x : F, (-x) ^ 7 = -x ^ 7 := fun x => Odd.neg_pow ⟨3, by norm_num⟩ x
  have hBudgetPerm : pairValuationSup D S.projectedUnitValuation v ^ 14 ≤ pairingGrowth D S.projectedUnitValuation S.δ0 v ∧
      ((S.projectedUnitValuation ((∏ i, v i) * jetFirst ^ 7) / T ^ 4) ^ 14 ≤ pairingGrowth D S.projectedUnitValuation S.δ0 v ∨
        (S.projectedUnitValuation ((∏ i, v i) * jetSecond ^ 7) / T ^ 4) ^ 14 ≤ pairingGrowth D S.projectedUnitValuation S.δ0 v) := by
    rcases hBlockBound with hDataZ | hDataZ | hDataZ
    ·
      have hs : S.projectedUnitValuation (v 0 + v 1) = T := by
        refine le_antisymm ((Valuation.map_add _ _ _).trans (max_le (le_of_eq hRatioNeZero7) hv1)) ?_
        by_contra hlt
        rw [not_le] at hlt
        have hVOneT : S.projectedUnitValuation (v 1) = T := by
          by_contra hNonzero
          have hValOneLt : S.projectedUnitValuation (v 1) < S.projectedUnitValuation (v 0) := by rw [hRatioNeZero7]; exact lt_of_le_of_ne hv1 hNonzero
          rw [Valuation.map_add_eq_of_lt_left S.projectedUnitValuation hValOneLt, hRatioNeZero7] at hlt
          exact lt_irrefl _ hlt
        apply hControlled11 0
        have hFineEq : permutePairing 0 v = v := by funext j; simp [permutePairing]
        rw [hFineEq]
        refine ⟨?_, by rw [hVOneT]; exact hlt, by rw [hValThreeEqNorm]; exact hlt⟩
        unfold ArithmeticCore.DiophantineExamples.pairValuationMax; exact max_lt hDataZ.1 hDataZ.2
      obtain ⟨hep, hjk⟩ := tuple_bound_of_scale_invariance hS D v hWitness S.projectedUnitValuation S.δ0 q0 hTwoPos5 S.generatorPencil2 hQuadBounds2
        (by unfold ArithmeticCore.DiophantineExamples.pairValuationMax; exact max_lt hDataZ.1 hDataZ.2) hRatioNeZero7 hs
        (by rw [h2', hValThreeEqNorm, max_self])
      refine ⟨hep, Or.inr ?_⟩
      have e : normalizedRankWeight D S.projectedUnitValuation S.δ0 v = S.projectedUnitValuation ((∏ i, v i) * jetSecond ^ 7) / T ^ 4 := by
        unfold normalizedRankWeight
        rw [rank_index_expansion, hNegPowSeven, mul_neg, Valuation.map_neg]
      rw [← e]; exact hjk
    ·
      have s0 : Equiv.swap (1 : Fin 4) 2 0 = 0 := by
        simp only [Equiv.swap_apply_def]; try simp
      have s1' : Equiv.swap (1 : Fin 4) 2 1 = 2 := by
        simp only [Equiv.swap_apply_def]; try simp
      have s2' : Equiv.swap (1 : Fin 4) 2 2 = 1 := by
        simp only [Equiv.swap_apply_def]; try simp
      have hSwapThree5 : Equiv.swap (1 : Fin 4) 2 3 = 3 := by
        simp only [Equiv.swap_apply_def]; try simp
      have hs : S.projectedUnitValuation (v 0 + v 2) = T := by
        refine le_antisymm ((Valuation.map_add _ _ _).trans (max_le (le_of_eq hRatioNeZero7)
          (le_of_eq h2'))) ?_
        by_contra hlt
        rw [not_le] at hlt
        apply hControlled11 1
        have hFineEq : permutePairing 1 v = v ∘ ⇑(Equiv.swap (1 : Fin 4) 2) := rfl
        rw [hFineEq]
        refine ⟨?_, ?_, ?_⟩
        · unfold ArithmeticCore.DiophantineExamples.pairValuationMax
          rw [tuple_ratio_block_bound, tuple_ratio_block_bound, tuple_pair_ratio_bound, s0, s1', s2', hSwapThree5]
          exact max_lt hDataZ.1 hDataZ.2
        · simp only [Function.comp_apply, s0, s1']; rw [h2']; exact hlt
        · simp only [Function.comp_apply, s0, s1', hSwapThree5]; rw [hValThreeEqNorm]; exact hlt
      obtain ⟨hep, hjk⟩ := tuple_bound_of_scale_invariance hS D (v ∘ π) ha S.projectedUnitValuation S.δ0 q0 hTwoPos5 S.generatorPencil2 hQuadBounds2
        (by
          unfold ArithmeticCore.DiophantineExamples.pairValuationMax
          rw [tuple_ratio_block_bound, tuple_ratio_block_bound, tuple_pair_ratio_bound, p0, p1, p2, hPiThree,
            hpp 2 0]
          exact max_lt hDataZ.1 hDataZ.2)
        (by rw [tuple_size_invariant_under_perm, Function.comp_apply, p0]; exact h2')
        (by simp only [Function.comp_apply, p0, p1]; rw [tuple_size_invariant_under_perm, add_comm]; exact hs)
        (by simp only [Function.comp_apply, p2, hPiThree]; rw [tuple_size_invariant_under_perm, hValThreeEqNorm]
            exact max_eq_right hv1)
      rw [tuple_pair_ratio_bound, hTotalRadiusPerm] at hep
      rw [hTotalRadiusPerm] at hjk
      refine ⟨hep, Or.inl ?_⟩
      have e : normalizedRankWeight D S.projectedUnitValuation S.δ0 (v ∘ π) = S.projectedUnitValuation ((∏ i, v i) * jetFirst ^ 7) / T ^ 4 := by
        unfold normalizedRankWeight
        simp only [Function.comp_apply, p1, p2, hPiThree]
        rw [tuple_size_invariant_under_perm, Equiv.prod_comp π v]
      rw [← e]; exact hjk
    ·
      have s0 : Equiv.swap (1 : Fin 4) 3 0 = 0 := by
        simp only [Equiv.swap_apply_def]; try simp
      have s1' : Equiv.swap (1 : Fin 4) 3 1 = 3 := by
        simp only [Equiv.swap_apply_def]; try simp
      have s2' : Equiv.swap (1 : Fin 4) 3 2 = 2 := by
        simp only [Equiv.swap_apply_def]; try simp
      have hSwapThree5 : Equiv.swap (1 : Fin 4) 3 3 = 1 := by
        simp only [Equiv.swap_apply_def]; try simp
      have hSum12 : v 1 + v 2 = -(v 0 + v 3) := by linear_combination hsum
      have hs : S.projectedUnitValuation (v 0 + v 3) = T := by
        refine le_antisymm ((Valuation.map_add _ _ _).trans (max_le (le_of_eq hRatioNeZero7)
          (le_of_eq hValThreeEqNorm))) ?_
        by_contra hlt
        rw [not_le] at hlt
        have hVOneT : S.projectedUnitValuation (v 1) = T := by
          by_contra hNonzero
          have hValOneLt : S.projectedUnitValuation (v 1) < S.projectedUnitValuation (v 2) := by rw [h2']; exact lt_of_le_of_ne hv1 hNonzero
          have := Valuation.map_add_eq_of_lt_right S.projectedUnitValuation hValOneLt
          rw [hSum12, Valuation.map_neg, h2'] at this
          rw [this] at hlt
          exact lt_irrefl _ hlt
        apply hControlled11 2
        have hFineEq : permutePairing 2 v = v ∘ ⇑(Equiv.swap (1 : Fin 4) 3) := rfl
        rw [hFineEq]
        refine ⟨?_, ?_, ?_⟩
        · unfold ArithmeticCore.DiophantineExamples.pairValuationMax
          rw [tuple_ratio_block_bound, tuple_ratio_block_bound, tuple_pair_ratio_bound, s0, s1', s2', hSwapThree5,
            hpp 2 1]
          exact max_lt hDataZ.1 hDataZ.2
        · simp only [Function.comp_apply, s0, s1']; rw [hValThreeEqNorm]; exact hlt
        · simp only [Function.comp_apply, s0, s1', hSwapThree5]; rw [hVOneT]; exact hlt
      have hs' : S.projectedUnitValuation (v 2 + v 1) = T := by
        rw [add_comm, hSum12, Valuation.map_neg, hs]
      obtain ⟨hep, hjk⟩ := tuple_bound_of_scale_invariance hS D (v ∘ Equiv.swap 0 2)
        (matched_basic_ratio_nonzero D hWitness _) S.projectedUnitValuation S.δ0 q0 hTwoPos5 S.generatorPencil2 hQuadBounds2
        (by
          unfold ArithmeticCore.DiophantineExamples.pairValuationMax
          rw [tuple_ratio_block_bound, tuple_ratio_block_bound, tuple_pair_ratio_bound, hSwapAtZero, hSwap02FixOne, main_assembly3, hSwapAtThree,
            hpp 2 1]
          exact max_lt hDataZ.2 hDataZ.1)
        (by rw [tuple_size_invariant_under_perm, Function.comp_apply, hSwapAtZero]; exact h2')
        (by simp only [Function.comp_apply, hSwapAtZero, hSwap02FixOne]; rw [tuple_size_invariant_under_perm]; exact hs')
        (by simp only [Function.comp_apply, main_assembly3, hSwapAtThree]; rw [tuple_size_invariant_under_perm, hRatioNeZero7, hValThreeEqNorm, max_self])
      rw [tuple_pair_ratio_bound, hTotalRadiusPerm] at hep
      rw [hTotalRadiusPerm] at hjk
      refine ⟨hep, Or.inl ?_⟩
      have e : normalizedRankWeight D S.projectedUnitValuation S.δ0 (v ∘ Equiv.swap 0 2) = S.projectedUnitValuation ((∏ i, v i) * jetFirst ^ 7) / T ^ 4 := by
        unfold normalizedRankWeight
        simp only [Function.comp_apply, hSwap02FixOne, main_assembly3, hSwapAtThree]
        rw [tuple_size_invariant_under_perm, Equiv.prod_comp, rank_index_expansion, hNegPowSeven, mul_neg,
          Valuation.map_neg]
      rw [← e]; exact hjk
  obtain ⟨hep, hjk⟩ := hBudgetPerm
  have hVZeroEq2 := hVNeZero4 0
  have hProdSqFactor : ∀ (i j : Fin 4) (c : F), (∏ k, v k) ^ 2 = (v i * v j) ^ 2 * v 0 ^ 4 * c →
      S.projectedUnitValuation c ≤ 1 → (S.projectedUnitValuation (∏ i, v i) ^ 2 * (S.projectedUnitValuation (logDeriv2 D (v i / v j)) ^ 2 / T) ^ 7 / T) ^ 7 ≤
        pairingGrowth D S.projectedUnitValuation S.δ0 v := fun i j c hp hc =>
    nu_bound_of_first_value S.projectedUnitValuation v hVZeroEq2 T hRatioNeZero7 i j _ c _ hp hc (le_trans (pow_le_pow_left₀ zero_le
      (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.projectedUnitValuation v c.1 c.2)
        (Finset.mem_univ (i, j))) 14) hep)
  have hsq : ∀ x : F, S.projectedUnitValuation x ≤ 1 → S.projectedUnitValuation (x ^ 2) ≤ 1 := fun x hx => by
    rw [map_pow]; exact pow_le_one₀ zero_le hx
  have hProdSq13 := hProdSqFactor 1 3 ((v 2 / v 0) ^ 2) (by rw [Fin.prod_univ_four]; field_simp; try ring)
    (hsq _ (by rw [map_div₀, h2', hRatioNeZero7, div_self hTNeZero]))
  have hPair03Estimate := hProdSqFactor 0 3 ((v 1 * v 2 / v 0 ^ 2) ^ 2) (by rw [Fin.prod_univ_four]; field_simp; try ring)
    (hsq _ (by
      rw [map_div₀, map_mul, map_pow, h2', hRatioNeZero7, div_le_one₀ (lt_of_le_of_ne zero_le
        (Ne.symm (pow_ne_zero 2 hTNeZero)))]
      exact (mul_le_mul_left hv1 T).trans (le_of_eq (sq T).symm)))
  have hProdSq23 := hProdSqFactor 2 3 ((v 1 / v 0) ^ 2) (by rw [Fin.prod_univ_four]; field_simp; try ring)
    (hsq _ (by rw [map_div₀, hRatioNeZero7, div_le_one₀ hTPos]; exact hv1))
  have hProdSq10 := hProdSqFactor 1 0 ((v 2 * v 3 / v 0 ^ 2) ^ 2) (by rw [Fin.prod_univ_four]; field_simp; try ring)
    (hsq _ (by rw [map_div₀, map_mul, map_pow, h2', hValThreeEqNorm, hRatioNeZero7, ← sq,
      div_self (pow_ne_zero 2 hTNeZero)]))
  have hTotalBoundA := nested_seventh_bound_of_le (S.projectedUnitValuation (∏ i, v i)) T (pairingGrowth D S.projectedUnitValuation S.δ0 v)
  have hTotalBoundB := nested_seventh_bound_max (S.projectedUnitValuation (∏ i, v i)) T (pairingGrowth D S.projectedUnitValuation S.δ0 v)
  have hCombBound : S.projectedUnitValuation (v 0 * jetFirst + v 2 * jetSecond) ≤ S.projectedUnitValuation (v 3 * logDeriv2 D (v 1 / v 3)) := hK0
  have hAuxLeMax : S.projectedUnitValuation jetFirst ≤ max (S.projectedUnitValuation jetSecond) (S.projectedUnitValuation (logDeriv2 D (v 1 / v 3))) := by
    have h : S.projectedUnitValuation (v 0 * jetFirst) ≤ max (S.projectedUnitValuation (v 3 * logDeriv2 D (v 1 / v 3))) (S.projectedUnitValuation (v 2 * jetSecond)) := by
      rw [show v 0 * jetFirst = (v 0 * jetFirst + v 2 * jetSecond) - v 2 * jetSecond by ring]
      exact (Valuation.map_sub _ _ _).trans (max_le_max hCombBound le_rfl)
    rw [map_mul, map_mul, map_mul, hRatioNeZero7, h2', hValThreeEqNorm] at h
    have h' := h.trans (max_le (mul_le_mul_right (le_max_right _ _) T)
      (mul_le_mul_right (le_max_left _ _) T))
    exact (mul_le_mul_iff_right₀ hTPos).mp h'
  have hAuxLeMaxAlt : S.projectedUnitValuation jetSecond ≤ max (S.projectedUnitValuation jetFirst) (S.projectedUnitValuation (logDeriv2 D (v 1 / v 3))) := by
    have h : S.projectedUnitValuation (v 2 * jetSecond) ≤ max (S.projectedUnitValuation (v 3 * logDeriv2 D (v 1 / v 3))) (S.projectedUnitValuation (v 0 * jetFirst)) := by
      rw [show v 2 * jetSecond = (v 0 * jetFirst + v 2 * jetSecond) - v 0 * jetFirst by ring]
      exact (Valuation.map_sub _ _ _).trans (max_le_max hCombBound le_rfl)
    rw [map_mul, map_mul, map_mul, hRatioNeZero7, h2', hValThreeEqNorm] at h
    have h' := h.trans (max_le (mul_le_mul_right (le_max_right _ _) T)
      (mul_le_mul_right (le_max_left _ _) T))
    exact (mul_le_mul_iff_right₀ hTPos).mp h'
  have hPowBoundPair : (S.projectedUnitValuation (∏ i, v i) ^ 2 * (S.projectedUnitValuation jetFirst ^ 2 / T) ^ 7 / T) ^ 7 ≤ pairingGrowth D S.projectedUnitValuation S.δ0 v ∧
      (S.projectedUnitValuation (∏ i, v i) ^ 2 * (S.projectedUnitValuation jetSecond ^ 2 / T) ^ 7 / T) ^ 7 ≤ pairingGrowth D S.projectedUnitValuation S.δ0 v := by
    rcases hjk with h | h
    · have g1 := nu_comparison_of_first_value S.projectedUnitValuation v hVZeroEq2 T hRatioNeZero7 jetFirst _ h
      exact ⟨g1, hTotalBoundA _ _ hAuxLeMaxAlt (hTotalBoundB _ _ g1 hProdSq13)⟩
    · have g2 := nu_comparison_of_first_value S.projectedUnitValuation v hVZeroEq2 T hRatioNeZero7 jetSecond _ h
      exact ⟨hTotalBoundA _ _ hAuxLeMax (hTotalBoundB _ _ g2 hProdSq13), g2⟩
  have hPowBoundS1 : (S.projectedUnitValuation (∏ i, v i) ^ 2 * (s1 ^ 2 / T) ^ 7 / T) ^ 7 ≤ pairingGrowth D S.projectedUnitValuation S.δ0 v :=
    hTotalBoundB _ _ hPowBoundPair.1 (hTotalBoundB _ _ hPair03Estimate hProdSq13)
  have equalityExponent_pair : (S.projectedUnitValuation (∏ i, v i) ^ 2 * (s2 ^ 2 / T) ^ 7 / T) ^ 7 ≤ pairingGrowth D S.projectedUnitValuation S.δ0 v :=
    hTotalBoundB _ _ hPowBoundPair.2 (hTotalBoundB _ _ hProdSq23 hProdSq13)
  have hProdPowLeRadius : (S.projectedUnitValuation (∏ i, v i) ^ 2 * (sizeVal ^ 2 / T) ^ 7 / T) ^ 7 ≤ pairingGrowth D S.projectedUnitValuation S.δ0 v := by
    have tripleFormPairSumDefect : sizeVal = max (S.projectedUnitValuation (halfSymbol D S.δ0 (-(v 1 / v 3)) (-(v 0 / v 3))))
        (max (S.projectedUnitValuation (logDeriv2 D (v 1 / v 3))) (S.projectedUnitValuation (logDeriv2 D (v 0 / v 3)))) := by
      rw [hYPowBound]; unfold size
      rw [neg_div, neg_div, block_vector_neg_invariant2, block_vector_neg_invariant2]
    have hj := path_symbol_valuation_bound D S.projectedUnitValuation S.δ0 S.generatorPencil2 hTwoValNeZero (div_ne_zero (hVNeZero4 1) (hVNeZero4 3))
      (div_ne_zero (hVNeZero4 0) (hVNeZero4 3))
    rw [rank_index_expansion D S.δ0 (v 0 / v 3) (v 1 / v 3), Valuation.map_neg] at hj
    rw [tripleFormPairSumDefect]
    exact hTotalBoundB _ _ (hTotalBoundA _ _ hj (hTotalBoundB _ _ hPowBoundPair.1 (hTotalBoundB _ _ hProdSq13 hPair03Estimate))) (hTotalBoundB _ _ hProdSq13 hPair03Estimate)
  exact hTotalBoundB _ _ (hTotalBoundB _ _ hPowBoundS1 equalityExponent_pair) (hTotalBoundB _ _ hProdPowLeRadius hProdSq10)

theorem block_identity_under_perm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (σ : Perm (Fin 4)) (hu : NondegenerateSolution D u) : NondegenerateSolution D (u ∘ σ) where
  eq := by rw [← hu.eq]; exact Equiv.sum_comp σ u
  ne i := hu.ne (σ i)
  off i j h := hu.off (σ i) (σ j) fun e => h (σ.injective e)
  exists_nondegenerate_index := by
    obtain ⟨i, j, h⟩ := hu.exists_nondegenerate_index
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem path_bound_under_perm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : IsApproximateDerivation2 2 w δ) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0)
    (h2 : (2 : F) ≠ 0) : w (halfSymbol D δ (-g) h) ≤ max (w (halfSymbol D δ g h)) (w (logDeriv2 D h)) := by
  have h0 : δ 0 = 0 := by simpa using hδ.add 0 0
  have he : w (δ (-g) + δ g) ≤ w 2 * w g := by
    have e : δ (-g) + δ g = -(δ (g + -g) - δ g - δ (-g)) := by rw [add_neg_cancel, h0]; ring
    rw [e, Valuation.map_neg]
    have := hδ.add g (-g)
    simpa only [Valuation.map_neg, max_self, Nat.cast_ofNat] using this
  have key : halfSymbol D δ (-g) h = halfSymbol D δ g h + (-(δ (-g) + δ g) / (2 * g)) * logDeriv2 D h := by
    simp only [halfSymbol, symbol, logDeriv2, map_neg]
    field_simp
    ring
  rw [key]
  refine (Valuation.map_add _ _ _).trans (max_le_max le_rfl ?_)
  rw [map_mul, map_div₀, Valuation.map_neg, map_mul]
  apply mul_le_of_le_one_left'
  have hNonzero : w 2 * w g ≠ 0 :=
    mul_ne_zero ((Valuation.ne_zero_iff _).mpr h2) ((Valuation.ne_zero_iff _).mpr hg)
  rw [div_le_one₀ (zero_lt_iff.mpr hNonzero)]
  exact he

theorem div_le_div_of_ne_zero {a b c : Γ} (hc : c ≠ 0) (h : a ≤ b) : a / c ≤ b / c :=
  (div_le_div_iff₀ (zero_lt_iff.mpr hc) (zero_lt_iff.mpr hc)).mpr (by gcongr)

theorem seventh_power_ratio_mono (P x t t' : Γ) (hx : x ≠ 0) (h : t ≤ t') :
    (P ^ 2 * t ^ 14 / x ^ 8) ^ 7 ≤ (P ^ 2 * t' ^ 14 / x ^ 8) ^ 7 :=
  pow_le_pow_left' (div_le_div_of_ne_zero (pow_ne_zero 8 hx) (by gcongr)) 7

theorem scaled_fourteenth_power_le_sq (P a x N : Γ) (hx : x ≠ 0) (hXLeN : x ≤ N) :
    P ^ 2 * (a * x) ^ 14 / x ^ 8 ≤ (P * a ^ 7 * N ^ 3) ^ 2 := by
  have e : P ^ 2 * (a * x) ^ 14 / x ^ 8 = (P * a ^ 7 * x ^ 3) ^ 2 := by field_simp
  rw [e]; gcongr

theorem two_scale_max_estimate (x y s o N : Γ) (hx : x ≠ 0) (hy : y ≠ 0) (hsx : s ≤ x) (hsy : s ≤ y)
    (hN : (N = x ∧ y ≤ x) ∨ (N = y ∧ x ≤ y)) :
    (x * x * y * y) ^ 2 * (s / y * o) ^ 14 / x ^ 8 ≤
      (s / N) ^ 7 * (x * y * o ^ 7 / N ^ 2) ^ 2 / (min x y / N) ^ 5 := by
  rcases hN with ⟨rfl, hyx⟩ | ⟨rfl, hxy⟩
  · rw [min_eq_right hyx]
    have e : (N * N * y * y) ^ 2 * (s / y * o) ^ 14 / N ^ 8 =
        (s / N) ^ 7 * (N * y * o ^ 7 / N ^ 2) ^ 2 / (y / N) ^ 5 * (s / y) ^ 7 := by
      field_simp
    rw [e]
    apply mul_le_of_le_one_right'
    apply pow_le_one'
    exact (div_le_one₀ (zero_lt_iff.mpr hy)).mpr hsy
  · rw [min_eq_left hxy]
    have e : (x * x * N * N) ^ 2 * (s / N * o) ^ 14 / x ^ 8 =
        (s / N) ^ 7 * (x * N * o ^ 7 / N ^ 2) ^ 2 / (x / N) ^ 5 * ((s / x) * (s / N) ^ 6) := by
      field_simp
    rw [e]
    apply mul_le_of_le_one_right'
    apply mul_le_one'
    · exact (div_le_one₀ (zero_lt_iff.mpr hx)).mpr hsx
    · apply pow_le_one'
      exact (div_le_one₀ (zero_lt_iff.mpr hy)).mpr hsy

theorem fourteenth_ratio_eq_sq (x y t : Γ) (hx : x ≠ 0) :
    (x * x * y * y) ^ 2 * t ^ 14 / x ^ 8 = (y * y * t ^ 7 / x ^ 2) ^ 2 := by
  field_simp

theorem scaled_ratio_bound_of_le (x y t : Γ) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≤ y) :
    (x * x * y * y) ^ 2 * (x / y * t) ^ 14 / x ^ 8 ≤ (x * x * t ^ 7 / y ^ 2) ^ 2 := by
  have e : (x * x * y * y) ^ 2 * (x / y * t) ^ 14 / x ^ 8 =
      (x * x * t ^ 7 / y ^ 2) ^ 2 * (x / y) ^ 6 := by
    field_simp
  rw [e]
  apply mul_le_of_le_one_right'
  apply pow_le_one'
  exact (div_le_one₀ (zero_lt_iff.mpr hy)).mpr hxy

theorem matched_scaled_ratio_bound (hA : LocalSymbolBounds) (hS : RadiusProperties) (hN : AdmissibleValueEstimates) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : NondegenerateSolution D u) (S : DirectionalValuationSystem 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, IsDerivativeControlParameter2 S t) (hQuadBounds2 : QuadraticCorrectionBounds S.projectedUnitValuation S.δ0 q0) (hq : ∀ d, QuadraticCorrectionBounds (S.w d) (S.δ d) (q d))
    (d : S.Dir) (σ : Perm (Fin 4)) (hσ : σ 0 = 0)
    (h1 : LocalConfiguration D (S.w d) (u ∘ σ)) (hControlled11 : LocalConfiguration D S.projectedUnitValuation (u ∘ σ)) :
    nu2 S.projectedUnitValuation u ((hAConditions D S.δ0 q0 (u ∘ σ) / (u ∘ σ) 0) - (hAConditions D (S.δ d) (q d) (u ∘ σ) / (u ∘ σ) 0)) ≤ S.projectedUnitValuation 2 ^ 49 * pairingGrowth D S.projectedUnitValuation S.δ0 u := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hTwoNeZero9 : (2 : F) ≠ 0 := two_ne_zero
  have hWitness : NondegenerateSolution D (u ∘ σ) := block_identity_under_perm D u σ hu
  have h2 : S.projectedUnitValuation 2 < 1 := by simpa using S.small
  have hBudgetPerm : pairingGrowth D S.projectedUnitValuation S.δ0 u = localValuationBound D S.projectedUnitValuation S.δ0 (u ∘ σ) := by
    rw [← (hS K F D u hu S.projectedUnitValuation S.δ0 q0 h2 S.generatorPencil2 hQuadBounds2).2.1 σ]
    exact (hS K F D (u ∘ σ) hWitness S.projectedUnitValuation S.δ0 q0 h2 S.generatorPencil2 hQuadBounds2).2.2 hControlled11.1
  have hDirSpec := hA.2.2.2 K F D u hu S q0 q hB hQuadBounds2 hq d
  have hProdPerm2 : ∏ i, u i = ∏ i, (u ∘ σ) i := (Equiv.prod_comp σ u).symm
  have hu0 : u 0 = (u ∘ σ) 0 := by simp [hσ]
  have hap := S.generatorPencil2
  rw [hBudgetPerm]
  unfold nu2
  rw [hProdPerm2, hu0]
  clear hProdPerm2 hu0 hBudgetPerm h1
  generalize u ∘ σ = v at hWitness hControlled11 ⊢
  obtain ⟨hnn, hs1, hSizeLe37⟩ := hControlled11
  have hNonzero : ∀ i, v i ≠ 0 := hWitness.ne
  have hVZeroEq2 := hNonzero 0
  have hv1 := hNonzero 1
  have hThreeNeZero2 := hNonzero 3
  have hw : ∀ i, S.projectedUnitValuation (v i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).mpr (hNonzero i)
  have hSumNeZero4 : v 0 + v 1 ≠ 0 := hWitness.off 0 1 (by decide)
  have hsum : v 2 = -(v 0 + v 1) - v 3 := by
    have := hWitness.eq
    rw [Fin.sum_univ_four] at this
    linear_combination this
  have hx : S.projectedUnitValuation (v 1) = S.projectedUnitValuation (v 0) := by
    have e : v 0 = (v 0 + v 1) + -v 1 := by ring
    rw [e, Valuation.map_add_eq_of_lt_right _ (by rwa [Valuation.map_neg]), Valuation.map_neg]
  have hy : S.projectedUnitValuation (v 3) = S.projectedUnitValuation (v 2) := by
    rw [hsum, sub_eq_add_neg,
      Valuation.map_add_eq_of_lt_right _ (by rwa [Valuation.map_neg, Valuation.map_neg]),
      Valuation.map_neg]
  have hRatioNeZero5 : (v 0 + v 1) / v 3 ≠ 0 := div_ne_zero hSumNeZero4 (hNonzero 3)
  have hU : -v 1 / v 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hNonzero 1)) (hNonzero 3)
  have hwb : S.projectedUnitValuation ((v 0 + v 1) / v 3) = S.projectedUnitValuation (v 0 + v 1) / S.projectedUnitValuation (v 2) := by rw [map_div₀, hy]
  have hb1 : S.projectedUnitValuation ((v 0 + v 1) / v 3) < 1 := by
    rw [map_div₀, div_lt_one₀ (zero_lt_iff.mpr (hw 3))]; exact hSizeLe37
  have h1b : S.projectedUnitValuation (1 + (v 0 + v 1) / v 3) = 1 := Valuation.map_one_add_of_lt _ hb1
  have hX : hAConditions D S.δ0 q0 v / v 0 - hAConditions D (S.δ d) (q d) v / v 0 =
      ((v 0 + v 1) / v 3) ^ 2 * (quadraticSymbol D S.δ0 q0 (-v 1 / v 3) ((v 0 + v 1) / v 3) -
        quadraticSymbol D (S.δ d) (q d) (-v 1 / v 3) ((v 0 + v 1) / v 3)) /
        ((1 + (v 0 + v 1) / v 3) ^ 2 * v 0) := by
    simp only [hAConditions]
    rw [div_div, div_div, ← sub_div]
    congr 1
    ring
  have hΔ := hDirSpec _ _ hU hRatioNeZero5
  rw [Valuation.map_sub_swap] at hΔ
  have hPairSumDiff : S.projectedUnitValuation (hAConditions D S.δ0 q0 v / v 0 - hAConditions D (S.δ d) (q d) v / v 0) ≤
      S.projectedUnitValuation 2 * (S.projectedUnitValuation ((v 0 + v 1) / v 3) *
        size D S.projectedUnitValuation S.δ0 (-v 1 / v 3) ((v 0 + v 1) / v 3)) ^ 2 / S.projectedUnitValuation (v 0) := by
    rw [hX, map_div₀, map_mul, map_mul, map_pow, map_pow, h1b, one_pow, one_mul]
    apply div_le_div_of_ne_zero (hw 0)
    calc S.projectedUnitValuation ((v 0 + v 1) / v 3) ^ 2 * S.projectedUnitValuation (quadraticSymbol D S.δ0 q0 (-v 1 / v 3) ((v 0 + v 1) / v 3) -
          quadraticSymbol D (S.δ d) (q d) (-v 1 / v 3) ((v 0 + v 1) / v 3))
        ≤ S.projectedUnitValuation ((v 0 + v 1) / v 3) ^ 2 *
          (S.projectedUnitValuation 2 * size D S.projectedUnitValuation S.δ0 (-v 1 / v 3) ((v 0 + v 1) / v 3) ^ 2) := by gcongr
      _ = _ := by rw [mul_pow]; exact mul_left_comm _ _ _
  have hom : logDeriv2 D (-(v 1 / v 3)) = logDeriv2 D (v 1 / v 3) := by
    simp only [logDeriv2, map_neg, neg_div_neg_eq]
  have hMulBlockEq : S.projectedUnitValuation ((v 0 + v 1) / v 3) * S.projectedUnitValuation (logDeriv2 D ((v 0 + v 1) / v 3)) =
      S.projectedUnitValuation (D ((v 0 + v 1) / v 3)) := by
    rw [← map_mul]; congr 1; simp only [logDeriv2]
    rw [mul_div_assoc', mul_comm, mul_div_assoc, div_self hRatioNeZero5, mul_one]
  have hjn := path_bound_under_perm D S.projectedUnitValuation S.δ0 S.generatorPencil2 (v 1 / v 3) ((v 0 + v 1) / v 3)
    (div_ne_zero (hNonzero 1) (hNonzero 3)) hRatioNeZero5 hTwoNeZero9
  have hMulSizeBound : S.projectedUnitValuation ((v 0 + v 1) / v 3) * size D S.projectedUnitValuation S.δ0 (-v 1 / v 3) ((v 0 + v 1) / v 3) ≤
      max (S.projectedUnitValuation ((v 0 + v 1) / v 3 * halfSymbol D S.δ0 (v 1 / v 3) ((v 0 + v 1) / v 3)))
        (max (S.projectedUnitValuation ((v 0 + v 1) / v 3 * logDeriv2 D (v 1 / v 3))) (S.projectedUnitValuation (D ((v 0 + v 1) / v 3)))) := by
    have hm : Monotone (fun t : Γ => S.projectedUnitValuation ((v 0 + v 1) / v 3) * t) := fun a b h => by
      dsimp only; gcongr
    rw [size, neg_div, hom, map_mul, map_mul, ← hMulBlockEq]
    refine (hm (max_le_max hjn le_rfl)).trans ?_
    dsimp only
    rw [hm.map_max, hm.map_max, hm.map_max]
    exact max_le (max_le (le_max_left _ _) (le_max_of_le_right (le_max_right _ _)))
      (le_max_of_le_right le_rfl)
  have hValLeMax : ∀ i, S.projectedUnitValuation (v i) ≤ maxCoordValuation S.projectedUnitValuation v := fun i =>
    Finset.le_sup (f := fun i => S.projectedUnitValuation (v i)) (Finset.mem_univ i)
  have hNormNeZero7 : maxCoordValuation S.projectedUnitValuation v ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (hw 0)) (hValLeMax 0))
  have hMaxCases : (maxCoordValuation S.projectedUnitValuation v = S.projectedUnitValuation (v 0) ∧ S.projectedUnitValuation (v 2) ≤ S.projectedUnitValuation (v 0)) ∨
      (maxCoordValuation S.projectedUnitValuation v = S.projectedUnitValuation (v 2) ∧ S.projectedUnitValuation (v 0) ≤ S.projectedUnitValuation (v 2)) := by
    have hMaxLe02 : maxCoordValuation S.projectedUnitValuation v ≤ max (S.projectedUnitValuation (v 0)) (S.projectedUnitValuation (v 2)) := by
      unfold maxCoordValuation; apply Finset.sup_le; intro i _; fin_cases i <;> simp [hx, hy]
    rcases le_total (S.projectedUnitValuation (v 0)) (S.projectedUnitValuation (v 2)) with h | h
    · exact Or.inr ⟨le_antisymm (hMaxLe02.trans (max_eq_right h).le) (hValLeMax 2), h⟩
    · exact Or.inl ⟨le_antisymm (hMaxLe02.trans (max_eq_left h).le) (hValLeMax 0), h⟩
  have hDegreeEq24 : pairMaxRatio S.projectedUnitValuation v = min (S.projectedUnitValuation (v 0)) (S.projectedUnitValuation (v 2)) / maxCoordValuation S.projectedUnitValuation v := by
    unfold pairMaxRatio; rw [hx, hy, max_self, max_self]
  have hDegreeNeZero4 : pairMaxRatio S.projectedUnitValuation v ≠ 0 := by
    rw [hDegreeEq24]; refine div_ne_zero ?_ hNormNeZero7
    rcases min_choice (S.projectedUnitValuation (v 0)) (S.projectedUnitValuation (v 2)) with h | h <;> rw [h] <;> exact hw _
  have hjs : symbolOrMinorSize D S.projectedUnitValuation S.δ0 v = S.projectedUnitValuation ((∏ i, v i) * scaledPairSumHalfSymbol D S.δ0 v ^ 7) * maxCoordValuation S.projectedUnitValuation v ^ 3 := by
    unfold symbolOrMinorSize; rw [ite_eq_left_iff.mpr (fun h => absurd ⟨hnn, hs1, hSizeLe37⟩ h)]
  have hpp : ∀ i j, pp D S.projectedUnitValuation v i j ≤ pairValuationSup D S.projectedUnitValuation v := fun i j => by
    unfold pairValuationSup; exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.projectedUnitValuation v c.1 c.2)
      (Finset.mem_univ (i, j))
  have hRadiusProdBound : (pairValuationSup D S.projectedUnitValuation v * pairValuationMax D S.projectedUnitValuation v) ^ 7 ≤ localValuationBound D S.projectedUnitValuation S.δ0 v := by
    unfold localValuationBound; exact le_max_of_le_left (le_max_left _ _)
  have hZ2 : ((S.projectedUnitValuation (v 0 + v 1) / maxCoordValuation S.projectedUnitValuation v) ^ 7 * pairValuationSup D S.projectedUnitValuation v ^ 2 / pairMaxRatio S.projectedUnitValuation v ^ 5) ^ 7 ≤
      localValuationBound D S.projectedUnitValuation S.δ0 v := by
    unfold localValuationBound; exact le_max_of_le_left (le_max_right _ _)
  have hPow14Bound : symbolOrMinorSize D S.projectedUnitValuation S.δ0 v ^ 14 ≤ localValuationBound D S.projectedUnitValuation S.δ0 v := by
    unfold localValuationBound; exact le_max_of_le_right (le_max_right _ _)
  have hsq : ∀ a, a ≤ pairValuationMax D S.projectedUnitValuation v → (a ^ 2) ^ 7 ≤ localValuationBound D S.projectedUnitValuation S.δ0 v := fun a ha => by
    refine le_trans (pow_le_pow_left' ?_ 7) hRadiusProdBound
    rw [sq]; exact mul_le_mul' (ha.trans hnn.le) ha
  have hP : S.projectedUnitValuation (∏ i, v i) = S.projectedUnitValuation (v 0) * S.projectedUnitValuation (v 0) * S.projectedUnitValuation (v 2) * S.projectedUnitValuation (v 2) := by
    rw [map_prod, Fin.prod_univ_four, hx, hy]
  have hPowBoundSum : (S.projectedUnitValuation (∏ i, v i) ^ 2 * S.projectedUnitValuation ((v 0 + v 1) / v 3 *
      halfSymbol D S.δ0 (v 1 / v 3) ((v 0 + v 1) / v 3)) ^ 14 / S.projectedUnitValuation (v 0) ^ 8) ^ 7 ≤
      localValuationBound D S.projectedUnitValuation S.δ0 v := by
    have e1 : (v 0 + v 1) / v 3 * halfSymbol D S.δ0 (v 1 / v 3) ((v 0 + v 1) / v 3) =
        scaledPairSumHalfSymbol D S.δ0 v * v 1 := by
      have h1 := hNonzero 1
      have h3 := hNonzero 3
      unfold scaledPairSumHalfSymbol; field_simp
    rw [e1, map_mul, hx]
    refine le_trans (pow_le_pow_left' (scaled_fourteenth_power_le_sq _ _ _ _ (hw 0) (hValLeMax 0)) 7) (le_trans ?_ hPow14Bound)
    rw [hjs, map_mul, map_pow, ← pow_mul]
  have hPowBoundBlock : (S.projectedUnitValuation (∏ i, v i) ^ 2 * S.projectedUnitValuation ((v 0 + v 1) / v 3 * logDeriv2 D (v 1 / v 3)) ^ 14 /
      S.projectedUnitValuation (v 0) ^ 8) ^ 7 ≤ localValuationBound D S.projectedUnitValuation S.δ0 v := by
    rw [map_mul, hwb, hP]
    refine le_trans (pow_le_pow_left' (two_scale_max_estimate _ _ _ _ _ (hw 0) (hw 2)
      (by rw [← hx]; exact hs1.le) (by rw [← hy]; exact hSizeLe37.le) hMaxCases) 7) (le_trans ?_ hZ2)
    apply pow_le_pow_left'
    rw [hDegreeEq24]
    apply div_le_div_of_ne_zero (by rw [← hDegreeEq24]; exact pow_ne_zero 5 hDegreeNeZero4)
    have h13 := hpp 1 3
    unfold pp at h13
    rw [map_mul, map_mul, map_pow, hx, hy] at h13
    gcongr
  have hPowBoundDeriv : (S.projectedUnitValuation (∏ i, v i) ^ 2 * S.projectedUnitValuation (D ((v 0 + v 1) / v 3)) ^ 14 /
      S.projectedUnitValuation (v 0) ^ 8) ^ 7 ≤ localValuationBound D S.projectedUnitValuation S.δ0 v := by
    rcases hMaxCases with ⟨hCaseLeft, hyx⟩ | ⟨hValCase, hxy⟩
    · have e2 : v 2 / v 3 = -1 - (v 0 + v 1) / v 3 := by
        rw [hsum, sub_div, div_self hThreeNeZero2]; ring
      have tripleFormPairSumDefect : D (v 2 / v 3) = -D ((v 0 + v 1) / v 3) := by
        rw [e2, map_sub, map_neg, Derivation.map_one_eq_zero, neg_zero, zero_sub]
      have ho : S.projectedUnitValuation (logDeriv2 D (v 2 / v 3)) = S.projectedUnitValuation (D ((v 0 + v 1) / v 3)) := by
        unfold logDeriv2
        rw [map_div₀ S.projectedUnitValuation, tripleFormPairSumDefect, Valuation.map_neg, map_div₀ S.projectedUnitValuation (v 2) (v 3), hy, div_self (hw 2),
          div_one]
      have h23 : pp D S.projectedUnitValuation v 2 3 ≤ pairValuationMax D S.projectedUnitValuation v := le_max_right _ _
      unfold pp at h23
      rw [map_mul, map_mul, map_pow, hy, ho, hCaseLeft] at h23
      rw [hP, fourteenth_ratio_eq_sq _ _ _ (hw 0)]
      exact hsq _ h23
    · have hPowRewrite2 : D ((v 0 + v 1) / v 3) =
          v 1 / v 3 * D (v 0 / v 1) + (v 0 + v 1) / v 3 * logDeriv2 D (v 1 / v 3) := by
        have e : (v 0 + v 1) / v 3 = v 1 / v 3 * (1 + v 0 / v 1) := by
          field_simp; ring
        rw [e, Derivation.leibniz, map_add, Derivation.map_one_eq_zero, zero_add,
          smul_eq_mul, smul_eq_mul]
        unfold logDeriv2; field_simp
      have hle := Valuation.map_add S.projectedUnitValuation (v 1 / v 3 * D (v 0 / v 1))
        ((v 0 + v 1) / v 3 * logDeriv2 D (v 1 / v 3))
      rw [← hPowRewrite2] at hle
      refine le_trans (seventh_power_ratio_mono _ _ _ _ (hw 0) hle) ?_
      rcases max_choice (S.projectedUnitValuation (v 1 / v 3 * D (v 0 / v 1)))
        (S.projectedUnitValuation ((v 0 + v 1) / v 3 * logDeriv2 D (v 1 / v 3))) with hc | hc <;> rw [hc]
      · have ho : S.projectedUnitValuation (logDeriv2 D (v 0 / v 1)) = S.projectedUnitValuation (D (v 0 / v 1)) := by
          unfold logDeriv2
          rw [map_div₀ S.projectedUnitValuation (D (v 0 / v 1)) (v 0 / v 1), map_div₀ S.projectedUnitValuation (v 0) (v 1), hx,
            div_self (hw 0), div_one]
        have hPairLeMax2 : pp D S.projectedUnitValuation v 0 1 ≤ pairValuationMax D S.projectedUnitValuation v := le_max_left _ _
        unfold pp at hPairLeMax2
        rw [map_mul, map_mul, map_pow, hx, ho, hValCase] at hPairLeMax2
        rw [map_mul, map_div₀ S.projectedUnitValuation (v 1) (v 3), hx, hy, hP]
        exact le_trans (pow_le_pow_left' (scaled_ratio_bound_of_le _ _ _ (hw 0) (hw 2) hxy) 7) (hsq _ hPairLeMax2)
      · exact hPowBoundBlock
  calc _ = (S.projectedUnitValuation (∏ i, v i) ^ 2 * S.projectedUnitValuation (hAConditions D S.δ0 q0 v / v 0 - hAConditions D (S.δ d) (q d) v / v 0) ^ 7 /
        S.projectedUnitValuation (v 0)) ^ 7 := by rw [map_div₀, map_mul, map_pow, map_pow]
    _ ≤ (S.projectedUnitValuation (∏ i, v i) ^ 2 * (S.projectedUnitValuation 2 * (S.projectedUnitValuation ((v 0 + v 1) / v 3) *
        size D S.projectedUnitValuation S.δ0 (-v 1 / v 3) ((v 0 + v 1) / v 3)) ^ 2 / S.projectedUnitValuation (v 0)) ^ 7 /
        S.projectedUnitValuation (v 0)) ^ 7 := by
      apply pow_le_pow_left'
      apply div_le_div_of_ne_zero (hw 0)
      gcongr
    _ = S.projectedUnitValuation 2 ^ 49 * (S.projectedUnitValuation (∏ i, v i) ^ 2 * (S.projectedUnitValuation ((v 0 + v 1) / v 3) *
        size D S.projectedUnitValuation S.δ0 (-v 1 / v 3) ((v 0 + v 1) / v 3)) ^ 14 / S.projectedUnitValuation (v 0) ^ 8) ^ 7 := by
      field_simp
    _ ≤ S.projectedUnitValuation 2 ^ 49 * localValuationBound D S.projectedUnitValuation S.δ0 v := by
      gcongr
      refine le_trans (seventh_power_ratio_mono _ _ _ _ (hw 0) hMulSizeBound) ?_
      rcases max_choice (S.projectedUnitValuation ((v 0 + v 1) / v 3 * halfSymbol D S.δ0 (v 1 / v 3) ((v 0 + v 1) / v 3)))
        (max (S.projectedUnitValuation ((v 0 + v 1) / v 3 * logDeriv2 D (v 1 / v 3))) (S.projectedUnitValuation (D ((v 0 + v 1) / v 3))))
        with hc | hc <;> rw [hc]
      · exact hPowBoundSum
      · rcases max_choice (S.projectedUnitValuation ((v 0 + v 1) / v 3 * logDeriv2 D (v 1 / v 3)))
          (S.projectedUnitValuation (D ((v 0 + v 1) / v 3))) with hc' | hc' <;> rw [hc']
        · exact hPowBoundBlock
        · exact hPowBoundDeriv

theorem le_of_zero_orders_dim_le {x y : Γ} (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hx : secondaryOrder x = 0) (hy : secondaryOrder y = 0)
    (h : size2 x ≤ size2 y) : x ≤ y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx0
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy0
  simp only [size2, secondaryOrder, dif_neg hx0, dif_neg hy0, WithZero.unzero_coe] at h hx hy
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, ← toLex_ofLex (Multiplicative.toAdd a),
    ← toLex_ofLex (Multiplicative.toAdd b), Prod.Lex.toLex_le_toLex]
  rcases h.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, by omega⟩

theorem dim_mono_on_nonzero2 {x y : Γ} (hx0 : x ≠ 0) (hy0 : y ≠ 0) (h : x ≤ y) : size2 x ≤ size2 y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx0
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy0
  simp only [size2, dif_neg hx0, dif_neg hy0, WithZero.unzero_coe]
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, ← toLex_ofLex (Multiplicative.toAdd a),
    ← toLex_ofLex (Multiplicative.toAdd b), Prod.Lex.toLex_le_toLex] at h
  rcases h with h | ⟨h, _⟩
  · exact h.le
  · exact h.le

theorem direction_dim_comparison2 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) (h : S.w d x < S.w d y) :
    S.projectedUnitValuation x ≤ S.projectedUnitValuation y := by
  apply le_of_zero_orders_dim_le ((S.projectedUnitValuation).ne_zero_iff.mpr hx) ((S.projectedUnitValuation).ne_zero_iff.mpr hy) (S.real2 x)
      (S.real2 y)
  rw [← S.size d x, ← S.size d y]
  exact dim_mono_on_nonzero2 ((S.w d).ne_zero_iff.mpr hx) ((S.w d).ne_zero_iff.mpr hy) h.le

theorem direction_valuation_comparison {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) (h : S.w d x = S.w d y) :
    S.projectedUnitValuation x = S.projectedUnitValuation y := by
  have hx0 := (S.projectedUnitValuation).ne_zero_iff.mpr hx
  have hy0 := (S.projectedUnitValuation).ne_zero_iff.mpr hy
  have hl : size2 (S.projectedUnitValuation x) = size2 (S.projectedUnitValuation y) := by rw [← S.size d x, ← S.size d y, h]
  exact le_antisymm (le_of_zero_orders_dim_le hx0 hy0 (S.real2 x) (S.real2 y) hl.le)
    (le_of_zero_orders_dim_le hy0 hx0 (S.real2 y) (S.real2 x) hl.ge)

theorem matched_basic_reindex {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : NondegenerateSolution D u) (σ : Perm (Fin 4)) : NondegenerateSolution D (u ∘ σ) where
  eq := by rw [← hu.eq]; exact Equiv.sum_comp σ u
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (fun h => hij (σ.injective h))
  exists_nondegenerate_index := by
    obtain ⟨i, j, h⟩ := hu.exists_nondegenerate_index
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem direction_ratio_estimate {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) {v : Fin 4 → F} (hWitness : NondegenerateSolution D v) (h : LocalConfiguration D (S.w d) v) :
    S.projectedUnitValuation (v 0 + v 1) ≤ S.projectedUnitValuation (v 3) ∧ S.projectedUnitValuation (v 2) = S.projectedUnitValuation (v 3) ∧ S.projectedUnitValuation (v 0) = S.projectedUnitValuation (v 1) := by
  obtain ⟨_, hSumNeZero4, hValZeroLtThree⟩ := h
  have hs : v 0 + v 1 + v 2 + v 3 = 0 := by simpa [Fin.sum_univ_four] using hWitness.eq
  have hPairLeMax2 : v 0 + v 1 ≠ 0 := hWitness.off 0 1 (by decide)
  refine ⟨direction_dim_comparison2 S d hPairLeMax2 (hWitness.ne 3) hValZeroLtThree, ?_, ?_⟩
  · apply direction_valuation_comparison S d (hWitness.ne 2) (hWitness.ne 3)
    have e : v 2 = -(v 0 + v 1) - v 3 := by linear_combination hs
    rw [e, (S.w d).map_sub_eq_of_lt_right (by rwa [Valuation.map_neg])]
  · apply direction_valuation_comparison S d (hWitness.ne 0) (hWitness.ne 1)
    have e : v 0 = (v 0 + v 1) - v 1 := by ring
    rw [e, (S.w d).map_sub_eq_of_lt_right hSumNeZero4]

theorem direction_block_estimate {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) {x y : F} (h : S.w d x ≤ S.w d y) : S.projectedUnitValuation x ≤ S.projectedUnitValuation y := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · exfalso; rw [hy, Valuation.map_zero] at h
    exact hx ((S.w d).zero_iff.mp (le_antisymm h zero_le'))
  apply le_of_zero_orders_dim_le ((S.projectedUnitValuation).ne_zero_iff.mpr hx) ((S.projectedUnitValuation).ne_zero_iff.mpr hy) (S.real2 x)
      (S.real2 y)
  rw [← S.size d x, ← S.size d y]
  exact dim_mono_on_nonzero2 ((S.w d).ne_zero_iff.mpr hx) ((S.w d).ne_zero_iff.mpr hy) h

theorem path_one_neg_one_bounds {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F} (ap : IsApproximateDerivation2 2
    w δ) :
    w (δ 1) ≤ w 2 ∧ w (δ (-1)) ≤ w 2 := by
  have h1 := ap.mul 1 1
  have h0 := ap.add 0 0
  have hm := ap.add 1 (-1)
  simp only [Nat.cast_ofNat, mul_one, one_mul, map_one, add_zero, map_zero, max_self, mul_zero]
      at h1 h0 hm
  have e1 : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
  rw [e1, Valuation.map_neg] at h1
  have e0 : δ 0 - δ 0 - δ 0 = -δ 0 := by ring
  rw [e0, Valuation.map_neg] at h0
  have hDeltaZero : δ 0 = 0 := (w.zero_iff).mp (le_antisymm h0 zero_le')
  refine ⟨h1, ?_⟩
  have e : δ (-1) = -(δ (1 + -1) - δ 1 - δ (-1)) - δ 1 := by
    rw [add_neg_cancel, hDeltaZero]; ring
  rw [e]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ h1)
  rw [Valuation.map_neg]
  simpa [Valuation.map_neg] using hm

theorem rank_index_formula {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g h : F) : halfSymbol D δ g h = -halfSymbol D δ h g := by
  unfold halfSymbol symbol; ring

theorem path_rank_index_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (ap : IsApproximateDerivation2 2 w δ) (h2 : (2 : F) ≠ 0) {g g' h : F} (hg : g ≠ 0)
    (hg' : g' ≠ 0) (hh : h ≠ 0) :
    w (halfSymbol D δ (g * g') h - halfSymbol D δ g h - halfSymbol D δ g' h) ≤ w (logDeriv2 D h) := by
  have e : halfSymbol D δ (g * g') h - halfSymbol D δ g h - halfSymbol D δ g' h =
      (δ (g * g') - g * δ g' - g' * δ g) / (g * g') * logDeriv2 D h / 2 := by
    unfold halfSymbol symbol logDeriv2
    rw [Derivation.leibniz]
    simp only [smul_eq_mul]
    field_simp
    ring
  have hm := ap.mul g g'
  simp only [Nat.cast_ofNat] at hm
  have hTwoPos5 : (0 : Γ) < w 2 := zero_lt_iff.mpr ((w.ne_zero_iff).mpr h2)
  have hValPos19 : (0 : Γ) < w (g * g') := zero_lt_iff.mpr ((w.ne_zero_iff).mpr (mul_ne_zero hg hg'))
  rw [e, Valuation.map_div, Valuation.map_mul, Valuation.map_div, div_le_iff₀ hTwoPos5,
    div_mul_eq_mul_div, div_le_iff₀ hValPos19, Valuation.map_mul]
  calc w (δ (g * g') - g * δ g' - g' * δ g) * w (logDeriv2 D h) ≤ w 2 * (w g * w g') * w (logDeriv2 D h) := by
        gcongr
    _ = _ := by ac_rfl

theorem path_rank_index_unit_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (ap : IsApproximateDerivation2 2 w δ) (h2 : (2 : F) ≠ 0) (h : F) :
    w (halfSymbol D δ 1 h) ≤ w (logDeriv2 D h) ∧ w (halfSymbol D δ (-1) h) ≤ w (logDeriv2 D h) := by
  have hTwoPos5 : (0 : Γ) < w 2 := zero_lt_iff.mpr ((w.ne_zero_iff).mpr h2)
  obtain ⟨h1, hm1⟩ := path_one_neg_one_bounds ap
  have e1 : halfSymbol D δ 1 h = δ 1 * logDeriv2 D h / 2 := by
    unfold halfSymbol symbol logDeriv2; rw [Derivation.map_one_eq_zero]; ring
  have em : halfSymbol D δ (-1) h = -(δ (-1) * logDeriv2 D h / 2) := by
    unfold halfSymbol symbol logDeriv2; rw [map_neg, Derivation.map_one_eq_zero]; ring
  rw [e1, em, Valuation.map_neg, Valuation.map_div, Valuation.map_mul, Valuation.map_div,
    Valuation.map_mul]
  constructor
  · rw [div_le_iff₀ hTwoPos5]
    calc w (δ 1) * w (logDeriv2 D h) ≤ w 2 * w (logDeriv2 D h) := by gcongr
      _ = _ := by ac_rfl
  · rw [div_le_iff₀ hTwoPos5]
    calc w (δ (-1)) * w (logDeriv2 D h) ≤ w 2 * w (logDeriv2 D h) := by gcongr
      _ = _ := by ac_rfl

theorem block_vector_map_neg {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x : F) :
    logDeriv2 D (-x) = logDeriv2 D x := by
  unfold logDeriv2; rw [map_neg, neg_div_neg_eq]

theorem path_rank_index_neg_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (ap : IsApproximateDerivation2 2 w δ) (h2 : (2 : F) ≠ 0) {x y : F} (hx : x ≠ 0)
    (hy : y ≠ 0) : w (halfSymbol D δ (-x) (-y) - halfSymbol D δ x y) ≤ max (w (logDeriv2 D x)) (w (logDeriv2 D y)) := by
  have hny : -y ≠ 0 := neg_ne_zero.mpr hy
  have a1 := path_rank_index_estimate D ap h2 (neg_ne_zero.mpr one_ne_zero) hx hny
  have a2 := (path_rank_index_unit_estimate D ap h2 (-y)).2
  have a3 := path_rank_index_estimate D ap h2 (neg_ne_zero.mpr one_ne_zero) hy hx
  have hMulLeftLe := (path_rank_index_unit_estimate D ap h2 x).2
  rw [block_vector_map_neg] at a1 a2
  have e : halfSymbol D δ (-x) (-y) - halfSymbol D δ x y = (halfSymbol D δ (-1 * x) (-y) - halfSymbol D δ (-1) (-y) - halfSymbol D δ x
      (-y)) +
      halfSymbol D δ (-1) (-y) - (halfSymbol D δ (-1 * y) x - halfSymbol D δ (-1) x - halfSymbol D δ y x) - halfSymbol D δ (-1) x := by
    rw [rank_index_formula D δ x (-y), rank_index_formula D δ x y]
    simp only [neg_one_mul]; ring
  rw [e]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ (hMulLeftLe.trans (le_max_left _ _)))
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ (a3.trans (le_max_left _ _)))
  refine (Valuation.map_add _ _ _).trans (max_le ?_ (a2.trans (le_max_right _ _)))
  exact a1.trans (le_max_right _ _)

theorem path_rank_index_ratio_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (ap : IsApproximateDerivation2 2 w δ) (h2 : (2 : F) ≠ 0) {x y : F} (hx : x ≠ 0)
    (hy : y ≠ 0) : w (halfSymbol D δ x⁻¹ (y * x⁻¹) + halfSymbol D δ x y) ≤ max (w (logDeriv2 D x)) (w (logDeriv2 D (y * x⁻¹)))
        := by
  have hxi : x⁻¹ ≠ 0 := inv_ne_zero hx
  have hz : y * x⁻¹ ≠ 0 := mul_ne_zero hy hxi
  have a1 := path_rank_index_estimate D ap h2 hx hxi hz
  have a2 := (path_rank_index_unit_estimate D ap h2 (y * x⁻¹)).1
  have a3 := path_rank_index_estimate D ap h2 hy hxi hx
  have hMulLeftLe := path_rank_index_estimate D ap h2 hx hxi hx
  have hInterpFst2 := (path_rank_index_unit_estimate D ap h2 x).1
  rw [mul_inv_cancel₀ hx] at a1 hMulLeftLe
  have hs : halfSymbol D δ x x = 0 := by unfold halfSymbol symbol; ring
  have e : halfSymbol D δ x⁻¹ (y * x⁻¹) + halfSymbol D δ x y = -(halfSymbol D δ 1 (y * x⁻¹) - halfSymbol D δ x (y * x⁻¹) - halfSymbol D δ
      x⁻¹ (y * x⁻¹))
      + halfSymbol D δ 1 (y * x⁻¹) + (halfSymbol D δ (y * x⁻¹) x - halfSymbol D δ y x - halfSymbol D δ x⁻¹ x)
      - (halfSymbol D δ 1 x - halfSymbol D δ x x - halfSymbol D δ x⁻¹ x) + halfSymbol D δ 1 x := by
    rw [rank_index_formula D δ x (y * x⁻¹), rank_index_formula D δ x y, hs]; ring
  rw [e]
  refine (Valuation.map_add _ _ _).trans (max_le ?_ (hInterpFst2.trans (le_max_left _ _)))
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ (hMulLeftLe.trans (le_max_left _ _)))
  refine (Valuation.map_add _ _ _).trans (max_le ?_ (a3.trans (le_max_left _ _)))
  refine (Valuation.map_add _ _ _).trans (max_le ?_ (a2.trans (le_max_right _ _)))
  rw [Valuation.map_neg]; exact a1.trans (le_max_right _ _)

theorem direction_rank_index_estimate {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (h2 : (2 : F) ≠ 0) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    S.projectedUnitValuation (halfSymbol D (S.δ d) g h - halfSymbol D S.δ0 g h) ≤ max (S.projectedUnitValuation (logDeriv2 D g)) (S.projectedUnitValuation (logDeriv2 D h)) := by
  obtain ⟨φ, hφ⟩ := S.compat d
  have eg := hφ g
  have hRatioEq20 := hφ h
  simp only [Nat.cast_ofNat] at eg hRatioEq20
  have e : halfSymbol D (S.δ d) g h - halfSymbol D S.δ0 g h =
      (S.δ d g - S.δ0 g - φ * D g) / g * logDeriv2 D h / 2 - (S.δ d h - S.δ0 h - φ * D h) / h * logDeriv2 D g /
          2 := by
    unfold halfSymbol symbol logDeriv2; field_simp; ring
  have hTwoPos5 : (0 : Γ) < S.projectedUnitValuation 2 := zero_lt_iff.mpr ((S.projectedUnitValuation.ne_zero_iff).mpr h2)
  have hValPos19 : (0 : Γ) < S.projectedUnitValuation g := zero_lt_iff.mpr ((S.projectedUnitValuation.ne_zero_iff).mpr hg)
  have hValPos : (0 : Γ) < S.projectedUnitValuation h := zero_lt_iff.mpr ((S.projectedUnitValuation.ne_zero_iff).mpr hh)
  rw [e]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · refine le_trans ?_ (le_max_right _ _)
    rw [Valuation.map_div, Valuation.map_mul, Valuation.map_div, div_le_iff₀ hTwoPos5,
        div_mul_eq_mul_div,
      div_le_iff₀ hValPos19]
    calc S.projectedUnitValuation (S.δ d g - S.δ0 g - φ * D g) * S.projectedUnitValuation (logDeriv2 D h) ≤ S.projectedUnitValuation 2 * S.projectedUnitValuation g * S.projectedUnitValuation (logDeriv2 D h) :=
        by gcongr
      _ = _ := by ac_rfl
  · refine le_trans ?_ (le_max_left _ _)
    rw [Valuation.map_div, Valuation.map_mul, Valuation.map_div, div_le_iff₀ hTwoPos5,
        div_mul_eq_mul_div,
      div_le_iff₀ hValPos]
    calc S.projectedUnitValuation (S.δ d h - S.δ0 h - φ * D h) * S.projectedUnitValuation (logDeriv2 D g) ≤ S.projectedUnitValuation 2 * S.projectedUnitValuation h * S.projectedUnitValuation (logDeriv2 D g) :=
        by gcongr
      _ = _ := by ac_rfl

theorem direction_bound_of_annihilator (hA : LocalSymbolBounds) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : NondegenerateSolution D u) (S : DirectionalValuationSystem 2 K F D) (q0 :
        F → F)
    (q : S.Dir → F → F) (hB : ∃ t, IsDerivativeControlParameter2 S t) (hQuadBounds2 : QuadraticCorrectionBounds S.projectedUnitValuation S.δ0 q0)
    (hq : ∀ d, QuadraticCorrectionBounds (S.w d) (S.δ d) (q d)) (d : S.Dir) (v : Fin 4 → F) (hWitness : NondegenerateSolution D v)
    (hn : LocalConfiguration D (S.w d) v) (hTwoNeZero9 : (2 : F) ≠ 0) :
    S.projectedUnitValuation (auxiliaryExpression D S.δ0 q0 v - hAConditions D (S.δ d) (q d) v) ≤
      S.projectedUnitValuation 2 * size D S.projectedUnitValuation S.δ0 (-v 1 / v 3) (-v 2 / v 3) ^ 2 := by
  have hNotControlled := direction_ratio_estimate S d hWitness hn
  set b := (v 0 + v 1) / v 3 with hbDef
  set U := -v 1 / v 3 with hU
  have hs : v 0 + v 1 + v 2 + v 3 = 0 := by simpa [Fin.sum_univ_four] using hWitness.eq
  have h3 := hWitness.ne 3
  have e1 : -v 2 / v 3 = 1 + b := by
    rw [hbDef]; field_simp; linear_combination -hs
  have hUNeZero4 : U ≠ 0 := by rw [hU]; exact div_ne_zero (neg_ne_zero.mpr (hWitness.ne 1)) h3
  have hRatioNeZero5 : b ≠ 0 := div_ne_zero (hWitness.off 0 1 (by decide)) h3
  have hOnePlusBNeZero : (1 + b) ≠ 0 := by rw [← e1]; exact div_ne_zero (neg_ne_zero.mpr (hWitness.ne 2)) h3
  obtain ⟨_, hSumNeZero4, hValZeroLtThree⟩ := hn
  have hValThreePos : (0 : Γ) < S.w d (v 3) := zero_lt_iff.mpr (((S.w d).ne_zero_iff).mpr h3)
  have hValBLe : S.w d b ≤ 1 := by
    rw [hbDef, Valuation.map_div, div_le_iff₀ hValThreePos, one_mul]; exact hValZeroLtThree.le
  have hVal23Eq : S.w d (v 2) = S.w d (v 3) := by
    have e : v 2 = -(v 0 + v 1) - v 3 := by linear_combination hs
    rw [e, (S.w d).map_sub_eq_of_lt_right (by rwa [Valuation.map_neg])]
  have hOneAddBUnit2 : S.w d (1 + b) = 1 := by
    rw [← e1, Valuation.map_div, Valuation.map_neg, hVal23Eq, div_self hValThreePos.ne']
  have h1b : S.projectedUnitValuation (1 + b) = 1 := by
    have hValThreeNeZero : S.projectedUnitValuation (v 3) ≠ 0 := (S.projectedUnitValuation.ne_zero_iff).mpr h3
    rw [← e1, Valuation.map_div, Valuation.map_neg, hNotControlled.2.1, div_self hValThreeNeZero]
  have h2 : S.projectedUnitValuation 2 < 1 := by simpa using S.small
  have hTwoLtOne : S.w d 2 < 1 := by
    by_contra hc
    rw [not_lt] at hc
    have := direction_block_estimate S d (x := 1) (y := 2) (by rwa [Valuation.map_one])
    rw [Valuation.map_one] at this
    exact absurd h2 (not_lt.mpr this)
  have hL := (hA.2.1 K F D u hu (S.w d) (S.δ d) (q d) hTwoLtOne (S.ap d) (hq d) U b U hUNeZero4 hRatioNeZero5
      hUNeZero4).2.2.2 hValBLe hOneAddBUnit2
  have hDirSpec := hA.2.2.2 K F D u hu S q0 q hB hQuadBounds2 hq d U (1 + b) hUNeZero4 hOnePlusBNeZero
  rw [e1]
  set s := size D S.projectedUnitValuation S.δ0 U (1 + b) with hsDef
  have hBlockLeS : S.projectedUnitValuation (logDeriv2 D U) ≤ s := le_max_of_le_right (le_max_left _ _)
  set N := (1 + b) ^ 2 * quadraticSymbol D (S.δ d) (q d) U (1 + b) - b ^ 2 * quadraticSymbol D (S.δ d) (q d) U b -
    b * logDeriv2 D U * (logDeriv2 D b - logDeriv2 D U) with hNSpec
  have hN : S.projectedUnitValuation N ≤ S.projectedUnitValuation 2 * s ^ 2 := by
    by_cases hM : S.w d (halfSymbol D (S.δ d) U (1 + b)) ≤ S.w d (logDeriv2 D U)
    · rw [max_eq_right hM] at hL
      have ht := direction_block_estimate S d (x := N) (y := 2 * logDeriv2 D U * logDeriv2 D U)
        (by rw [Valuation.map_mul, Valuation.map_mul]; exact hL)
      rw [Valuation.map_mul, Valuation.map_mul, mul_assoc] at ht
      refine ht.trans ?_
      rw [sq]; gcongr
    · rw [max_eq_left (not_le.mp hM).le] at hL
      have ht := direction_block_estimate S d (x := N) (y := 2 * halfSymbol D (S.δ d) U (1 + b) * logDeriv2 D U)
        (by rw [Valuation.map_mul, Valuation.map_mul]; exact hL)
      rw [Valuation.map_mul, Valuation.map_mul, mul_assoc] at ht
      refine ht.trans ?_
      have hj : S.projectedUnitValuation (halfSymbol D (S.δ d) U (1 + b)) ≤ s := by
        have e : halfSymbol D (S.δ d) U (1 + b) = (halfSymbol D (S.δ d) U (1 + b) - halfSymbol D S.δ0 U (1 + b)) + halfSymbol D
            S.δ0 U (1 + b) := by
          ring
        rw [e]
        refine (Valuation.map_add _ _ _).trans (max_le ?_ (le_max_left _ _))
        exact (direction_rank_index_estimate S d hTwoNeZero9 hUNeZero4 hOnePlusBNeZero).trans (le_max_right _ _)
      rw [sq]; gcongr
  have key : auxiliaryExpression D S.δ0 q0 v - hAConditions D (S.δ d) (q d) v =
      -(quadraticSymbol D (S.δ d) (q d) U (1 + b) - quadraticSymbol D S.δ0 q0 U (1 + b)) + N / (1 + b) ^ 2 := by
    have hLogHeightEqU : auxiliaryExpression D S.δ0 q0 v = quadraticSymbol D S.δ0 q0 U (1 + b) := by unfold auxiliaryExpression; rw [e1]
    have hCorrectedFormEq : hAConditions D (S.δ d) (q d) v =
        (b ^ 2 * quadraticSymbol D (S.δ d) (q d) U b + b * logDeriv2 D U * (logDeriv2 D b - logDeriv2 D U)) / (1 + b) ^ 2 := rfl
    rw [hLogHeightEqU, hCorrectedFormEq, hNSpec]; field_simp; ring
  rw [key]
  refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
  · rw [Valuation.map_neg]; exact hDirSpec
  · rw [Valuation.map_div, map_pow, h1b, one_pow, div_one]; exact hN

theorem tuple_size_perm_invariant {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) (τ : Perm
    (Fin 4)) :
    maxCoordValuation w (v ∘ τ) = maxCoordValuation w v := by
  unfold maxCoordValuation
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ (τ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((v ∘ τ) i)) (Finset.mem_univ (τ.symm i))
    simpa using this

theorem tuple_permutation_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (τ : Perm (Fin 4)) : pairValuationSup D w (v ∘ τ) = pairValuationSup D w v := by
  unfold pairValuationSup pp
  rw [tuple_size_perm_invariant]
  apply le_antisymm
  · exact Finset.sup_le fun c _ => Finset.le_sup
      (f := fun c : Fin 4 × Fin 4 => w (v c.1 * v c.2 * logDeriv2 D (v c.1 / v c.2) ^ 7) / maxCoordValuation w v ^ 2)
      (Finset.mem_univ (τ c.1, τ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup
      (f := fun c : Fin 4 × Fin 4 => w ((v ∘ τ) c.1 * (v ∘ τ) c.2 * logDeriv2 D ((v ∘ τ) c.1 / (v ∘ τ)
          c.2) ^ 7) /
        maxCoordValuation w v ^ 2) (Finset.mem_univ (τ.symm c.1, τ.symm c.2))
    simpa using this

theorem matched_tuple_valuation_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) {v : Fin 4 → F} (hWitness : ∀ i, v i ≠ 0) (h0 : w (v 0) = maxCoordValuation w v) (i j k : Fin 4)
    (hp : (∏ i, v i) = v 0 * v i * v j * v k) :
    w ((∏ i, v i) ^ 2 * logDeriv2 D (v i / v j) ^ 14 / v 0 ^ 8) = pp D w v i j ^ 2 * w (v k / v 0) ^ 2
        := by
  unfold pp
  rw [← h0, hp]
  have hVZeroNeZero := hWitness 0
  have e : (v 0 * v i * v j * v k) ^ 2 * logDeriv2 D (v i / v j) ^ 14 / v 0 ^ 8 =
      (v i * v j * logDeriv2 D (v i / v j) ^ 7 / v 0 ^ 2) ^ 2 * (v k / v 0) ^ 2 := by
    field_simp
  rw [e]
  simp only [map_mul, map_pow, map_div₀]

theorem matched_tuple_path_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) {v : Fin 4 → F} (hWitness : ∀ i, v i ≠ 0) (h0 : w (v 0) = maxCoordValuation w v) :
    w ((∏ i, v i) ^ 2 * halfSymbol D δ (v 1 / v 3) (v 2 / v 3) ^ 14 / v 0 ^ 8) = normalizedRankWeight D w δ v ^ 2 := by
  unfold normalizedRankWeight
  rw [← h0]
  have hVZeroNeZero := hWitness 0
  have e : (∏ i, v i) ^ 2 * halfSymbol D δ (v 1 / v 3) (v 2 / v 3) ^ 14 / v 0 ^ 8 =
      ((∏ i, v i) * halfSymbol D δ (v 1 / v 3) (v 2 / v 3) ^ 7 / v 0 ^ 4) ^ 2 := by
    field_simp
  rw [e]
  simp only [map_mul, map_pow, map_div₀]

theorem matched_bound_of_scale_invariance (hS : RadiusProperties) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (h2 : w 2 < 1)
    (ap : IsApproximateDerivation2 2 w δ) (fr : QuadraticCorrectionBounds w δ q) {v : Fin 4 → F} (hWitness : NondegenerateSolution D v) (τ : Perm (Fin 4))
    (hz : pairValuationMax D w (v ∘ τ) < pairValuationSup D w v) : pairingGrowth D w δ v = localValuationBound D w δ (v ∘ τ) := by
  rw [← (hS K F D v hWitness w δ q h2 ap fr).2.1 τ]
  exact (hS K F D (v ∘ τ) (matched_basic_reindex hWitness τ) w δ q h2 ap fr).2.2 (by rwa [tuple_permutation_estimate])

theorem path_pair_sum_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (t : Fin 4 → F) (hn : ¬ LocalConfiguration D w t) (h0 : w (t 0) = maxCoordValuation w t) :
    symbolOrMinorSize D w δ t = normalizedRankWeight D w δ t := by
  unfold symbolOrMinorSize; rw [if_neg hn, if_pos h0]

theorem valuation_bound_of_maximal_pair_sum {F : Type} [Field F] (w : Valuation F Γ) (t : Fin 4 → F) (e : Γ)
    (hSumNeZero4 : w (t 0 + t 1) = maxCoordValuation w t) (hDegreeEq24 : pairMaxRatio w t = 1) (hA : maxCoordValuation w t ≠ 0) :
    ((w (t 0 + t 1) / maxCoordValuation w t) ^ 7 * e ^ 2 / pairMaxRatio w t ^ 5) ^ 7 = e ^ 14 := by
  rw [hSumNeZero4, div_self hA, hDegreeEq24]; simp only [one_pow, one_mul, div_one]; rw [← pow_mul]

theorem path_bound_of_maximal_pair_sum {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (t : Fin 4 → F) :
    symbolOrMinorSize D w δ t ^ 14 ≤ localValuationBound D w δ t ∧ (w (t 0 + t 1) = maxCoordValuation w t → pairMaxRatio w t = 1 → maxCoordValuation w t ≠ 0 →
      pairValuationSup D w t ^ 14 ≤ localValuationBound D w δ t) := by
  refine ⟨le_max_of_le_right (le_max_right _ _), fun hSumNeZero4 hDegreeEq24 hA => ?_⟩
  unfold localValuationBound
  rw [valuation_bound_of_maximal_pair_sum w t _ hSumNeZero4 hDegreeEq24 hA]
  exact le_max_of_le_left (le_max_right _ _)

theorem pow_seven_le_pow_fourteen {y e : Γ} (h : y ≤ e ^ 2) : y ^ 7 ≤ e ^ 14 :=
  (pow_le_pow_left' h 7).trans_eq (by rw [← pow_mul])

theorem valuation_fourteenth_ratio_mono {F : Type} [Field F] (w : Valuation F Γ) (P a : F) {z z' : F}
    (h : w z ≤ w z') : w (P ^ 2 * z ^ 14 / a ^ 8) ≤ w (P ^ 2 * z' ^ 14 / a ^ 8) := by
  simp only [map_div₀, map_mul, map_pow]
  gcongr
  all_goals exact zero_le'

theorem pair_sum_bound_of_scale_invariance (hS : RadiusProperties) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (h2 : w 2 < 1)
    (ap : IsApproximateDerivation2 2 w δ) (fr : QuadraticCorrectionBounds w δ q) {v : Fin 4 → F} (hWitness : NondegenerateSolution D v) (hTwoNeZero9 : (2 : F) ≠ 0)
    (h0 : w (v 0) = maxCoordValuation w v) (hSumNeZero4 : w (v 0) = w (v 1)) (h23 : w (v 2) = w (v 3))
    (hb : w (v 0 + v 1) ≤ w (v 3)) (hNoneControlled : ∀ i, ¬ LocalConfiguration D w (permutePairing i v)) :
    w ((∏ i, v i) ^ 2 * logDeriv2 D (v 1 / v 3) ^ 14 / v 0 ^ 8) ^ 7 ≤ pairingGrowth D w δ v ∧
    w ((∏ i, v i) ^ 2 * logDeriv2 D (v 2 / v 3) ^ 14 / v 0 ^ 8) ^ 7 ≤ pairingGrowth D w δ v ∧
    w ((∏ i, v i) ^ 2 * halfSymbol D δ (v 1 / v 3) (v 2 / v 3) ^ 14 / v 0 ^ 8) ^ 7 ≤ pairingGrowth D w δ v := by
  have hNonzero := hWitness.ne
  have hProdFour : (∏ i, v i) = v 0 * v 1 * v 2 * v 3 := Fin.prod_univ_four _
  have hTupleEst13 := matched_tuple_valuation_estimate D w hNonzero h0 1 3 2 (by rw [hProdFour]; ring)
  have hTupleEst23 := matched_tuple_valuation_estimate D w hNonzero h0 2 3 1 (by rw [hProdFour]; ring)
  have hTupleEst21 := matched_tuple_valuation_estimate D w hNonzero h0 2 1 3 (by rw [hProdFour]; ring)
  have hPathEst := matched_tuple_path_estimate D w δ hNonzero h0
  have hValZeroNeZero : w (v 0) ≠ 0 := (w.ne_zero_iff).mpr (hNonzero 0)
  have hle : ∀ i, w (v i) ≤ w (v 0) := fun i => h0 ▸ Finset.le_sup (f := fun i => w (v i))
      (Finset.mem_univ i)
  have hr : ∀ i, w (v i / v 0) ≤ 1 := fun i => by
    rw [Valuation.map_div, div_le_iff₀ (zero_lt_iff.mpr hValZeroNeZero), one_mul]; exact hle i
  have hr1 : w (v 1 / v 0) = 1 := by rw [Valuation.map_div, ← hSumNeZero4, div_self hValZeroNeZero]
  have hpp : ∀ i j, pp D w v i j ≤ pairValuationSup D w v := fun i j =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (i, j))
  have hPpBound13 : pp D w v 1 3 ^ 2 * w (v 2 / v 0) ^ 2 ≤ pairValuationSup D w v ^ 2 := by
    calc pp D w v 1 3 ^ 2 * w (v 2 / v 0) ^ 2 ≤ pairValuationSup D w v ^ 2 * 1 ^ 2 := by
          gcongr
          · exact hpp 1 3
          · exact hr 2
      _ = _ := by rw [one_pow, mul_one]
  have hPpBound23 : pp D w v 2 3 ^ 2 * w (v 1 / v 0) ^ 2 ≤ pairValuationSup D w v ^ 2 := by
    rw [hr1, one_pow, mul_one]; gcongr; exact hpp 2 3
  have hPpBound21 : pp D w v 2 1 ^ 2 * w (v 3 / v 0) ^ 2 ≤ pairValuationSup D w v ^ 2 := by
    calc pp D w v 2 1 ^ 2 * w (v 3 / v 0) ^ 2 ≤ pairValuationSup D w v ^ 2 * 1 ^ 2 := by
          gcongr
          · exact hpp 2 1
          · exact hr 3
      _ = _ := by rw [one_pow, mul_one]

  have hSqPowSeven : ∀ t : Fin 4 → F, (normalizedRankWeight D w δ t ^ 2) ^ 7 = normalizedRankWeight D w δ t ^ 14 := fun t => by rw [←
      pow_mul]
  have hVal23RatioEq : w (v 2 / v 0) = w (v 3 / v 0) := by rw [Valuation.map_div, Valuation.map_div, h23]
  have hρ : w (v 3 / v 0) ≠ 0 := (w.ne_zero_iff).mpr (div_ne_zero (hNonzero 3) (hNonzero 0))
  rw [hTupleEst13, hTupleEst23]
  by_cases hz : HasSubmaximalPairing D w v
  swap
  · have hR : pairingGrowth D w δ v =
        max (pairValuationSup D w v) (Finset.univ.sup fun k => normalizedRankWeight D w δ (v ∘ Equiv.swap 0 k)) ^ 14 := by
      unfold pairingGrowth; rw [dif_neg hz]
    rw [hR, hPathEst, hSqPowSeven]
    have hjk : normalizedRankWeight D w δ v ≤ Finset.univ.sup fun k => normalizedRankWeight D w δ (v ∘ Equiv.swap 0 k) := by
      have := Finset.le_sup (f := fun k => normalizedRankWeight D w δ (v ∘ Equiv.swap 0 k)) (Finset.mem_univ 0)
      simpa [Equiv.swap_self] using this
    refine ⟨pow_seven_le_pow_fourteen (hPpBound13.trans ?_), pow_seven_le_pow_fourteen (hPpBound23.trans ?_), ?_⟩
    · gcongr; exact le_max_left _ _
    · gcongr; exact le_max_left _ _
    · gcongr; exact hjk.trans (le_max_right _ _)
  obtain ⟨i, hi⟩ := hz
  fin_cases i
  ·
    have ht : permutePairing 0 v = v := by funext j; simp [permutePairing]
    change pairValuationMax D w (permutePairing 0 v) < pairValuationSup D w v at hi
    rw [ht] at hi
    have hNotControlledZero := hNoneControlled 0
    rw [ht] at hNotControlledZero
    rw [(hS K F D v hWitness w δ q h2 ap fr).2.2 hi, hPathEst, hSqPowSeven]
    have he : w (v 0 + v 1) = w (v 3) :=
      le_antisymm hb (not_lt.mp fun hlt => hNotControlledZero ⟨hi, lt_of_lt_of_le hlt ((hle 3).trans hSumNeZero4.le), hlt⟩)
    have hDegreeEq24 : pairMaxRatio w v = w (v 3 / v 0) := by
      unfold pairMaxRatio
      rw [← hSumNeZero4, max_self, h23, max_self, min_eq_right (hle 3), ← h0, Valuation.map_div]
    have hPowRadiusBound : (w (v 3 / v 0) ^ 2 * pairValuationSup D w v ^ 2) ^ 7 ≤ localValuationBound D w δ v := by
      calc (w (v 3 / v 0) ^ 2 * pairValuationSup D w v ^ 2) ^ 7 =
            ((w (v 0 + v 1) / maxCoordValuation w v) ^ 7 * pairValuationSup D w v ^ 2 / pairMaxRatio w v ^ 5) ^ 7 := by
            rw [he, hDegreeEq24, ← h0, ← Valuation.map_div]
            congr 1
            symm
            rw [div_eq_iff (pow_ne_zero 5 hρ), mul_right_comm, ← pow_add]
        _ ≤ localValuationBound D w δ v := by unfold localValuationBound; exact le_max_of_le_left (le_max_right _ _)
    refine ⟨(pow_le_pow_left' ?_ 7).trans hPowRadiusBound, ?_, ?_⟩
    · rw [hVal23RatioEq, mul_comm]; gcongr; exact hpp 1 3
    · refine le_trans ?_ ((le_max_left _ _).trans (le_max_left _ _ : _ ≤ localValuationBound D w δ v))
      rw [hr1, one_pow, mul_one, sq]
      exact pow_le_pow_left' (mul_le_mul' (hpp 2 3) (le_max_right _ _)) 7
    · have h := (path_bound_of_maximal_pair_sum D w δ v).1
      rwa [path_pair_sum_estimate D w δ v hNotControlledZero h0] at h
  ·
    change pairValuationMax D w (permutePairing 1 v) < pairValuationSup D w v at hi
    have hR := matched_bound_of_scale_invariance hS D w δ q h2 ap fr hWitness (Equiv.swap 1 (Fin.succ 1)) hi
    change pairingGrowth D w δ v = localValuationBound D w δ (permutePairing 1 v) at hR
    have hnt := hNoneControlled 1
    set t := permutePairing 1 v with htDef2
    have t0 : t 0 = v 0 := by simp [htDef2, permutePairing, Equiv.swap_apply_of_ne_of_ne]
    have t1 : t 1 = v 2 := by simp [htDef2, permutePairing]
    have t2 : t 2 = v 1 := by simp [htDef2, permutePairing]
    have hThreeFixed2 : t 3 = v 3 := by simp [htDef2, permutePairing, Equiv.swap_apply_of_ne_of_ne]
    have hnA : maxCoordValuation w t = maxCoordValuation w v := tuple_size_perm_invariant w v _
    have hPairMaxEq : pairValuationSup D w t = pairValuationSup D w v := tuple_permutation_estimate D w v _
    have hMaxLtFine : pairValuationMax D w t < pairValuationSup D w t := by rw [hPairMaxEq]; exact hi
    have he : w (t 0 + t 1) = maxCoordValuation w t := by
      rw [t0, t1, hnA, ← h0]
      rcases (hle 2).lt_or_eq with hlt | heq
      · exact w.map_add_eq_of_lt_left hlt
      · refine le_antisymm ((w.map_add _ _).trans (max_le le_rfl (hle 2))) ?_
        by_contra hc
        rw [not_le] at hc
        refine hnt ⟨hMaxLtFine, ?_, ?_⟩
        · rw [t0, t1, heq]; exact hc
        · rw [t0, t1, hThreeFixed2, ← h23, heq]; exact hc
    have hDegreeEq24 : pairMaxRatio w t = 1 := by
      unfold pairMaxRatio
      rw [t0, t1, t2, hThreeFixed2, hnA, ← h0, ← hSumNeZero4, max_eq_left (hle 2), max_eq_left (hle 3), min_self,
          div_self hValZeroNeZero]
    have hT := (path_bound_of_maximal_pair_sum D w δ t).2 he hDegreeEq24 (by rw [hnA, ← h0]; exact hValZeroNeZero)
    rw [hPairMaxEq] at hT
    have hProdEq57 : (∏ i, t i) = ∏ i, v i := by
      simp only [htDef2, permutePairing, Function.comp]; exact Equiv.prod_comp _ v
    have hjk : normalizedRankWeight D w δ t = normalizedRankWeight D w δ v := by
      unfold normalizedRankWeight
      rw [hnA, hProdEq57, t1, t2, hThreeFixed2, rank_index_formula D δ (v 2 / v 3), Odd.neg_pow (by decide),
          mul_neg,
        Valuation.map_neg]
    have hjs := (path_bound_of_maximal_pair_sum D w δ t).1
    rw [path_pair_sum_estimate D w δ t hnt (by rw [t0, hnA, h0]), hjk] at hjs
    rw [hR, hPathEst, hSqPowSeven]
    exact ⟨(pow_seven_le_pow_fourteen hPpBound13).trans hT, (pow_seven_le_pow_fourteen hPpBound23).trans hT, hjs⟩
  ·
    change pairValuationMax D w (permutePairing 2 v) < pairValuationSup D w v at hi
    have hR := matched_bound_of_scale_invariance hS D w δ q h2 ap fr hWitness (Equiv.swap 1 (Fin.succ 2)) hi
    change pairingGrowth D w δ v = localValuationBound D w δ (permutePairing 2 v) at hR
    have hnt := hNoneControlled 2
    set t := permutePairing 2 v with htDef2
    have t0 : t 0 = v 0 := by simp [htDef2, permutePairing, Equiv.swap_apply_of_ne_of_ne]
    have t1 : t 1 = v 3 := by simp [htDef2, permutePairing]
    have t2 : t 2 = v 2 := by simp [htDef2, permutePairing, Equiv.swap_apply_of_ne_of_ne]
    have hThreeFixed2 : t 3 = v 1 := by simp [htDef2, permutePairing]
    have hnA : maxCoordValuation w t = maxCoordValuation w v := tuple_size_perm_invariant w v _
    have hPairMaxEq : pairValuationSup D w t = pairValuationSup D w v := tuple_permutation_estimate D w v _
    have hMaxLtFine : pairValuationMax D w t < pairValuationSup D w t := by rw [hPairMaxEq]; exact hi
    have he : w (t 0 + t 1) = maxCoordValuation w t := by
      rw [t0, t1, hnA, ← h0]
      rcases (hle 3).lt_or_eq with hlt | heq
      · exact w.map_add_eq_of_lt_left hlt
      · refine le_antisymm ((w.map_add _ _).trans (max_le le_rfl (hle 3))) ?_
        by_contra hc
        rw [not_le] at hc
        refine hnt ⟨hMaxLtFine, ?_, ?_⟩
        · rw [t0, t1, heq]; exact hc
        · rw [t0, t1, hThreeFixed2, ← hSumNeZero4]; exact hc
    have hDegreeEq24 : pairMaxRatio w t = 1 := by
      unfold pairMaxRatio
      rw [t0, t1, t2, hThreeFixed2, hnA, ← h0, ← hSumNeZero4, max_eq_left (hle 3), max_eq_right (hle 2), min_self,
          div_self hValZeroNeZero]
    have hT := (path_bound_of_maximal_pair_sum D w δ t).2 he hDegreeEq24 (by rw [hnA, ← h0]; exact hValZeroNeZero)
    rw [hPairMaxEq] at hT
    have hProdEq57 : (∏ i, t i) = ∏ i, v i := by
      simp only [htDef2, permutePairing, Function.comp]; exact Equiv.prod_comp _ v
    have hjs := (path_bound_of_maximal_pair_sum D w δ t).1
    rw [path_pair_sum_estimate D w δ t hnt (by rw [t0, hnA, h0])] at hjs
    have hPathEstT := matched_tuple_path_estimate D w δ (v := t)
      (fun i => by simp only [htDef2, permutePairing, Function.comp]; exact hNonzero _)
      (by rw [t0, hnA, h0])
    rw [hProdEq57, t0, t1, t2, hThreeFixed2] at hPathEstT
    have hx : v 1 / v 3 ≠ 0 := div_ne_zero (hNonzero 1) (hNonzero 3)
    have hy : v 2 / v 3 ≠ 0 := div_ne_zero (hNonzero 2) (hNonzero 3)
    have hinv := path_rank_index_ratio_estimate D ap hTwoNeZero9 hx hy
    have e1 : (v 1 / v 3)⁻¹ = v 3 / v 1 := inv_div _ _
    have e2 : v 2 / v 3 * (v 3 / v 1) = v 2 / v 1 := by
      have := hNonzero 3; field_simp
    rw [e1, e2] at hinv
    have hJetLeMax : w (halfSymbol D δ (v 1 / v 3) (v 2 / v 3)) ≤
        max (w (halfSymbol D δ (v 3 / v 1) (v 2 / v 1))) (max (w (logDeriv2 D (v 1 / v 3))) (w (logDeriv2 D (v 2 / v
            1)))) := by
      have e : halfSymbol D δ (v 1 / v 3) (v 2 / v 3) =
          (halfSymbol D δ (v 3 / v 1) (v 2 / v 1) + halfSymbol D δ (v 1 / v 3) (v 2 / v 3)) - halfSymbol D δ (v 3 / v 1)
                   (v 2 / v 1) := by
        ring
      rw [e]
      exact (w.map_sub _ _).trans (max_le (hinv.trans (le_max_right _ _)) (le_max_left _ _))
    rw [hR]
    refine ⟨(pow_seven_le_pow_fourteen hPpBound13).trans hT, (pow_seven_le_pow_fourteen hPpBound23).trans hT, ?_⟩
    rcases le_max_iff.mp hJetLeMax with h | h
    · refine (pow_le_pow_left' (valuation_fourteenth_ratio_mono w _ _ h) 7).trans ?_
      rw [hPathEstT, hSqPowSeven]; exact hjs
    rcases le_max_iff.mp h with h | h
    · refine (pow_le_pow_left' (valuation_fourteenth_ratio_mono w _ _ h) 7).trans ?_
      rw [hTupleEst13]; exact (pow_seven_le_pow_fourteen hPpBound13).trans hT
    · refine (pow_le_pow_left' (valuation_fourteenth_ratio_mono w _ _ h) 7).trans ?_
      rw [hTupleEst21]; exact (pow_seven_le_pow_fourteen hPpBound21).trans hT

theorem valuation_ratio_of_twice_sq_bound {F : Type} [Field F] (w : Valuation F Γ) {X z P a : F} (ha : a ≠ 0)
    (h : w X ≤ w 2 * w z ^ 2) :
    w (P ^ 2 * (X / a) ^ 7 / a) ≤ w 2 ^ 7 * w (P ^ 2 * z ^ 14 / a ^ 8) := by
  have e : P ^ 2 * (X / a) ^ 7 / a = P ^ 2 * X ^ 7 / a ^ 8 := by field_simp
  rw [e]
  simp only [map_div₀, map_mul, map_pow]
  calc w P ^ 2 * w X ^ 7 / w a ^ 8 ≤ w P ^ 2 * (w 2 * w z ^ 2) ^ 7 / w a ^ 8 := by
        gcongr
        all_goals exact zero_le'
    _ = w 2 ^ 7 * (w P ^ 2 * w z ^ 14 / w a ^ 8) := by
        rw [mul_pow, ← pow_mul, show 2 * 7 = 14 from rfl, mul_div_assoc, mul_div_assoc,
            mul_div_assoc,
          mul_left_comm]

theorem matched_pair_sum_bound (hA : LocalSymbolBounds) (hS : RadiusProperties) (hN : AdmissibleValueEstimates) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : NondegenerateSolution D u) (S : DirectionalValuationSystem 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, IsDerivativeControlParameter2 S t) (hQuadBounds2 : QuadraticCorrectionBounds S.projectedUnitValuation S.δ0 q0) (hq : ∀ d, QuadraticCorrectionBounds (S.w d) (S.δ d) (q d))
    (d : S.Dir) (σ : Perm (Fin 4)) (hσ : σ 0 = 0)
    (h1 : LocalConfiguration D (S.w d) (u ∘ σ)) (hControlled11 : ¬ LocalConfiguration D S.projectedUnitValuation (u ∘ σ)) (hNoneControlled : (∀ i, ¬ LocalConfiguration D S.projectedUnitValuation (permutePairing i (u ∘ σ))))
    (hRatioNeZero7 : S.projectedUnitValuation ((u ∘ σ) 0) = maxCoordValuation S.projectedUnitValuation (u ∘ σ)) :
    nu2 S.projectedUnitValuation u ((auxiliaryExpression D S.δ0 q0 (u ∘ σ) / (u ∘ σ) 0) - (hAConditions D (S.δ d) (q d) (u ∘ σ) / (u ∘ σ) 0)) ≤ S.projectedUnitValuation 2 ^ 49 * pairingGrowth D S.projectedUnitValuation S.δ0 u := by
  have hWitness := matched_basic_reindex hu σ
  have hTwoNeZero9 : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    intro h0; apply h; rw [map_ofNat, map_zero]; exact h0
  have h2 : S.projectedUnitValuation 2 < 1 := by simpa using S.small
  have hNotControlled := direction_ratio_estimate S d hWitness h1
  have hStep := direction_bound_of_annihilator hA D u hu S q0 q hB hQuadBounds2 hq d (u ∘ σ) hWitness h1 hTwoNeZero9
  have hValBLe := pair_sum_bound_of_scale_invariance hS D S.projectedUnitValuation S.δ0 q0 h2 S.generatorPencil2 hQuadBounds2 hWitness hTwoNeZero9 hRatioNeZero7 hNotControlled.2.2 hNotControlled.2.1
      hNotControlled.1 hNoneControlled
  have hBudgetPerm : pairingGrowth D S.projectedUnitValuation S.δ0 u = pairingGrowth D S.projectedUnitValuation S.δ0 (u ∘ σ) :=
    ((hS K F D u hu S.projectedUnitValuation S.δ0 q0 h2 S.generatorPencil2 hQuadBounds2).2.1 σ).symm
  set v := u ∘ σ with hvDef
  have hNonzero := hWitness.ne
  have hx : v 1 / v 3 ≠ 0 := div_ne_zero (hNonzero 1) (hNonzero 3)
  have hy : v 2 / v 3 ≠ 0 := div_ne_zero (hNonzero 2) (hNonzero 3)
  have hSizeLe35 : size D S.projectedUnitValuation S.δ0 (-v 1 / v 3) (-v 2 / v 3) ≤
      max (S.projectedUnitValuation (halfSymbol D S.δ0 (v 1 / v 3) (v 2 / v 3))) (max (S.projectedUnitValuation (logDeriv2 D (v 1 / v 3))) (S.projectedUnitValuation (logDeriv2 D
          (v 2 / v 3)))) := by
    unfold size
    rw [neg_div, neg_div, block_vector_map_neg, block_vector_map_neg]
    refine max_le ?_ (le_max_right _ _)
    have hj := path_rank_index_neg_estimate D S.generatorPencil2 hTwoNeZero9 hx hy
    have e : halfSymbol D S.δ0 (-(v 1 / v 3)) (-(v 2 / v 3)) =
        (halfSymbol D S.δ0 (-(v 1 / v 3)) (-(v 2 / v 3)) - halfSymbol D S.δ0 (v 1 / v 3) (v 2 / v 3)) +
          halfSymbol D S.δ0 (v 1 / v 3) (v 2 / v 3) := by ring
    rw [e]
    exact (S.projectedUnitValuation.map_add _ _).trans (max_le (hj.trans (le_max_right _ _)) (le_max_left _ _))
  have hpu : (∏ i, u i) = ∏ i, v i := (Equiv.prod_comp σ u).symm
  have hu0 : u 0 = v 0 := by rw [hvDef, Function.comp, hσ]
  have hfin : ∀ z : F, size D S.projectedUnitValuation S.δ0 (-v 1 / v 3) (-v 2 / v 3) ≤ S.projectedUnitValuation z →
      S.projectedUnitValuation ((∏ i, v i) ^ 2 * z ^ 14 / v 0 ^ 8) ^ 7 ≤ pairingGrowth D S.projectedUnitValuation S.δ0 v →
      nu2 S.projectedUnitValuation u ((auxiliaryExpression D S.δ0 q0 v / v 0) - (hAConditions D (S.δ d) (q d) v / v 0)) ≤
        S.projectedUnitValuation 2 ^ 49 * pairingGrowth D S.projectedUnitValuation S.δ0 u := by
    intro z hz hG
    unfold nu2
    rw [hpu, hu0, ← sub_div, hBudgetPerm]
    have hX : S.projectedUnitValuation (auxiliaryExpression D S.δ0 q0 v - hAConditions D (S.δ d) (q d) v) ≤ S.projectedUnitValuation 2 * S.projectedUnitValuation z ^ 2 :=
      hStep.trans (by gcongr)
    calc S.projectedUnitValuation ((∏ i, v i) ^ 2 * ((auxiliaryExpression D S.δ0 q0 v - hAConditions D (S.δ d) (q d) v) / v 0) ^ 7 / v 0) ^ 7
        ≤ (S.projectedUnitValuation 2 ^ 7 * S.projectedUnitValuation ((∏ i, v i) ^ 2 * z ^ 14 / v 0 ^ 8)) ^ 7 :=
          pow_le_pow_left' (valuation_ratio_of_twice_sq_bound S.projectedUnitValuation (hNonzero 0) hX) 7
      _ = S.projectedUnitValuation 2 ^ 49 * S.projectedUnitValuation ((∏ i, v i) ^ 2 * z ^ 14 / v 0 ^ 8) ^ 7 := by rw [mul_pow, ← pow_mul]
      _ ≤ S.projectedUnitValuation 2 ^ 49 * pairingGrowth D S.projectedUnitValuation S.δ0 v := by gcongr
  rcases le_max_iff.mp hSizeLe35 with h | h
  · exact hfin _ h hValBLe.2.2
  rcases le_max_iff.mp h with h | h
  · exact hfin _ h hValBLe.1
  · exact hfin _ h hValBLe.2.1

namespace matched_direction_error_bound

def swappedHeightTorusCorrection {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ q : F → F) (v : Fin 4 → F) : F :=
  v 0 * auxiliaryExpression D δ q (v ∘ Equiv.swap 0 2) / v 2 ^ 2 + logDeriv2 D (v 1 / v 3) * sumLogDerivRatios D v / v 2

def P {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (v : Fin 4 → F) : Γ :=
  max (w (logDeriv2 D (v 1 / v 3)) * max (w (v 0) / w (v 3) * w (logDeriv2 D (v 1 / v 3))) (w (logDeriv2 D (v 0 / v 1))))
    (w (v 0) / w (v 3) * max (w (halfSymbol D δ (v 1 / v 3) (v 0 / v 1))) (max (w (logDeriv2 D (v 0 / v 1))) (w (logDeriv2 D (v 1 / v 3)))) ^ 2)

def B {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F)
    (v : Fin 4 → F) : Γ :=
  max (max (w (logDeriv2 D (v 1 / v 3)) * w (logDeriv2 D (v 0 / v 1))) (w (logDeriv2 D (v 1 / v 3)) * w (logDeriv2 D (v 2 / v 3))))
    (max (w (v 0) / w (v 3) * max (w (logDeriv2 D (v 0 / v 1))) (w (logDeriv2 D (v 1 / v 3))) ^ 2) (w (v 3 * swappedHeightTorusCorrection D δ q v)))

def tripleFormDoubleSquareDefect {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ q : F → F) (v : Fin 4 → F) : F :=
  quadraticSymbol D δ q (-v 1 / v 3) (-v 0 / v 3) - 2 * logDeriv2 D (-v 1 / v 3) ^ 2 - quadraticSymbol D δ q (-v 1 / v 3) (1 + -(v 0 + v 1) / v 1)

def e2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ q : F → F) (v : Fin 4 → F) : F :=
  (1 + -(v 0 + v 1) / v 1) ^ 2 * quadraticSymbol D δ q (-v 1 / v 3) (1 + -(v 0 + v 1) / v 1) -
    (-(v 0 + v 1) / v 1) ^ 2 * quadraticSymbol D δ q (-v 1 / v 3) (-(v 0 + v 1) / v 1) -
    -(v 0 + v 1) / v 1 * logDeriv2 D (-v 1 / v 3) * (logDeriv2 D (-(v 0 + v 1) / v 1) - logDeriv2 D (-v 1 / v 3))

def tripleFormPairSumDefect {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ q : F → F) (v : Fin 4 → F) : F :=
  quadraticSymbol D δ q (-v 1 / v 3) ((v 0 + v 1) / v 3) - quadraticSymbol D δ q (-v 1 / v 3) (-(v 0 + v 1) / v 1) - logDeriv2 D (-v 1 / v 3) ^ 2

def ratioBlockCrossTerm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (v : Fin 4 → F) : F :=
  2 * logDeriv2 D (v 1 / v 3) * (-v 1 / v 3 * logDeriv2 D (v 1 / v 3) - (1 + (v 0 + v 1) / v 3) * logDeriv2 D (v 0 / v 1))

theorem matched_basic_pair_sum_ne_zero {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F}
    (hu : NondegenerateSolution D u) (σ : Perm (Fin 4)) : NondegenerateSolution D (u ∘ σ) where
  eq := by simpa [Function.comp] using (Equiv.sum_comp σ u).trans hu.eq
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (σ.injective.ne hij)
  exists_nondegenerate_index := by
    obtain ⟨i, j, h⟩ := hu.exists_nondegenerate_index
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem nu_comp_perm_fix_zero {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) (hσ : σ 0 = 0)
    (E : F) : nu2 w (u ∘ σ) E = nu2 w u E := by
  unfold nu2
  rw [show (∏ i, (u ∘ σ) i) = ∏ i, u i from Equiv.prod_comp σ u]
  simp [hσ]

theorem valuation_ratio_of_sum_zero {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) (hs : ∑ i, v i = 0)
    (h3 : v 3 ≠ 0) (h23 : w (v 2) = w (v 3)) : w (1 + (v 0 + v 1) / v 3) = 1 := by
  have hs' : v 0 + v 1 + v 2 + v 3 = 0 := by simpa [Fin.sum_univ_four] using hs
  have e : 1 + (v 0 + v 1) / v 3 = -(v 2 / v 3) := by
    field_simp
    linear_combination hs'
  rw [e, Valuation.map_neg, map_div₀, h23, div_self]
  exact (Valuation.ne_zero_iff w).2 h3

theorem valuation_mul_div_le_right {F : Type} [Field F] (w : Valuation F Γ) (X Y c : F) (hc : c ≠ 0)
    (hX : w X ≤ w c) : w (X * Y / c) ≤ w Y := by
  rw [map_div₀, map_mul, div_le_iff₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hc)),
    mul_comm (w Y)]
  gcongr

theorem path_zero_unit_estimates {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsApproximateDerivation2 2 w δ) : δ 0 = 0 ∧ w (δ 1) ≤ w 2 ∧ w (δ (-1)) ≤ w 2 := by
  have hm := hap.mul
  have ha := hap.add
  simp only [Nat.cast_ofNat] at hm ha
  have h0 : δ 0 = 0 := by
    have := hm 0 0
    simp only [mul_zero, zero_mul, sub_zero, map_zero] at this
    exact (Valuation.zero_iff w).1 (le_antisymm this zero_le)
  have h1 : w (δ 1) ≤ w 2 := by
    have := hm 1 1
    simp only [mul_one, one_mul, map_one] at this
    have e : δ 1 = -(δ 1 - δ 1 - δ 1) := by ring
    rw [e, Valuation.map_neg]
    exact this
  refine ⟨h0, h1, ?_⟩
  have := ha 1 (-1)
  simp only [add_neg_cancel, h0, map_one, Valuation.map_neg, max_self, mul_one] at this
  have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ h1)
  rw [Valuation.map_neg]
  exact this

theorem path_unit_ratio_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ)
    (δ : F → F) (h2 : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ) :
    (∀ g h : F, g ≠ 0 → h ≠ 0 → w (halfSymbol D δ (-g) h - halfSymbol D δ g h) ≤ w (logDeriv2 D h)) ∧
    (∀ g g' h : F, g ≠ 0 → g' ≠ 0 → h ≠ 0 → w (halfSymbol D δ (g * g') h - halfSymbol D δ g h - halfSymbol D δ g' h) ≤ w (logDeriv2 D h)) ∧
    (∀ g h : F, g ≠ 0 → 1 + g ≠ 0 → h ≠ 0 → w g ≤ 1 →
      w ((1 + g) * halfSymbol D δ (1 + g) h - g * halfSymbol D δ g h) ≤ w (logDeriv2 D h)) ∧
    (∀ g h : F, halfSymbol D δ g h = -halfSymbol D δ h g) := by
  obtain ⟨_, h1, hm1⟩ := path_zero_unit_estimates w δ hap
  have hm := hap.mul
  have ha := hap.add
  simp only [Nat.cast_ofNat] at hm ha
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g h hg hh
    by_cases hTwoEqZero : (2 : F) = 0
    · simp [halfSymbol, hTwoEqZero]
    have e : halfSymbol D δ (-g) h - halfSymbol D δ g h = -(δ (-g) + δ g) * logDeriv2 D h / (2 * g) := by
      unfold halfSymbol symbol logDeriv2
      rw [map_neg]
      field_simp
      ring
    rw [e]
    refine valuation_mul_div_le_right w _ _ _ (mul_ne_zero hTwoEqZero hg) ?_
    have e2 : -(δ (-g) + δ g) = -((δ (-1 * g) - -1 * δ g - g * δ (-1)) + g * δ (-1)) := by
      rw [neg_one_mul]
      ring
    rw [e2, Valuation.map_neg, map_mul]
    refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
    · exact (hm (-1) g).trans_eq (by simp)
    · rw [map_mul, mul_comm]
      gcongr
  · intro g g' h hg hg' hh
    by_cases hTwoEqZero : (2 : F) = 0
    · simp [halfSymbol, hTwoEqZero]
    have e : halfSymbol D δ (g * g') h - halfSymbol D δ g h - halfSymbol D δ g' h =
        (δ (g * g') - g * δ g' - g' * δ g) * logDeriv2 D h / (2 * g * g') := by
      unfold halfSymbol symbol logDeriv2
      simp only [Derivation.leibniz, smul_eq_mul]
      field_simp
      ring
    rw [e]
    refine valuation_mul_div_le_right w _ _ _ (mul_ne_zero (mul_ne_zero hTwoEqZero hg) hg') ?_
    rw [map_mul, map_mul, mul_assoc]
    exact hm g g'
  · intro g h hg hg1 hh hValPos19
    by_cases hTwoEqZero : (2 : F) = 0
    · simp [halfSymbol, hTwoEqZero]
    have e : (1 + g) * halfSymbol D δ (1 + g) h - g * halfSymbol D δ g h = (δ (1 + g) - δ g) * logDeriv2 D h / 2 := by
      unfold halfSymbol symbol logDeriv2
      simp only [map_add, Derivation.map_one_eq_zero, zero_add]
      field_simp
      ring
    rw [e]
    refine valuation_mul_div_le_right w _ _ _ hTwoEqZero ?_
    have e2 : δ (1 + g) - δ g = (δ (1 + g) - δ 1 - δ g) + δ 1 := by ring
    rw [e2]
    refine (Valuation.map_add _ _ _).trans (max_le ?_ h1)
    have := ha 1 g
    rw [map_one, max_eq_left hValPos19, mul_one] at this
    exact this
  · intro g h
    unfold halfSymbol symbol
    ring

theorem eq_of_dim_eq_of_orders_zero (a b : Γ) (ha : a ≠ 0) (hb : b ≠ 0) (hl : size2 a = size2 b) (hOrderZero29 : secondaryOrder a = 0)
    (hOrderZeroB : secondaryOrder b = 0) : a = b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [size2, secondaryOrder, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe] at hl hOrderZero29 hOrderZeroB
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext hl (by omega)

theorem direction_eq_of_dim_eq {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D)
    (d : S.Dir) (v : Fin 4 → F) (hWitness : ∀ i, v i ≠ 0) (h1 : LocalConfiguration D (S.w d) v) : S.projectedUnitValuation (v 0) = S.projectedUnitValuation (v 1) := by
  unfold LocalConfiguration at h1
  have hd : S.w d (v 0) = S.w d (v 1) := by
    by_contra hNonzero
    have h := h1.2.1
    rw [Valuation.map_add_of_distinct_val (S.w d) hNonzero] at h
    exact absurd h (not_lt.2 (le_max_right _ _))
  apply eq_of_dim_eq_of_orders_zero
  · exact (Valuation.ne_zero_iff _).2 (hWitness 0)
  · exact (Valuation.ne_zero_iff _).2 (hWitness 1)
  · rw [← S.size d, ← S.size d, hd]
  · exact S.real2 _
  · exact S.real2 _

theorem block_vector_div_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    logDeriv2 D (x / y) = D x / x - D y / y := by
  unfold logDeriv2
  rw [D.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem tuple_triple_form_identity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ q : F → F)
    (v : Fin 4 → F) (hWitness : NondegenerateSolution D v) :
    v 3 * (swappedHeightTorusCorrection D δ q v - hAConditions D δ q v / v 0) * (1 + (v 0 + v 1) / v 3) ^ 2 =
      ratioBlockCrossTerm D v + -v 0 / v 1 * (-v 1 / v 3) * tripleFormDoubleSquareDefect D δ q v + -v 1 / v 3 * e2 D δ q v / (-v 0 / v 1) -
        (-(v 0 + v 1) / v 1) ^ 2 * (-v 1 / v 3) * tripleFormPairSumDefect D δ q v / (-v 0 / v 1) := by
  obtain ⟨heq, hNonzero, hoff, -⟩ := hWitness
  have h0 := hNonzero 0
  have h1 := hNonzero 1
  have h2 := hNonzero 2
  have h3 := hNonzero 3
  have hSumNeZero4 : v 0 + v 1 ≠ 0 := hoff 0 1 (by decide)
  have hs : v 2 = -(v 0 + v 1 + v 3) := by
    rw [Fin.sum_univ_four] at heq
    linear_combination heq
  unfold swappedHeightTorusCorrection auxiliaryExpression hAConditions sumLogDerivRatios tripleFormDoubleSquareDefect e2 tripleFormPairSumDefect ratioBlockCrossTerm
  simp only [Function.comp_apply, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 4) ≠ 0) (by decide : (1 : Fin 4) ≠ 2),
    Equiv.swap_apply_of_ne_of_ne (by decide : (3 : Fin 4) ≠ 0) (by decide : (3 : Fin 4) ≠ 2)]
  generalize quadraticSymbol D δ q (-v 1 / v 3) (-v 0 / v 3) = f1
  generalize quadraticSymbol D δ q (-v 1 / v 3) (1 + -(v 0 + v 1) / v 1) = f2
  generalize quadraticSymbol D δ q (-v 1 / v 3) (-(v 0 + v 1) / v 1) = hBranch15
  generalize quadraticSymbol D δ q (-v 1 / v 3) ((v 0 + v 1) / v 3) = hConstraint
  rw [block_vector_div_identity D h1 h3, block_vector_div_identity D (neg_ne_zero.2 h1) h3,
    block_vector_div_identity D h0 h1, block_vector_div_identity D h2 h3, block_vector_div_identity D hSumNeZero4 h3,
    block_vector_div_identity D (neg_ne_zero.2 hSumNeZero4) h1]
  have hSum013NeZero : v 0 + v 1 + v 3 ≠ 0 := by
    intro h
    exact h2 (by rw [hs, h, neg_zero])
  rw [hs]
  simp only [map_neg, map_add]
  generalize D (v 0) = d0
  generalize D (v 1) = d1
  generalize D (v 3) = d3
  generalize v 0 = a at *
  generalize v 1 = b at *
  generalize v 3 = c at *
  have hbc : c + (a + b) ≠ 0 := by rwa [add_comm]
  field_simp
  ring

theorem triple_form_expansion {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (g h : F) : quadraticSymbol D δ q g h = quadraticSymbol D δ q h g := by
  unfold quadraticSymbol halfSymbol symbol
  ring

theorem block_vector_neg_apply {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) : logDeriv2 D (-g) = logDeriv2 D g := by
  simp [logDeriv2, neg_div_neg_eq]

theorem block_vector_ratio_difference {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g g' : F) (hg : g ≠ 0) (hg' : g' ≠ 0) : logDeriv2 D (g * g') = logDeriv2 D g + logDeriv2 D g' := by
  simp only [logDeriv2, Derivation.leibniz, smul_eq_mul]
  field_simp
  ring

theorem valuation_four_term_bound2 {F : Type} [Field F] (w : Valuation F Γ) (a b c d : F) (m : Γ)
    (ha : w a ≤ m) (hb : w b ≤ m) (hc : w c ≤ m) (hd : w d ≤ m) : w (a + b + c + d) ≤ m :=
  (w.map_add _ _).trans (max_le ((w.map_add _ _).trans
    (max_le ((w.map_add _ _).trans (max_le ha hb)) hc)) hd)

theorem path_four_term_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ)
    (U : F) (hU : U ≠ 0) : w (halfSymbol D δ (-1) U) ≤ w (logDeriv2 D U) := by
  have hIndexJ := (path_unit_ratio_estimate D w δ h2 hap).1 1 U one_ne_zero hU
  have e : halfSymbol D δ 1 U = δ 1 / 2 * logDeriv2 D U := by
    simp only [halfSymbol, symbol, logDeriv2, Derivation.map_one_eq_zero]
    ring
  have h1 : w (δ 1) ≤ w 2 := by
    have := hap.mul 1 1
    simp only [mul_one, one_mul, map_one, Nat.cast_ofNat] at this
    rwa [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at this
  have h3 : w (halfSymbol D δ 1 U) ≤ w (logDeriv2 D U) := by
    rw [e, map_mul, map_div₀]
    calc w (δ 1) / w 2 * w (logDeriv2 D U) ≤ 1 * w (logDeriv2 D U) := by
          gcongr
          exact div_le_one_of_le₀ h1 zero_le
      _ = w (logDeriv2 D U) := one_mul _
  calc w (halfSymbol D δ (-1) U) = w ((halfSymbol D δ (-1) U - halfSymbol D δ 1 U) + halfSymbol D δ 1 U) := by ring_nf
    _ ≤ max _ _ := w.map_add _ _
    _ ≤ w (logDeriv2 D U) := max_le hIndexJ h3

theorem triple_form_bound_of_box_estimates (hL : QuadraticSymbolBounds) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Fin 4 → F) (hWitness : NondegenerateSolution D v) (w : Valuation F Γ) (δ q : F → F) (h2 : w 2 < 1)
    (hap : IsApproximateDerivation2 2 w δ) (hq : QuadraticCorrectionBounds w δ q)
    (hSumNeZero4 : w (v 0) = w (v 1)) (h23 : w (v 2) = w (v 3)) (hValZeroLtThree : w (v 0) < w (v 3)) :
    w (-v 0 / v 1 * (-v 1 / v 3) * tripleFormDoubleSquareDefect D δ q v) ≤ w 2 * P D w δ v := by
  have hl := hL K F D v hWitness w δ q h2 hap hq
  have hIndexJ := path_unit_ratio_estimate D w δ h2 hap
  have h0 := hWitness.ne 0
  have h1 := hWitness.ne 1
  have h3 := hWitness.ne 3
  have hU : -v 1 / v 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 h1) h3
  have hA : -v 0 / v 1 ≠ 0 := div_ne_zero (neg_ne_zero.2 h0) h1
  have hAU : -v 0 / v 1 * (-v 1 / v 3) ≠ 0 := mul_ne_zero hA hU
  have eA : 1 + -(v 0 + v 1) / v 1 = -v 0 / v 1 := by
    field_simp
    ring
  have eB : -v 0 / v 3 = -1 * (-v 0 / v 1 * (-v 1 / v 3)) := by
    field_simp
  have hcU : logDeriv2 D (-v 1 / v 3) = logDeriv2 D (v 1 / v 3) := by
    rw [neg_div, block_vector_neg_apply]
  have hBlockNegEq2 : logDeriv2 D (-v 0 / v 1) = logDeriv2 D (v 0 / v 1) := by
    rw [neg_div, block_vector_neg_apply]
  obtain ⟨M, hM⟩ : ∃ M : Γ, M = max (w (halfSymbol D δ (v 1 / v 3) (v 0 / v 1)))
      (max (w (logDeriv2 D (v 0 / v 1))) (w (logDeriv2 D (v 1 / v 3)))) := ⟨_, rfl⟩
  have hLogDerivULe : w (logDeriv2 D (-v 1 / v 3)) ≤ M := by
    rw [hcU, hM]
    exact le_max_of_le_right (le_max_right _ _)
  have hBlockNegBound : w (logDeriv2 D (-v 0 / v 1)) ≤ M := by
    rw [hBlockNegEq2, hM]
    exact le_max_of_le_right (le_max_left _ _)
  have hJetBound2 : w (halfSymbol D δ (v 1 / v 3) (v 0 / v 1)) ≤ M := by
    rw [hM]
    exact le_max_left _ _
  have hNegRankLeM : w (halfSymbol D δ (-v 0 / v 1) (-v 1 / v 3)) ≤ M := by
    have s1 := hIndexJ.1 (v 1 / v 3) (-v 0 / v 1) (div_ne_zero h1 h3) hA
    have s2 := hIndexJ.1 (v 0 / v 1) (v 1 / v 3) (div_ne_zero h0 h1) (div_ne_zero h1 h3)
    have s2' : w (halfSymbol D δ (-v 0 / v 1) (v 1 / v 3) - halfSymbol D δ (v 0 / v 1) (v 1 / v 3)) ≤ M := by
      rw [neg_div]
      refine s2.trans ?_
      rw [hM]
      exact le_max_of_le_right (le_max_right _ _)
    have s1' : w (halfSymbol D δ (-v 1 / v 3) (-v 0 / v 1) - halfSymbol D δ (v 1 / v 3) (-v 0 / v 1)) ≤ M := by
      rw [neg_div (v 3) (v 1)]
      exact s1.trans hBlockNegBound
    rw [hIndexJ.2.2.2, Valuation.map_neg]
    calc w (halfSymbol D δ (-v 1 / v 3) (-v 0 / v 1))
        = w ((halfSymbol D δ (-v 1 / v 3) (-v 0 / v 1) - halfSymbol D δ (v 1 / v 3) (-v 0 / v 1)) +
            halfSymbol D δ (v 1 / v 3) (-v 0 / v 1)) := by rw [sub_add_cancel]
      _ ≤ max _ _ := w.map_add _ _
      _ ≤ M := by
        refine max_le s1' ?_
        rw [hIndexJ.2.2.2, Valuation.map_neg]
        calc w (halfSymbol D δ (-v 0 / v 1) (v 1 / v 3))
            = w ((halfSymbol D δ (-v 0 / v 1) (v 1 / v 3) - halfSymbol D δ (v 0 / v 1) (v 1 / v 3)) +
                halfSymbol D δ (v 0 / v 1) (v 1 / v 3)) := by rw [sub_add_cancel]
          _ ≤ max _ _ := w.map_add _ _
          _ ≤ M := by
            refine max_le s2' ?_
            rw [hIndexJ.2.2.2, Valuation.map_neg]
            exact hJetBound2
  have hom1 : logDeriv2 D (-1 : F) = 0 := by simp [logDeriv2]
  have hJetSelfZero3 : halfSymbol D δ (-v 1 / v 3) (-v 1 / v 3) = 0 := by simp [halfSymbol, symbol]
  have hs1 : size D w δ (-1) (-v 1 / v 3) ≤ M := by
    unfold size
    rw [hom1, map_zero]
    exact max_le ((path_four_term_estimate D w δ h2 hap _ hU).trans hLogDerivULe) (max_le zero_le hLogDerivULe)
  have hSizeLe36 : size D w δ (-v 0 / v 1) (-v 1 / v 3) ≤ M :=
    max_le hNegRankLeM (max_le hBlockNegBound hLogDerivULe)
  have hSizeLe37 : size D w δ (-v 0 / v 1 * (-v 1 / v 3)) (-v 1 / v 3) ≤ M := by
    unfold size
    have t := hIndexJ.2.1 (-v 0 / v 1) (-v 1 / v 3) (-v 1 / v 3) hA hU hU
    rw [hJetSelfZero3, sub_zero] at t
    refine max_le ?_ (max_le ?_ hLogDerivULe)
    · calc w (halfSymbol D δ (-v 0 / v 1 * (-v 1 / v 3)) (-v 1 / v 3))
          = w ((halfSymbol D δ (-v 0 / v 1 * (-v 1 / v 3)) (-v 1 / v 3) -
                halfSymbol D δ (-v 0 / v 1) (-v 1 / v 3)) +
              halfSymbol D δ (-v 0 / v 1) (-v 1 / v 3)) := by rw [sub_add_cancel]
        _ ≤ max _ _ := w.map_add _ _
        _ ≤ M := max_le (t.trans hLogDerivULe) hNegRankLeM
    · rw [block_vector_ratio_difference D _ _ hA hU]
      exact (w.map_add _ _).trans (max_le hBlockNegBound hLogDerivULe)
  have hSizeLe34 : size D w δ (-v 1 / v 3) (-v 1 / v 3) ≤ M := by
    unfold size
    rw [hJetSelfZero3, map_zero]
    exact max_le zero_le (max_le hLogDerivULe hLogDerivULe)
  have T1 := (hl (-1) (-v 1 / v 3) (-v 0 / v 1 * (-v 1 / v 3)) (neg_ne_zero.2 one_ne_zero) hU hAU).1
  have hInterpFst := (hl (-v 0 / v 1) (-v 1 / v 3) (-v 1 / v 3) hA hU hU).1
  have hUnitRankBound := (hl 1 (-v 1 / v 3) 1 one_ne_zero hU one_ne_zero).2
  have mono : ∀ a : Γ, a ≤ M → w 2 * a ^ 2 ≤ w 2 * M ^ 2 :=
    fun a ha => mul_le_mul_right (pow_le_pow_left' ha 2) _
  have he1 : tripleFormDoubleSquareDefect D δ q v =
      (quadraticSymbol D δ q (-1 * (-v 0 / v 1 * (-v 1 / v 3))) (-v 1 / v 3) - quadraticSymbol D δ q (-1) (-v 1 / v 3) -
          quadraticSymbol D δ q (-v 0 / v 1 * (-v 1 / v 3)) (-v 1 / v 3)) +
        (quadraticSymbol D δ q (-v 0 / v 1 * (-v 1 / v 3)) (-v 1 / v 3) -
          quadraticSymbol D δ q (-v 0 / v 1) (-v 1 / v 3) -
          quadraticSymbol D δ q (-v 1 / v 3) (-v 1 / v 3)) +
        (quadraticSymbol D δ q (-1) (-v 1 / v 3) - logDeriv2 D (-v 1 / v 3) ^ 2) +
        (quadraticSymbol D δ q (-v 1 / v 3) (-v 1 / v 3) - logDeriv2 D (-v 1 / v 3) ^ 2) := by
    unfold tripleFormDoubleSquareDefect
    rw [eA, eB, triple_form_expansion D δ q (-v 1 / v 3) (-1 * (-v 0 / v 1 * (-v 1 / v 3))),
      triple_form_expansion D δ q (-v 1 / v 3) (-v 0 / v 1)]
    ring
  have he : w (tripleFormDoubleSquareDefect D δ q v) ≤ w 2 * M ^ 2 := by
    rw [he1]
    exact valuation_four_term_bound2 w _ _ _ _ _ (T1.trans (mono _ (max_le hs1 hSizeLe37)))
      (hInterpFst.trans (mono _ (max_le hSizeLe36 hSizeLe34))) (hUnitRankBound.1.trans (mono _ hLogDerivULe)) (hUnitRankBound.2.1.trans (mono _ hLogDerivULe))
  have hρ : w (-v 0 / v 1 * (-v 1 / v 3)) = w (v 0) / w (v 3) := by
    rw [map_mul, map_div₀, map_div₀, Valuation.map_neg, Valuation.map_neg, hSumNeZero4,
      div_self ((Valuation.ne_zero_iff w).2 h1), one_mul]
  rw [Valuation.map_mul w (-v 0 / v 1 * (-v 1 / v 3)), hρ]
  unfold P
  rw [← hM]
  calc w (v 0) / w (v 3) * w (tripleFormDoubleSquareDefect D δ q v) ≤ w (v 0) / w (v 3) * (w 2 * M ^ 2) :=
        mul_le_mul_right he _
    _ = w 2 * (w (v 0) / w (v 3) * M ^ 2) := mul_left_comm _ _ _
    _ ≤ _ := mul_le_mul_right (le_max_right _ _) _

theorem block_vector_neg_argument {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) : logDeriv2 D (-g) = logDeriv2 D g := by
  simp [logDeriv2, neg_div_neg_eq]

theorem path_neg_argument_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ) (g h : F) (hg : g ≠ 0)
    (hh : h ≠ 0) :
    w (halfSymbol D δ (-g) (-h)) ≤ max (w (halfSymbol D δ g h)) (max (w (logDeriv2 D g)) (w (logDeriv2 D h))) := by
  obtain ⟨hJs, -, -, hUnitRatio⟩ := path_unit_ratio_estimate D w δ h2 hap
  have e1 := hJs g (-h) hg (neg_ne_zero.2 hh)
  have e2 := hJs h g hh hg
  rw [block_vector_neg_argument] at e1
  have hsplit : halfSymbol D δ (-g) (-h) = (halfSymbol D δ (-g) (-h) - halfSymbol D δ g (-h))
      + (-(halfSymbol D δ (-h) g - halfSymbol D δ h g)) + halfSymbol D δ g h := by
    linear_combination hUnitRatio g (-h) - hUnitRatio g h
  rw [hsplit]
  refine (w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le ?_ ?_)) (le_max_left _ _))
  · exact e1.trans ((le_max_right _ _).trans (le_max_right _ _))
  · rw [Valuation.map_neg]
    exact e2.trans ((le_max_left _ _).trans (le_max_right _ _))

theorem negated_bound_of_box_estimates (hL : QuadraticSymbolBounds) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Fin 4 → F) (hWitness : NondegenerateSolution D v) (w : Valuation F Γ) (δ q : F → F) (h2 : w 2 < 1)
    (hap : IsApproximateDerivation2 2 w δ) (hq : QuadraticCorrectionBounds w δ q)
    (hSumNeZero4 : w (v 0) = w (v 1)) (h23 : w (v 2) = w (v 3)) (hValZeroLtThree : w (v 0) < w (v 3)) :
    w (ratioBlockCrossTerm D v) ≤ w 2 * P D w δ v ∧ w (-v 1 / v 3 * e2 D δ q v / (-v 0 / v 1)) ≤ w 2 * P D w δ v := by
  have hNonzero := hWitness.ne
  have hv1 : v 1 ≠ 0 := hNonzero 1
  have hControlled11 : v 1 / v 3 ≠ 0 := div_ne_zero (hNonzero 1) (hNonzero 3)
  have hRatioNeZero7 : v 0 / v 1 ≠ 0 := div_ne_zero (hNonzero 0) (hNonzero 1)
  have hw1 : w (v 1) ≠ 0 := (Valuation.ne_zero_iff w).2 (hNonzero 1)
  have hU : w (-v 1 / v 3) = w (v 0) / w (v 3) := by rw [map_div₀, Valuation.map_neg, ← hSumNeZero4]
  have hA1 : w (v 0 / v 1) = 1 := by rw [map_div₀, hSumNeZero4, div_self hw1]
  have hA : w (-v 0 / v 1) = 1 := by rw [neg_div, Valuation.map_neg, hA1]
  have hunit := valuation_ratio_of_sum_zero w v hWitness.eq (hNonzero 3) h23
  have hPEq : P D w δ v = max (w (logDeriv2 D (v 1 / v 3)) *
      max (w (v 0) / w (v 3) * w (logDeriv2 D (v 1 / v 3))) (w (logDeriv2 D (v 0 / v 1))))
      (w (v 0) / w (v 3) * max (w (halfSymbol D δ (v 1 / v 3) (v 0 / v 1)))
        (max (w (logDeriv2 D (v 0 / v 1))) (w (logDeriv2 D (v 1 / v 3)))) ^ 2) := rfl
  constructor
  · unfold ratioBlockCrossTerm
    rw [map_mul, map_mul, mul_assoc]
    refine mul_le_mul_right ?_ _
    have hx : w (-v 1 / v 3 * logDeriv2 D (v 1 / v 3)) = w (v 0) / w (v 3) * w (logDeriv2 D (v 1 / v 3)) := by
      rw [map_mul, hU]
    have hy : w ((1 + (v 0 + v 1) / v 3) * logDeriv2 D (v 0 / v 1)) = w (logDeriv2 D (v 0 / v 1)) := by
      rw [map_mul, hunit, one_mul]
    have hsub : w (-v 1 / v 3 * logDeriv2 D (v 1 / v 3) - (1 + (v 0 + v 1) / v 3) * logDeriv2 D (v 0 / v 1)) ≤
        max (w (v 0) / w (v 3) * w (logDeriv2 D (v 1 / v 3))) (w (logDeriv2 D (v 0 / v 1))) :=
      (w.map_sub _ _).trans (le_of_eq (by rw [hx, hy]))
    refine (mul_le_mul_right hsub _).trans ?_
    rw [hPEq]
    exact le_max_left _ _
  · have hg : -v 1 / v 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 (hNonzero 1)) (hNonzero 3)
    have hh : -(v 0 + v 1) / v 1 ≠ 0 :=
      div_ne_zero (neg_ne_zero.2 (hWitness.off 0 1 (by decide))) (hNonzero 1)
    have hOnePlusEq : 1 + -(v 0 + v 1) / v 1 = -(v 0 / v 1) := by
      field_simp
      ring
    have hRatioLeOne : w (-(v 0 + v 1) / v 1) ≤ 1 := by
      rw [show -(v 0 + v 1) / v 1 = -(v 0 / v 1) - 1 by field_simp; ring]
      refine (w.map_sub _ _).trans (max_le ?_ ?_)
      · rw [Valuation.map_neg, hA1]
      · rw [map_one]
    have hS := (hL K F D v hWitness w δ q h2 hap hq (-v 1 / v 3) (-(v 0 + v 1) / v 1) (-v 1 / v 3)
      hg hh hg).2.2.2 hRatioLeOne (by rw [hOnePlusEq, Valuation.map_neg, hA1])
    have hS' : w (e2 D δ q v) ≤ w 2 * max (w (halfSymbol D δ (-v 1 / v 3) (1 + -(v 0 + v 1) / v 1)))
        (w (logDeriv2 D (-v 1 / v 3))) * w (logDeriv2 D (-v 1 / v 3)) := hS
    rw [hOnePlusEq, neg_div, block_vector_neg_argument] at hS'
    have hIndexJ := path_neg_argument_estimate D w δ h2 hap (v 1 / v 3) (v 0 / v 1) hControlled11 hRatioNeZero7
    have hValProdEq : w (-v 1 / v 3 * e2 D δ q v / (-v 0 / v 1)) =
        w (v 0) / w (v 3) * w (e2 D δ q v) := by
      rw [map_div₀, map_mul, hU, hA, div_one]
    have hM1 : max (w (halfSymbol D δ (-(v 1 / v 3)) (-(v 0 / v 1)))) (w (logDeriv2 D (v 1 / v 3))) ≤
        max (w (halfSymbol D δ (v 1 / v 3) (v 0 / v 1)))
          (max (w (logDeriv2 D (v 0 / v 1))) (w (logDeriv2 D (v 1 / v 3)))) :=
      max_le (hIndexJ.trans (max_le (le_max_left _ _)
        (max_le ((le_max_right _ _).trans (le_max_right _ _))
          ((le_max_left _ _).trans (le_max_right _ _)))))
        ((le_max_right _ _).trans (le_max_right _ _))
    have hM2 : w (logDeriv2 D (v 1 / v 3)) ≤
        max (w (halfSymbol D δ (v 1 / v 3) (v 0 / v 1)))
          (max (w (logDeriv2 D (v 0 / v 1))) (w (logDeriv2 D (v 1 / v 3)))) :=
      (le_max_right _ _).trans (le_max_right _ _)
    rw [hValProdEq, hPEq]
    refine (mul_le_mul_right (hS'.trans (mul_le_mul' (mul_le_mul_right hM1 _) hM2)) _).trans ?_
    refine le_of_eq_of_le ?_ (mul_le_mul_right (le_max_right _ _) _)
    rw [sq]
    ac_rfl

theorem triple_form_formula {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (g h : F) : quadraticSymbol D δ q g h = quadraticSymbol D δ q h g := by
  unfold quadraticSymbol halfSymbol symbol
  ring

theorem block_vector_neg_input {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : logDeriv2 D (-g) = logDeriv2 D g := by
  unfold logDeriv2
  rw [map_neg, neg_div_neg_eq]

theorem valuation_le_max_sub_right {F : Type} [Field F] (w : Valuation F Γ) (a b : F) :
    w a ≤ max (w (a - b)) (w b) := by
  simpa using w.map_add (a - b) b

theorem mul_max_le_of_mul_le2 (a b c X : Γ) (hb : a * b ≤ X) (hc : a * c ≤ X) :
    a * max b c ≤ X := by
  rcases max_choice b c with e | e <;> rw [e] <;> assumption

theorem max_bound_of_box_estimates (hL : QuadraticSymbolBounds) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (v : Fin 4 → F) (hWitness : NondegenerateSolution D v)
    (w : Valuation F Γ) (δ q : F → F) (h2 : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ) (hq : QuadraticCorrectionBounds w δ q)
    (g U : F) (hg : g ≠ 0) (hU : U ≠ 0) :
    w (quadraticSymbol D δ q U (g * U) - quadraticSymbol D δ q U g - logDeriv2 D U ^ 2) ≤
      w 2 * max (size D w δ g U) (w (logDeriv2 D U)) ^ 2 := by
  obtain ⟨c1, -, hFineThree, -⟩ := hL K F D v hWitness w δ q h2 hap hq g U U hg hU hU
  have hJetSelfZero3 : size D w δ U U = w (logDeriv2 D U) := by
    simp only [size, halfSymbol, symbol, sub_self, zero_div, map_zero, max_self]
    exact max_eq_right zero_le
  rw [hJetSelfZero3] at c1
  have e : quadraticSymbol D δ q U (g * U) - quadraticSymbol D δ q U g - logDeriv2 D U ^ 2 =
      (quadraticSymbol D δ q (g * U) U - quadraticSymbol D δ q g U - quadraticSymbol D δ q U U) +
        (quadraticSymbol D δ q U U - logDeriv2 D U ^ 2) := by
    rw [triple_form_formula D δ q U (g * U), triple_form_formula D δ q U g]
    ring
  rw [e]
  refine (Valuation.map_add w _ _).trans (max_le c1 (hFineThree.trans ?_))
  gcongr
  exact le_max_right _ _

theorem comparison_of_box_estimates (hL : QuadraticSymbolBounds) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Fin 4 → F) (hWitness : NondegenerateSolution D v) (w : Valuation F Γ) (δ q : F → F) (h2 : w 2 < 1)
    (hap : IsApproximateDerivation2 2 w δ) (hq : QuadraticCorrectionBounds w δ q)
    (hSumNeZero4 : w (v 0) = w (v 1)) (h23 : w (v 2) = w (v 3)) (hValZeroLtThree : w (v 0) < w (v 3)) :
    w ((-(v 0 + v 1) / v 1) ^ 2 * (-v 1 / v 3) * tripleFormPairSumDefect D δ q v / (-v 0 / v 1)) ≤ w 2 * P D w δ v := by
  have n0 := hWitness.ne 0
  have n1 := hWitness.ne 1
  have hThreeNeZero := hWitness.ne 3
  have hSumNeZero5 : v 0 + v 1 ≠ 0 := hWitness.off 0 1 (by decide)
  obtain ⟨jetFirst, -, hPathRatio, hJetAntisymm⟩ := path_unit_ratio_estimate D w δ h2 hap
  have hb : (v 0 + v 1) / v 3 = (-(v 0 + v 1) / v 1) * (-v 1 / v 3) := by
    field_simp
  have hA1 : 1 + -(v 0 + v 1) / v 1 = -v 0 / v 1 := by
    field_simp
    ring
  have hRatioSubEq : -(v 0 + v 1) / v 1 = -v 0 / v 1 - 1 := by
    field_simp
    ring
  have hRatioNeZero : -(v 0 + v 1) / v 1 ≠ 0 := div_ne_zero (neg_ne_zero.2 hSumNeZero5) n1
  have hNegV01NeZero : -v 0 / v 1 ≠ 0 := div_ne_zero (neg_ne_zero.2 n0) n1
  have hNegV13NeZero : -v 1 / v 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 n1) hThreeNeZero
  have hV01NeZero : v 0 / v 1 ≠ 0 := div_ne_zero n0 n1
  have hRatioNeZero6 : v 1 / v 3 ≠ 0 := div_ne_zero n1 hThreeNeZero
  have hValV1NeZero : w (v 1) ≠ 0 := (Valuation.ne_zero_iff w).2 n1
  have hValRatioOne : w (-v 0 / v 1) = 1 := by
    rw [map_div₀, Valuation.map_neg, hSumNeZero4, div_self hValV1NeZero]
  have hValNegRatio : w (-v 1 / v 3) = w (v 0) / w (v 3) := by
    rw [map_div₀, Valuation.map_neg, hSumNeZero4]
  have hRatioLeOneAlt : w (-(v 0 + v 1) / v 1) ≤ 1 := by
    rw [hRatioSubEq]
    refine (Valuation.map_sub w _ _).trans ?_
    rw [hValRatioOne, map_one, max_self]
  have hBlockNeg13 : logDeriv2 D (-v 1 / v 3) = logDeriv2 D (v 1 / v 3) := by
    rw [neg_div, block_vector_neg_input]
  have hBlockNegEq : logDeriv2 D (-v 0 / v 1) = logDeriv2 D (v 0 / v 1) := by
    rw [neg_div, block_vector_neg_input]
  have hNegRankLeMax : w (halfSymbol D δ (-v 0 / v 1) (-v 1 / v 3)) ≤ max (w (halfSymbol D δ (v 1 / v 3) (v 0 / v 1)))
      (max (w (logDeriv2 D (v 0 / v 1))) (w (logDeriv2 D (v 1 / v 3)))) := by
    rw [hJetAntisymm, Valuation.map_neg, neg_div, neg_div]
    have a1 := jetFirst (v 1 / v 3) (-(v 0 / v 1)) hRatioNeZero6 (neg_ne_zero.2 hV01NeZero)
    have a2 := jetFirst (v 0 / v 1) (v 1 / v 3) hV01NeZero hRatioNeZero6
    rw [block_vector_neg_input] at a1
    have hJetSymm : w (halfSymbol D δ (v 1 / v 3) (-(v 0 / v 1))) = w (halfSymbol D δ (-(v 0 / v 1)) (v 1 / v 3)) := by
      rw [hJetAntisymm, Valuation.map_neg]
    have hJetSymm01 : w (halfSymbol D δ (v 0 / v 1) (v 1 / v 3)) = w (halfSymbol D δ (v 1 / v 3) (v 0 / v 1)) := by
      rw [hJetAntisymm, Valuation.map_neg]
    refine (valuation_le_max_sub_right w _ (halfSymbol D δ (v 1 / v 3) (-(v 0 / v 1)))).trans (max_le ?_ ?_)
    · exact a1.trans (le_max_of_le_right (le_max_left _ _))
    · rw [hJetSymm]
      refine (valuation_le_max_sub_right w _ (halfSymbol D δ (v 0 / v 1) (v 1 / v 3))).trans (max_le ?_ ?_)
      · exact a2.trans (le_max_of_le_right (le_max_right _ _))
      · rw [hJetSymm01]
        exact le_max_left _ _
  have hMulBlockBound : w (-(v 0 + v 1) / v 1) * w (logDeriv2 D (-v 1 / v 3)) ≤
      max (w (halfSymbol D δ (v 1 / v 3) (v 0 / v 1)))
        (max (w (logDeriv2 D (v 0 / v 1))) (w (logDeriv2 D (v 1 / v 3)))) := by
    rw [hBlockNeg13]
    exact (mul_le_of_le_one_left' hRatioLeOneAlt).trans (le_max_of_le_right (le_max_right _ _))
  have hMulBlockSelf : w (-(v 0 + v 1) / v 1) * w (logDeriv2 D (-(v 0 + v 1) / v 1)) ≤
      max (w (halfSymbol D δ (v 1 / v 3) (v 0 / v 1)))
        (max (w (logDeriv2 D (v 0 / v 1))) (w (logDeriv2 D (v 1 / v 3)))) := by
    have e : -(v 0 + v 1) / v 1 * logDeriv2 D (-(v 0 + v 1) / v 1) = -v 0 / v 1 * logDeriv2 D (-v 0 / v 1) := by
      unfold logDeriv2
      rw [mul_div_cancel₀ _ hRatioNeZero, mul_div_cancel₀ _ hNegV01NeZero, hRatioSubEq, map_sub, Derivation.map_one_eq_zero,
        sub_zero]
    rw [← map_mul, e, map_mul, hValRatioOne, one_mul, hBlockNegEq]
    exact le_max_of_le_right (le_max_left _ _)
  have hMulJetBound : w (-(v 0 + v 1) / v 1) * w (halfSymbol D δ (-(v 0 + v 1) / v 1) (-v 1 / v 3)) ≤
      max (w (halfSymbol D δ (v 1 / v 3) (v 0 / v 1)))
        (max (w (logDeriv2 D (v 0 / v 1))) (w (logDeriv2 D (v 1 / v 3)))) := by
    have t := hPathRatio (-(v 0 + v 1) / v 1) (-v 1 / v 3) hRatioNeZero (by rw [hA1]; exact hNegV01NeZero) hNegV13NeZero hRatioLeOneAlt
    rw [hA1, hBlockNeg13] at t
    rw [← map_mul]
    refine (valuation_le_max_sub_right w _ (-v 0 / v 1 * halfSymbol D δ (-v 0 / v 1) (-v 1 / v 3))).trans
      (max_le ?_ ?_)
    · rw [← Valuation.map_neg, neg_sub]
      exact t.trans (le_max_of_le_right (le_max_right _ _))
    · rw [map_mul, hValRatioOne, one_mul]
      exact hNegRankLeMax
  have hMulSizeBound2 : w (-(v 0 + v 1) / v 1) * max (size D w δ (-(v 0 + v 1) / v 1) (-v 1 / v 3))
      (w (logDeriv2 D (-v 1 / v 3))) ≤
      max (w (halfSymbol D δ (v 1 / v 3) (v 0 / v 1)))
        (max (w (logDeriv2 D (v 0 / v 1))) (w (logDeriv2 D (v 1 / v 3)))) := by
    refine mul_max_le_of_mul_le2 _ _ _ _ ?_ hMulBlockBound
    exact mul_max_le_of_mul_le2 _ _ _ _ hMulJetBound (mul_max_le_of_mul_le2 _ _ _ _ hMulBlockSelf hMulBlockBound)
  have E := max_bound_of_box_estimates hL D v hWitness w δ q h2 hap hq _ _ hRatioNeZero hNegV13NeZero
  unfold tripleFormPairSumDefect
  rw [hb, map_div₀, hValRatioOne, div_one, map_mul, map_mul, map_pow, hValNegRatio]
  calc w (-(v 0 + v 1) / v 1) ^ 2 * (w (v 0) / w (v 3)) *
        w (quadraticSymbol D δ q (-v 1 / v 3) (-(v 0 + v 1) / v 1 * (-v 1 / v 3)) -
          quadraticSymbol D δ q (-v 1 / v 3) (-(v 0 + v 1) / v 1) - logDeriv2 D (-v 1 / v 3) ^ 2)
      ≤ w (-(v 0 + v 1) / v 1) ^ 2 * (w (v 0) / w (v 3)) *
        (w 2 * max (size D w δ (-(v 0 + v 1) / v 1) (-v 1 / v 3)) (w (logDeriv2 D (-v 1 / v 3))) ^ 2) := by
        gcongr
    _ = w 2 * (w (v 0) / w (v 3) * (w (-(v 0 + v 1) / v 1) *
        max (size D w δ (-(v 0 + v 1) / v 1) (-v 1 / v 3)) (w (logDeriv2 D (-v 1 / v 3)))) ^ 2) := by
        rw [mul_pow]
        ac_rfl
    _ ≤ w 2 * (w (v 0) / w (v 3) * max (w (halfSymbol D δ (v 1 / v 3) (v 0 / v 1)))
        (max (w (logDeriv2 D (v 0 / v 1))) (w (logDeriv2 D (v 1 / v 3)))) ^ 2) := by
        gcongr
    _ ≤ w 2 * P D w δ v := by
        gcongr
        exact le_max_right _ _

theorem valuation_le_max_left_sub {F : Type} [Field F] (w : Valuation F Γ) (a c : F) :
    w a ≤ max (w c) (w (a - c)) := by
  have := w.map_add c (a - c)
  rwa [add_sub_cancel] at this

theorem block_vector_neg_eq_self {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) : logDeriv2 D (-g) = logDeriv2 D g := by
  simp only [logDeriv2, map_neg, neg_div_neg_eq]

theorem block_vector_div_difference {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g g' : F) (hg : g ≠ 0) (hg' : g' ≠ 0) : logDeriv2 D (g * g') = logDeriv2 D g + logDeriv2 D g' := by
  simp only [logDeriv2, Derivation.leibniz, smul_eq_mul]
  field_simp
  ring

theorem rank_index_self_of_symbol_identity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g : F) (h4 : ∀ g h : F, halfSymbol D δ g h = -halfSymbol D δ h g) : halfSymbol D δ g g = 0 := by
  by_cases h : (2 : F) = 0
  · simp [halfSymbol, h]
  · have e := h4 g g
    have : 2 * halfSymbol D δ g g = 0 := by linear_combination e
    exact (mul_eq_zero.1 this).resolve_left h

theorem path_rank_index_self_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ) (x y : F) (hx : x ≠ 0)
    (hy : y ≠ 0) (hy1 : -y - 1 ≠ 0) (hwy : w y = 1) :
    w (-y - 1) * size D w δ (-x) ((-y - 1) * -x) ≤
      max (w (halfSymbol D δ x y)) (max (w (logDeriv2 D y)) (w (logDeriv2 D x))) := by
  obtain ⟨jetFirst, jetSecond, hPathRatio, hJetAntisymm⟩ := path_unit_ratio_estimate D w δ h2 hap
  have hU : -x ≠ 0 := neg_ne_zero.2 hx
  have hA : -y ≠ 0 := neg_ne_zero.2 hy
  have hNegSubOneLe : w (-y - 1) ≤ 1 := by
    refine (w.map_sub _ _).trans (max_le ?_ ?_)
    · rw [Valuation.map_neg, hwy]
    · rw [w.map_one]
  set M := max (w (halfSymbol D δ x y)) (max (w (logDeriv2 D y)) (w (logDeriv2 D x))) with hM
  have hLogDerivXLe : w (logDeriv2 D (-x)) ≤ M := by
    rw [block_vector_neg_eq_self]; exact le_max_of_le_right (le_max_right _ _)
  have hLogDerivYLe : w (logDeriv2 D (-y)) ≤ M := by
    rw [block_vector_neg_eq_self]; exact le_max_of_le_right (le_max_left _ _)
  have hcU : w (-y - 1) * w (logDeriv2 D (-x)) ≤ M := (mul_le_of_le_one_left' hNegSubOneLe).trans hLogDerivXLe
  have hJetNegLe : w (halfSymbol D δ (-y) (-x)) ≤ M := by
    have e1 : halfSymbol D δ (-y) (-x) = -halfSymbol D δ (-x) (-y) := hJetAntisymm _ _
    have hJetBound4 := jetFirst x (-y) hx hA
    have hJetSwap := jetFirst y x hy hx
    have e2 : halfSymbol D δ x (-y) = -halfSymbol D δ (-y) x := hJetAntisymm _ _
    have tripleFormPairSumDefect : halfSymbol D δ y x = -halfSymbol D δ x y := hJetAntisymm _ _
    rw [e1, Valuation.map_neg]
    refine (valuation_le_max_left_sub w _ (halfSymbol D δ x (-y))).trans (max_le ?_ (hJetBound4.trans hLogDerivYLe))
    rw [e2, Valuation.map_neg]
    refine (valuation_le_max_left_sub w _ (halfSymbol D δ y x)).trans (max_le ?_ (hJetSwap.trans ?_))
    · rw [tripleFormPairSumDefect, Valuation.map_neg]; exact le_max_left _ _
    · exact le_max_of_le_right (le_max_right _ _)
  have sh : w ((-y - 1) * halfSymbol D δ (-y - 1) (-x)) ≤ M := by
    have k := hPathRatio (-y - 1) (-x) hy1 (by rw [show 1 + (-y - 1) = -y by ring]; exact hA) hU hNegSubOneLe
    rw [show 1 + (-y - 1) = -y by ring] at k
    refine (valuation_le_max_left_sub w _ (-y * halfSymbol D δ (-y) (-x))).trans (max_le ?_ ?_)
    · rw [w.map_mul, Valuation.map_neg, hwy, one_mul]; exact hJetNegLe
    · rw [Valuation.map_sub_swap]; exact k.trans hLogDerivXLe
  have hj : w (-y - 1) * w (halfSymbol D δ (-x) ((-y - 1) * -x)) ≤ M := by
    rw [← w.map_mul, hJetAntisymm, mul_neg, Valuation.map_neg]
    have k := jetSecond (-y - 1) (-x) (-x) hy1 hU hU
    rw [rank_index_self_of_symbol_identity D δ (-x) hJetAntisymm, sub_zero] at k
    refine (valuation_le_max_left_sub w _ ((-y - 1) * halfSymbol D δ (-y - 1) (-x))).trans (max_le sh ?_)
    rw [← mul_sub, w.map_mul]
    exact (mul_le_mul' le_rfl k).trans hcU
  have hb : w (-y - 1) * w (logDeriv2 D ((-y - 1) * -x)) ≤ M := by
    rw [← w.map_mul, block_vector_div_difference D _ _ hy1 hU, mul_add]
    refine w.map_add_le ?_ (by rw [w.map_mul]; exact hcU)
    have e : (-y - 1) * logDeriv2 D (-y - 1) = -y * logDeriv2 D (-y) := by
      simp only [logDeriv2, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero]
      field_simp
    rw [e, w.map_mul, Valuation.map_neg, hwy, one_mul]
    exact hLogDerivYLe
  unfold size
  rw [mul_max, mul_max]
  exact max_le hj (max_le hcU hb)

theorem rank_index_bound_of_annihilator (hA : LocalSymbolBounds) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Fin 4 → F) (hWitness : NondegenerateSolution D v) (S : DirectionalValuationSystem 2 K F D) (q0 : F → F) (q : S.Dir → F → F)
    (hB : ∃ t, IsDerivativeControlParameter2 S t) (hQuadBounds2 : QuadraticCorrectionBounds S.projectedUnitValuation S.δ0 q0) (hq : ∀ d, QuadraticCorrectionBounds (S.w d) (S.δ d) (q d)) (d : S.Dir)
    (hSumNeZero4 : S.projectedUnitValuation (v 0) = S.projectedUnitValuation (v 1)) (h23 : S.projectedUnitValuation (v 2) = S.projectedUnitValuation (v 3)) (hValZeroLtThree : S.projectedUnitValuation (v 0) < S.projectedUnitValuation (v 3)) :
    S.projectedUnitValuation (v 3 * (hAConditions D S.δ0 q0 v / v 0 - hAConditions D (S.δ d) (q d) v / v 0)) ≤ S.projectedUnitValuation 2 * P D S.projectedUnitValuation S.δ0 v := by
  have n0 := hWitness.ne 0
  have n1 := hWitness.ne 1
  have hThreeNeZero := hWitness.ne 3
  have hSumNeZero5 : v 0 + v 1 ≠ 0 := hWitness.off 0 1 (by decide)
  have h2 : S.projectedUnitValuation 2 < 1 := by simpa using S.small
  have hap : IsApproximateDerivation2 2 S.projectedUnitValuation S.δ0 := S.generatorPencil2
  have hUNeZero4 : -v 1 / v 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 n1) hThreeNeZero
  have hRatioNeZero5 : (v 0 + v 1) / v 3 ≠ 0 := div_ne_zero hSumNeZero5 hThreeNeZero
  have huniq := hA.2.2.2 K F D v hWitness S q0 q hB hQuadBounds2 hq d (-v 1 / v 3) ((v 0 + v 1) / v 3) hUNeZero4 hRatioNeZero5
  have hunit : S.projectedUnitValuation (1 + (v 0 + v 1) / v 3) = 1 := valuation_ratio_of_sum_zero S.projectedUnitValuation v hWitness.eq hThreeNeZero h23
  have e1 : v 3 * (hAConditions D S.δ0 q0 v / v 0 - hAConditions D (S.δ d) (q d) v / v 0) =
      v 3 / v 0 * ((v 0 + v 1) / v 3) ^ 2 *
        (quadraticSymbol D S.δ0 q0 (-v 1 / v 3) ((v 0 + v 1) / v 3) -
          quadraticSymbol D (S.δ d) (q d) (-v 1 / v 3) ((v 0 + v 1) / v 3)) / (1 + (v 0 + v 1) / v 3) ^ 2 := by
    simp only [hAConditions]
    ring
  have e2 : v 3 / v 0 * ((v 0 + v 1) / v 3) ^ 2 =
      v 1 / v 0 * (v 1 / v 3) * (-(v 0 + v 1) / v 1) ^ 2 := by
    field_simp
  have hy : v 0 / v 1 ≠ 0 := div_ne_zero n0 n1
  have hx : v 1 / v 3 ≠ 0 := div_ne_zero n1 hThreeNeZero
  have hRatioEq20 : -(v 0 + v 1) / v 1 = -(v 0 / v 1) - 1 := by field_simp; ring
  have hNegDivEq : -v 1 / v 3 = -(v 1 / v 3) := neg_div _ _
  have hSumFactor : (v 0 + v 1) / v 3 = (-(v 0 / v 1) - 1) * -(v 1 / v 3) := by field_simp; ring
  have hy1 : -(v 0 / v 1) - 1 ≠ 0 := by rw [← hRatioEq20]; exact div_ne_zero (neg_ne_zero.2 hSumNeZero5) n1
  have hwy : S.projectedUnitValuation (v 0 / v 1) = 1 := by
    rw [map_div₀, hSumNeZero4, div_self ((Valuation.ne_zero_iff _).2 n1)]
  have hSizeLe35 := path_rank_index_self_estimate D S.projectedUnitValuation S.δ0 h2 hap (v 1 / v 3) (v 0 / v 1) hx hy hy1 hwy
  rw [← hSumFactor, ← hRatioEq20, ← hNegDivEq] at hSizeLe35
  rw [e1, e2, map_div₀, map_pow, hunit, one_pow, div_one, map_mul, map_mul, map_mul, map_pow]
  have r1 : S.projectedUnitValuation (v 1 / v 0) = 1 := by
    rw [map_div₀, hSumNeZero4, div_self ((Valuation.ne_zero_iff _).2 n1)]
  have r2 : S.projectedUnitValuation (v 1 / v 3) = S.projectedUnitValuation (v 0) / S.projectedUnitValuation (v 3) := by rw [map_div₀, hSumNeZero4]
  rw [r1, r2, one_mul, Valuation.map_sub_swap]
  set M := max (S.projectedUnitValuation (halfSymbol D S.δ0 (v 1 / v 3) (v 0 / v 1)))
    (max (S.projectedUnitValuation (logDeriv2 D (v 0 / v 1))) (S.projectedUnitValuation (logDeriv2 D (v 1 / v 3)))) with hM
  set ρ := S.projectedUnitValuation (v 0) / S.projectedUnitValuation (v 3)
  set hw := S.projectedUnitValuation (-(v 0 + v 1) / v 1)
  set sz := size D S.projectedUnitValuation S.δ0 (-v 1 / v 3) ((v 0 + v 1) / v 3)
  calc ρ * hw ^ 2 * S.projectedUnitValuation (quadraticSymbol D (S.δ d) (q d) (-v 1 / v 3) ((v 0 + v 1) / v 3) -
          quadraticSymbol D S.δ0 q0 (-v 1 / v 3) ((v 0 + v 1) / v 3))
      ≤ ρ * hw ^ 2 * (S.projectedUnitValuation 2 * sz ^ 2) := mul_le_mul' le_rfl huniq
    _ = S.projectedUnitValuation 2 * (ρ * (hw * sz) * (hw * sz)) := by rw [sq, sq]; ac_rfl
    _ ≤ S.projectedUnitValuation 2 * (ρ * M * M) := mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul' le_rfl hSizeLe35) hSizeLe35)
    _ = S.projectedUnitValuation 2 * (ρ * M ^ 2) := by rw [sq, mul_assoc]
    _ ≤ S.projectedUnitValuation 2 * P D S.projectedUnitValuation S.δ0 v := mul_le_mul' le_rfl (le_max_right _ _)

theorem block_vector_neg_unchanged {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : F) : logDeriv2 D (-x) = logDeriv2 D x := by
  unfold logDeriv2
  rw [map_neg, neg_div_neg_eq]

theorem block_vector_quotient_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    logDeriv2 D (x * y) = logDeriv2 D x + logDeriv2 D y := by
  unfold logDeriv2
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem rank_index_self {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g : F) : halfSymbol D δ g g = 0 := by
  simp [halfSymbol, symbol]

theorem mul_max_distrib (a b c : Γ) : a * max b c = max (a * b) (a * c) := by
  rcases le_total b c with h | h
  · rw [max_eq_right h, max_eq_right (mul_le_mul_right h a)]
  · rw [max_eq_left h, max_eq_left (mul_le_mul_right h a)]

theorem max_sq_eq_max_sq (a b : Γ) : max a b ^ 2 = max (a ^ 2) (b ^ 2) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (pow_le_pow_left' h 2)]
  · rw [max_eq_left h, max_eq_left (pow_le_pow_left' h 2)]

theorem path_rank_index_max_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ) (factorA g1 : F)
    (hg0 : factorA ≠ 0) (hg1 : g1 ≠ 0) :
    w (halfSymbol D δ g1 factorA) ≤
      max (w (halfSymbol D δ (-g1) (-(factorA * g1)))) (max (w (logDeriv2 D factorA)) (w (logDeriv2 D g1))) := by
  obtain ⟨hJ1, hJ2, -, hUnitRatio2⟩ := path_unit_ratio_estimate D w δ h2 hap
  have hP : factorA * g1 ≠ 0 := mul_ne_zero hg0 hg1
  have hNegProdNeZero : -(factorA * g1) ≠ 0 := neg_ne_zero.2 hP
  have hW : w (logDeriv2 D (-(factorA * g1))) ≤ max (w (logDeriv2 D factorA)) (w (logDeriv2 D g1)) := by
    rw [block_vector_neg_unchanged, block_vector_quotient_identity D _ _ hg0 hg1]
    exact w.map_add _ _
  have e : halfSymbol D δ g1 factorA = halfSymbol D δ (-g1) (-(factorA * g1)) -
      (halfSymbol D δ (-g1) (-(factorA * g1)) - halfSymbol D δ g1 (-(factorA * g1))) +
      (halfSymbol D δ (-(factorA * g1)) g1 - halfSymbol D δ (factorA * g1) g1) +
      (halfSymbol D δ (factorA * g1) g1 - halfSymbol D δ factorA g1 - halfSymbol D δ g1 g1) := by
    rw [hUnitRatio2 g1 factorA, hUnitRatio2 (-(factorA * g1)) g1, rank_index_self]
    ring
  rw [e]
  refine w.map_add_le (w.map_add_le (w.map_sub_le (le_max_left _ _) ?_) ?_) ?_
  · exact le_max_of_le_right ((hJ1 g1 _ hg1 hNegProdNeZero).trans hW)
  · exact le_max_of_le_right ((hJ1 _ g1 hP hg1).trans (le_max_right _ _))
  · exact le_max_of_le_right ((hJ2 factorA g1 g1 hg0 hg1 hg1).trans (le_max_right _ _))

theorem triple_form_max_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (hq : QuadraticCorrectionBounds w δ q) (U W : F) (M : Γ)
    (hLogDerivULe : w (logDeriv2 D U) ≤ M) (hLogDerivWLe : w (logDeriv2 D W) ≤ M) :
    w (halfSymbol D δ U W) ^ 2 ≤ max (w (quadraticSymbol D δ q U W)) (M ^ 2) := by
  have hb : ∀ g : F, w (q g / g ^ 2) ≤ 1 := by
    intro g
    rw [map_div₀, map_pow]
    exact div_le_one_of_le₀ (hq.bound g) zero_le
  have e : halfSymbol D δ U W ^ 2 = quadraticSymbol D δ q U W -
      (q U / U ^ 2 * logDeriv2 D W ^ 2 + q W / W ^ 2 * logDeriv2 D U ^ 2 + logDeriv2 D U * logDeriv2 D W) := by
    unfold quadraticSymbol
    ring
  rw [← map_pow, e]
  refine (w.map_sub _ _).trans (max_le_max le_rfl ?_)
  refine w.map_add_le (w.map_add_le ?_ ?_) ?_
  · rw [map_mul, map_pow]
    calc _ ≤ 1 * M ^ 2 := mul_le_mul' (hb U) (pow_le_pow_left' hLogDerivWLe 2)
      _ = M ^ 2 := one_mul _
  · rw [map_mul, map_pow]
    calc _ ≤ 1 * M ^ 2 := mul_le_mul' (hb W) (pow_le_pow_left' hLogDerivULe 2)
      _ = M ^ 2 := one_mul _
  · rw [map_mul, pow_two]
    exact mul_le_mul' hLogDerivULe hLogDerivWLe

theorem max_bound_of_square_estimate (hLogDerivXLe hLogDerivYLe crossBound3 ρ hJetNegLe t f X : Γ) (hRankLeMax2 : hJetNegLe ≤ max t (max hLogDerivYLe hLogDerivXLe))
    (hsq : t ^ 2 ≤ max f (max hLogDerivYLe hLogDerivXLe ^ 2)) (hf : ρ * f ≤ max X (hLogDerivXLe * max hLogDerivYLe crossBound3)) :
    max (hLogDerivXLe * max (ρ * hLogDerivXLe) hLogDerivYLe) (ρ * max hJetNegLe (max hLogDerivYLe hLogDerivXLe) ^ 2) ≤
      max (max (hLogDerivXLe * hLogDerivYLe) (hLogDerivXLe * crossBound3)) (max (ρ * max hLogDerivYLe hLogDerivXLe ^ 2) X) := by
  have hM : ρ * max hLogDerivYLe hLogDerivXLe ^ 2 ≤ max (max (hLogDerivXLe * hLogDerivYLe) (hLogDerivXLe * crossBound3)) (max (ρ * max hLogDerivYLe hLogDerivXLe ^ 2) X) :=
    le_max_of_le_right (le_max_left _ _)
  have hF : ρ * f ≤ max (max (hLogDerivXLe * hLogDerivYLe) (hLogDerivXLe * crossBound3)) (max (ρ * max hLogDerivYLe hLogDerivXLe ^ 2) X) := by
    refine hf.trans (max_le (le_max_of_le_right (le_max_right _ _)) ?_)
    rw [mul_max_distrib]
    exact le_max_left _ _
  apply max_le
  · rw [mul_max_distrib]
    apply max_le
    · rw [mul_left_comm, ← pow_two]
      exact (mul_le_mul_right (pow_le_pow_left' (le_max_right _ _) 2) ρ).trans hM
    · exact le_max_of_le_left (le_max_left _ _)
  · have h1 : max hJetNegLe (max hLogDerivYLe hLogDerivXLe) ^ 2 ≤ max f (max hLogDerivYLe hLogDerivXLe ^ 2) := by
      refine (pow_le_pow_left' (max_le hRankLeMax2 (le_max_right _ _)) 2).trans ?_
      rw [max_sq_eq_max_sq]
      exact max_le hsq (le_max_right _ _)
    refine (mul_le_mul_right h1 ρ).trans ?_
    rw [mul_max_distrib]
    exact max_le hF hM

theorem matched_tuple_algebraic_estimate {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Fin 4 → F) (hWitness : NondegenerateSolution D v) (w : Valuation F Γ) (δ q : F → F) (h2 : w 2 < 1)
    (hap : IsApproximateDerivation2 2 w δ) (hq : QuadraticCorrectionBounds w δ q)
    (h23 : w (v 2) = w (v 3)) : P D w δ v ≤ B D w δ q v := by
  have hNonzero := hWitness.ne
  have h0 := hNonzero 0
  have h1 := hNonzero 1
  have h2n := hNonzero 2
  have h3 := hNonzero 3
  have hg0 : v 0 / v 1 ≠ 0 := div_ne_zero h0 h1
  have hg1 : v 1 / v 3 ≠ 0 := div_ne_zero h1 h3
  have hNegFactorEq : -v 0 / v 3 = -(v 0 / v 1 * (v 1 / v 3)) := by field_simp
  have hNegDivEq2 : -v 1 / v 3 = -(v 1 / v 3) := neg_div _ _
  have hLogHeightSwap : auxiliaryExpression D δ q (v ∘ Equiv.swap 0 2) =
      quadraticSymbol D δ q (-(v 1 / v 3)) (-(v 0 / v 1 * (v 1 / v 3))) := by
    simp only [auxiliaryExpression, Function.comp, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (show (1 : Fin 4) ≠ 0 by decide)
        (show (1 : Fin 4) ≠ 2 by decide),
      Equiv.swap_apply_of_ne_of_ne (show (3 : Fin 4) ≠ 0 by decide)
        (show (3 : Fin 4) ≠ 2 by decide)]
    rw [hNegDivEq2, hNegFactorEq]
  have hW : w (logDeriv2 D (-(v 0 / v 1 * (v 1 / v 3)))) ≤
      max (w (logDeriv2 D (v 0 / v 1))) (w (logDeriv2 D (v 1 / v 3))) := by
    rw [block_vector_neg_unchanged, block_vector_quotient_identity D _ _ hg0 hg1]
    exact w.map_add _ _
  have hLogDerivULe : w (logDeriv2 D (-(v 1 / v 3))) ≤ max (w (logDeriv2 D (v 0 / v 1))) (w (logDeriv2 D (v 1 / v 3))) := by
    rw [block_vector_neg_unchanged]
    exact le_max_right _ _
  have hRankLeMax2 := path_rank_index_max_bound D w δ h2 hap _ _ hg0 hg1
  have hsq := triple_form_max_bound D w δ q hq _ _ _ hLogDerivULe hW
  have hE : v 3 * swappedHeightTorusCorrection D δ q v =
      v 0 / v 3 * quadraticSymbol D δ q (-(v 1 / v 3)) (-(v 0 / v 1 * (v 1 / v 3))) * (v 3 / v 2) ^ 2 +
        logDeriv2 D (v 1 / v 3) * sumLogDerivRatios D v * (v 3 / v 2) := by
    unfold swappedHeightTorusCorrection
    rw [hLogHeightSwap]
    field_simp
  have h32 : w (v 3 / v 2) = 1 := by
    rw [map_div₀, h23, div_self ((Valuation.ne_zero_iff w).2 h3)]
  have hTorusBound : w (sumLogDerivRatios D v) ≤ max (w (logDeriv2 D (v 0 / v 1))) (w (logDeriv2 D (v 2 / v 3))) := by
    unfold sumLogDerivRatios
    exact w.map_add _ _
  have hf : w (v 0) / w (v 3) * w (quadraticSymbol D δ q (-(v 1 / v 3)) (-(v 0 / v 1 * (v 1 / v 3)))) ≤
      max (w (v 3 * swappedHeightTorusCorrection D δ q v))
        (w (logDeriv2 D (v 1 / v 3)) * max (w (logDeriv2 D (v 0 / v 1))) (w (logDeriv2 D (v 2 / v 3)))) := by
    have e2 : v 0 / v 3 * quadraticSymbol D δ q (-(v 1 / v 3)) (-(v 0 / v 1 * (v 1 / v 3))) * (v 3 / v 2) ^ 2 =
        v 3 * swappedHeightTorusCorrection D δ q v - logDeriv2 D (v 1 / v 3) * sumLogDerivRatios D v * (v 3 / v 2) := by
      rw [hE]
      ring
    rw [← map_div₀]
    calc _ = w (v 0 / v 3 * quadraticSymbol D δ q (-(v 1 / v 3)) (-(v 0 / v 1 * (v 1 / v 3))) *
          (v 3 / v 2) ^ 2) := by rw [map_mul, map_mul, map_pow, h32, one_pow, mul_one]
      _ ≤ _ := by
        rw [e2]
        refine (w.map_sub _ _).trans (max_le_max le_rfl ?_)
        rw [map_mul, map_mul, h32, mul_one]
        exact mul_le_mul_right hTorusBound _
  unfold P B
  exact max_bound_of_square_estimate _ _ _ _ _ _ _ _ hRankLeMax2 hsq hf

theorem paired_valuation_product_bound {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) (hWitness : ∀ i, v i ≠ 0)
    (hSumNeZero4 : w (v 0) = w (v 1)) (h23 : w (v 2) = w (v 3)) (X : F) (errBound6 : Γ) (hX : w (v 3 * X) ≤ w 2 * errBound6) :
    nu2 w v X ≤ w 2 ^ 49 * ((w (v 0) / w (v 3)) ^ 3 * errBound6 ^ 7) ^ 7 := by
  have hx : w (v 0) ≠ 0 := (Valuation.ne_zero_iff w).2 (hWitness 0)
  have hn : w (v 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (hWitness 3)
  have key : w ((∏ i, v i) ^ 2 * X ^ 7 / v 0) = (w (v 0) / w (v 3)) ^ 3 * w (v 3 * X) ^ 7 := by
    simp only [map_mul, map_pow, map_div₀, Fin.prod_univ_four, ← hSumNeZero4, h23]
    have e1 : (w (v 0) * w (v 0) * w (v 3) * w (v 3)) ^ 2 * w X ^ 7 / w (v 0) =
        w (v 0) ^ 3 * w (v 3) ^ 4 * w X ^ 7 := by
      rw [div_eq_iff hx]
      simp only [pow_succ, pow_zero, one_mul]
      ac_rfl
    have e2 : (w (v 0) / w (v 3)) ^ 3 * (w (v 3) * w X) ^ 7 =
        w (v 0) ^ 3 * w (v 3) ^ 4 * w X ^ 7 := by
      rw [div_pow, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero _ hn)]
      simp only [pow_succ, pow_zero, one_mul]
      ac_rfl
    rw [e1, e2]
  have step : (w (v 0) / w (v 3)) ^ 3 * w (v 3 * X) ^ 7 ≤
      w 2 ^ 7 * ((w (v 0) / w (v 3)) ^ 3 * errBound6 ^ 7) := by
    calc (w (v 0) / w (v 3)) ^ 3 * w (v 3 * X) ^ 7
        ≤ (w (v 0) / w (v 3)) ^ 3 * (w 2 * errBound6) ^ 7 := by gcongr
      _ = w 2 ^ 7 * ((w (v 0) / w (v 3)) ^ 3 * errBound6 ^ 7) := by
        rw [mul_pow]; exact mul_left_comm _ _ _
  unfold nu2
  rw [key]
  calc ((w (v 0) / w (v 3)) ^ 3 * w (v 3 * X) ^ 7) ^ 7
      ≤ (w 2 ^ 7 * ((w (v 0) / w (v 3)) ^ 3 * errBound6 ^ 7)) ^ 7 := by gcongr
    _ = w 2 ^ 49 * ((w (v 0) / w (v 3)) ^ 3 * errBound6 ^ 7) ^ 7 := by rw [mul_pow, ← pow_mul]

theorem paired_valuation_size_bound {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (hSumNeZero4 : w (v 0) = w (v 1)) (h23 : w (v 2) = w (v 3)) (hValZeroLtThree : w (v 0) < w (v 3)) :
    maxCoordValuation w v = w (v 3) := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i <;> simp [← hSumNeZero4, h23, hValZeroLtThree.le]
  · exact Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 3)

theorem scaled_seventh_bound_max (r x y R : Γ) (hx : (r ^ 3 * x ^ 7) ^ 7 ≤ R)
    (hy : (r ^ 3 * y ^ 7) ^ 7 ≤ R) : (r ^ 3 * max x y ^ 7) ^ 7 ≤ R := by
  rcases max_choice x y with h | h <;> rw [h] <;> assumption

theorem matched_paired_valuation_estimate {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Fin 4 → F) (hWitness : NondegenerateSolution D v) (w : Valuation F Γ) (δ q : F → F) (h2 : w 2 < 1)
    (hap : IsApproximateDerivation2 2 w δ) (hq : QuadraticCorrectionBounds w δ q)
    (hSumNeZero4 : w (v 0) = w (v 1)) (h23 : w (v 2) = w (v 3)) (hValZeroLtThree : w (v 0) < w (v 3)) (hz : ¬ HasSubmaximalPairing D w v) (hNuLeBudget : nu2 w v (swappedHeightTorusCorrection D δ q v) ≤ pairingGrowth D w δ v) :
    ((w (v 0) / w (v 3)) ^ 3 * B D w δ q v ^ 7) ^ 7 ≤ pairingGrowth D w δ v := by
  have hc := paired_valuation_size_bound w v hSumNeZero4 h23 hValZeroLtThree
  have ha : w (v 0) ≠ 0 := (Valuation.ne_zero_iff w).2 (hWitness.ne 0)
  have hc0 : w (v 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (hWitness.ne 3)
  have hρ : w (v 0) / w (v 3) ≤ 1 := div_le_one_of_le₀ hValZeroLtThree.le zero_le
  have hRatioPowLe2 : ∀ n : ℕ, (w (v 0) / w (v 3)) ^ n ≤ 1 := fun n => pow_le_one₀ zero_le hρ
  have hep : ∀ i j, pp D w v i j ≤ pairValuationSup D w v := fun i j =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (i, j))
  have hBudgetPerm : pairValuationSup D w v ^ 14 ≤ pairingGrowth D w δ v := by
    unfold pairingGrowth
    rw [dif_neg hz]
    exact pow_le_pow_left₀ zero_le (le_max_left _ _) 14
  have hsq : ∀ X : Γ, X ≤ pairValuationSup D w v ^ 2 → X ^ 7 ≤ pairingGrowth D w δ v := fun X hX =>
    (pow_le_pow_left₀ zero_le hX 7).trans (by rw [← pow_mul]; exact hBudgetPerm)
  have hPairZeroOne4 : pp D w v 0 1 = (w (v 0) / w (v 3)) ^ 2 * w (logDeriv2 D (v 0 / v 1)) ^ 7 := by
    unfold pp
    rw [hc]
    simp only [map_mul, map_pow, ← hSumNeZero4]
    field_simp
  have hPairOneThree3 : pp D w v 1 3 = w (v 0) / w (v 3) * w (logDeriv2 D (v 1 / v 3)) ^ 7 := by
    unfold pp
    rw [hc]
    simp only [map_mul, map_pow, ← hSumNeZero4]
    field_simp
  have hPairTwoThree5 : pp D w v 2 3 = w (logDeriv2 D (v 2 / v 3)) ^ 7 := by
    unfold pp
    rw [hc]
    simp only [map_mul, map_pow, h23]
    field_simp
  unfold B
  refine scaled_seventh_bound_max _ _ _ _ (scaled_seventh_bound_max _ _ _ _ ?_ ?_)
    (scaled_seventh_bound_max _ _ _ _ ?_ ?_)
  · apply hsq
    calc _ = pp D w v 1 3 * pp D w v 0 1 := by rw [hPairOneThree3, hPairZeroOne4]; field_simp
      _ ≤ pairValuationSup D w v * pairValuationSup D w v := mul_le_mul' (hep 1 3) (hep 0 1)
      _ = pairValuationSup D w v ^ 2 := (sq _).symm
  · apply hsq
    calc _ = (w (v 0) / w (v 3)) ^ 2 * (pp D w v 1 3 * pp D w v 2 3) := by
          rw [hPairOneThree3, hPairTwoThree5]; field_simp
      _ ≤ pp D w v 1 3 * pp D w v 2 3 := mul_le_of_le_one_left zero_le (hRatioPowLe2 2)
      _ ≤ pairValuationSup D w v * pairValuationSup D w v := mul_le_mul' (hep 1 3) (hep 2 3)
      _ = pairValuationSup D w v ^ 2 := (sq _).symm
  · rcases max_choice (w (logDeriv2 D (v 0 / v 1))) (w (logDeriv2 D (v 1 / v 3))) with h | h <;> rw [h] <;>
      apply hsq
    · calc _ = (w (v 0) / w (v 3)) ^ 6 * (pp D w v 0 1 * pp D w v 0 1) := by
            rw [hPairZeroOne4]; field_simp
        _ ≤ pp D w v 0 1 * pp D w v 0 1 := mul_le_of_le_one_left zero_le (hRatioPowLe2 6)
        _ ≤ pairValuationSup D w v * pairValuationSup D w v := mul_le_mul' (hep 0 1) (hep 0 1)
        _ = pairValuationSup D w v ^ 2 := (sq _).symm
    · calc _ = (w (v 0) / w (v 3)) ^ 8 * (pp D w v 1 3 * pp D w v 1 3) := by
            rw [hPairOneThree3]; field_simp
        _ ≤ pp D w v 1 3 * pp D w v 1 3 := mul_le_of_le_one_left zero_le (hRatioPowLe2 8)
        _ ≤ pairValuationSup D w v * pairValuationSup D w v := mul_le_mul' (hep 1 3) (hep 1 3)
        _ = pairValuationSup D w v ^ 2 := (sq _).symm
  · have e : (w (v 0) / w (v 3)) ^ 3 * w (v 3 * swappedHeightTorusCorrection D δ q v) ^ 7 =
        w ((∏ i, v i) ^ 2 * swappedHeightTorusCorrection D δ q v ^ 7 / v 0) := by
      simp only [Fin.prod_univ_four, map_mul, map_pow, map_div₀, ← hSumNeZero4, h23]
      field_simp
    rw [e]
    exact hNuLeBudget

theorem fine_coordinates_zero3 {F : Type} (v : Fin 4 → F) : permutePairing 0 v = v := by
  funext j
  simp [permutePairing]

theorem tuple_size_comp_perm_eq {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (σ : Perm (Fin 4)) : maxCoordValuation w (v ∘ σ) = maxCoordValuation w v := by
  unfold maxCoordValuation
  apply le_antisymm
  · exact Finset.sup_le fun i _ =>
      Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun i => w ((v ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using h

theorem fine_coordinate_valuation_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (σ : Perm (Fin 4)) :
    ArithmeticCore.DiophantineExamples.pairValuationSup D w (v ∘ σ) = ArithmeticCore.DiophantineExamples.pairValuationSup D w v := by
  have hp : ∀ i j, ArithmeticCore.DiophantineExamples.pp D w (v ∘ σ) i j = ArithmeticCore.DiophantineExamples.pp D w v (σ i) (σ j) := by
    intro i j
    simp only [ArithmeticCore.DiophantineExamples.pp, tuple_size_comp_perm_eq, Function.comp_apply]
  unfold ArithmeticCore.DiophantineExamples.pairValuationSup
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [hp]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => ArithmeticCore.DiophantineExamples.pp D w v c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => ArithmeticCore.DiophantineExamples.pp D w (v ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa only [hp, Equiv.apply_symm_apply] using h

theorem paired_valuation_ratio_bound {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (hWitness : ∀ i, v i ≠ 0) (hSumNeZero4 : w (v 0) = w (v 1)) (h23 : w (v 2) = w (v 3)) (X : F) :
    ArithmeticCore.DiophantineExamples.nu2 w v X = ((w (v 0) / w (v 3)) ^ 3 * w (v 3 * X) ^ 7) ^ 7 := by
  have hx : w (v 0) ≠ 0 := (Valuation.ne_zero_iff w).2 (hWitness 0)
  have hn : w (v 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (hWitness 3)
  unfold ArithmeticCore.DiophantineExamples.nu2
  congr 1
  simp only [map_mul, map_pow, map_div₀, Fin.prod_univ_four, ← hSumNeZero4, h23]
  field_simp

theorem scaled_seventh_bound_max_four (r x1 secondVal3 thirdVal3 fourthVal2 R : Γ) (h1 : (r ^ 3 * x1 ^ 7) ^ 7 ≤ R)
    (h2 : (r ^ 3 * secondVal3 ^ 7) ^ 7 ≤ R) (h3 : (r ^ 3 * thirdVal3 ^ 7) ^ 7 ≤ R)
    (h4 : (r ^ 3 * fourthVal2 ^ 7) ^ 7 ≤ R) : (r ^ 3 * max (max x1 secondVal3) (max thirdVal3 fourthVal2) ^ 7) ^ 7 ≤ R := by
  have hf : Monotone fun x : Γ => (r ^ 3 * x ^ 7) ^ 7 := fun x y hxy => by
    simp only
    gcongr
  have e1 := hf.map_max (a := max x1 secondVal3) (b := max thirdVal3 fourthVal2)
  have e2 := hf.map_max (a := x1) (b := secondVal3)
  have tripleFormPairSumDefect := hf.map_max (a := thirdVal3) (b := fourthVal2)
  rw [e1, e2, tripleFormPairSumDefect]
  exact max_le (max_le h1 h2) (max_le h3 h4)


theorem matched_four_term_estimate {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Fin 4 → F) (hWitness : NondegenerateSolution D v) (w : Valuation F Γ) (δ q : F → F) (h2 : w 2 < 1)
    (hap : IsApproximateDerivation2 2 w δ) (hq : QuadraticCorrectionBounds w δ q)
    (hSumNeZero4 : w (v 0) = w (v 1)) (h23 : w (v 2) = w (v 3)) (hValZeroLtThree : w (v 0) < w (v 3)) (hn : ¬ LocalConfiguration D w v) (hz : HasSubmaximalPairing D w v) (hNuLeBudget : nu2 w v (swappedHeightTorusCorrection D δ q v) ≤ pairingGrowth D w δ v) :
    ((w (v 0) / w (v 3)) ^ 3 * B D w δ q v ^ 7) ^ 7 ≤ pairingGrowth D w δ v := by
  have hN : w (v 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (hWitness.ne 3)
  have ha : w (v 0) ≠ 0 := (Valuation.ne_zero_iff w).2 (hWitness.ne 0)
  have hnA : maxCoordValuation w v = w (v 3) := by
    apply le_antisymm
    · unfold maxCoordValuation
      refine Finset.sup_le fun i _ => ?_
      fin_cases i
      · simpa using hValZeroLtThree.le
      · simpa [← hSumNeZero4] using hValZeroLtThree.le
      · simpa using h23.le
      · simp
    · exact Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 3)
  have hρ : w (v 0) / w (v 3) ≤ 1 := by
    calc w (v 0) / w (v 3) ≤ w (v 3) / w (v 3) := by gcongr; exact zero_le'
      _ = 1 := div_self hN
  have hRatioPowLe : ∀ k : ℕ, (w (v 0) / w (v 3)) ^ k ≤ 1 := fun k => pow_le_one₀ zero_le' hρ
  have hPairZeroOne4 : ArithmeticCore.DiophantineExamples.pp D w v 0 1 = (w (v 0) / w (v 3)) ^ 2 * w (logDeriv2 D (v 0 / v 1)) ^ 7 := by
    simp only [ArithmeticCore.DiophantineExamples.pp, map_mul, map_pow, hnA, ← hSumNeZero4]
    field_simp
  have hPairOneThree3 : ArithmeticCore.DiophantineExamples.pp D w v 1 3 = w (v 0) / w (v 3) * w (logDeriv2 D (v 1 / v 3)) ^ 7 := by
    simp only [ArithmeticCore.DiophantineExamples.pp, map_mul, map_pow, hnA, ← hSumNeZero4]
    field_simp
  have hPairTwoThree5 : ArithmeticCore.DiophantineExamples.pp D w v 2 3 = w (logDeriv2 D (v 2 / v 3)) ^ 7 := by
    simp only [ArithmeticCore.DiophantineExamples.pp, map_mul, map_pow, hnA, h23]
    field_simp
  have hPairZeroOneLe2 : ArithmeticCore.DiophantineExamples.pp D w v 0 1 ≤ ArithmeticCore.DiophantineExamples.pairValuationSup D w v :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => ArithmeticCore.DiophantineExamples.pp D w v c.1 c.2)
      (Finset.mem_univ (0, 1))
  have hPpLeRadius : ArithmeticCore.DiophantineExamples.pp D w v 1 3 ≤ ArithmeticCore.DiophantineExamples.pairValuationSup D w v :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => ArithmeticCore.DiophantineExamples.pp D w v c.1 c.2)
      (Finset.mem_univ (1, 3))
  have hPairTwoThree4 : ArithmeticCore.DiophantineExamples.pp D w v 2 3 ≤ ArithmeticCore.DiophantineExamples.pairValuationSup D w v :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => ArithmeticCore.DiophantineExamples.pp D w v c.1 c.2)
      (Finset.mem_univ (2, 3))
  have hSumNeZero5 : ArithmeticCore.DiophantineExamples.pp D w v 0 1 ≤ ArithmeticCore.DiophantineExamples.pairValuationMax D w v := le_max_left _ _
  have hPpLeOther : ArithmeticCore.DiophantineExamples.pp D w v 2 3 ≤ ArithmeticCore.DiophantineExamples.pairValuationMax D w v := le_max_right _ _
  have ne : ArithmeticCore.DiophantineExamples.pairValuationMax D w v ≤ ArithmeticCore.DiophantineExamples.pairValuationSup D w v := max_le hPairZeroOneLe2 hPairTwoThree4
  have hDataZ : (ArithmeticCore.DiophantineExamples.pairValuationSup D w v * ArithmeticCore.DiophantineExamples.pairValuationMax D w v) ^ 7 ≤ ArithmeticCore.DiophantineExamples.pairingGrowth D w δ v ∧
      ((w (v 0) / w (v 3)) ^ 2 * ArithmeticCore.DiophantineExamples.pairValuationSup D w v ^ 2) ^ 7 ≤ ArithmeticCore.DiophantineExamples.pairingGrowth D w δ v := by
    unfold ArithmeticCore.DiophantineExamples.pairingGrowth
    rw [dif_pos hz]
    have hs := hz.choose_spec
    generalize hz.choose = i at hs ⊢
    have hRadiusReindex : ArithmeticCore.DiophantineExamples.pairValuationSup D w (permutePairing i v) = ArithmeticCore.DiophantineExamples.pairValuationSup D w v := fine_coordinate_valuation_bound D w v _
    have hFineSizeEq : maxCoordValuation w (permutePairing i v) = w (v 3) := (tuple_size_comp_perm_eq w v _).trans hnA
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    have hPowImp : ((ArithmeticCore.DiophantineExamples.pairValuationSup D w v) ^ 2) ^ 7 ≤ ArithmeticCore.DiophantineExamples.localValuationBound D w δ (permutePairing i v) →
        (ArithmeticCore.DiophantineExamples.pairValuationSup D w v * ArithmeticCore.DiophantineExamples.pairValuationMax D w v) ^ 7 ≤ ArithmeticCore.DiophantineExamples.localValuationBound D w δ (permutePairing i v) ∧
        ((w (v 0) / w (v 3)) ^ 2 * ArithmeticCore.DiophantineExamples.pairValuationSup D w v ^ 2) ^ 7 ≤
          ArithmeticCore.DiophantineExamples.localValuationBound D w δ (permutePairing i v) := by
      intro h
      refine ⟨le_trans ?_ h, le_trans ?_ h⟩
      · rw [sq]
        gcongr
      · gcongr
        exact mul_le_of_le_one_left' (hRatioPowLe 2)
    rcases hi with rfl | rfl | rfl
    · rw [fine_coordinates_zero3] at hs ⊢
      have hSumValLe : w (v 0 + v 1) ≤ w (v 0) := (w.map_add _ _).trans (by rw [← hSumNeZero4, max_self])
      have h0 : w (v 0 + v 1) = w (v 0) := by
        refine le_antisymm hSumValLe (not_lt.1 fun hlt => hn ⟨hs, ?_, lt_of_le_of_lt hSumValLe hValZeroLtThree⟩)
        rwa [← hSumNeZero4]
      have hDegreeEq24 : pairMaxRatio w v = w (v 0) / w (v 3) := by
        unfold pairMaxRatio
        rw [hnA, ← hSumNeZero4, h23, max_self, max_self, min_eq_left hValZeroLtThree.le]
      unfold ArithmeticCore.DiophantineExamples.localValuationBound
      refine ⟨le_max_of_le_left (le_max_left _ _),
        le_max_of_le_left (le_max_of_le_right (le_of_eq ?_))⟩
      rw [h0, hnA, hDegreeEq24]
      field_simp
    · apply hPowImp
      have hs1 : w (permutePairing 1 v 0 + permutePairing 1 v 1) = w (v 3) := by
        simp only [permutePairing, Function.comp_apply]
        rw [show (Equiv.swap (1 : Fin 4) (Fin.succ 1)) 0 = 0 by decide,
          show (Equiv.swap (1 : Fin 4) (Fin.succ 1)) 1 = 2 by decide,
          Valuation.map_add_eq_of_lt_right _ (h23 ▸ hValZeroLtThree), h23]
      have hDegreeEq24 : pairMaxRatio w (permutePairing 1 v) = 1 := by
        unfold pairMaxRatio
        rw [hFineSizeEq]
        simp only [permutePairing, Function.comp_apply]
        rw [show (Equiv.swap (1 : Fin 4) (Fin.succ 1)) 0 = 0 by decide,
          show (Equiv.swap (1 : Fin 4) (Fin.succ 1)) 1 = 2 by decide,
          show (Equiv.swap (1 : Fin 4) (Fin.succ 1)) 2 = 1 by decide,
          show (Equiv.swap (1 : Fin 4) (Fin.succ 1)) 3 = 3 by decide,
          ← hSumNeZero4, h23]
        simp only [max_eq_right hValZeroLtThree.le, min_self, div_self hN]
      unfold ArithmeticCore.DiophantineExamples.localValuationBound
      refine le_max_of_le_left (le_max_of_le_right (le_of_eq ?_))
      rw [hs1, hFineSizeEq, hDegreeEq24, hRadiusReindex, div_self hN]
      simp
    · apply hPowImp
      have hs1 : w (permutePairing 2 v 0 + permutePairing 2 v 1) = w (v 3) := by
        simp only [permutePairing, Function.comp_apply]
        rw [show (Equiv.swap (1 : Fin 4) (Fin.succ 2)) 0 = 0 by decide,
          show (Equiv.swap (1 : Fin 4) (Fin.succ 2)) 1 = 3 by decide,
          Valuation.map_add_eq_of_lt_right _ hValZeroLtThree]
      have hDegreeEq24 : pairMaxRatio w (permutePairing 2 v) = 1 := by
        unfold pairMaxRatio
        rw [hFineSizeEq]
        simp only [permutePairing, Function.comp_apply]
        rw [show (Equiv.swap (1 : Fin 4) (Fin.succ 2)) 0 = 0 by decide,
          show (Equiv.swap (1 : Fin 4) (Fin.succ 2)) 1 = 3 by decide,
          show (Equiv.swap (1 : Fin 4) (Fin.succ 2)) 2 = 2 by decide,
          show (Equiv.swap (1 : Fin 4) (Fin.succ 2)) 3 = 1 by decide,
          ← hSumNeZero4, h23]
        simp only [max_eq_right hValZeroLtThree.le, max_eq_left hValZeroLtThree.le, min_self, div_self hN]
      unfold ArithmeticCore.DiophantineExamples.localValuationBound
      refine le_max_of_le_left (le_max_of_le_right (le_of_eq ?_))
      rw [hs1, hFineSizeEq, hDegreeEq24, hRadiusReindex, div_self hN]
      simp
  have hMonoBound : ∀ x y : Γ, x ≤ y → y ^ 7 ≤ ArithmeticCore.DiophantineExamples.pairingGrowth D w δ v →
      x ^ 7 ≤ ArithmeticCore.DiophantineExamples.pairingGrowth D w δ v :=
    fun x y hxy hy => le_trans (by gcongr) hy
  unfold B
  apply scaled_seventh_bound_max_four
  ·
    refine hMonoBound _ _ ?_ hDataZ.1
    have e : (w (v 0) / w (v 3)) ^ 3 * (w (logDeriv2 D (v 1 / v 3)) * w (logDeriv2 D (v 0 / v 1))) ^ 7 =
        ArithmeticCore.DiophantineExamples.pp D w v 1 3 * ArithmeticCore.DiophantineExamples.pp D w v 0 1 := by
      rw [hPairOneThree3, hPairZeroOne4]
      field_simp
    rw [e]
    exact mul_le_mul' hPpLeRadius hSumNeZero5
  ·
    refine hMonoBound _ _ ?_ hDataZ.1
    have e : (w (v 0) / w (v 3)) ^ 3 * (w (logDeriv2 D (v 1 / v 3)) * w (logDeriv2 D (v 2 / v 3))) ^ 7 =
        (w (v 0) / w (v 3)) ^ 2 * (ArithmeticCore.DiophantineExamples.pp D w v 1 3 * ArithmeticCore.DiophantineExamples.pp D w v 2 3) := by
      rw [hPairOneThree3, hPairTwoThree5]
      field_simp
    rw [e]
    exact (mul_le_of_le_one_left' (hRatioPowLe 2)).trans (mul_le_mul' hPpLeRadius hPpLeOther)
  ·
    rcases max_choice (w (logDeriv2 D (v 0 / v 1))) (w (logDeriv2 D (v 1 / v 3))) with hm | hm <;> rw [hm]
    · refine hMonoBound _ _ ?_ hDataZ.1
      have e : (w (v 0) / w (v 3)) ^ 3 * (w (v 0) / w (v 3) * w (logDeriv2 D (v 0 / v 1)) ^ 2) ^ 7 =
          (w (v 0) / w (v 3)) ^ 6 * (ArithmeticCore.DiophantineExamples.pp D w v 0 1 * ArithmeticCore.DiophantineExamples.pp D w v 0 1) := by
        rw [hPairZeroOne4]
        field_simp
      rw [e]
      exact (mul_le_of_le_one_left' (hRatioPowLe 6)).trans (mul_le_mul' hPairZeroOneLe2 hSumNeZero5)
    · refine hMonoBound _ _ ?_ hDataZ.2
      have e : (w (v 0) / w (v 3)) ^ 3 * (w (v 0) / w (v 3) * w (logDeriv2 D (v 1 / v 3)) ^ 2) ^ 7 =
          (w (v 0) / w (v 3)) ^ 2 * ((w (v 0) / w (v 3)) ^ 6 *
            (ArithmeticCore.DiophantineExamples.pp D w v 1 3 * ArithmeticCore.DiophantineExamples.pp D w v 1 3)) := by
        rw [hPairOneThree3]
        field_simp
      rw [e]
      gcongr
      rw [← sq]
      exact (mul_le_of_le_one_left' (hRatioPowLe 6)).trans (by gcongr)
  ·
    rw [← paired_valuation_ratio_bound w v hWitness.ne hSumNeZero4 h23]
    exact hNuLeBudget

end matched_direction_error_bound


theorem matched_direction_error_bound (hA : LocalSymbolBounds) (hS : RadiusProperties) (hN : AdmissibleValueEstimates) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : NondegenerateSolution D u) (S : DirectionalValuationSystem 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, IsDerivativeControlParameter2 S t) (hQuadBounds2 : QuadraticCorrectionBounds S.projectedUnitValuation S.δ0 q0) (hq : ∀ d, QuadraticCorrectionBounds (S.w d) (S.δ d) (q d))
    (d : S.Dir) (σ : Perm (Fin 4)) (hσ : σ 0 = 0)
    (h1 : LocalConfiguration D (S.w d) (u ∘ σ)) (hControlled11 : ¬ LocalConfiguration D S.projectedUnitValuation (u ∘ σ)) (hNoneControlled : (∀ i, ¬ LocalConfiguration D S.projectedUnitValuation (permutePairing i (u ∘ σ))))
    (hRatioNeZero7 : S.projectedUnitValuation ((u ∘ σ) 0) < maxCoordValuation S.projectedUnitValuation (u ∘ σ)) (h2' : S.projectedUnitValuation ((u ∘ σ) 2) = maxCoordValuation S.projectedUnitValuation (u ∘ σ)) (hValThreeEqNorm : S.projectedUnitValuation ((u ∘ σ) 3) = maxCoordValuation S.projectedUnitValuation (u ∘ σ)) :
    nu2 S.projectedUnitValuation u (((u ∘ σ) 0 * auxiliaryExpression D S.δ0 q0 ((u ∘ σ) ∘ Equiv.swap 0 2) / (u ∘ σ) 2 ^ 2 +
      logDeriv2 D ((u ∘ σ) 1 / (u ∘ σ) 3) * sumLogDerivRatios D (u ∘ σ) / (u ∘ σ) 2) -
      (hAConditions D (S.δ d) (q d) (u ∘ σ) / (u ∘ σ) 0)) ≤ S.projectedUnitValuation 2 ^ 49 * pairingGrowth D S.projectedUnitValuation S.δ0 u := by
  have hDirection : NondegenerateSolution D (u ∘ σ) := matched_direction_error_bound.matched_basic_pair_sum_ne_zero hu σ
  have h2 : S.projectedUnitValuation 2 < 1 := by simpa using S.small
  have hSumNeZero4 : S.projectedUnitValuation ((u ∘ σ) 0) = S.projectedUnitValuation ((u ∘ σ) 1) := matched_direction_error_bound.direction_eq_of_dim_eq S d _ hDirection.ne h1
  have h23 : S.projectedUnitValuation ((u ∘ σ) 2) = S.projectedUnitValuation ((u ∘ σ) 3) := h2'.trans hValThreeEqNorm.symm
  have hValZeroLtThree : S.projectedUnitValuation ((u ∘ σ) 0) < S.projectedUnitValuation ((u ∘ σ) 3) := by rw [hValThreeEqNorm]; exact hRatioNeZero7
  have hb1 := matched_direction_error_bound.valuation_ratio_of_sum_zero S.projectedUnitValuation (u ∘ σ) hDirection.eq (hDirection.ne 3) h23
  have hTupleEst := matched_direction_error_bound.tuple_triple_form_identity D S.δ0 q0 (u ∘ σ) hDirection
  have hTripleBound := matched_direction_error_bound.triple_form_bound_of_box_estimates hA.2.1 D (u ∘ σ) hDirection S.projectedUnitValuation S.δ0 q0 h2 S.generatorPencil2 hQuadBounds2 hSumNeZero4 h23 hValZeroLtThree
  have hTripleBoundB := matched_direction_error_bound.negated_bound_of_box_estimates hA.2.1 D (u ∘ σ) hDirection S.projectedUnitValuation S.δ0 q0 h2 S.generatorPencil2 hQuadBounds2 hSumNeZero4 h23 hValZeroLtThree
  have hTripleBoundC := matched_direction_error_bound.comparison_of_box_estimates hA.2.1 D (u ∘ σ) hDirection S.projectedUnitValuation S.δ0 q0 h2 S.generatorPencil2 hQuadBounds2 hSumNeZero4 h23 hValZeroLtThree
  have hStepBound := matched_direction_error_bound.rank_index_bound_of_annihilator hA D (u ∘ σ) hDirection S q0 q hB hQuadBounds2 hq d hSumNeZero4 h23 hValZeroLtThree
  have hGradeBound := matched_direction_error_bound.matched_tuple_algebraic_estimate D (u ∘ σ) hDirection S.projectedUnitValuation S.δ0 q0 h2 S.generatorPencil2 hQuadBounds2 h23
  have hc0 : S.projectedUnitValuation ((u ∘ σ) 3 * (matched_direction_error_bound.swappedHeightTorusCorrection D S.δ0 q0 (u ∘ σ) - hAConditions D S.δ0 q0 (u ∘ σ) / (u ∘ σ) 0)) ≤
      S.projectedUnitValuation 2 * matched_direction_error_bound.P D S.projectedUnitValuation S.δ0 (u ∘ σ) := by
    have e := congrArg S.projectedUnitValuation hTupleEst
    rw [map_mul, map_pow, hb1, one_pow, mul_one] at e
    rw [e]
    exact Valuation.map_sub_le _ (Valuation.map_add_le _ (Valuation.map_add_le _ hTripleBoundB.1 hTripleBound) hTripleBoundB.2) hTripleBoundC
  have hdiff : S.projectedUnitValuation ((u ∘ σ) 3 * (matched_direction_error_bound.swappedHeightTorusCorrection D S.δ0 q0 (u ∘ σ) - hAConditions D (S.δ d) (q d) (u ∘ σ) / (u ∘ σ) 0)) ≤
      S.projectedUnitValuation 2 * matched_direction_error_bound.B D S.projectedUnitValuation S.δ0 q0 (u ∘ σ) := by
    have e : (u ∘ σ) 3 * (matched_direction_error_bound.swappedHeightTorusCorrection D S.δ0 q0 (u ∘ σ) - hAConditions D (S.δ d) (q d) (u ∘ σ) / (u ∘ σ) 0) =
        (u ∘ σ) 3 * (matched_direction_error_bound.swappedHeightTorusCorrection D S.δ0 q0 (u ∘ σ) - hAConditions D S.δ0 q0 (u ∘ σ) / (u ∘ σ) 0) +
        (u ∘ σ) 3 * (hAConditions D S.δ0 q0 (u ∘ σ) / (u ∘ σ) 0 - hAConditions D (S.δ d) (q d) (u ∘ σ) / (u ∘ σ) 0) := by ring
    rw [e]
    exact (Valuation.map_add_le _ hc0 hStepBound).trans (by gcongr)
  have hNuEq11 := matched_direction_error_bound.paired_valuation_product_bound S.projectedUnitValuation (u ∘ σ) hDirection.ne hSumNeZero4 h23 _ _ hdiff
  have hNuLeBudget : nu2 S.projectedUnitValuation (u ∘ σ) (matched_direction_error_bound.swappedHeightTorusCorrection D S.δ0 q0 (u ∘ σ)) ≤ pairingGrowth D S.projectedUnitValuation S.δ0 (u ∘ σ) :=
    ((hN K F D (u ∘ σ) hDirection S.projectedUnitValuation S.δ0 q0 h2 S.generatorPencil2 hQuadBounds2).2 _ (Or.inr ⟨hNoneControlled, Or.inr ⟨hRatioNeZero7, h2', hValThreeEqNorm, rfl⟩⟩)).1
  have hBudgetPerm : ((S.projectedUnitValuation ((u ∘ σ) 0) / S.projectedUnitValuation ((u ∘ σ) 3)) ^ 3 * matched_direction_error_bound.B D S.projectedUnitValuation S.δ0 q0 (u ∘ σ) ^ 7) ^ 7 ≤
      pairingGrowth D S.projectedUnitValuation S.δ0 (u ∘ σ) := by
    by_cases hz : HasSubmaximalPairing D S.projectedUnitValuation (u ∘ σ)
    · exact matched_direction_error_bound.matched_four_term_estimate D (u ∘ σ) hDirection S.projectedUnitValuation S.δ0 q0 h2 S.generatorPencil2 hQuadBounds2 hSumNeZero4 h23 hValZeroLtThree hControlled11 hz hNuLeBudget
    · exact matched_direction_error_bound.matched_paired_valuation_estimate D (u ∘ σ) hDirection S.projectedUnitValuation S.δ0 q0 h2 S.generatorPencil2 hQuadBounds2 hSumNeZero4 h23 hValZeroLtThree hz hNuLeBudget
  have hsym : pairingGrowth D S.projectedUnitValuation S.δ0 (u ∘ σ) = pairingGrowth D S.projectedUnitValuation S.δ0 u := (hS K F D u hu S.projectedUnitValuation S.δ0 q0 h2 S.generatorPencil2 hQuadBounds2).2.1 σ
  show nu2 S.projectedUnitValuation u (matched_direction_error_bound.swappedHeightTorusCorrection D S.δ0 q0 (u ∘ σ) - hAConditions D (S.δ d) (q d) (u ∘ σ) / (u ∘ σ) 0) ≤ _
  rw [← matched_direction_error_bound.nu_comp_perm_fix_zero S.projectedUnitValuation u σ hσ, ← hsym]
  exact hNuEq11.trans (by gcongr)

theorem valuation_eq_of_add_lt_right {F : Type} [Field F] (w : Valuation F Γ) {x y : F} (h : w (x + y) < w y) :
    w x = w y := by
  by_contra hNonzero
  rw [Valuation.map_add_of_distinct_val w hNonzero] at h
  exact absurd h (not_lt.mpr (le_max_right _ _))

theorem tuple_cancellation_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (x : Fin 4 → F) (a : Γ) (ha : a ≠ 0) (hx : ∀ k, w (x k) = a)
    (k l : Fin 4) :
    ArithmeticCore.DiophantineExamples.pp D w x k l = w (x l * D (x k) - x k * D (x l)) ^ 7 / (a * a) ^ 6 / a ^ 2 := by
  have hA : maxCoordValuation w x = a := by
    unfold maxCoordValuation
    simp only [hx]
    exact Finset.sup_const Finset.univ_nonempty a
  have hk : x k ≠ 0 := fun h => ha (by rw [← hx k, h, map_zero])
  have hl : x l ≠ 0 := fun h => ha (by rw [← hx l, h, map_zero])
  have e : x k * x l * logDeriv2 D (x k / x l) ^ 7 =
      (x l * D (x k) - x k * D (x l)) ^ 7 / (x k * x l) ^ 6 := by
    unfold logDeriv2
    rw [Derivation.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
  unfold ArithmeticCore.DiophantineExamples.pp
  rw [hA, e, map_div₀, map_pow, map_pow, map_mul, hx k, hx l]

theorem matched_cancellation_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (hNonzero : ∀ k, v k ≠ 0) (hsum : ∑ k, v k = 0) (i : Fin 3)
    (hi : i ≠ 0) (h : LocalConfiguration D w v) (h' : LocalConfiguration D w (permutePairing i v)) : False := by
  have hSizeLe34 : v 0 + v 1 + v 2 + v 3 = 0 := by simpa [Fin.sum_univ_four] using hsum
  have hPairZeroOneLe2 : w (v 0) = w (v 1) := valuation_eq_of_add_lt_right w h.2.1
  have hPairTwoThree4 : w (v 2) = w (v 3) := by
    apply valuation_eq_of_add_lt_right w
    have e : v 2 + v 3 = -(v 0 + v 1) := by linear_combination hSizeLe34
    rw [e, Valuation.map_neg]
    exact h.2.2
  obtain ⟨P, hP⟩ : ∃ P : Fin 4 → Fin 4 → F, P = fun k l => v l * D (v k) - v k * D (v l) :=
    ⟨_, rfl⟩
  have hPz : ∀ k, P k k = 0 := fun k => by simp only [hP, sub_self]
  have hPs : ∀ k l, w (P l k) = w (P k l) := fun k l => by
    rw [show P l k = -P k l by simp only [hP]; ring, Valuation.map_neg]
  have hD : D (v 0) + D (v 1) + D (v 2) + D (v 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, hSizeLe34, map_zero]
  have hrel : ∀ l, P 0 l + P 1 l + P 2 l + P 3 l = 0 := fun l => by
    simp only [hP]
    linear_combination v l * hD - D (v l) * hSizeLe34
  have hNegSumImp : ∀ k₁ k₂ k₃ l, P k₁ l = -(P k₂ l + P k₃ l) →
      w (P k₁ l) ≤ max (w (P k₂ l)) (w (P k₃ l)) := fun k₁ k₂ k₃ l e => by
    rw [e, Valuation.map_neg]
    exact Valuation.map_add w _ _
  have ha : w (v 0) ≠ 0 := (Valuation.ne_zero_iff w).mpr (hNonzero 0)
  obtain ⟨f, hf⟩ : ∃ f : Γ → Γ, f = fun t => t ^ 7 / (w (v 0) * w (v 0)) ^ 6 / w (v 0) ^ 2 :=
    ⟨_, rfl⟩
  have hMono : Monotone f := fun s t hst => by
    simp only [hf, div_eq_mul_inv]
    exact mul_le_mul_left (mul_le_mul_left (pow_le_pow_left' hst 7) _) _
  have hFZero : f 0 = 0 := by simp [hf]
  have hpp : ∀ x : Fin 4 → F, (∀ k, w (x k) = w (v 0)) → ∀ k l,
      ArithmeticCore.DiophantineExamples.pp D w x k l = f (w (x l * D (x k) - x k * D (x l))) :=
    fun x hx k l => by rw [hf]; exact tuple_cancellation_estimate D w x _ ha hx k l
  have hep : ∀ x : Fin 4 → F, (∀ k, w (x k) = w (v 0)) → ∀ M,
      (∀ k l, f (w (x l * D (x k) - x k * D (x l))) ≤ M) → ArithmeticCore.DiophantineExamples.pairValuationSup D w x ≤ M :=
    fun x hx M hb => by
      unfold ArithmeticCore.DiophantineExamples.pairValuationSup
      refine Finset.sup_le fun c _ => ?_
      rw [hpp x hx]
      exact hb c.1 c.2
  have dg : ∀ M k, f (w (P k k)) ≤ M := fun M k => by rw [hPz, map_zero, hFZero]; exact zero_le
  have hSymmBound : ∀ M k l, f (w (P k l)) ≤ M → f (w (P l k)) ≤ M := fun M k l hb => by
    rw [hPs]; exact hb
  have up : ∀ M k₁ k₂ k₃ l, P k₁ l = -(P k₂ l + P k₃ l) → f (w (P k₂ l)) ≤ M →
      f (w (P k₃ l)) ≤ M → f (w (P k₁ l)) ≤ M := fun M k₁ k₂ k₃ l e b₂ b₃ =>
    (hMono (hNegSumImp k₁ k₂ k₃ l e)).trans (by rw [hMono.map_max]; exact max_le b₂ b₃)
  fin_cases i
  · exact absurd rfl hi
  · have t : w (v 0) = w (v 2) := valuation_eq_of_add_lt_right w h'.2.1
    have hx0 : ∀ k, w (v k) = w (v 0) := by
      intro k
      fin_cases k
      · rfl
      · exact hPairZeroOneLe2.symm
      · exact t.symm
      · exact hPairTwoThree4.symm.trans t.symm
    have hx1 : ∀ k, w (permutePairing 1 v k) = w (v 0) := fun k => hx0 _
    set M := max (max (f (w (P 0 1))) (f (w (P 2 3)))) (max (f (w (P 0 2))) (f (w (P 1 3)))) with hM
    have b₁ : f (w (P 0 1)) ≤ M := le_max_of_le_left (le_max_left _ _)
    have b₂ : f (w (P 2 3)) ≤ M := le_max_of_le_left (le_max_right _ _)
    have b₃ : f (w (P 0 2)) ≤ M := le_max_of_le_right (le_max_left _ _)
    have b₄ : f (w (P 1 3)) ≤ M := le_max_of_le_right (le_max_right _ _)
    have hEntryBound29 : f (w (P 0 3)) ≤ M :=
      up M 0 1 2 3 (by linear_combination hrel 3 - hPz 3) b₄ b₂
    have b₆ : f (w (P 1 2)) ≤ M :=
      up M 1 0 3 2 (by linear_combination hrel 2 - hPz 2) b₃ (hSymmBound M 2 3 b₂)
    have bound : ∀ k l, f (w (P k l)) ≤ M := by
      intro k l
      fin_cases k <;> fin_cases l
      all_goals first
        | exact dg M _ | exact b₁ | exact b₂ | exact b₃ | exact b₄ | exact hEntryBound29 | exact b₆
        | exact hSymmBound M _ _ b₁ | exact hSymmBound M _ _ b₂ | exact hSymmBound M _ _ b₃ | exact hSymmBound M _ _ b₄
        | exact hSymmBound M _ _ hEntryBound29 | exact hSymmBound M _ _ b₆
    have hn : ArithmeticCore.DiophantineExamples.pairValuationMax D w v = max (f (w (P 0 1))) (f (w (P 2 3))) := by
      unfold ArithmeticCore.DiophantineExamples.pairValuationMax
      rw [hpp v hx0, hpp v hx0, hP]
    have hn' : ArithmeticCore.DiophantineExamples.pairValuationMax D w (permutePairing 1 v) = max (f (w (P 0 2))) (f (w (P 1 3))) := by
      unfold ArithmeticCore.DiophantineExamples.pairValuationMax
      rw [hpp _ hx1, hpp _ hx1, hP]
      rfl
    have he : ArithmeticCore.DiophantineExamples.pairValuationSup D w v ≤ M := hep v hx0 M fun k l => by
      have b := bound k l
      rw [hP] at b
      exact b
    have hFineLe : ArithmeticCore.DiophantineExamples.pairValuationSup D w (permutePairing 1 v) ≤ M :=
      hep _ hx1 M fun k l => by
        have b := bound (Equiv.swap 1 (Fin.succ 1) k) (Equiv.swap 1 (Fin.succ 1) l)
        rw [hP] at b
        exact b
    have c1 : ArithmeticCore.DiophantineExamples.pairValuationMax D w v < ArithmeticCore.DiophantineExamples.pairValuationSup D w v := h.1
    have c2 : ArithmeticCore.DiophantineExamples.pairValuationMax D w (permutePairing 1 v) < ArithmeticCore.DiophantineExamples.pairValuationSup D w (permutePairing 1 v) := h'.1
    rw [hn] at c1
    rw [hn'] at c2
    exact lt_irrefl M (max_lt (c1.trans_le he) (c2.trans_le hFineLe))
  · have t : w (v 0) = w (v 3) := valuation_eq_of_add_lt_right w h'.2.1
    have hx0 : ∀ k, w (v k) = w (v 0) := by
      intro k
      fin_cases k
      · rfl
      · exact hPairZeroOneLe2.symm
      · exact hPairTwoThree4.trans t.symm
      · exact t.symm
    have hx1 : ∀ k, w (permutePairing 2 v k) = w (v 0) := fun k => hx0 _
    set M := max (max (f (w (P 0 1))) (f (w (P 2 3)))) (max (f (w (P 0 3))) (f (w (P 2 1)))) with hM
    have b₁ : f (w (P 0 1)) ≤ M := le_max_of_le_left (le_max_left _ _)
    have b₂ : f (w (P 2 3)) ≤ M := le_max_of_le_left (le_max_right _ _)
    have b₃ : f (w (P 0 3)) ≤ M := le_max_of_le_right (le_max_left _ _)
    have b₄ : f (w (P 2 1)) ≤ M := le_max_of_le_right (le_max_right _ _)
    have hEntryBound29 : f (w (P 0 2)) ≤ M :=
      up M 0 1 3 2 (by linear_combination hrel 2 - hPz 2) (hSymmBound M 2 1 b₄) (hSymmBound M 2 3 b₂)
    have b₆ : f (w (P 1 3)) ≤ M :=
      up M 1 0 2 3 (by linear_combination hrel 3 - hPz 3) b₃ b₂
    have bound : ∀ k l, f (w (P k l)) ≤ M := by
      intro k l
      fin_cases k <;> fin_cases l
      all_goals first
        | exact dg M _ | exact b₁ | exact b₂ | exact b₃ | exact b₄ | exact hEntryBound29 | exact b₆
        | exact hSymmBound M _ _ b₁ | exact hSymmBound M _ _ b₂ | exact hSymmBound M _ _ b₃ | exact hSymmBound M _ _ b₄
        | exact hSymmBound M _ _ hEntryBound29 | exact hSymmBound M _ _ b₆
    have hn : ArithmeticCore.DiophantineExamples.pairValuationMax D w v = max (f (w (P 0 1))) (f (w (P 2 3))) := by
      unfold ArithmeticCore.DiophantineExamples.pairValuationMax
      rw [hpp v hx0, hpp v hx0, hP]
    have hn' : ArithmeticCore.DiophantineExamples.pairValuationMax D w (permutePairing 2 v) = max (f (w (P 0 3))) (f (w (P 2 1))) := by
      unfold ArithmeticCore.DiophantineExamples.pairValuationMax
      rw [hpp _ hx1, hpp _ hx1, hP]
      rfl
    have he : ArithmeticCore.DiophantineExamples.pairValuationSup D w v ≤ M := hep v hx0 M fun k l => by
      have b := bound k l
      rw [hP] at b
      exact b
    have hFineLe : ArithmeticCore.DiophantineExamples.pairValuationSup D w (permutePairing 2 v) ≤ M :=
      hep _ hx1 M fun k l => by
        have b := bound (Equiv.swap 1 (Fin.succ 2) k) (Equiv.swap 1 (Fin.succ 2) l)
        rw [hP] at b
        exact b
    have c1 : ArithmeticCore.DiophantineExamples.pairValuationMax D w v < ArithmeticCore.DiophantineExamples.pairValuationSup D w v := h.1
    have c2 : ArithmeticCore.DiophantineExamples.pairValuationMax D w (permutePairing 2 v) < ArithmeticCore.DiophantineExamples.pairValuationSup D w (permutePairing 2 v) := h'.1
    rw [hn] at c1
    rw [hn'] at c2
    exact lt_irrefl M (max_lt (c1.trans_le he) (c2.trans_le hFineLe))

theorem direction_bound_of_cancellation (hA : LocalSymbolBounds) (hS : RadiusProperties) (hN : AdmissibleValueEstimates) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : NondegenerateSolution D u) (S : DirectionalValuationSystem 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, IsDerivativeControlParameter2 S t) (hQuadBounds2 : QuadraticCorrectionBounds S.projectedUnitValuation S.δ0 q0) (hq : ∀ d, QuadraticCorrectionBounds (S.w d) (S.δ d) (q d))
    (d : S.Dir) (σ : Perm (Fin 4)) (hσ : σ 0 = 0)
    (h1 : LocalConfiguration D (S.w d) (u ∘ σ)) (hno : ¬ ∃ E'', IsAdmissibleAuxiliaryValue D S.projectedUnitValuation S.δ0 q0 (u ∘ σ) E'') :
    ∃ τ : Perm (Fin 4), τ 0 = 0 ∧ ∃ E'', IsAdmissibleAuxiliaryValue D S.projectedUnitValuation S.δ0 q0 ((u ∘ σ) ∘ τ) E'' ∧
      nu2 S.projectedUnitValuation u (E'' - (hAConditions D (S.δ d) (q d) (u ∘ σ) / (u ∘ σ) 0)) ≤ S.projectedUnitValuation 2 ^ 49 * pairingGrowth D S.projectedUnitValuation S.δ0 u := by
  exfalso
  have hNonzero : ∀ k, (u ∘ σ) k ≠ 0 := fun k => hu.ne _
  have hsum : ∑ k, (u ∘ σ) k = 0 := by
    rw [← hu.eq]
    exact Equiv.sum_comp σ u
  have hFineEq2 : ∃ i, LocalConfiguration D S.projectedUnitValuation (permutePairing i (u ∘ σ)) := by
    by_contra hNoneControlled
    push_neg at hNoneControlled
    apply hno
    have hle : S.projectedUnitValuation ((u ∘ σ) 0) ≤ maxCoordValuation S.projectedUnitValuation (u ∘ σ) :=
      Finset.le_sup (f := fun i => S.projectedUnitValuation ((u ∘ σ) i)) (Finset.mem_univ 0)
    rcases hle.eq_or_lt with heq | hlt
    · exact ⟨_, Or.inr ⟨hNoneControlled, Or.inl ⟨heq, rfl⟩⟩⟩
    · have hSizeLe34 : (u ∘ σ) 0 + (u ∘ σ) 1 + (u ∘ σ) 2 + (u ∘ σ) 3 = 0 := by
        simpa [Fin.sum_univ_four] using hsum
      have hPairZeroOneLe2 : S.w d ((u ∘ σ) 0) = S.w d ((u ∘ σ) 1) := valuation_eq_of_add_lt_right (S.w d) h1.2.1
      have hPairTwoThree4 : S.w d ((u ∘ σ) 2) = S.w d ((u ∘ σ) 3) := by
        apply valuation_eq_of_add_lt_right (S.w d)
        have e : (u ∘ σ) 2 + (u ∘ σ) 3 = -((u ∘ σ) 0 + (u ∘ σ) 1) := by
          linear_combination hSizeLe34
        rw [e, Valuation.map_neg]
        exact h1.2.2
      obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (fun i => S.w d ((u ∘ σ) i))
      have hj' : maxCoordValuation (S.w d) (u ∘ σ) = S.w d ((u ∘ σ) j) := hj
      have top : S.w d ((u ∘ σ) 0) = maxCoordValuation (S.w d) (u ∘ σ) ∨
          (S.w d ((u ∘ σ) 2) = maxCoordValuation (S.w d) (u ∘ σ) ∧ S.w d ((u ∘ σ) 3) = maxCoordValuation (S.w d) (u ∘ σ)) := by
        fin_cases j
        · exact Or.inl hj'.symm
        · exact Or.inl (hPairZeroOneLe2.trans hj'.symm)
        · exact Or.inr ⟨hj'.symm, hPairTwoThree4.symm.trans hj'.symm⟩
        · exact Or.inr ⟨hPairTwoThree4.trans hj'.symm, hj'.symm⟩
      rcases top with t | ⟨t2, hThreeFixed2⟩
      · exact absurd (square_step_direction_dim_bound S d _ 0 t) hlt.ne
      · exact ⟨_, Or.inr ⟨hNoneControlled, Or.inr ⟨hlt, square_step_direction_dim_bound S d _ 2 t2,
          square_step_direction_dim_bound S d _ 3 hThreeFixed2, rfl⟩⟩⟩
  obtain ⟨i, hi⟩ := hFineEq2
  by_cases hIZero : i = 0
  · subst hIZero
    apply hno
    have e : permutePairing 0 (u ∘ σ) = u ∘ σ := by
      funext k
      simp [permutePairing]
    rw [e] at hi
    exact ⟨_, Or.inl ⟨hi, rfl⟩⟩
  · exact matched_cancellation_bound D (S.w d) (u ∘ σ) hNonzero hsum i hIZero h1 (square_step_direction_order_zero S d _ hi)

end MatchedErrorComparison

theorem error_comparison_of_three_hypotheses : DirectionalAgreementReduction := by
  intro hA hS hN K F _ _ _ _ _ D u hu S q0 q hB hQuadBounds2 hq d σ E E' hσ hE hEProp
  have h2 : S.projectedUnitValuation 2 < 1 := by simpa using S.small
  have hNormNeZero7 := hN K F D u hu S.projectedUnitValuation S.δ0 q0 h2 S.generatorPencil2 hQuadBounds2
  suffices key : ∃ σ' : Perm (Fin 4), σ' 0 = 0 ∧ ∃ E'', IsAdmissibleAuxiliaryValue D S.projectedUnitValuation S.δ0 q0 (u ∘ σ') E'' ∧
      nu2 S.projectedUnitValuation u (E'' - E') ≤ S.projectedUnitValuation 2 ^ 49 * pairingGrowth D S.projectedUnitValuation S.δ0 u by
    obtain ⟨σ', hσ', E'', hCases24, hc⟩ := key
    have h1 := (hNormNeZero7.2 E hE).2 σ' E'' hσ' hCases24
    calc nu2 S.projectedUnitValuation u (E - E') = nu2 S.projectedUnitValuation u ((E - E'') + (E'' - E')) := by rw [sub_add_sub_cancel]
      _ ≤ max (nu2 S.projectedUnitValuation u (E - E'')) (nu2 S.projectedUnitValuation u (E'' - E')) := MatchedErrorComparison.nu_add_le_max _ _ _ _
      _ ≤ _ := max_le h1 hc
  have hApproxTransfer : (∀ i, ¬ LocalConfiguration D (S.w d) (permutePairing i (u ∘ σ))) → ∀ i, ¬ LocalConfiguration D S.projectedUnitValuation (permutePairing i (u ∘ σ)) :=
    fun h i hn => h i (MatchedErrorComparison.square_step_direction_order_zero S d _ hn)
  have hle : S.projectedUnitValuation ((u ∘ σ) 0) ≤ maxCoordValuation S.projectedUnitValuation (u ∘ σ) :=
    Finset.le_sup (f := fun i => S.projectedUnitValuation ((u ∘ σ) i)) (Finset.mem_univ 0)
  rcases hEProp with ⟨hn, rfl⟩ | ⟨hNoneControlled, ⟨h0, rfl⟩ | ⟨hlt, h2t, hCastEq2, rfl⟩⟩
  ·
    by_cases hNotControlledZero : LocalConfiguration D S.projectedUnitValuation (u ∘ σ)
    · exact ⟨σ, hσ, _, Or.inl ⟨hNotControlledZero, rfl⟩,
        MatchedErrorComparison.matched_scaled_ratio_bound hA hS hN D u hu S q0 q hB hQuadBounds2 hq d σ hσ hn hNotControlledZero⟩
    by_cases hc : ∃ E'', IsAdmissibleAuxiliaryValue D S.projectedUnitValuation S.δ0 q0 (u ∘ σ) E''
    · obtain ⟨E'', hCases24⟩ := hc
      rcases hCases24 with ⟨h, _⟩ | ⟨hAllEq, ⟨h0, rfl⟩ | ⟨hCaseLeft2, hCaseMid, hCaseRight, rfl⟩⟩
      · exact absurd h hNotControlledZero
      · exact ⟨σ, hσ, _, Or.inr ⟨hAllEq, Or.inl ⟨h0, rfl⟩⟩,
          MatchedErrorComparison.matched_pair_sum_bound hA hS hN D u hu S q0 q hB hQuadBounds2 hq d σ hσ hn hNotControlledZero hAllEq h0⟩
      · exact ⟨σ, hσ, _, Or.inr ⟨hAllEq, Or.inr ⟨hCaseLeft2, hCaseMid, hCaseRight, rfl⟩⟩,
          MatchedErrorComparison.matched_direction_error_bound hA hS hN D u hu S q0 q hB hQuadBounds2 hq d σ hσ hn hNotControlledZero hAllEq hCaseLeft2 hCaseMid hCaseRight⟩
    · obtain ⟨τ, hτ, E'', hCases24, hc'⟩ := MatchedErrorComparison.direction_bound_of_cancellation hA hS hN D u hu S q0 q hB hQuadBounds2 hq d σ hσ hn hc
      refine ⟨τ.trans σ, by simp [hτ, hσ], E'', ?_, hc'⟩
      have e : u ∘ ⇑(τ.trans σ) = (u ∘ σ) ∘ τ := by ext; simp
      rw [e]; exact hCases24
  ·
    have hRatioNeZero7 := MatchedErrorComparison.square_step_direction_dim_bound S d _ 0 h0
    refine ⟨σ, hσ, _, Or.inr ⟨hApproxTransfer hNoneControlled, Or.inl ⟨hRatioNeZero7, rfl⟩⟩, ?_⟩
    by_cases hz : HasSubmaximalPairing D S.projectedUnitValuation u
    · exact MatchedErrorComparison.matched_tuple_comparison hA hS hN D u hu S q0 q hB hQuadBounds2 hq d σ hσ hNoneControlled h0 (hApproxTransfer hNoneControlled) hRatioNeZero7 hz
    · exact MatchedErrorComparison.matched_block_bound_of_hypotheses hA hS hN D u hu S q0 q hB hQuadBounds2 hq d σ hσ hNoneControlled h0 (hApproxTransfer hNoneControlled) hRatioNeZero7 hz
  ·
    have h2' := MatchedErrorComparison.square_step_direction_dim_bound S d _ 2 h2t
    have hValThreeEqNorm := MatchedErrorComparison.square_step_direction_dim_bound S d _ 3 hCastEq2
    rcases lt_or_eq_of_le hle with hlt' | heq'
    · refine ⟨σ, hσ, _, Or.inr ⟨hApproxTransfer hNoneControlled, Or.inr ⟨hlt', h2', hValThreeEqNorm, rfl⟩⟩, ?_⟩
      by_cases hz : HasSubmaximalPairing D S.projectedUnitValuation u
      · exact MatchedErrorComparison.matched_pair_exchange_bound hA hS hN D u hu S q0 q hB hQuadBounds2 hq d σ hσ hNoneControlled hlt h2t hCastEq2 (hApproxTransfer hNoneControlled) hlt' h2' hValThreeEqNorm hz
      · exact MatchedErrorComparison.matched_ratio_bound_of_hypotheses hA hS hN D u hu S q0 q hB hQuadBounds2 hq d σ hσ hNoneControlled hlt h2t hCastEq2 (hApproxTransfer hNoneControlled) hlt' h2' hValThreeEqNorm hz
    · refine ⟨σ, hσ, _, Or.inr ⟨hApproxTransfer hNoneControlled, Or.inl ⟨heq', rfl⟩⟩, ?_⟩
      by_cases hz : HasSubmaximalPairing D S.projectedUnitValuation u
      · exact MatchedErrorComparison.matched_nu_bound_of_hypotheses hA hS hN D u hu S q0 q hB hQuadBounds2 hq d σ hσ hNoneControlled hlt h2t hCastEq2 (hApproxTransfer hNoneControlled) heq' h2' hValThreeEqNorm hz
      · exact MatchedErrorComparison.matched_triple_form_bound hA hS hN D u hu S q0 q hB hQuadBounds2 hq d σ hσ hNoneControlled hlt h2t hCastEq2 (hApproxTransfer hNoneControlled) heq' h2' hValThreeEqNorm hz

end ArithmeticCore.DiophantineExamples
