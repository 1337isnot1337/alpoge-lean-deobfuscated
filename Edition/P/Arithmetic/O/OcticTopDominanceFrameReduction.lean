/- Reading edition
Combines valuation estimates, coordinate permutations and derivation identities for octic
solutions to establish the frame reduction for top dominance rigidity under translation,
choice and nondegeneracy hypotheses.
-/

import P.Arithmetic.O.OcticFourTermFinitenessAssembly

noncomputable section

namespace ArithmeticCore.ExistsOcticWithUniqueSingularRoot

open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth IntermediateField

namespace TopDominanceFrameReduction


theorem dim_lt_of_lt_of_valuation_order_eq2 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (reduction_main2 : secondaryOrder x = secondaryOrder y) (h : x < y) : size2 x < size2 y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [size2, secondaryOrder, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at reduction_main2 ⊢
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt] at h
  have h2 : (ofLex (Multiplicative.toAdd x')).2 = (ofLex (Multiplicative.toAdd y')).2 := by omega
  rcases Prod.Lex.lt_iff.mp h with h | ⟨_, h⟩
  · exact h
  · exact absurd h2 (ne_of_lt h)

theorem lt_of_dim_lt2 {x y : Γ} (hy : y ≠ 0) (h : size2 x < size2 y) (hx : x ≠ 0) : x < y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [size2, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt]
  exact Prod.Lex.lt_iff.mpr (Or.inl h)

theorem dim_le_of_asymptotic_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) {x y : F} (h : S.projectedUnitValuation x < S.projectedUnitValuation y) (d : S.Dir) : S.w d x < S.w d y := by
  have hy0 : S.projectedUnitValuation y ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h)
  have hy : y ≠ 0 := fun h' => hy0 (by simp [h'])
  have hdy : S.w d y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
  by_cases hx : x = 0
  · subst hx; simpa using zero_lt_iff.mpr hdy
  have hx0 : S.projectedUnitValuation x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  have hl := dim_lt_of_lt_of_valuation_order_eq2 hx0 hy0 (by rw [S.real2, S.real2]) h
  rw [← S.size d x, ← S.size d y] at hl
  exact lt_of_dim_lt2 hdy hl ((Valuation.ne_zero_iff _).mpr hx)

theorem weighted_bound_of_directional_approx {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (e : S.Dir → Γ) (g : F) (k : ℕ)
    (hd : ∀ d, ∃ H, S.w d H * n746359 (S.w d) a ^ k ≤ e d ∧ S.projectedUnitValuation (g - H) < S.projectedUnitValuation g) :
    ∀ d, S.w d g * n746359 (S.w d) a ^ k ≤ e d := by
  intro d
  obtain ⟨H, hH, hc⟩ := hd d
  have h1 := dim_le_of_asymptotic_bound S hc d
  have h2 : S.w d g ≤ max (S.w d H) (S.w d (g - H)) := by
    simpa using Valuation.map_add (S.w d) H (g - H)
  rcases le_max_iff.mp h2 with h | h
  · exact le_trans (mul_le_mul_left h _) hH
  · exact absurd h (not_le.mpr h1)

theorem sup_fin_four_eq_max {b : Fin 4 → Γ} : Finset.univ.sup b = max (max (b 0) (b 1)) (max (b 2) (b 3)) := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => by fin_cases i <;> simp
  · exact max_le (max_le (Finset.le_sup (Finset.mem_univ 0)) (Finset.le_sup (Finset.mem_univ 1)))
      (max_le (Finset.le_sup (Finset.mem_univ 2)) (Finset.le_sup (Finset.mem_univ 3)))

theorem valuation_root_of_unity {F : Type} [Field F] (v : Valuation F Γ) {ζ : F} (hζ : ζ ^ 8 = -1) : v ζ = 1 := by
  have h : v ζ ^ 8 = 1 := by rw [← map_pow, hζ, Valuation.map_neg, map_one]
  rcases lt_trichotomy (v ζ) 1 with h1 | h1 | h1
  · exact absurd h (ne_of_lt (pow_lt_one₀ zero_le h1 (by norm_num)))
  · exact h1
  · exact absurd h (ne_of_gt (one_lt_pow₀ h1 (by norm_num)))

theorem coordinate_valuation_le_sup {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F) (k : Fin 4) :
    n746359 v (kleinFourPermute k c) = n746359 v c := by
  fin_cases k <;> simp [kleinFourPermute, swapPairs3, n746359, sup_fin_four_eq_max, max_comm, max_left_comm]

theorem selected_coordinate_valuation_bound {F : Type} [Field F] (v : Valuation F Γ) (a : Fin 4 → F) {ζ : F} (hζ : v ζ = 1)
    (q : Fin 3 × Bool) : n746359 v (selectedColumn a ζ q) = n746359 v a := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, n746359, sup_fin_four_eq_max, hζ, max_comm, max_left_comm]

def differentialSize {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (v : Valuation F Γ)
    (δ : F → F) (c : Fin 4 → F) : F :=
  if v (c 0) = n746359 v c then firstChartExpression D δ c else if v (c 2) = n746359 v c then secondChartExpression D δ c
  else secondChartExpression D δ ![c 0, c 2, c 1, c 3]

theorem differential_size_nonneg {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) : chartBound5 D v δ c = n746359 v c * v (differentialSize D v δ c) := by
  unfold chartBound5 differentialSize; split_ifs <;> rfl

theorem differential_size_le_of_bounds {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) : ∃ k, chartBoundSup D v δ c = chartBound5 D v δ (kleinFourPermute k c) := by
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k => chartBound5 D v δ (kleinFourPermute k c))
  exact ⟨k, hk⟩


theorem le_of_dim_eq_of_order_le {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hl : size2 x = size2 y) (h : x ≤ y) :
    secondaryOrder y ≤ secondaryOrder x := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [size2, secondaryOrder, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ⊢
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le] at h
  rcases Prod.Lex.le_iff.mp h with h | ⟨_, h⟩
  · exact absurd hl (ne_of_lt h)
  · omega

theorem lt_of_dim_eq_of_order_lt {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hl : size2 x = size2 y)
    (ho : secondaryOrder x = secondaryOrder y) : x = y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [size2, secondaryOrder, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ho
  have h : x' = y' := by
    apply Multiplicative.toAdd.injective
    apply ofLex.injective
    exact Prod.ext hl (by omega)
  rw [h]

theorem selected_frame_size_bound {F : Type} [Field F] (v : Valuation F Γ) (a : Fin 4 → F) (j : Fin 4) :
    v (a j) ≤ n746359 v a :=
  Finset.le_sup (f := fun i => v (a i)) (Finset.mem_univ j)

theorem dim_le_of_differential_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) (e : S.Dir → Γ) (E : Γ) (g : F)
    (k : ℕ) (hk : 0 < k) (hEBound2 : E < S.projectedUnitValuation g * n746359 S.projectedUnitValuation a ^ k)
    (hle : ∀ d, e d ≤ S.projectedUnitValuation g * n746359 S.projectedUnitValuation a ^ k)
    (hEvalEq6 : ∀ d, S.w d g * n746359 (S.w d) a ^ k ≤ max (e d) E)
    (i : Fin 4) (hi : S.projectedUnitValuation (a i) = n746359 S.projectedUnitValuation a) (d : S.Dir) :
    S.w d (a i) = n746359 (S.w d) a ∧ e d = S.projectedUnitValuation g * n746359 S.projectedUnitValuation a ^ k := by
  have hNBound : S.projectedUnitValuation g * n746359 S.projectedUnitValuation a ^ k ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hEBound2)
  have hg : g ≠ 0 := by
    rintro rfl
    exact hNBound (by simp)
  have hgi : g * a i ^ k ≠ 0 := mul_ne_zero hg (pow_ne_zero _ (ha i))
  have hw0 : S.projectedUnitValuation (g * a i ^ k) = S.projectedUnitValuation g * n746359 S.projectedUnitValuation a ^ k := by rw [map_mul, map_pow, hi]
  have hOrderZero6 : secondaryOrder (S.projectedUnitValuation g * n746359 S.projectedUnitValuation a ^ k) = 0 := by rw [← hw0]; exact S.real2 _
  have hM : ∀ d, S.w d (g * a i ^ k) ≤ S.w d g * n746359 (S.w d) a ^ k := by
    intro d
    rw [map_mul, map_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le (selected_frame_size_bound _ a i) k) zero_le
  have hP : ∀ d, S.w d (g * a i ^ k) ≤ S.projectedUnitValuation g * n746359 S.projectedUnitValuation a ^ k := fun d =>
    le_trans (hM d) (le_trans (hEvalEq6 d) (max_le (hle d) hEBound2.le))
  have hpos : ∀ d, 0 ≤ secondaryOrder (S.w d (g * a i ^ k)) := by
    intro d
    have h := le_of_dim_eq_of_order_le ((Valuation.ne_zero_iff _).mpr hgi) hNBound
      (by rw [S.size, hw0]) (hP d)
    rwa [hOrderZero6] at h
  have hZeroTerm : ∀ d, secondaryOrder (S.w d (g * a i ^ k)) = 0 := by
    have hs := S.sum (g * a i ^ k)
    have hf := S.fin (g * a i ^ k)
    intro d
    by_contra hNonzero
    rw [finsum_eq_sum _ hf] at hs
    have hmem : d ∈ hf.toFinset := by simpa using hNonzero
    exact hNonzero ((Finset.sum_eq_zero_iff_of_nonneg (fun d _ => hpos d)).mp hs d hmem)
  have hPN : S.w d (g * a i ^ k) = S.projectedUnitValuation g * n746359 S.projectedUnitValuation a ^ k :=
    lt_of_dim_eq_of_order_lt ((Valuation.ne_zero_iff _).mpr hgi) hNBound (by rw [S.size, hw0])
      (by rw [hZeroTerm, hOrderZero6])
  have hMN : S.w d g * n746359 (S.w d) a ^ k = S.projectedUnitValuation g * n746359 S.projectedUnitValuation a ^ k :=
    le_antisymm (le_trans (hEvalEq6 d) (max_le (hle d) hEBound2.le)) (hPN ▸ hM d)
  refine ⟨?_, ?_⟩
  · apply le_antisymm (selected_frame_size_bound _ a i)
    have hgd : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
    have h2 : S.w d g * S.w d (a i) ^ k = S.w d g * n746359 (S.w d) a ^ k := by
      rw [← map_pow, ← map_mul, hPN, hMN]
    exact le_of_pow_le_pow_left₀ (Nat.pos_iff_ne_zero.mp hk) zero_le
      (mul_left_cancel₀ hgd h2).symm.le
  · apply le_antisymm (hle d)
    have h3 := hEvalEq6 d
    rw [hMN] at h3
    rcases le_max_iff.mp h3 with h | h
    · exact h
    · exact absurd h (not_le.mpr hEBound2)

theorem dim_eq_of_asymptotic_bounds {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) (e : S.Dir → Γ) (E : Γ) (g : F)
    (k : ℕ) (hk : 0 < k) (hE : secondaryOrder E = 0) (hEBound2 : E < S.projectedUnitValuation g * n746359 S.projectedUnitValuation a ^ k)
    (hle : ∀ d, e d ≤ S.projectedUnitValuation g * n746359 S.projectedUnitValuation a ^ k)
    (hEvalEq6 : ∀ d, S.w d g * n746359 (S.w d) a ^ k ≤ max (e d) E) :
    ¬ HasNonconstantReduction S a ∧ ∀ d, e d = S.projectedUnitValuation g * n746359 S.projectedUnitValuation a ^ k := by
  refine ⟨?_, fun d => ?_⟩
  · rintro ⟨i, j, hi, hj⟩
    obtain ⟨c, hc⟩ := S.regular (a j / a i) (fun d => by
      rw [map_div₀, (dim_le_of_differential_bound S a ha e E g k hk hEBound2 hle hEvalEq6 i hi d).1]
      exact div_le_one_of_le₀ (selected_frame_size_bound _ a j) zero_le)
    exact hj c hc
  · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.projectedUnitValuation (a i))
    exact (dim_le_of_differential_bound S a ha e E g k hk hEBound2 hle hEvalEq6 i hi.symm d).2

theorem differential_size_mul_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ δ' : F → F) (φ : F) (a : Fin 4 → F) (k : Fin 4) :
    m768693 D δ' a k - m768693 D δ a k = 4 * (
      (δ' (a (k.succAbove 0)) - δ (a (k.succAbove 0)) - φ * D (a (k.succAbove 0))) *
        derivativeBracket D a (k.succAbove 1) (k.succAbove 2) -
      (δ' (a (k.succAbove 1)) - δ (a (k.succAbove 1)) - φ * D (a (k.succAbove 1))) *
        derivativeBracket D a (k.succAbove 0) (k.succAbove 2) +
      (δ' (a (k.succAbove 2)) - δ (a (k.succAbove 2)) - φ * D (a (k.succAbove 2))) *
        derivativeBracket D a (k.succAbove 0) (k.succAbove 1)) := by
  simp only [m768693, deletedRowDerivativeMinor, derivativeBracket, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
    Matrix.vecTail, Fin.succ_zero_eq_one]
  ring

theorem differential_size_add_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (a : Fin 4 → F) (i j : Fin 4) :
    v (derivativeBracket D a i j) ≤ f670928 D v a * n746359 v a ^ 2 := by
  by_cases h0 : n746359 v a = 0
  · have ha : ∀ l, a l = 0 := fun l => by
      have : v (a l) ≤ n746359 v a := Finset.le_sup (f := fun i => v (a i)) (Finset.mem_univ l)
      rw [h0] at this
      exact (Valuation.zero_iff v).mp (le_antisymm this zero_le)
    simp [derivativeBracket, ha]
  · rw [f670928, div_mul_cancel₀ _ (pow_ne_zero _ h0)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (derivativeBracket D a q.1 q.2))
      (Finset.mem_univ (i, j))

theorem differential_size_pow_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ δ' : F → F) (φ : F) (a : Fin 4 → F)
    (h : ∀ i, v (δ' (a i) - δ (a i) - φ * D (a i)) ≤ v 2 * v (a i)) (i j l : Fin 4) :
    v ((δ' (a i) - δ (a i) - φ * D (a i)) * derivativeBracket D a j l) ≤ v 2 * (f670928 D v a * n746359 v a ^ 3) := by
  rw [Valuation.map_mul]
  have hi : v (a i) ≤ n746359 v a := Finset.le_sup (f := fun i => v (a i)) (Finset.mem_univ i)
  calc v (δ' (a i) - δ (a i) - φ * D (a i)) * v (derivativeBracket D a j l)
      ≤ (v 2 * n746359 v a) * (f670928 D v a * n746359 v a ^ 2) :=
        mul_le_mul' (le_trans (h i) (mul_le_mul_right hi _)) (differential_size_add_bound D v a j l)
    _ = v 2 * (f670928 D v a * n746359 v a ^ 3) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem differential_size_div_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ δ' : F → F) (φ : F) (a : Fin 4 → F)
    (h : ∀ i, v (δ' (a i) - δ (a i) - φ * D (a i)) ≤ v 2 * v (a i)) (k : Fin 4) :
    v (m768693 D δ' a k - m768693 D δ a k) ≤ v 8 * (f670928 D v a * n746359 v a ^ 3) := by
  rw [differential_size_mul_bound D δ δ' φ a k, Valuation.map_mul]
  have hMulLe33 : v 8 = v 4 * v 2 := by rw [← Valuation.map_mul]; norm_num
  rw [hMulLe33, mul_assoc (v 4)]
  refine mul_le_mul_right (α := Γ) ?_ _
  refine le_trans (Valuation.map_add _ _ _) (max_le ?_ (differential_size_pow_bound D v δ δ' φ a h _ _ _))
  refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_) <;>
    exact differential_size_pow_bound D v δ δ' φ a h _ _ _

theorem differential_bound_of_dim_lt {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (v : Valuation F Γ) {a : Fin 4 → F} (hs : NondegenerateSolution D a) (j : Fin 4)
    (h : ∀ i, i ≠ j → v (a i) < n746359 v a) : False := by
  obtain ⟨k, -, hk⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => v (a i))
  have hN : n746359 v a = v (a k) := hk
  have hkj : k = j := by
    by_contra hNonzero
    exact lt_irrefl _ (hN ▸ h k hNonzero)
  subst hkj
  have hp : ∀ i, i ≠ k → v (a i ^ 8) < v (a k ^ 8) := fun i hi => by
    rw [map_pow, map_pow, ← hN]
    exact pow_lt_pow_left₀ (h i hi) zero_le (by norm_num)
  have he := hs.eq
  obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
  · have e : a 0 ^ 8 = a 1 ^ 8 + a 2 ^ 8 - a 3 ^ 8 := by linear_combination he
    have := v.map_sub_lt (v.map_add_lt (hp 1 (by decide)) (hp 2 (by decide))) (hp 3 (by decide))
    rw [← e] at this
    exact lt_irrefl _ this
  · have e : a 1 ^ 8 = a 0 ^ 8 + a 3 ^ 8 - a 2 ^ 8 := by linear_combination -he
    have := v.map_sub_lt (v.map_add_lt (hp 0 (by decide)) (hp 3 (by decide))) (hp 2 (by decide))
    rw [← e] at this
    exact lt_irrefl _ this
  · have e : a 2 ^ 8 = a 0 ^ 8 + a 3 ^ 8 - a 1 ^ 8 := by linear_combination -he
    have := v.map_sub_lt (v.map_add_lt (hp 0 (by decide)) (hp 3 (by decide))) (hp 1 (by decide))
    rw [← e] at this
    exact lt_irrefl _ this
  · have e : a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8 - a 0 ^ 8 := by linear_combination he
    have := v.map_sub_lt (v.map_add_lt (hp 1 (by decide)) (hp 2 (by decide))) (hp 0 (by decide))
    rw [← e] at this
    exact lt_irrefl _ this

theorem frame_valuation_sup_bound {F : Type} [Field F] (v : Valuation F Γ) (a : Fin 4 → F) {ζ : F}
    (hζ : v ζ = 1) (hN : 0 < n746359 v a) (q : Fin 3 × Bool) (hq : e721402 v (selectedColumn a ζ q) < 1) :
    v (selectedColumn a ζ q 0) < n746359 v a ∧ v (selectedColumn a ζ q 1) < n746359 v a := by
  unfold e721402 at hq
  rw [selected_coordinate_valuation_bound v a hζ q, div_lt_one₀ hN, max_lt_iff] at hq
  exact hq

theorem differential_size_frame_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hs : NondegenerateSolution D a)
    (q q' : Fin 3 × Bool) (hq : e721402 v (selectedColumn a ζ q) < 1) (hq' : e721402 v (selectedColumn a ζ q') < 1) : q = q' := by
  have hz := valuation_root_of_unity v hζ
  have hN : 0 < n746359 v a :=
    lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr (hs.ne 0)))
    (Finset.le_sup (f := fun i => v (a i)) (Finset.mem_univ 0))
  have h := frame_valuation_sup_bound v a hz hN q hq
  have h' := frame_valuation_sup_bound v a hz hN q' hq'
  have key := differential_bound_of_dim_lt v hs
  obtain ⟨i, s⟩ := q
  obtain ⟨i', s'⟩ := q'
  fin_cases i <;> cases s <;> fin_cases i' <;> cases s' <;>
    simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, map_mul, hz] at h h' ⊢ <;>
    obtain ⟨h0, h1⟩ := h <;> obtain ⟨h2, h3⟩ := h' <;>
    first
    | (refine (key 0 ?_).elim; intro i hi
       fin_cases i <;> first | exact absurd rfl hi | assumption)
    | (refine (key 1 ?_).elim; intro i hi
       fin_cases i <;> first | exact absurd rfl hi | assumption)
    | (refine (key 2 ?_).elim; intro i hi
       fin_cases i <;> first | exact absurd rfl hi | assumption)
    | (refine (key 3 ?_).elim; intro i hi
       fin_cases i <;> first | exact absurd rfl hi | assumption)

theorem derivation_nat_cast_eq_zero {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] :
    CharZero F :=
  charZero_of_injective_algebraMap (algebraMap K F).injective

theorem valuation_nat_cast_le_one7 {F : Type} [Field F] (v : Valuation F Γ) (n : ℕ) : v (n : F) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact le_trans (Valuation.map_add _ _ _) (max_le ih (le_of_eq (map_one v)))

theorem derivation_root_of_unity_eq_zero {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a : Fin 4 → F) (h : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) :
    a 2 ^ 7 * a 1 * derivativeBracket D a 2 3 - a 0 ^ 7 * a 3 * derivativeBracket D a 0 1 = octicDifference a * derivativeBracket D a 1 3 := by
  have := derivation_nat_cast_eq_zero (K := K) (F := F)
  have hD := congrArg D h
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at hD
  have hD' : a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) = a 1 ^ 7 * D (a 1) + a 2 ^ 7 * D (a 2) := by
    have hMulLe33 : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ hMulLe33
    norm_num at hD
    linear_combination hD
  simp only [derivativeBracket, octicDifference]
  linear_combination (-(a 1) * D (a 3)) * h + (a 1 * a 3) * hD'

theorem valuation_odd_of_two_lt_one {F : Type} [Field F] (v : Valuation F Γ) (h2 : v 2 < 1) (x : F)
    (hx : v (x ^ 8 - 1) < 1) : v (x - 1) < 1 := by
  by_contra hy
  rw [not_lt] at hy
  have hpos : (0 : Γ) < v (x - 1) := lt_of_lt_of_le zero_lt_one hy
  have hk : ∀ (n k : ℕ), k ≤ 7 → v ((n : F) * (x - 1) ^ k) ≤ v (x - 1) ^ 7 := by
    intro n k hk
    rw [Valuation.map_mul, map_pow]
    calc v (n : F) * v (x - 1) ^ k ≤ 1 * v (x - 1) ^ k :=
          mul_le_mul_left (valuation_nat_cast_le_one7 v n) _
      _ = v (x - 1) ^ k := one_mul _
      _ ≤ v (x - 1) ^ 7 := pow_le_pow_right₀ hy hk
  have hP : v ((4 : ℕ) * (x - 1) ^ 7 + (14 : ℕ) * (x - 1) ^ 6 + (28 : ℕ) * (x - 1) ^ 5 +
      (35 : ℕ) * (x - 1) ^ 4 + (28 : ℕ) * (x - 1) ^ 3 + (14 : ℕ) * (x - 1) ^ 2 +
      (4 : ℕ) * (x - 1) ^ 1) ≤ v (x - 1) ^ 7 := by
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ (hk _ _ (by norm_num)))
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ (hk _ _ (by norm_num)))
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ (hk _ _ (by norm_num)))
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ (hk _ _ (by norm_num)))
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ (hk _ _ (by norm_num)))
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ (hk _ _ (by norm_num)))
    exact hk _ _ (by norm_num)
  have he : (x - 1) ^ 8 = (x ^ 8 - 1) - 2 * ((4 : ℕ) * (x - 1) ^ 7 + (14 : ℕ) * (x - 1) ^ 6 +
      (28 : ℕ) * (x - 1) ^ 5 + (35 : ℕ) * (x - 1) ^ 4 + (28 : ℕ) * (x - 1) ^ 3 +
      (14 : ℕ) * (x - 1) ^ 2 + (4 : ℕ) * (x - 1) ^ 1) := by
    push_cast; ring
  have h7 : v (x - 1) ^ 7 ≤ v (x - 1) ^ 8 := pow_le_pow_right₀ hy (by norm_num)
  have h1 : 1 ≤ v (x - 1) ^ 8 := one_le_pow₀ hy
  have hlt : v ((x - 1) ^ 8) < v (x - 1) ^ 8 := by
    rw [he]
    refine Valuation.map_sub_lt _ (lt_of_lt_of_le hx h1) ?_
    rw [Valuation.map_mul]
    calc v 2 * _ ≤ v 2 * v (x - 1) ^ 7 := mul_le_mul_right hP _
      _ < 1 * v (x - 1) ^ 7 := by
          apply mul_lt_mul_of_pos_right h2 (pow_pos hpos 7)
      _ = v (x - 1) ^ 7 := one_mul _
      _ ≤ v (x - 1) ^ 8 := h7
  rw [map_pow] at hlt
  exact lt_irrefl _ hlt

theorem octic_coordinate_valuation_bound {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F) :
    n746359 v (swapPairs3 c) = n746359 v c := by
  simpa [kleinFourPermute] using coordinate_valuation_le_sup v c 2

theorem frame_derivative_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (c : Fin 4 → F) :
    o153732 D v (swapPairs3 c) = o153732 D v c := by
  simp only [o153732, octic_coordinate_valuation_bound]
  rw [max_comm]
  rfl

theorem frame_differential_size_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (c : Fin 4 → F) :
    f670928 D v (swapPairs3 c) = f670928 D v c := by
  have h : ∀ i j, derivativeBracket D (swapPairs3 c) i j = derivativeBracket D c (i + 2) (j + 2) := by
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  have h4 : ∀ i : Fin 4, i + 2 + 2 = i := by decide
  simp only [f670928, octic_coordinate_valuation_bound]
  congr 1
  apply le_antisymm
  · apply Finset.sup_le
    intro q _
    rw [h]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (derivativeBracket D c q.1 q.2))
      (Finset.mem_univ (q.1 + 2, q.2 + 2))
  · apply Finset.sup_le
    intro q _
    have e : derivativeBracket D c q.1 q.2 = derivativeBracket D (swapPairs3 c) (q.1 + 2) (q.2 + 2) := by rw [h, h4, h4]
    rw [e]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (derivativeBracket D (swapPairs3 c) q.1 q.2))
      (Finset.mem_univ (q.1 + 2, q.2 + 2))

theorem eq_of_dim_eq_of_order_eq2 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hl : size2 x = size2 y)
    (ho : secondaryOrder x = secondaryOrder y) : x = y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [size2, secondaryOrder, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ho
  have h : ofLex (Multiplicative.toAdd x') = ofLex (Multiplicative.toAdd y') :=
    Prod.ext hl (by omega)
  rw [ofLex_inj] at h
  rw [Multiplicative.toAdd.injective h]

theorem derivation_octic_identity {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) : S.w d 2 = S.projectedUnitValuation 2 := by
  have := derivation_nat_cast_eq_zero (K := K) (F := F)
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have e : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  apply eq_of_dim_eq_of_order_eq2 ((Valuation.ne_zero_iff _).mpr h2)
    ((Valuation.ne_zero_iff _).mpr h2) (S.size d 2)
  rw [S.real2, e, S.const]

theorem oriented_frame_valuation_bound {F : Type} [Field F] (v : Valuation F Γ) (s : Bool) (c : Fin 4 → F) :
    n746359 v (homogeneous_vanish_of_generic s c) = n746359 v c := by
  cases s <;> simp [homogeneous_vanish_of_generic, octic_coordinate_valuation_bound]

theorem oriented_frame_derivative_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (s : Bool) (c : Fin 4 → F) :
    o153732 D v (homogeneous_vanish_of_generic s c) = o153732 D v c := by
  cases s <;> simp [homogeneous_vanish_of_generic, frame_derivative_bound]

theorem oriented_frame_size_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (s : Bool) (c : Fin 4 → F) :
    f670928 D v (homogeneous_vanish_of_generic s c) = f670928 D v c := by
  cases s <;> simp [homogeneous_vanish_of_generic, frame_differential_size_bound]

theorem exists_nondegenerate_selection (hC : Choice) (hT : SelectionNondegeneracy) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (q : Fin 3 × Bool)
    (hq : IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q)) (d : S.Dir) :
    ∃ s, IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (q.1, s)) ∧
      selectedSecondaryBound D (S.w d) (S.δ d) a (algebraMap K F z) =
        secondaryBound D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (q.1, s)) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  obtain ⟨s, hs'⟩ := ((hT K F D S a z X hz hs).2 d).2.2 q.1 ⟨q.2, hq⟩
  have h2 : S.w d 2 < 1 := by rw [derivation_octic_identity]; exact S.small
  exact ⟨s, hs', ((hC K F D (S.w d) (S.δ d) a _ h2 (S.ap d) hζ hs (q.1, s)).2 hs').2.1⟩

theorem selected_differential_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (c : Fin 4 → F) (j : Fin 4)
    (hj : v (c j) = n746359 v c) (p : F) (hp : p = derivativeBracket D c 0 1 ∨ p = derivativeBracket D c 2 3) (i i' : Fin 4) :
    v (p * derivativeBracket D c i i' / c j ^ 6) * n746359 v c ^ 2 ≤ o153732 D v c * f670928 D v c := by
  by_cases h0 : n746359 v c = 0
  · rw [h0]; simp
  have hp1 : v p ≤ max (v (derivativeBracket D c 0 1)) (v (derivativeBracket D c 2 3)) := by
    rcases hp with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hp2 : v (derivativeBracket D c i i') ≤ Finset.univ.sup fun q : Fin 4 × Fin 4 => v (derivativeBracket D c q.1 q.2) :=
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (derivativeBracket D c q.1 q.2)) (Finset.mem_univ (i, i'))
  have e1 : v (p * derivativeBracket D c i i' / c j ^ 6) * n746359 v c ^ 2 =
      v p * v (derivativeBracket D c i i') / (n746359 v c ^ 2 * n746359 v c ^ 2) := by
    rw [Valuation.map_div, Valuation.map_mul, map_pow, hj, div_mul_eq_mul_div,
      div_eq_div_iff (pow_ne_zero _ h0) (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h0))]
    simp only [mul_assoc, ← pow_add, Nat.reduceAdd]
  rw [e1, o153732, f670928, div_mul_div_comm]
  exact div_le_div_of_nonneg_right (mul_le_mul' hp1 hp2) zero_le'

theorem selected_dim_le_of_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (c : Fin 4 → F) (hc : NondegenerateSolution D c) (hem : e721402 S.projectedUnitValuation c < 1) :
    S.projectedUnitValuation (c 3) = n746359 S.projectedUnitValuation c ∧ ∀ d, S.w d (c 3) = n746359 (S.w d) c := by
  have hn : ∀ v : Valuation F Γ,
      n746359 v c = max (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) := fun v => sup_fin_four_eq_max
  have hc3 : c 3 ≠ 0 := hc.ne 3
  have hpos : (0 : Γ) < n746359 S.projectedUnitValuation c := by
    rw [hn]
    exact lt_of_lt_of_le ((Valuation.pos_iff _).mpr hc3)
      (le_trans (le_max_right _ _) (le_max_right _ _))
  have hPair2 : max (S.projectedUnitValuation (c 0)) (S.projectedUnitValuation (c 1)) < n746359 S.projectedUnitValuation c := (div_lt_one₀ hpos).mp hem
  have hbe : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination (-1 : F) * hc.eq
  have hDiffLt : S.projectedUnitValuation (c 2 ^ 8 - c 3 ^ 8) < n746359 S.projectedUnitValuation c ^ 8 := by
    rw [hbe]
    refine Valuation.map_sub_lt _ ?_ ?_ <;> rw [map_pow] <;>
      refine pow_lt_pow_left₀ (lt_of_le_of_lt ?_ hPair2) zero_le' (by norm_num)
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hm : max (S.projectedUnitValuation (c 2)) (S.projectedUnitValuation (c 3)) = n746359 S.projectedUnitValuation c := by
    have e := hn S.projectedUnitValuation
    rcases le_total (max (S.projectedUnitValuation (c 0)) (S.projectedUnitValuation (c 1))) (max (S.projectedUnitValuation (c 2)) (S.projectedUnitValuation (c 3))) with h | h
    · rw [e, max_eq_right h]
    · rw [e, max_eq_left h] at hPair2
      exact absurd hPair2 (lt_irrefl _)
  have h23 : S.projectedUnitValuation (c 2) = S.projectedUnitValuation (c 3) := by
    by_contra hNonzero
    rcases lt_or_gt_of_ne hNonzero with h | h
    · have e : S.projectedUnitValuation (c 2 ^ 8 - c 3 ^ 8) = S.projectedUnitValuation (c 3) ^ 8 := by
        rw [Valuation.map_sub_eq_of_lt_right _ (by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le' (by norm_num)), map_pow]
      have e3 : S.projectedUnitValuation (c 3) = n746359 S.projectedUnitValuation c := by rw [← hm, max_eq_right (le_of_lt h)]
      rw [e, e3] at hDiffLt
      exact lt_irrefl _ hDiffLt
    · have e : S.projectedUnitValuation (c 2 ^ 8 - c 3 ^ 8) = S.projectedUnitValuation (c 2) ^ 8 := by
        rw [Valuation.map_sub_eq_of_lt_left _ (by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le' (by norm_num)), map_pow]
      have e2 : S.projectedUnitValuation (c 2) = n746359 S.projectedUnitValuation c := by rw [← hm, max_eq_left (le_of_lt h)]
      rw [e, e2] at hDiffLt
      exact lt_irrefl _ hDiffLt
  have h3 : S.projectedUnitValuation (c 3) = n746359 S.projectedUnitValuation c := by rw [← hm, h23, max_self]
  have hVal : (0 : Γ) < S.projectedUnitValuation (c 3) := (Valuation.pos_iff _).mpr hc3
  have hXPowNonneg : S.projectedUnitValuation ((c 2 / c 3) ^ 8 - 1) < 1 := by
    have e : (c 2 / c 3) ^ 8 - 1 = (c 2 ^ 8 - c 3 ^ 8) / c 3 ^ 8 := by field_simp
    rw [e, Valuation.map_div, map_pow, div_lt_one₀ (pow_pos hVal 8), h3]
    exact hDiffLt
  have hApproxDist := valuation_odd_of_two_lt_one S.projectedUnitValuation S.small (c 2 / c 3) hXPowNonneg
  have hlt : S.projectedUnitValuation (c 2 - c 3) < S.projectedUnitValuation (c 3) := by
    have e : c 2 - c 3 = c 3 * (c 2 / c 3 - 1) := by field_simp
    rw [e, Valuation.map_mul]
    calc S.projectedUnitValuation (c 3) * S.projectedUnitValuation (c 2 / c 3 - 1) < S.projectedUnitValuation (c 3) * 1 :=
          mul_lt_mul_of_pos_left hApproxDist hVal
      _ = S.projectedUnitValuation (c 3) := mul_one _
  refine ⟨h3, fun d => ?_⟩
  have hPP23Eq : S.w d (c 2) = S.w d (c 3) := Valuation.map_eq_of_sub_lt _ (dim_le_of_asymptotic_bound S hlt d)
  have h0d : S.w d (c 0) < S.w d (c 3) :=
    dim_le_of_asymptotic_bound S (lt_of_le_of_lt (le_max_left _ _) (hPair2.trans_eq h3.symm)) d
  have hDerivAux9 : S.w d (c 1) < S.w d (c 3) :=
    dim_le_of_asymptotic_bound S (lt_of_le_of_lt (le_max_right _ _) (hPair2.trans_eq h3.symm)) d
  rw [hn, hPP23Eq, max_self, max_eq_right (max_le h0d.le hDerivAux9.le)]

theorem exists_selection_with_dim_eq (hC : Choice) (hT : SelectionNondegeneracy) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (q : Fin 3 × Bool)
    (hq : IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q))
    (hElim2 : selectedSecondaryBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) =
      o153732 D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) * f670928 D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q))
    (g : F) (hg0 : S.projectedUnitValuation g * n746359 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) ^ 2 =
      o153732 D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) * f670928 D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q))
    (hgd : ∀ d, S.w d g * n746359 (S.w d) (selectedColumn a (algebraMap K F z) q) ^ 2 ≤
      o153732 D (S.w d) (selectedColumn a (algebraMap K F z) q) * f670928 D (S.w d) (selectedColumn a (algebraMap K F z) q))
    (hnd : ∀ d s, IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (q.1, s)) →
      ¬ primaryBoundSquared D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (q.1, s)) ≤
        (S.w d 2 * (e721402 (S.w d) (selectedColumn a (algebraMap K F z) (q.1, s)) *
          f670928 D (S.w d) (selectedColumn a (algebraMap K F z) (q.1, s))) ^ 2) ^ 2 →
      o153732 D (S.w d) (selectedColumn a (algebraMap K F z) q) * f670928 D (S.w d) (selectedColumn a (algebraMap K F z) q) ≤
        max (chartBoundSup D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (q.1, s))) (S.projectedUnitValuation 2 * X)) :
    ∃ (g : F) (k : ℕ), 0 < k ∧ S.projectedUnitValuation g * n746359 S.projectedUnitValuation a ^ k = selectedSecondaryBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) ∧
      ∀ d, S.w d g * n746359 (S.w d) a ^ k ≤
        max (selectedSecondaryBound D (S.w d) (S.δ d) a (algebraMap K F z)) (S.projectedUnitValuation 2 * X) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hA : ∀ v : Valuation F Γ, n746359 v a = n746359 v (selectedColumn a (algebraMap K F z) q) :=
    fun v => (selected_coordinate_valuation_bound v a (valuation_root_of_unity v hζ) q).symm
  refine ⟨g, 2, by norm_num, by rw [hElim2, hA, hg0], fun d => ?_⟩
  rw [hA]
  obtain ⟨s, hRAux, productConfig⟩ := exists_nondegenerate_selection hC hT K F D S a z X hz hs q hq d
  have hb := hgd d
  rw [productConfig, secondaryBound]
  split_ifs with hEvent
  · have hnn : o153732 D (S.w d) (selectedColumn a (algebraMap K F z) (q.1, s)) *
        f670928 D (S.w d) (selectedColumn a (algebraMap K F z) (q.1, s)) =
        o153732 D (S.w d) (selectedColumn a (algebraMap K F z) q) * f670928 D (S.w d) (selectedColumn a (algebraMap K F z) q) := by
      have e : selectedColumn a (algebraMap K F z) (q.1, s) = homogeneous_vanish_of_generic s (reorderCoordinates (algebraMap K F z) q.1 a) := rfl
      have e' : selectedColumn a (algebraMap K F z) q = homogeneous_vanish_of_generic q.2 (reorderCoordinates (algebraMap K F z) q.1 a) := rfl
      rw [e, e', oriented_frame_derivative_bound, oriented_frame_size_bound, oriented_frame_derivative_bound, oriented_frame_size_bound]
    rw [hnn]
    exact le_trans hb (le_max_left _ _)
  · exact le_trans hb (hnd d s hRAux hEvent)

theorem selection_bound_of_asymptotics {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (c : Fin 4 → F) (hc : NondegenerateSolution D c) (j : Fin 4)
    (hj0 : S.projectedUnitValuation (c j) = n746359 S.projectedUnitValuation c) (hjBound2 : ∀ d, S.w d (c j) = n746359 (S.w d) c) :
    ∃ g : F, S.projectedUnitValuation g * n746359 S.projectedUnitValuation c ^ 2 = o153732 D S.projectedUnitValuation c * f670928 D S.projectedUnitValuation c ∧
      ∀ d, S.w d g * n746359 (S.w d) c ^ 2 ≤ o153732 D (S.w d) c * f670928 D (S.w d) c := by
  obtain ⟨p, hp, hvAux6⟩ : ∃ p, (p = derivativeBracket D c 0 1 ∨ p = derivativeBracket D c 2 3) ∧
      S.projectedUnitValuation p = max (S.projectedUnitValuation (derivativeBracket D c 0 1)) (S.projectedUnitValuation (derivativeBracket D c 2 3)) := by
    rcases le_total (S.projectedUnitValuation (derivativeBracket D c 0 1)) (S.projectedUnitValuation (derivativeBracket D c 2 3)) with h | h
    · exact ⟨_, Or.inr rfl, (max_eq_right h).symm⟩
    · exact ⟨_, Or.inl rfl, (max_eq_left h).symm⟩
  obtain ⟨r, -, hr⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => S.projectedUnitValuation (derivativeBracket D c q.1 q.2))
  refine ⟨p * derivativeBracket D c r.1 r.2 / c j ^ 6, ?_,
    fun d => selected_differential_bound D (S.w d) c j (hjBound2 d) p hp r.1 r.2⟩
  have h0 : n746359 S.projectedUnitValuation c ≠ 0 := by
    rw [← hj0]; exact (Valuation.ne_zero_iff _).mpr (hc.ne j)
  rw [o153732, f670928, hr, ← hvAux6, Valuation.map_div, Valuation.map_mul, map_pow, hj0,
    div_mul_div_comm, div_mul_eq_mul_div,
    div_eq_div_iff (pow_ne_zero _ h0) (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h0))]
  simp only [mul_assoc, ← pow_add, Nat.reduceAdd]

theorem valuation_one_add_of_lt_one {F : Type} [Field F] (v : Valuation F Γ) (x : F)
    (hx : v (x - 1) < 1) (n : ℕ) : v (x ^ n - 1) < 1 := by
  have h1 : v x = 1 := by
    have := Valuation.map_eq_of_sub_lt v (x := (1 : F)) (y := x) (by rwa [map_one])
    rwa [map_one] at this
  rw [← geom_sum_mul, Valuation.map_mul]
  have hs : v (∑ i ∈ Finset.range n, x ^ i) ≤ 1 :=
    Valuation.map_sum_le v fun i _ => by rw [map_pow, h1, one_pow]
  calc v (∑ i ∈ Finset.range n, x ^ i) * v (x - 1) ≤ 1 * v (x - 1) := mul_le_mul_left hs _
    _ < 1 := by rw [one_mul]; exact hx

theorem valuation_add_of_dominance {F : Type} [Field F] (v : Valuation F Γ) (x y : F) (hy : y ≠ 0)
    (h : v (x / y - 1) < 1) : v (x - y) < v y := by
  have hWitness : (0 : Γ) < v y := (Valuation.pos_iff _).mpr hy
  have e : x - y = y * (x / y - 1) := by field_simp
  rw [e, Valuation.map_mul]
  calc v y * v (x / y - 1) < v y * 1 := mul_lt_mul_of_pos_left h hWitness
    _ = v y := mul_one _

theorem valuation_two_adic_difference {F : Type} [Field F] (v : Valuation F Γ) (h2 : v 2 < 1) (x y : F)
    (N : Γ) (hy0 : y ≠ 0) (hm : max (v x) (v y) = N) (hb : v (x ^ 8 - y ^ 8) < N ^ 8) :
    v x = N ∧ v y = N ∧ v (x / y - 1) < 1 := by
  have hxy : v x = v y := by
    by_contra hNonzero
    rcases lt_or_gt_of_ne hNonzero with h | h
    · rw [Valuation.map_sub_eq_of_lt_right _ (by
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le' (by norm_num)), map_pow,
        ← hm, max_eq_right h.le] at hb
      exact lt_irrefl _ hb
    · rw [Valuation.map_sub_eq_of_lt_left _ (by
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le' (by norm_num)), map_pow,
        ← hm, max_eq_left h.le] at hb
      exact lt_irrefl _ hb
  have hClosed3 : v y = N := by rw [← hm, hxy, max_self]
  refine ⟨hxy.trans hClosed3, hClosed3, valuation_odd_of_two_lt_one v h2 _ ?_⟩
  have hWitness : (0 : Γ) < v y := (Valuation.pos_iff _).mpr hy0
  have e : (x / y) ^ 8 - 1 = (x ^ 8 - y ^ 8) / y ^ 8 := by field_simp
  rw [e, Valuation.map_div, map_pow, div_lt_one₀ (pow_pos hWitness 8), hClosed3]
  exact hb

theorem valuation_product_error_bound {F : Type} [Field F] (v : Valuation F Γ) (x y u P : F) (N m : Γ)
    (hx : v x = N) (hy : v y = N) (hy0 : y ≠ 0) (hP : v P ≤ m) (hm : 0 < m) (hN : 0 < N)
    (hq : v (u / y - 1) < 1) : v (x * P * (u ^ 7 - y ^ 7)) < m * N ^ 8 := by
  have e : u ^ 7 - y ^ 7 = y ^ 7 * ((u / y) ^ 7 - 1) := by field_simp
  have hr := valuation_one_add_of_lt_one v _ hq 7
  rw [e, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, map_pow, hx, hy]
  calc N * v P * (N ^ 7 * v ((u / y) ^ 7 - 1)) ≤ N * m * (N ^ 7 * v ((u / y) ^ 7 - 1)) :=
        mul_le_mul_left (mul_le_mul_right hP N) _
    _ < N * m * (N ^ 7 * 1) :=
        mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hr (pow_pos hN 7)) (mul_pos hN hm)
    _ = m * N ^ 8 := by rw [mul_one, mul_comm N m, mul_assoc, ← pow_succ']

theorem differential_product_error_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ) (hem : e721402 w c = 1)
    (hE : 0 < f670928 D w c) (h2 : 0 < w 2)
    (hX : primaryBoundSquared D w δ c ≤ X ^ 2) (hPowLe : w 2 * X < o153732 D w c * f670928 D w c)
    (hEvent : primaryBoundSquared D w δ c ≤ (w 2 * (e721402 w c * f670928 D w c) ^ 2) ^ 2) :
    o097893 w c * f670928 D w c < o153732 D w c := by
  have hpos : p531163 D w c ≤ primaryBoundSquared D w δ c := by
    unfold primaryBoundSquared; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have h4 : w 4 = w 2 ^ 2 := by rw [← map_pow]; norm_num
  rw [hem, one_mul] at hEvent
  simp only [p531163, hem, one_pow, one_mul, mul_one] at hpos
  rcases le_or_gt (o097893 w c) (w 4) with hb | hb
  · have hForty : 0 < w 4 := by rw [h4]; exact pow_pos h2 2
    rw [max_eq_right hb, div_le_iff₀ hForty] at hpos
    have h1 : f670928 D w c ^ 4 * o097893 w c ^ 2 < (o153732 D w c * f670928 D w c) ^ 2 := by
      calc f670928 D w c ^ 4 * o097893 w c ^ 2 ≤ primaryBoundSquared D w δ c * w 4 := hpos
        _ ≤ X ^ 2 * w 4 := mul_le_mul_left hX _
        _ = (w 2 * X) ^ 2 := by   rw [h4, mul_pow, mul_comm]
        _ < (o153732 D w c * f670928 D w c) ^ 2 := pow_lt_pow_left₀ hPowLe zero_le' (by norm_num)
    have e1 : f670928 D w c ^ 4 * o097893 w c ^ 2 = (o097893 w c * f670928 D w c) ^ 2 * f670928 D w c ^ 2 := by
      rw [mul_pow, mul_assoc,     ← pow_add, mul_comm]
    rw [e1, mul_pow (o153732 D w c)] at h1
    exact lt_of_pow_lt_pow_left₀  2 zero_le' (lt_of_mul_lt_mul_right h1 zero_le')
  · exfalso
    have hNonneg6 : 0 < o097893 w c := lt_of_le_of_lt zero_le' hb
    rw [max_eq_left hb.le, div_le_iff₀ hNonneg6] at hpos
    have : f670928 D w c ^ 4 * o097893 w c ^ 2 < f670928 D w c ^ 4 * o097893 w c ^ 2 := by
      calc f670928 D w c ^ 4 * o097893 w c ^ 2 ≤ primaryBoundSquared D w δ c * o097893 w c := hpos
        _ ≤ (w 2 * f670928 D w c ^ 2) ^ 2 * o097893 w c := mul_le_mul_left hEvent _
        _ = w 4 * f670928 D w c ^ 4 * o097893 w c := by rw [mul_pow, h4, ← pow_mul]
        _ < o097893 w c * f670928 D w c ^ 4 * o097893 w c := by
            refine mul_lt_mul_of_pos_right ?_ hNonneg6
            exact mul_lt_mul_of_pos_right hb (pow_pos hE 4)
        _ = f670928 D w c ^ 4 * o097893 w c ^ 2 := by rw [mul_comm (o097893 w c), mul_assoc, ← pow_two]
    exact lt_irrefl _ this

theorem octic_derivative_error_bound {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (c : Fin 4 → F) (hc : NondegenerateSolution D c)
    (hem : e721402 S.projectedUnitValuation c = 1) (hNorm4 : e721402 S.projectedUnitValuation (swapPairs3 c) = 1) (hnb : o097893 S.projectedUnitValuation c < 1)
    (hlt : o097893 S.projectedUnitValuation c * f670928 D S.projectedUnitValuation c < o153732 D S.projectedUnitValuation c) :
    ∃ g : F, S.projectedUnitValuation g * n746359 S.projectedUnitValuation c ^ 2 = o153732 D S.projectedUnitValuation c * f670928 D S.projectedUnitValuation c ∧
      ∀ d, S.w d g * n746359 (S.w d) c ^ 2 ≤ o153732 D (S.w d) c * f670928 D (S.w d) c := by
  obtain ⟨N, hN⟩ : ∃ N, n746359 S.projectedUnitValuation c = N := ⟨_, rfl⟩
  have hn : ∀ v : Valuation F Γ,
      n746359 v c = max (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) := fun v => sup_fin_four_eq_max
  have hc1 : c 1 ≠ 0 := hc.ne 1
  have hc3 : c 3 ≠ 0 := hc.ne 3
  have hNBound : N ≠ 0 := by
    rw [← hN, hn]
    exact ne_of_gt (lt_of_lt_of_le ((Valuation.pos_iff _).mpr hc1)
      (le_trans (le_max_right _ _) (le_max_left _ _)))
  have hpBound : 0 < N := lt_of_le_of_ne zero_le' (Ne.symm hNBound)
  rw [e721402, hN] at hem
  rw [e721402, octic_coordinate_valuation_bound, hN] at hNorm4
  have e0 : swapPairs3 c 0 = c 2 := rfl
  have e1 : swapPairs3 c 1 = c 3 := rfl
  rw [e0, e1] at hNorm4
  rw [o097893, hN] at hnb
  have hMEq5 : max (S.projectedUnitValuation (c 0)) (S.projectedUnitValuation (c 1)) = N := (div_eq_one_iff_eq hNBound).mp hem
  have hMaxLast : max (S.projectedUnitValuation (c 2)) (S.projectedUnitValuation (c 3)) = N := (div_eq_one_iff_eq hNBound).mp hNorm4
  have hbe : S.projectedUnitValuation (octicDifference c) < N ^ 8 := (div_lt_one₀ (pow_pos hpBound 8)).mp hnb
  have hBNe5 : c 2 ^ 8 - c 3 ^ 8 = octicDifference c := by
    simp only [octicDifference]; linear_combination (-1 : F) * hc.eq
  obtain ⟨-, hOneMemN, huZeroOne⟩ := valuation_two_adic_difference S.projectedUnitValuation S.small (c 0) (c 1) N hc1 hMEq5 hbe
  obtain ⟨-, hThreePow, hCombo23Scaled⟩ :=
    valuation_two_adic_difference S.projectedUnitValuation S.small (c 2) (c 3) N hc3 hMaxLast (by rw [hBNe5]; exact hbe)
  have hPair01 : 0 < S.projectedUnitValuation (derivativeBracket D c 0 1) := (Valuation.pos_iff _).mpr (hc.exists_nondegenerate_index 0 1 (by decide))
  obtain ⟨r, -, hr⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => S.projectedUnitValuation (derivativeBracket D c q.1 q.2))
  have hsup : ∀ i j, S.projectedUnitValuation (derivativeBracket D c i j) ≤ S.projectedUnitValuation (derivativeBracket D c r.1 r.2) := fun i j => by
    rw [← hr]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.projectedUnitValuation (derivativeBracket D c q.1 q.2))
      (Finset.mem_univ (i, j))
  have hP : 0 < S.projectedUnitValuation (derivativeBracket D c r.1 r.2) := lt_of_lt_of_le hPair01 (hsup 0 1)
  obtain ⟨m, hmDef⟩ : ∃ m, max (S.projectedUnitValuation (derivativeBracket D c 0 1)) (S.projectedUnitValuation (derivativeBracket D c 2 3)) = m := ⟨_, rfl⟩
  have hLe01 : S.projectedUnitValuation (derivativeBracket D c 0 1) ≤ m := hmDef ▸ le_max_left _ _
  have hLe23 : S.projectedUnitValuation (derivativeBracket D c 2 3) ≤ m := hmDef ▸ le_max_right _ _
  have hm : 0 < m := lt_of_lt_of_le hPair01 hLe01
  have hAux : S.projectedUnitValuation (octicDifference c) * S.projectedUnitValuation (derivativeBracket D c r.1 r.2) < m * N ^ 8 := by
    rw [o097893, f670928, o153732, hN, hr, hmDef, div_mul_div_comm, div_lt_div_iff₀ (mul_pos (pow_pos hpBound 8)
      (pow_pos hpBound 2)) (pow_pos hpBound 2), ← mul_assoc] at hlt
    exact lt_of_mul_lt_mul_right hlt zero_le'
  have t1 : S.projectedUnitValuation (octicDifference c * derivativeBracket D c 1 3) < m * N ^ 8 := by
    rw [Valuation.map_mul]
    exact lt_of_le_of_lt (mul_le_mul_right (hsup 1 3) _) hAux
  have t2 := valuation_product_error_bound S.projectedUnitValuation (c 1) (c 3) (c 2) (derivativeBracket D c 2 3) N m hOneMemN hThreePow hc3 hLe23 hm hpBound hCombo23Scaled
  have hEstimate13 := valuation_product_error_bound S.projectedUnitValuation (c 3) (c 1) (c 0) (derivativeBracket D c 0 1) N m hThreePow hOneMemN hc1 hLe01 hm hpBound huZeroOne
  have auxiliaryBlockCompatibility : c 1 * c 3 * (c 3 ^ 6 * derivativeBracket D c 2 3 - c 1 ^ 6 * derivativeBracket D c 0 1) =
      octicDifference c * derivativeBracket D c 1 3 - c 1 * derivativeBracket D c 2 3 * (c 2 ^ 7 - c 3 ^ 7) +
        c 3 * derivativeBracket D c 0 1 * (c 0 ^ 7 - c 1 ^ 7) := by
    linear_combination derivation_root_of_unity_eq_zero D c hc.eq
  have hdiff : S.projectedUnitValuation (c 3 ^ 6 * derivativeBracket D c 2 3 - c 1 ^ 6 * derivativeBracket D c 0 1) < m * N ^ 6 := by
    have h := Valuation.map_add_lt S.projectedUnitValuation (Valuation.map_sub_lt S.projectedUnitValuation t1 t2) hEstimate13
    rw [← auxiliaryBlockCompatibility, Valuation.map_mul, Valuation.map_mul, hOneMemN, hThreePow] at h
    have e : m * N ^ 8 = m * N ^ 6 * (N * N) := by rw [mul_assoc, ← pow_two, ← pow_add]
    rw [e, mul_comm (N * N)] at h
    exact lt_of_mul_lt_mul_right h zero_le'
  have hWitness : S.projectedUnitValuation (derivativeBracket D c 0 1) = m ∧ S.projectedUnitValuation (derivativeBracket D c 2 3) = m := by
    rcases lt_trichotomy (S.projectedUnitValuation (derivativeBracket D c 0 1)) (S.projectedUnitValuation (derivativeBracket D c 2 3)) with h | h | h
    · exfalso
      have hEq23_2 : S.projectedUnitValuation (derivativeBracket D c 2 3) = m := by rw [← hmDef, max_eq_right h.le]
      have hStrict : S.projectedUnitValuation (c 1 ^ 6 * derivativeBracket D c 0 1) < S.projectedUnitValuation (c 3 ^ 6 * derivativeBracket D c 2 3) := by
        rw [Valuation.map_mul, Valuation.map_mul, map_pow, map_pow, hOneMemN, hThreePow]
        exact mul_lt_mul_of_pos_left h (pow_pos hpBound 6)
      rw [Valuation.map_sub_eq_of_lt_left _ hStrict, Valuation.map_mul, map_pow, hThreePow, hEq23_2,
        mul_comm] at hdiff
      exact lt_irrefl _ hdiff
    · have hMaxBound : max (S.projectedUnitValuation (derivativeBracket D c 0 1)) (S.projectedUnitValuation (derivativeBracket D c 2 3)) = S.projectedUnitValuation (derivativeBracket D c 0 1) := by
        rw [h, max_self]
      exact ⟨by rw [← hmDef, hMaxBound], by rw [← h, ← hmDef, hMaxBound]⟩
    · exfalso
      have hEq01 : S.projectedUnitValuation (derivativeBracket D c 0 1) = m := by rw [← hmDef, max_eq_left h.le]
      have hStrict : S.projectedUnitValuation (c 3 ^ 6 * derivativeBracket D c 2 3) < S.projectedUnitValuation (c 1 ^ 6 * derivativeBracket D c 0 1) := by
        rw [Valuation.map_mul, Valuation.map_mul, map_pow, map_pow, hOneMemN, hThreePow]
        exact mul_lt_mul_of_pos_left h (pow_pos hpBound 6)
      rw [Valuation.map_sub_eq_of_lt_right _ hStrict, Valuation.map_mul, map_pow, hOneMemN, hEq01,
        mul_comm] at hdiff
      exact lt_irrefl _ hdiff
  have hg : S.projectedUnitValuation (derivativeBracket D c 0 1 * derivativeBracket D c r.1 r.2 / c 3 ^ 6) =
      m * S.projectedUnitValuation (derivativeBracket D c r.1 r.2) / N ^ 6 := by
    rw [Valuation.map_div, Valuation.map_mul, map_pow, hThreePow, hWitness.1]
  have hgg : S.projectedUnitValuation (derivativeBracket D c 0 1 * derivativeBracket D c r.1 r.2 / c 3 ^ 6 - derivativeBracket D c 2 3 * derivativeBracket D c r.1 r.2 / c 1 ^ 6)
      < S.projectedUnitValuation (derivativeBracket D c 0 1 * derivativeBracket D c r.1 r.2 / c 3 ^ 6) := by
    have e : derivativeBracket D c 0 1 * derivativeBracket D c r.1 r.2 / c 3 ^ 6 - derivativeBracket D c 2 3 * derivativeBracket D c r.1 r.2 / c 1 ^ 6 =
        derivativeBracket D c r.1 r.2 * (c 1 ^ 6 * derivativeBracket D c 0 1 - c 3 ^ 6 * derivativeBracket D c 2 3) / (c 1 ^ 6 * c 3 ^ 6) := by
      field_simp
    rw [hg, e, Valuation.map_div, Valuation.map_mul, Valuation.map_sub_swap, Valuation.map_mul,
      map_pow, map_pow, hOneMemN, hThreePow,
      div_lt_div_iff₀ (mul_pos (pow_pos hpBound 6) (pow_pos hpBound 6)) (pow_pos hpBound 6)]
    calc S.projectedUnitValuation (derivativeBracket D c r.1 r.2) * S.projectedUnitValuation (c 3 ^ 6 * derivativeBracket D c 2 3 - c 1 ^ 6 * derivativeBracket D c 0 1) * N ^ 6
        < S.projectedUnitValuation (derivativeBracket D c r.1 r.2) * (m * N ^ 6) * N ^ 6 :=
          mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hdiff hP) (pow_pos hpBound 6)
      _ = m * S.projectedUnitValuation (derivativeBracket D c r.1 r.2) * (N ^ 6 * N ^ 6) := by ac_rfl
  refine ⟨derivativeBracket D c 0 1 * derivativeBracket D c r.1 r.2 / c 3 ^ 6, ?_, fun d => ?_⟩
  · rw [hg, o153732, f670928, hN, hr, hmDef, div_mul_div_comm, div_mul_eq_mul_div,
      div_eq_div_iff (pow_ne_zero _ hNBound) (mul_ne_zero (pow_ne_zero _ hNBound) (pow_ne_zero _ hNBound))]
    simp only [mul_assoc, ← pow_add, Nat.reduceAdd]
  · have hEqCoord : S.w d (c 0) = S.w d (c 1) :=
      Valuation.map_eq_of_sub_lt _ (dim_le_of_asymptotic_bound S (valuation_add_of_dominance S.projectedUnitValuation _ _ hc1 huZeroOne) d)
    have hC23LtC02 : S.w d (c 2) = S.w d (c 3) :=
      Valuation.map_eq_of_sub_lt _ (dim_le_of_asymptotic_bound S (valuation_add_of_dominance S.projectedUnitValuation _ _ hc3 hCombo23Scaled) d)
    have hnd : n746359 (S.w d) c = max (S.w d (c 1)) (S.w d (c 3)) := by
      rw [hn, hEqCoord, hC23LtC02, max_self, max_self]
    rcases le_total (S.w d (c 1)) (S.w d (c 3)) with h | h
    · have hj : S.w d (c 3) = n746359 (S.w d) c := by rw [hnd, max_eq_right h]
      exact selected_differential_bound D (S.w d) c 3 hj _ (Or.inl         rfl) r.1 r.2
    · have hj : S.w d (c 1) = n746359 (S.w d) c := by rw [hnd, max_eq_left h]
      have hb := selected_differential_bound D (S.w d) c 1 hj              _ (Or.inr rfl) r.1 r.2
      have he : S.w d (derivativeBracket D c 2 3 * derivativeBracket D c r.1 r.2 / c 1 ^ 6) =
          S.w d (derivativeBracket D c 0 1 * derivativeBracket D c r.1 r.2 / c 3 ^ 6) :=
        Valuation.map_eq_of_sub_lt _ (by rw [Valuation.map_sub_swap]; exact dim_le_of_asymptotic_bound S hgg d)
      rw [← he]
      exact hb

theorem selection_with_differential_bound (hC : Choice) (hT : SelectionNondegeneracy) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a)
    (hB : IsGlobalPrimaryBound S a (algebraMap K F z) X)
    (hPowLe : S.projectedUnitValuation 2 * X < selectedSecondaryBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z)) (q : Fin 3 × Bool)
    (hq : IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q))
    (hEvent : primaryBoundSquared D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q) ≤
      (S.projectedUnitValuation 2 * (e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) *
        f670928 D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q)) ^ 2) ^ 2)
    (hElim2 : selectedSecondaryBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) =
      o153732 D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) * f670928 D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q))
    (hnd : ∀ d s, IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (q.1, s)) →
      ¬ primaryBoundSquared D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (q.1, s)) ≤
        (S.w d 2 * (e721402 (S.w d) (selectedColumn a (algebraMap K F z) (q.1, s)) *
          f670928 D (S.w d) (selectedColumn a (algebraMap K F z) (q.1, s))) ^ 2) ^ 2 →
      o153732 D (S.w d) (selectedColumn a (algebraMap K F z) q) * f670928 D (S.w d) (selectedColumn a (algebraMap K F z) q) ≤
        max (chartBoundSup D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (q.1, s))) (S.projectedUnitValuation 2 * X)) :
    ∃ (g : F) (k : ℕ), 0 < k ∧ S.projectedUnitValuation g * n746359 S.projectedUnitValuation a ^ k = selectedSecondaryBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) ∧
      ∀ d, S.w d g * n746359 (S.w d) a ^ k ≤
        max (selectedSecondaryBound D (S.w d) (S.δ d) a (algebraMap K F z)) (S.projectedUnitValuation 2 * X) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hCBound3 := hC K F D S.projectedUnitValuation S.δ0 a _ S.small S.alpha_grade_zero_projection hζ hs q
  have hFourK : NondegenerateSolution D (selectedColumn a (algebraMap K F z) q) := hCBound3.1
  have hEvalEq6 : ∃ g : F, S.projectedUnitValuation g * n746359 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) ^ 2 =
      o153732 D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) * f670928 D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) ∧
      ∀ d, S.w d g * n746359 (S.w d) (selectedColumn a (algebraMap K F z) q) ^ 2 ≤
        o153732 D (S.w d) (selectedColumn a (algebraMap K F z) q) * f670928 D (S.w d) (selectedColumn a (algebraMap K F z) q) := by
    by_cases hem : e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1
    · obtain ⟨h3, hCubeLe2⟩ := selected_dim_le_of_bound S _ hFourK hem
      exact selection_bound_of_asymptotics S _ hFourK 3 h3 hCubeLe2
    · have hq' := hq
      rw [IsAdmissibleBlock, if_neg hem] at hq'
      obtain ⟨hMaxSwap, hnb, -, -⟩ := hq'
      have hnNonneg : 0 < n746359 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) := by
        rw [n746359, sup_fin_four_eq_max]
        exact lt_of_lt_of_le ((Valuation.pos_iff _).mpr (hFourK.ne 0))
          (le_trans (le_max_left _ _) (le_max_left _ _))
      have hRatioSwapOne : e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) = 1 := by
        refine le_antisymm ?_ (not_lt.mp hem)
        rw [e721402, div_le_one₀ hnNonneg, n746359, sup_fin_four_eq_max]
        exact le_max_left _ _
      have hE : 0 < f670928 D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) := by
        rw [f670928]
        refine div_pos (lt_of_lt_of_le ((Valuation.pos_iff _).mpr (hFourK.exists_nondegenerate_index 0 1 (by decide)))
          (Finset.le_sup (f := fun p : Fin 4 × Fin 4 =>
            S.projectedUnitValuation (derivativeBracket D (selectedColumn a (algebraMap K F z) q) p.1 p.2)) (Finset.mem_univ (0, 1))))
          (pow_pos hnNonneg 2)
      have h2 : (0 : Γ) < S.projectedUnitValuation 2 := by
        have := derivation_nat_cast_eq_zero (K := K) (F := F)
        exact (Valuation.pos_iff _).mpr two_ne_zero
      have hX : primaryBoundSquared D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q) ≤ X ^ 2 := by
        rw [← (hCBound3.2 hq).1]
        exact hB.2.2.1
      have hlt := differential_product_error_bound D S.projectedUnitValuation S.δ0 _ X hRatioSwapOne hE h2 hX (hElim2 ▸ hPowLe) hEvent
      exact octic_derivative_error_bound S _ hFourK hRatioSwapOne hMaxSwap hnb hlt
  obtain ⟨g, hg0, hgd⟩ := hEvalEq6
  exact exists_selection_with_dim_eq hC hT K F D S a z X hz hs q hq hElim2 g hg0 hgd hnd

namespace SelectionEstimates

theorem dim_mul8 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : size2 (x * y) = size2 x + size2 y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  simp only [size2, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.fst_add]

theorem valuation_order_mul19 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : secondaryOrder (x * y) = secondaryOrder x + secondaryOrder y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  simp only [secondaryOrder, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.snd_add]
  ring

theorem dim_inv4 {x : Γ} (hx : x ≠ 0) : size2 x⁻¹ = -size2 x := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  rw [← WithZero.coe_inv]
  simp only [size2, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_inv, ofLex_neg,
    Prod.fst_neg]

theorem valuation_order_inv10 {x : Γ} (hx : x ≠ 0) : secondaryOrder x⁻¹ = -secondaryOrder x := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  rw [← WithZero.coe_inv]
  simp only [secondaryOrder, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_inv, ofLex_neg,
    Prod.snd_neg]

theorem dim_pow11 {x : Γ} (hx : x ≠ 0) (n : ℕ) : size2 (x ^ n) = n * size2 x := by
  induction n with
  | zero =>
    rw [pow_zero, ← WithZero.coe_one]
    simp [size2]
    rfl
  | succ n ih =>
    rw [pow_succ, dim_mul8 (pow_ne_zero _ hx) hx, ih]
    push_cast; ring

theorem dim_mono_of_ne_zero4 {x y : Γ} (hx : x ≠ 0) (h : x ≤ y) : size2 x ≤ size2 y := by
  have hy : y ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hx) h)
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [size2, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le] at h
  rcases Prod.Lex.le_iff.mp h with h | ⟨h, -⟩
  · exact h.le
  · exact h.le

theorem valuation_order_mul_eq_zero2 {x y : Γ} (hx : secondaryOrder x = 0) (hy : secondaryOrder y = 0) : secondaryOrder (x * y) = 0 := by
  by_cases h0 : x = 0
  · rw [h0, zero_mul]; simp [secondaryOrder]
  by_cases h1 : y = 0
  · rw [h1, mul_zero]; simp [secondaryOrder]
  rw [valuation_order_mul19 h0 h1, hx, hy, add_zero]

theorem valuation_order_div_eq_zero3 {x y : Γ} (hx : secondaryOrder x = 0) (hy : secondaryOrder y = 0) : secondaryOrder (x / y) = 0 := by
  rw [div_eq_mul_inv]
  refine valuation_order_mul_eq_zero2 hx ?_
  by_cases h1 : y = 0
  · rw [h1, inv_zero]; simp [secondaryOrder]
  rw [valuation_order_inv10 h1, hy, neg_zero]

theorem valuation_order_pow_eq_zero4 {x : Γ} (hx : secondaryOrder x = 0) (n : ℕ) : secondaryOrder (x ^ n) = 0 := by
  induction n with
  | zero =>
    rw [pow_zero, ← WithZero.coe_one]
    simp [secondaryOrder]
    rfl
  | succ n ih => rw [pow_succ]; exact valuation_order_mul_eq_zero2 ih hx

theorem valuation_order_max_eq_zero3 {x y : Γ} (hx : secondaryOrder x = 0) (hy : secondaryOrder y = 0) : secondaryOrder (max x y) = 0 := by
  rcases max_choice x y with h | h <;> rw [h] <;> assumption

theorem valuation_order_sup_eq_zero2 {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → Γ)
    (h : ∀ i, secondaryOrder (f i) = 0) : secondaryOrder (s.sup f) = 0 := by
  induction s using Finset.induction_on with
  | empty => show secondaryOrder ⊥ = 0; rw [show (⊥ : Γ) = 0 from rfl]; simp [secondaryOrder]
  | insert b s hb ih => rw [Finset.sup_insert]; exact valuation_order_max_eq_zero3 (h b) ih

theorem zero_dim_mul_congr {x x' y y' : Γ} (hx : (x = 0 ↔ x' = 0) ∧ size2 x = size2 x')
    (hy : (y = 0 ↔ y' = 0) ∧ size2 y = size2 y') :
    (x * y = 0 ↔ x' * y' = 0) ∧ size2 (x * y) = size2 (x' * y') := by
  refine ⟨by simp only [mul_eq_zero, hx.1, hy.1], ?_⟩
  by_cases h0 : x = 0
  · rw [h0, hx.1.mp h0, zero_mul, zero_mul]
  by_cases h1 : y = 0
  · rw [h1, hy.1.mp h1, mul_zero, mul_zero]
  rw [dim_mul8 h0 h1,
    dim_mul8 (fun h => h0 (hx.1.mpr h)) (fun h => h1 (hy.1.mpr h)), hx.2, hy.2]

theorem zero_dim_div_congr {x x' y y' : Γ} (hx : (x = 0 ↔ x' = 0) ∧ size2 x = size2 x')
    (hy : (y = 0 ↔ y' = 0) ∧ size2 y = size2 y') :
    (x / y = 0 ↔ x' / y' = 0) ∧ size2 (x / y) = size2 (x' / y') := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  refine zero_dim_mul_congr hx ⟨by simp only [inv_eq_zero, hy.1], ?_⟩
  by_cases h1 : y = 0
  · rw [h1, hy.1.mp h1, inv_zero]
  rw [dim_inv4 h1, dim_inv4 (fun h => h1 (hy.1.mpr h)), hy.2]

theorem zero_dim_pow_congr {x x' : Γ} (hx : (x = 0 ↔ x' = 0) ∧ size2 x = size2 x') (n : ℕ) :
    (x ^ n = 0 ↔ x' ^ n = 0) ∧ size2 (x ^ n) = size2 (x' ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact ⟨Iff.rfl, rfl⟩
  | succ n ih => rw [pow_succ, pow_succ]; exact zero_dim_mul_congr ih hx

theorem zero_dim_max_congr {x x' y y' : Γ} (hx : (x = 0 ↔ x' = 0) ∧ size2 x = size2 x')
    (hy : (y = 0 ↔ y' = 0) ∧ size2 y = size2 y') :
    (max x y = 0 ↔ max x' y' = 0) ∧ size2 (max x y) = size2 (max x' y') := by
  by_cases h0 : x = 0
  · rw [h0, hx.1.mp h0, max_eq_right zero_le', max_eq_right zero_le']; exact hy
  by_cases h1 : y = 0
  · rw [h1, hy.1.mp h1, max_eq_left zero_le', max_eq_left zero_le']; exact hx
  have hAtZero : x' ≠ 0 := fun h => h0 (hx.1.mpr h)
  have hFirst : y' ≠ 0 := fun h => h1 (hy.1.mpr h)
  have hm : max x y ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr h0) (le_max_left _ _))
  have hm' : max x' y' ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hAtZero) (le_max_left _ _))
  refine ⟨⟨fun h => absurd h hm, fun h => absurd h hm'⟩, ?_⟩
  have key : ∀ {u v u' v' : Γ}, u ≠ 0 → v ≠ 0 → u' ≠ 0 → v' ≠ 0 → size2 u = size2 u' → size2 v = size2 v' →
      u ≤ v → size2 (max u v) = size2 (max u' v') := by
    intro u v u' v' hu hWitness hu' hv' e1 e2 huv
    rw [max_eq_right huv]
    rcases le_total u' v' with h | h
    · rw [max_eq_right h, e2]
    · rw [max_eq_left h]
      have a1 := dim_mono_of_ne_zero4 hu huv
      have a2 := dim_mono_of_ne_zero4 hv' h
      linarith
  rcases le_total x y with h | h
  · exact key h0 h1 hAtZero hFirst hx.2 hy.2 h
  · rw [max_comm x, max_comm x']
    exact key h1 h0 hFirst hAtZero hy.2 hx.2 h

theorem zero_dim_sup_congr {ι : Type} [DecidableEq ι] (s : Finset ι) (f g : ι → Γ)
    (h : ∀ i, (f i = 0 ↔ g i = 0) ∧ size2 (f i) = size2 (g i)) :
    (s.sup f = 0 ↔ s.sup g = 0) ∧ size2 (s.sup f) = size2 (s.sup g) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨Iff.rfl, rfl⟩
  | insert b s hb ih =>
    rw [Finset.sup_insert, Finset.sup_insert]
    exact zero_dim_max_congr (h b) ih

theorem differential_size_order_zero {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v v' : Valuation F Γ) (hWitness : ∀ g, size2 (v g) = size2 (v' g))
    (c : Fin 4 → F) :
    (v 2 * (e721402 v c * f670928 D v c) ^ 2 = 0 ↔ v' 2 * (e721402 v' c * f670928 D v' c) ^ 2 = 0) ∧
      size2 (v 2 * (e721402 v c * f670928 D v c) ^ 2) = size2 (v' 2 * (e721402 v' c * f670928 D v' c) ^ 2) := by
  have hs : ∀ g, (v g = 0 ↔ v' g = 0) ∧ size2 (v g) = size2 (v' g) := fun g =>
    ⟨by rw [Valuation.zero_iff, Valuation.zero_iff], hWitness g⟩
  have hn : (n746359 v c = 0 ↔ n746359 v' c = 0) ∧ size2 (n746359 v c) = size2 (n746359 v' c) := by
    unfold n746359; exact zero_dim_sup_congr _ _ _ fun i => hs (c i)
  have he : (e721402 v c = 0 ↔ e721402 v' c = 0) ∧ size2 (e721402 v c) = size2 (e721402 v' c) := by
    unfold e721402; exact zero_dim_div_congr (zero_dim_max_congr (hs _) (hs _)) hn
  have hp : (f670928 D v c = 0 ↔ f670928 D v' c = 0) ∧ size2 (f670928 D v c) = size2 (f670928 D v' c) := by
    unfold f670928
    exact zero_dim_div_congr (zero_dim_sup_congr _ _ _ fun q => hs _)
      (zero_dim_pow_congr hn 2)
  exact zero_dim_mul_congr (hs 2) (zero_dim_pow_congr (zero_dim_mul_congr he hp) 2)

theorem differential_size_dim_congr {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (hWitness : ∀ g, secondaryOrder (v g) = 0) (c : Fin 4 → F) :
    secondaryOrder (v 2 * (e721402 v c * f670928 D v c) ^ 2) = 0 := by
  have hn : secondaryOrder (n746359 v c) = 0 := by unfold n746359; exact valuation_order_sup_eq_zero2 _ _ fun i => hWitness (c i)
  have he : secondaryOrder (e721402 v c) = 0 := by
    unfold e721402; exact valuation_order_div_eq_zero3 (valuation_order_max_eq_zero3 (hWitness _) (hWitness _)) hn
  have hp : secondaryOrder (f670928 D v c) = 0 := by
    unfold f670928
    exact valuation_order_div_eq_zero3 (valuation_order_sup_eq_zero2 _ _ fun q => hWitness _)
      (valuation_order_pow_eq_zero4 hn 2)
  exact valuation_order_mul_eq_zero2 (hWitness 2) (valuation_order_pow_eq_zero4 (valuation_order_mul_eq_zero2 he hp) 2)

theorem swap_pairs_involutive4 {F : Type} (c : Fin 4 → F) : swapPairs3 (swapPairs3 c) = c := by
  funext i; fin_cases i <;> rfl

theorem selection_swap_pairs {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool)
    (s : Bool) (hs : s ≠ q.2) : selectedColumn a ζ (q.1, s) = swapPairs3 (selectedColumn a ζ q) := by
  obtain ⟨i, t⟩ := q
  cases t <;> cases s <;> simp at hs
  · rfl
  · show reorderCoordinates ζ i a = swapPairs3 (swapPairs3 (reorderCoordinates ζ i a))
    rw [swap_pairs_involutive4]

theorem selection_dim_congr {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool)
    (hFourK : NondegenerateSolution D (selectedColumn a ζ q)) (hq : IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (selectedColumn a ζ q)) (d : S.Dir) (s : Bool)
    (hRAux : IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a ζ (q.1, s))) :
    e721402 S.projectedUnitValuation (selectedColumn a ζ (q.1, s)) = e721402 S.projectedUnitValuation (selectedColumn a ζ q) := by
  by_cases hs : s = q.2
  · subst hs; rfl
  rw [selection_swap_pairs a ζ q s hs] at hRAux ⊢
  set c := selectedColumn a ζ q with hcEq
  have hn : ∀ v : Valuation F Γ,
      n746359 v c = max (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) := fun v => sup_fin_four_eq_max
  by_cases hem : e721402 S.projectedUnitValuation c < 1
  · exfalso
    obtain ⟨h3, hCubeLe2⟩ := selected_dim_le_of_bound S c hFourK hem
    have hVal : (0 : Γ) < S.projectedUnitValuation (c 3) := (Valuation.pos_iff _).mpr (hFourK.ne 3)
    have hPair2 : max (S.projectedUnitValuation (c 0)) (S.projectedUnitValuation (c 1)) < S.projectedUnitValuation (c 3) := by
      rw [h3]; exact (div_lt_one₀ (h3 ▸ hVal)).mp hem
    have hdNonneg := dim_le_of_asymptotic_bound S (lt_of_le_of_lt (le_max_left _ _) hPair2) d
    have hBasicBound := dim_le_of_asymptotic_bound S (lt_of_le_of_lt (le_max_right _ _) hPair2) d
    have hpd : (0 : Γ) < n746359 (S.w d) c := by
      rw [← hCubeLe2 d]; exact (Valuation.pos_iff _).mpr (hFourK.ne 3)
    have hRatioOne : e721402 (S.w d) (swapPairs3 c) = 1 := by
      rw [e721402, octic_coordinate_valuation_bound]
      show max (S.w d (c 2)) (S.w d (c 3)) / n746359 (S.w d) c = 1
      rw [hCubeLe2 d, max_eq_right (by rw [hn]; exact le_trans (le_max_left _ _) (le_max_right _ _)),
        div_self (ne_of_gt hpd)]
    rw [IsAdmissibleBlock, if_neg (by rw [hRatioOne]; exact lt_irrefl 1), swap_pairs_involutive4] at hRAux
    have hlt : e721402 (S.w d) c < 1 := by
      rw [e721402, div_lt_one₀ hpd, ← hCubeLe2 d]
      exact max_lt hdNonneg hBasicBound
    exact absurd hRAux.1 (ne_of_lt hlt)
  · have hq' := hq
    rw [IsAdmissibleBlock, if_neg hem] at hq'
    have hnNonneg : 0 < n746359 S.projectedUnitValuation c := by
      rw [hn]
      exact lt_of_lt_of_le ((Valuation.pos_iff _).mpr (hFourK.ne 0))
        (le_trans (le_max_left _ _) (le_max_left _ _))
    have hRatioSwapOne : e721402 S.projectedUnitValuation c = 1 := by
      refine le_antisymm ?_ (not_lt.mp hem)
      rw [e721402, div_le_one₀ hnNonneg, hn]
      exact le_max_left _ _
    rw [hq'.1, hRatioSwapOne]

theorem exists_selection_preserving_dim (hC : Choice) (hT : SelectionNondegeneracy) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a)
    (hB : IsGlobalPrimaryBound S a (algebraMap K F z) X) (q : Fin 3 × Bool)
    (hq : IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q)) (d : S.Dir) (s : Bool)
    (hRAux : IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (q.1, s)))
    (hnd : ¬ primaryBoundSquared D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (q.1, s)) ≤
      (S.w d 2 * (e721402 (S.w d) (selectedColumn a (algebraMap K F z) (q.1, s)) *
        f670928 D (S.w d) (selectedColumn a (algebraMap K F z) (q.1, s))) ^ 2) ^ 2) :
    S.projectedUnitValuation 2 * (e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) * f670928 D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q)) ^ 2
      ≤ X := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hTwoPow : S.w d 2 < 1 := by rw [derivation_octic_identity]; exact S.small
  have hCNonneg := hC K F D S.projectedUnitValuation S.δ0 a _ S.small S.alpha_grade_zero_projection hζ hs q
  have hFourK : NondegenerateSolution D (selectedColumn a (algebraMap K F z) q) := hCNonneg.1
  have hx0 := (hCNonneg.2 hq).1
  have hxd := ((hC K F D (S.w d) (S.δ d) a _ hTwoPow (S.ap d) hζ hs (q.1, s)).2 hRAux).1
  obtain ⟨hNeZero, hT'⟩ := hT K F D S a z X hz hs
  obtain ⟨hTd, hlg, -⟩ := hT' d
  obtain ⟨hXZero, hXOrderZero, hB0, -⟩ := hB
  have hem := selection_dim_congr S a _ q hFourK hq d s hRAux
  have hep : f670928 D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) (q.1, s)) =
      f670928 D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) := by
    have e : selectedColumn a (algebraMap K F z) (q.1, s) = homogeneous_vanish_of_generic s (reorderCoordinates (algebraMap K F z) q.1 a) := rfl
    have e' : selectedColumn a (algebraMap K F z) q = homogeneous_vanish_of_generic q.2 (reorderCoordinates (algebraMap K F z) q.1 a) := rfl
    rw [e, e', oriented_frame_size_bound, oriented_frame_size_bound]
  have hDiffSize := differential_size_order_zero D (S.w d) S.projectedUnitValuation (S.size d)
    (selectedColumn a (algebraMap K F z) (q.1, s))
  rw [hem, hep] at hDiffSize
  have reduction_main2 := differential_size_dim_congr D S.projectedUnitValuation S.real2 (selectedColumn a (algebraMap K F z) q)
  by_cases hNonneg6 : S.projectedUnitValuation 2 * (e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) *
      f670928 D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q)) ^ 2 = 0
  · rw [hNonneg6]; exact zero_le'
  have hBounded3 := fun h => hNonneg6 (hDiffSize.1.mp h)
  have h1 := dim_mono_of_ne_zero4 (pow_ne_zero 2 hBounded3) (le_of_lt (not_le.mp hnd))
  rw [← hxd, hlg, dim_pow11 hBounded3, hDiffSize.2] at h1
  have h3 := dim_mono_of_ne_zero4 hNeZero hB0
  rw [dim_pow11 hXZero] at h3
  have hle : size2 (S.projectedUnitValuation 2 * (e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) *
      f670928 D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q)) ^ 2) ≤ size2 X := by
    push_cast at h1 h3; linarith
  rcases lt_or_eq_of_le hle with h | h
  · exact le_of_lt (lt_of_dim_lt2 hXZero h hNonneg6)
  · exact le_of_eq (eq_of_dim_eq_of_order_eq2 hNonneg6 hXZero h (by rw [reduction_main2, hXOrderZero]))

theorem valuation_delta_add_bound {F : Type} [Field F] (v : Valuation F Γ) (δ : F → F)
    (hap : IsApproximateDerivation2 2 v δ) (x y : F) :
    v (δ (x * y) - x * δ y - y * δ x) ≤ v 2 * (v x * v y) := by
  have h := hap.mul x y
  simp only [Nat.cast_ofNat] at h
  exact h

theorem valuation_delta_mul_bound {F : Type} [Field F] (v : Valuation F Γ) (δ : F → F)
    (hap : IsApproximateDerivation2 2 v δ) (x : F) (n : ℕ) :
    v (δ (x ^ (n + 1)) - ((n + 1 : ℕ) : F) * x ^ n * δ x) ≤ v 2 * v x ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hm := valuation_delta_add_bound v δ hap (x ^ (n + 1)) x
    have he : δ (x ^ (n + 1 + 1)) - ((n + 1 + 1 : ℕ) : F) * x ^ (n + 1) * δ x =
        (δ (x ^ (n + 1) * x) - x ^ (n + 1) * δ x - x * δ (x ^ (n + 1))) +
        x * (δ (x ^ (n + 1)) - ((n + 1 : ℕ) : F) * x ^ n * δ x) := by
      rw [← pow_succ]
      push_cast
      ring
    rw [he]
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
    · refine le_trans hm (le_of_eq ?_)
      rw [map_pow, ← pow_succ]
    · rw [Valuation.map_mul]
      calc v x * v (δ (x ^ (n + 1)) - ((n + 1 : ℕ) : F) * x ^ n * δ x)
          ≤ v x * (v 2 * v x ^ (n + 1)) := mul_le_mul_right ih _
        _ = v 2 * v x ^ (n + 1 + 1) := by rw [pow_succ _ (n + 1)]; ac_rfl

theorem valuation_delta_pow_bound {F : Type} [Field F] (v : Valuation F Γ) (δ : F → F)
    (hap : IsApproximateDerivation2 2 v δ) : δ 0 = 0 := by
  have h := hap.add 0 0
  rw [add_zero, map_zero, max_self, mul_zero, sub_self, zero_sub, Valuation.map_neg] at h
  exact (Valuation.zero_iff v).mp (le_antisymm h zero_le)

theorem quadratic_differential_identity {F : Type} [Field F] (h2 : (2 : F) ≠ 0)
    (A h g dA dehomogenize11 dg hxBound3 hcLe3 sh sg hStab2 : F) (hA : A ≠ 0) (hh : h ≠ 0)
    (third_joint_of_generation_and_bounds : dg = 8 * A ^ 7 * dA) (hdx : hxBound3 = h ^ 8 * dg + g * (8 * h ^ 7 * dehomogenize11)) :
    4 * A ^ 8 * ((hcLe3 * dehomogenize11 - sh * dA) / (A * h)) =
      (hStab2 * dehomogenize11 - sh * hxBound3) / (2 * h ^ 9) -
        (hStab2 - 8 * h ^ 7 * g * sh - h ^ 8 * sg) / (2 * h ^ 8) * (dehomogenize11 / h) -
        (sg / 2 - 4 * A ^ 7 * hcLe3) * (dehomogenize11 / h) := by
  subst hdx third_joint_of_generation_and_bounds
  field_simp
  ring

theorem quadratic_derivative_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F) (hap : IsApproximateDerivation2 2 v δ)
    (h2 : (2 : F) ≠ 0) (g h : F) (hh : h ≠ 0) :
    g * symbol D δ (h ^ 8 * g) h / 2 =
      (δ (h ^ 8 * g) * D h - δ h * D (h ^ 8 * g)) / (2 * h ^ 9) := by
  by_cases hg : g = 0
  · subst hg
    simp [valuation_delta_pow_bound v δ hap]
  · unfold symbol
    field_simp

theorem quadratic_valuation_bound {F : Type} [Field F] (v : Valuation F Γ) (A : F)
    (hg : v (A ^ 8 - 1) ≤ v 2 * v 2) : v (A ^ 4 - 1) ≤ v 2 := by
  by_contra hu
  rw [not_le] at hu
  have hpos : (0 : Γ) < v (A ^ 4 - 1) := lt_of_le_of_lt zero_le hu
  have hsum : v ((A ^ 4 - 1) + 2) = v (A ^ 4 - 1) := Valuation.map_add_eq_of_lt_left _ hu
  have he : A ^ 8 - 1 = (A ^ 4 - 1) * ((A ^ 4 - 1) + 2) := by ring
  rw [he, Valuation.map_mul, hsum] at hg
  have hlt : v 2 * v 2 < v (A ^ 4 - 1) * v (A ^ 4 - 1) :=
    calc v 2 * v 2 ≤ v 2 * v (A ^ 4 - 1) := mul_le_mul_right hu.le _
      _ < v (A ^ 4 - 1) * v (A ^ 4 - 1) := mul_lt_mul_of_pos_right hu hpos
  exact absurd hg (not_le.mpr hlt)

theorem quadratic_bound_of_translation (hR : DyadicOcticApproximationBounds) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F) (h2 : v 2 < 1)
    (hap : IsApproximateDerivation2 2 v δ) (c : Fin 4 → F) (hc : ∀ i, c i ≠ 0) (hPair2 : v (c 0) = v (c 1))
    (hbe : v (octicDifference c) ≤ v 4 * v (c 1) ^ 8) (hl : lam D c ≠ 0) :
    v (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)) ≤
      max (v (weightedSymbol D δ c) * v (c 3) ^ 4 / (v (c 1) ^ 4 * v (lam D c))) (v 2 * v (lam D c)) := by
  have hcz := derivation_nat_cast_eq_zero (K := K) (F := F)
  have hTwoNe2 : (2 : F) ≠ 0 := two_ne_zero
  have hc0 := hc 0
  have hc1 := hc 1
  have hc3 := hc 3
  have hv1 : v (c 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr hc1
  have h4 : v (4 : F) = v 2 * v 2 := by rw [← Valuation.map_mul]; norm_num
  have hPowTwentyTwo : v 2 * v 2 ≤ v (2 : F) :=
    calc v 2 * v 2 ≤ 1 * v 2 := mul_le_mul_left h2.le _
      _ = v 2 := one_mul _
  have h42 : v (4 : F) ≤ v 2 := h4 ▸ hPowTwentyTwo
  have hPowFortyOne : v (4 : F) < 1 := lt_of_le_of_lt h42 h2
  set A := c 0 / c 1 with hA
  set h := c 1 / c 3 with hh
  obtain ⟨g, hg⟩ : ∃ g : F, g = A ^ 8 - 1 := ⟨_, rfl⟩
  have hNonneg : A ≠ 0 := div_ne_zero hc0 hc1
  have hhNonneg2 : h ≠ 0 := div_ne_zero hc1 hc3
  have hvAux7 : v A = 1 := by rw [hA, map_div₀, hPair2, div_self hv1]
  have hUnitB1Bound : octicDifference c = c 1 ^ 8 * g := by
    rw [octicDifference, hg, hA]
    field_simp
  have hValG : v g ≤ v 4 := by
    have hb : v g * v (c 1) ^ 8 ≤ v 4 * v (c 1) ^ 8 := by
      rw [hUnitB1Bound, Valuation.map_mul, map_pow] at hbe
      rw [mul_comm (v g)]
      exact hbe
    exact le_of_mul_le_mul_right hb (pow_pos ((Valuation.pos_iff _).mpr hc1) 8)
  have hApproxDist : v (A - 1) < 1 := valuation_odd_of_two_lt_one v h2 A (hg ▸ lt_of_le_of_lt hValG hPowFortyOne)
  have hRA := (hR K F v δ h2 hap).2 A hApproxDist
  rw [← hg] at hRA
  have hu := quadratic_valuation_bound v A (hg ▸ h4 ▸ hValG)
  have hA2 : v (A ^ 2 - 1) ≤ 1 := by
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ (le_of_eq (map_one v)))
    rw [map_pow, hvAux7, one_pow]
  have hRb : v (δ g / 2 - 4 * A ^ 7 * δ A) ≤ v 2 := by
    have he : δ g / 2 - 4 * A ^ 7 * δ A =
        (A ^ 4 - 1) + (δ g / 2 - 4 * A ^ 7 * δ A - (A ^ 4 - 1)) := by ring
    have hHalf3 : v (2 * (A ^ 2 - 1)) ≤ v 2 := by
      rw [Valuation.map_mul]
      calc v 2 * v (A ^ 2 - 1) ≤ v 2 * 1 := mul_le_mul_right hA2 _
        _ = v 2 := mul_one _
    rw [he]
    exact le_trans (Valuation.map_add _ _ _)
      (max_le hu (le_trans hRA (max_le hHalf3 (max_le h42 (hValG.trans h42)))))
  have hx : octicDifference c / c 3 ^ 8 = h ^ 8 * g := by
    rw [hUnitB1Bound, hh]
    field_simp
  have hla : lam D c = D h / h := by
    rw [lam, derivativeBracket, hh, Derivation.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
  have hSymbolBound : weightedSymbol D δ c * c 3 ^ 4 = g * symbol D δ (h ^ 8 * g) h / 2 * (c 1 ^ 4 * lam D c) := by
    rw [weightedSymbol, hx, ← hh, hUnitB1Bound]
    field_simp
  have hlv : v (lam D c) ≠ 0 := (Valuation.ne_zero_iff _).mpr hl
  have hM : v (weightedSymbol D δ c) * v (c 3) ^ 4 / (v (c 1) ^ 4 * v (lam D c)) =
      v (g * symbol D δ (h ^ 8 * g) h / 2) := by
    rw [div_eq_iff (mul_ne_zero (pow_ne_zero 4 hv1) hlv), ← map_pow, ← Valuation.map_mul, hSymbolBound,
      Valuation.map_mul, Valuation.map_mul, map_pow]
  have third_joint_of_generation_and_bounds : D g = 8 * A ^ 7 * D A := by
    rw [hg, map_sub, Derivation.leibniz_pow, Derivation.map_one_eq_zero]
    simp only [nsmul_eq_mul, smul_eq_mul]
    norm_num
    ring
  have hdx : D (h ^ 8 * g) = h ^ 8 * D g + g * (8 * h ^ 7 * D h) := by
    rw [Derivation.leibniz, Derivation.leibniz_pow]
    simp only [nsmul_eq_mul, smul_eq_mul, show (8 - 1 : ℕ) = 7 from rfl]
    push_cast
    ring
  have auxiliaryBlockCompatibility := quadratic_differential_identity hTwoNe2 A h g (D A) (D h) (D g) (D (h ^ 8 * g)) (δ A) (δ h) (δ g)
    (δ (h ^ 8 * g)) hNonneg hhNonneg2 third_joint_of_generation_and_bounds hdx
  rw [← hla, ← quadratic_derivative_identity D v δ hap hTwoNe2 g h hhNonneg2] at auxiliaryBlockCompatibility
  have hsym : symbol D δ A h = (δ A * D h - δ h * D A) / (A * h) := rfl
  have hp : v (δ (h ^ 8) - 8 * h ^ 7 * δ h) ≤ v 2 * v h ^ 8 := by
    have := valuation_delta_mul_bound v δ hap h 7
    norm_num at this
    exact this
  have hE : v ((δ (h ^ 8 * g) - 8 * h ^ 7 * g * δ h - h ^ 8 * δ g) / (2 * h ^ 8)) ≤ v g := by
    have hpos : (0 : Γ) < v (2 * h ^ 8) :=
      (Valuation.pos_iff _).mpr (mul_ne_zero hTwoNe2 (pow_ne_zero 8 hhNonneg2))
    rw [map_div₀, div_le_iff₀ hpos, Valuation.map_mul, map_pow]
    have he : δ (h ^ 8 * g) - 8 * h ^ 7 * g * δ h - h ^ 8 * δ g =
        (δ (h ^ 8 * g) - h ^ 8 * δ g - g * δ (h ^ 8)) + g * (δ (h ^ 8) - 8 * h ^ 7 * δ h) := by
      ring
    rw [he]
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
    · refine le_trans (valuation_delta_add_bound v δ hap (h ^ 8) g) (le_of_eq ?_)
      rw [map_pow]
      ac_rfl
    · rw [Valuation.map_mul]
      exact mul_le_mul_right hp _
  have hP : v ((δ (h ^ 8 * g) - 8 * h ^ 7 * g * δ h - h ^ 8 * δ g) / (2 * h ^ 8) * lam D c) ≤
      v 2 * v (lam D c) := by
    rw [Valuation.map_mul]
    exact mul_le_mul_left (hE.trans (hValG.trans h42)) _
  have hQ : v ((δ g / 2 - 4 * A ^ 7 * δ A) * lam D c) ≤ v 2 * v (lam D c) := by
    rw [Valuation.map_mul]
    exact mul_le_mul_left hRb _
  have hMulLe33 : v (4 * symbol D δ A h) = v (4 * A ^ 8 * symbol D δ A h) := by
    rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, map_pow, hvAux7, one_pow, mul_one]
  rw [hMulLe33, hsym, auxiliaryBlockCompatibility, hM]
  refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ (le_trans hQ (le_max_right _ _)))
  refine le_trans (Valuation.map_sub _ _ _)
    (max_le (le_max_left _ _) (le_trans hP (le_max_right _ _)))

theorem coordinate_difference_identity {F : Type} [Field F]
    (c0 c1 finiteness_branch_of_auxiliary_results g h dc2 dc1 dc0 Dg denomPoly d0 d1 d3 dg dehomogenize11 : F)
    (h0 : c0 ≠ 0) (h1 : c1 ≠ 0) (h3 : finiteness_branch_of_auxiliary_results ≠ 0) (hg : c0 = g * c1) (hh : c1 = h * finiteness_branch_of_auxiliary_results)
    (hKey : dc2 = g * dc1 + c1 * Dg) (hDEstimate : dc1 = h * dc0 + finiteness_branch_of_auxiliary_results * denomPoly) :
    4 * (c0 * (dc1 * d3 - d1 * dc0) - dc2 * (c1 * d3 - d1 * finiteness_branch_of_auxiliary_results) + d0 * (c1 * dc0 - dc1 * finiteness_branch_of_auxiliary_results)) =
      -(c0 * c1 * finiteness_branch_of_auxiliary_results) * (4 * ((dg * denomPoly - dehomogenize11 * Dg) / (g * h)))
        - 4 * c1 * finiteness_branch_of_auxiliary_results * (d0 - g * d1 - c1 * dg) * ((finiteness_branch_of_auxiliary_results * dc1 - c1 * dc0) / (c1 * finiteness_branch_of_auxiliary_results))
        - 4 * finiteness_branch_of_auxiliary_results * (d1 - h * d3 - finiteness_branch_of_auxiliary_results * dehomogenize11) * (c0 * dc1 - c1 * dc2) / c1 := by
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact h0 (by rw [hg, zero_mul])
  have hhNonneg2 : h ≠ 0 := by
    rintro rfl
    exact h1 (by rw [hh, zero_mul])
  subst hKey
  subst hDEstimate
  subst hg
  subst hh
  field_simp
  ring

theorem coordinate_derivative_identity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (hap : IsApproximateDerivation2 2 v δ) (c : Fin 4 → F) (hc : ∀ i, c i ≠ 0) :
    v (m768693 D δ c 2) ≤ v (c 0) * v (c 1) * v (c 3) *
      max (v (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)))
        (v 8 * max (v (lam D c)) (v (derivativeBracket D c 0 1) / (v (c 0) * v (c 1)))) := by
  have h0 := hc 0
  have h1 := hc 1
  have h3 := hc 3
  have hg : c 0 = c 0 / c 1 * c 1 := (div_mul_cancel₀ _ h1).symm
  have hh : c 1 = c 1 / c 3 * c 3 := (div_mul_cancel₀ _ h3).symm
  have hKey : D (c 0) = c 0 / c 1 * D (c 1) + c 1 * D (c 0 / c 1) := by
    have := D.leibniz (c 0 / c 1) (c 1)
    rw [div_mul_cancel₀ _ h1, smul_eq_mul, smul_eq_mul] at this
    exact this
  have hDEstimate : D (c 1) = c 1 / c 3 * D (c 3) + c 3 * D (c 1 / c 3) := by
    have := D.leibniz (c 1 / c 3) (c 3)
    rw [div_mul_cancel₀ _ h3, smul_eq_mul, smul_eq_mul] at this
    exact this
  have auxiliaryBlockCompatibility : m768693 D δ c 2 = -(c 0 * c 1 * c 3) * (4 * symbol D δ (c 0 / c 1) (c 1 / c 3))
      - 4 * c 1 * c 3 * (δ (c 0) - c 0 / c 1 * δ (c 1) - c 1 * δ (c 0 / c 1)) * lam D c
      - 4 * c 3 * (δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) * derivativeBracket D c 0 1 / c 1 := by
    have key := coordinate_difference_identity (c 0) (c 1) (c 3) (c 0 / c 1) (c 1 / c 3) (D (c 0)) (D (c 1))
      (D (c 3)) (D (c 0 / c 1)) (D (c 1 / c 3)) (δ (c 0)) (δ (c 1)) (δ (c 3)) (δ (c 0 / c 1))
      (δ (c 1 / c 3)) h0 h1 h3 hg hh hKey hDEstimate
    have e0 : (2 : Fin 4).succAbove 0 = 0 := by decide
    have e1 : (2 : Fin 4).succAbove 1 = 1 := by decide
    have e2 : (2 : Fin 4).succAbove 2 = 3 := by decide
    rw [m768693, deletedRowDerivativeMinor, Matrix.det_fin_three]
    simp only [Matrix.of_apply, e0, e1, e2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      Function.comp, symbol, lam, derivativeBracket]
    linear_combination key
  have hEBound : v (δ (c 0) - c 0 / c 1 * δ (c 1) - c 1 * δ (c 0 / c 1)) ≤ v (2 * c 0) := by
    have := hap.mul (c 0 / c 1) (c 1)
    have hm : v (c 0 / c 1) * v (c 1) = v (c 0) := by rw [← map_mul, div_mul_cancel₀ _ h1]
    rw [div_mul_cancel₀ _ h1, hm] at this
    simpa [map_mul] using this
  have hTwoLeE : v (δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) ≤ v (2 * c 1) := by
    have := hap.mul (c 1 / c 3) (c 3)
    have hm : v (c 1 / c 3) * v (c 3) = v (c 1) := by rw [← map_mul, div_mul_cancel₀ _ h3]
    rw [div_mul_cancel₀ _ h3, hm] at this
    simpa [map_mul] using this
  have hmax : ∀ x y z : F, v (x - y - z) ≤ max (max (v x) (v y)) (v z) := fun x y z =>
    le_trans (v.map_sub _ _) (max_le_max (v.map_sub _ _) le_rfl)
  rw [auxiliaryBlockCompatibility]
  refine le_trans (hmax _ _ _) (max_le (max_le ?_ ?_) ?_)
  · calc v (-(c 0 * c 1 * c 3) * (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)))
          = v (c 0 * c 1 * c 3) * v (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)) := by
            rw [map_mul, Valuation.map_neg]
        _ = v (c 0) * v (c 1) * v (c 3) * v (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)) := by
            rw [map_mul v (c 0 * c 1), map_mul v (c 0)]
        _ ≤ _ := mul_le_mul_right (le_max_left _ _) _
  · calc v (4 * c 1 * c 3 * (δ (c 0) - c 0 / c 1 * δ (c 1) - c 1 * δ (c 0 / c 1)) * lam D c)
          = v (4 * c 1 * c 3 * lam D c *
            (δ (c 0) - c 0 / c 1 * δ (c 1) - c 1 * δ (c 0 / c 1))) := by
            congr 1; ring
        _ = v (4 * c 1 * c 3 * lam D c) *
            v (δ (c 0) - c 0 / c 1 * δ (c 1) - c 1 * δ (c 0 / c 1)) := map_mul _ _ _
        _ ≤ v (4 * c 1 * c 3 * lam D c) * v (2 * c 0) := mul_le_mul_right hEBound _
        _ = v (c 0 * c 1 * c 3 * (8 * lam D c)) := by
            rw [← map_mul]; congr 1; ring
        _ = v (c 0) * v (c 1) * v (c 3) * (v 8 * v (lam D c)) := by simp only [map_mul]
        _ ≤ _ := mul_le_mul_right (le_max_of_le_right (mul_le_mul_right (le_max_left _ _) _)) _
  · calc v (4 * c 3 * (δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) * derivativeBracket D c 0 1 / c 1)
          = v (4 * c 3 * derivativeBracket D c 0 1 / c 1 *
            (δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3))) := by
            congr 1; ring
        _ = v (4 * c 3 * derivativeBracket D c 0 1 / c 1) *
            v (δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) := map_mul _ _ _
        _ ≤ v (4 * c 3 * derivativeBracket D c 0 1 / c 1) * v (2 * c 1) := mul_le_mul_right hTwoLeE _
        _ = v (c 0 * c 1 * c 3 * (8 * (derivativeBracket D c 0 1 / (c 0 * c 1)))) := by
            rw [← map_mul]; congr 1; field_simp; ring
        _ = v (c 0) * v (c 1) * v (c 3) * (v 8 * (v (derivativeBracket D c 0 1) / (v (c 0) * v (c 1)))) := by
            simp only [map_mul, map_div₀]
        _ ≤ _ := mul_le_mul_right (le_max_of_le_right (mul_le_mul_right (le_max_right _ _) _)) _

theorem coordinate_differential_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) (h3 : c 3 ≠ 0) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (hD : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) = c 1 ^ 7 * D (c 1) + c 2 ^ 7 * D (c 2)) :
    c 2 ^ 7 * m768693 D δ c 3 = c 3 ^ 7 * m768693 D δ c 2 - derivativeBracket D c 0 1 *
      (4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2))) := by
  simp only [m768693, deletedRowDerivativeMinor, derivativeBracket, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply]
  simp [Fin.succAbove, Fin.castSucc, Fin.succ, Fin.lt_def]
  linear_combination (4 * (δ (c 0) * D (c 1) - δ (c 1) * D (c 0))) * heq +
    (4 * (c 0 * δ (c 1) - c 1 * δ (c 0))) * hD

theorem coordinate_bound_of_translation (hR : DyadicOcticApproximationBounds) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F)
    (h2 : v 2 < 1) (hap : IsApproximateDerivation2 2 v δ) (c : Fin 4 → F) (hc : ∀ i, c i ≠ 0) (N e : Γ)
    (h0 : v (c 0) = N) (h1 : v (c 1) = N) (h3 : v (c 3) = N) (hN : 0 < N)
    (hbe : v (octicDifference c) ≤ v 4 * N ^ 8) (hl : v (lam D c) = e) (he : 0 < e)
    (hp : v (derivativeBracket D c 0 1) ≤ e * N ^ 2) (hElim2 : v (weightedSymbol D δ c) ≤ v 2 * e ^ 2) :
    v (m768693 D δ c 2) ≤ v 2 * e * N ^ 3 := by
  have hLowerBound : lam D c ≠ 0 := by
    intro h
    rw [h, map_zero] at hl
    exact (ne_of_gt he) hl.symm
  have hB := quadratic_bound_of_translation hR K F D v δ h2 hap c hc (h0.trans h1.symm) (by rw [h1]; exact hbe) hLowerBound
  have hCReal := coordinate_derivative_identity D v δ hap c hc
  rw [h1, h3, hl] at hB
  rw [h0, h1, h3, hl] at hCReal
  have hNFourth : 0 < N ^ 4 := pow_pos hN 4
  have t1 : v (weightedSymbol D δ c) * N ^ 4 / (N ^ 4 * e) ≤ v 2 * e := by
    rw [div_le_iff₀ (mul_pos hNFourth he)]
    calc v (weightedSymbol D δ c) * N ^ 4 ≤ v 2 * e ^ 2 * N ^ 4 := mul_le_mul' hElim2 le_rfl
      _ = v 2 * e * (N ^ 4 * e) := by rw [pow_two]; ac_rfl
  have hS : v (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)) ≤ v 2 * e :=
    le_trans hB (max_le t1 le_rfl)
  have hMulLe33 : v (8 : F) ≤ v 2 := by
    have hProduct4 : (8 : F) = 2 * 4 := by norm_num
    have h4 : v (4 : F) ≤ 1 := by simpa using valuation_nat_cast_le_one7 v 4
    rw [hProduct4, Valuation.map_mul]
    calc v 2 * v 4 ≤ v 2 * 1 := mul_le_mul' le_rfl h4
      _ = v 2 := mul_one _
  have t2 : v (derivativeBracket D c 0 1) / (N * N) ≤ e := by
    rw [div_le_iff₀ (mul_pos hN hN), ← pow_two]
    exact hp
  have hEstimate13 : v 8 * max e (v (derivativeBracket D c 0 1) / (N * N)) ≤ v 2 * e :=
    mul_le_mul' hMulLe33 (max_le le_rfl t2)
  calc v (m768693 D δ c 2) ≤ N * N * N * max (v (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)))
        (v 8 * max e (v (derivativeBracket D c 0 1) / (N * N))) := hCReal
    _ ≤ N * N * N * (v 2 * e) := mul_le_mul' le_rfl (max_le hS hEstimate13)
    _ = v 2 * e * N ^ 3 := by rw [pow_three]; ac_rfl

theorem translated_derivative_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (c : Fin 4 → F) (N : Γ) (hN : 0 < N) (h0 : v (c 0) = N)
    (h1 : v (c 1) = N) (h2 : v (c 2) = N) (h3 : v (c 3) = N)
    (hlt : max (v (derivativeBracket D c 0 1)) (v (derivativeBracket D c 2 3)) <
      Finset.univ.sup fun q : Fin 4 × Fin 4 => v (derivativeBracket D c q.1 q.2)) :
    v (derivativeBracket D c 1 3) = Finset.univ.sup fun q : Fin 4 × Fin 4 => v (derivativeBracket D c q.1 q.2) := by
  obtain ⟨B, hB⟩ : ∃ B, max (v (derivativeBracket D c 1 3)) (max (v (derivativeBracket D c 0 1)) (v (derivativeBracket D c 2 3))) = B :=
    ⟨_, rfl⟩
  have hLe13_2 : v (derivativeBracket D c 1 3) ≤ B := hB ▸ le_max_left _ _
  have hLe01B : v (derivativeBracket D c 0 1) ≤ B := hB ▸ le_trans (le_max_left _ _) (le_max_right _ _)
  have hNLeMax23 : v (derivativeBracket D c 2 3) ≤ B := hB ▸ le_trans (le_max_right _ _) (le_max_right _ _)
  have cancel : ∀ x y : Γ, N * x ≤ N * y → x ≤ y := fun x y h =>
    not_lt.mp fun hxy => not_le.mpr (mul_lt_mul_of_pos_left hxy hN) h
  have hanti : ∀ i j, v (derivativeBracket D c j i) = v (derivativeBracket D c i j) := by
    intro i j
    have e : derivativeBracket D c j i = -derivativeBracket D c i j := by simp only [derivativeBracket]; ring
    rw [e, Valuation.map_neg]
  have hz : ∀ i, v (derivativeBracket D c i i) ≤ B := fun i => by
    have e : derivativeBracket D c i i = 0 := by simp only [derivativeBracket]; ring
    rw [e, map_zero]
    exact zero_le'
  have hPlucker013 : c 1 * derivativeBracket D c 0 3 = c 0 * derivativeBracket D c 1 3 + c 3 * derivativeBracket D c 0 1 := by simp only [derivativeBracket]; ring
  have main_assembly2 : c 3 * derivativeBracket D c 1 2 = c 2 * derivativeBracket D c 1 3 - c 1 * derivativeBracket D c 2 3 := by simp only [derivativeBracket]; ring
  have hPlucker023 : c 3 * derivativeBracket D c 0 2 = c 2 * derivativeBracket D c 0 3 - c 0 * derivativeBracket D c 2 3 := by simp only [derivativeBracket]; ring
  have hLe03 : v (derivativeBracket D c 0 3) ≤ B := by
    apply cancel
    calc N * v (derivativeBracket D c 0 3) = v (c 1 * derivativeBracket D c 0 3) := by rw [Valuation.map_mul, h1]
      _ = v (c 0 * derivativeBracket D c 1 3 + c 3 * derivativeBracket D c 0 1) := by rw [hPlucker013]
      _ ≤ max (v (c 0 * derivativeBracket D c 1 3)) (v (c 3 * derivativeBracket D c 0 1)) := Valuation.map_add _ _ _
      _ ≤ N * B := max_le (by rw [Valuation.map_mul, h0];           exact mul_le_mul' le_rfl hLe13_2)
          (by rw [Valuation.map_mul, h3]; exact mul_le_mul'         le_rfl hLe01B)
  have ad_mulVec_eq_zero : v (derivativeBracket D c 1 2) ≤ B := by
    apply cancel
    calc N * v (derivativeBracket D c 1 2) = v (c 3 * derivativeBracket D c 1 2) := by rw [Valuation.map_mul, h3]
      _ = v (c 2 * derivativeBracket D c 1 3 - c 1 * derivativeBracket D c 2 3) := by rw [main_assembly2]
      _ ≤ max (v (c 2 * derivativeBracket D c 1 3)) (v (c 1 * derivativeBracket D c 2 3)) := Valuation.map_sub _ _ _
      _ ≤ N * B := max_le (by rw [Valuation.map_mul, h2];           exact mul_le_mul' le_rfl hLe13_2)
          (by rw [Valuation.map_mul, h1]; exact mul_le_mul'         le_rfl hNLeMax23)
  have hBound24 : v (derivativeBracket D c 0 2) ≤ B := by
    apply cancel
    calc N * v (derivativeBracket D c 0 2) = v (c 3 * derivativeBracket D c 0 2) := by rw [Valuation.map_mul, h3]
      _ = v (c 2 * derivativeBracket D c 0 3 - c 0 * derivativeBracket D c 2 3) := by rw [hPlucker023]
      _ ≤ max (v (c 2 * derivativeBracket D c 0 3)) (v (c 0 * derivativeBracket D c 2 3)) := Valuation.map_sub _ _ _
      _ ≤ N * B := max_le (by rw [Valuation.map_mul, h2];           exact mul_le_mul' le_rfl hLe03)
          (by rw [Valuation.map_mul, h0]; exact mul_le_mul'         le_rfl hNLeMax23)
  have imported_bound_spec : ∀ i j, v (derivativeBracket D c i j) ≤ B := by
    intro i j
    fin_cases i <;> fin_cases j
    all_goals first
      | exact hz _
      | exact hLe01B | exact hNLeMax23 | exact hLe13_2 | exact hLe03 | exact ad_mulVec_eq_zero | exact hBound24
      | (rw [hanti]; first
          | exact hLe01B | exact hNLeMax23 | exact hLe13_2 | exact hLe03 | exact ad_mulVec_eq_zero | exact hBound24)
  have hDetProd : (Finset.univ.sup fun q : Fin 4 × Fin 4 => v (derivativeBracket D c q.1 q.2)) ≤ B :=
    Finset.sup_le fun q _ => imported_bound_spec q.1 q.2
  refine le_antisymm (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (derivativeBracket D c q.1 q.2))
    (Finset.mem_univ (1, 3))) ?_
  by_contra h
  push_neg at h
  rw [← hB] at hDetProd
  exact lt_irrefl _ (lt_of_le_of_lt hDetProd (max_lt h hlt))

theorem translated_coordinate_estimate (hR : DyadicOcticApproximationBounds) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F) (h2 : v 2 < 1)
    (hap : IsApproximateDerivation2 2 v δ) (c : Fin 4 → F) (hc : NondegenerateSolution D c) (hem : e721402 v c = 1)
    (hNorm4 : e721402 v (swapPairs3 c) = 1) (hnb : o097893 v c < 1) (hnn : o153732 D v c < f670928 D v c)
    (hEvent : primaryBoundSquared D v δ c ≤ (v 2 * f670928 D v c ^ 2) ^ 2)
    (hSquareLt : primaryBoundSquared D v δ (swapPairs3 c) ≤ (v 2 * f670928 D v c ^ 2) ^ 2) :
    normalizedCubicMinor D v δ c 0 ≤ v 2 * f670928 D v c ∧ normalizedCubicMinor D v δ c 2 ≤ v 2 * f670928 D v c := by
  have hn : ∀ a : Fin 4 → F,
      n746359 v a = max (max (v (a 0)) (v (a 1))) (max (v (a 2)) (v (a 3))) := fun a => sup_fin_four_eq_max
  obtain ⟨N, hN⟩ : ∃ N, n746359 v c = N := ⟨_, rfl⟩
  have hc1 : c 1 ≠ 0 := hc.ne 1
  have hc3 : c 3 ≠ 0 := hc.ne 3
  have hNBound : N ≠ 0 := by
    rw [← hN, hn]
    exact ne_of_gt (lt_of_lt_of_le ((Valuation.pos_iff _).mpr hc1)
      (le_trans (le_max_right _ _) (le_max_left _ _)))
  have hpBound : 0 < N := lt_of_le_of_ne zero_le' (Ne.symm hNBound)
  have hPowNe2 := hem
  rw [e721402, hN] at hPowNe2
  have hRatioSwapOne := hNorm4
  rw [e721402, octic_coordinate_valuation_bound, hN] at hRatioSwapOne
  have e0 : swapPairs3 c 0 = c 2 := rfl
  have e1 : swapPairs3 c 1 = c 3 := rfl
  rw [e0, e1] at hRatioSwapOne
  have hONe := hnb
  rw [o097893, hN] at hONe
  have hMEq5 : max (v (c 0)) (v (c 1)) = N := (div_eq_one_iff_eq hNBound).mp hPowNe2
  have hMaxLast : max (v (c 2)) (v (c 3)) = N := (div_eq_one_iff_eq hNBound).mp hRatioSwapOne
  have hUnitLt2 : v (octicDifference c) < N ^ 8 := (div_lt_one₀ (pow_pos hpBound 8)).mp hONe
  have hBNe5 : c 2 ^ 8 - c 3 ^ 8 = octicDifference c := by
    simp only [octicDifference]; linear_combination (-1 : F) * hc.eq
  obtain ⟨hZero3, hOneMemN, -⟩ := valuation_two_adic_difference v h2 (c 0) (c 1) N hc1 hMEq5 hUnitLt2
  obtain ⟨hTwoPowBound, hThreePow, -⟩ := valuation_two_adic_difference v h2 (c 2) (c 3) N hc3 hMaxLast (by rw [hBNe5]; exact hUnitLt2)
  obtain ⟨M, hM⟩ : ∃ M, (Finset.univ.sup fun q : Fin 4 × Fin 4 => v (derivativeBracket D c q.1 q.2)) = M :=
    ⟨_, rfl⟩
  have hep : f670928 D v c = M / N ^ 2 := by rw [f670928, hN, hM]
  have hsup : ∀ i j, v (derivativeBracket D c i j) ≤ M := fun i j => hM ▸
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (derivativeBracket D c q.1 q.2)) (Finset.mem_univ (i, j))
  have hMaxLt : max (v (derivativeBracket D c 0 1)) (v (derivativeBracket D c 2 3)) < M := by
    have h := hnn
    rw [o153732, hep, hN, div_lt_div_iff₀ (pow_pos hpBound 2) (pow_pos hpBound 2)] at h
    exact lt_of_mul_lt_mul_right h zero_le'
  have hMBound : 0 < M := lt_of_le_of_lt zero_le' hMaxLt
  have hE : 0 < f670928 D v c := by rw [hep]; exact div_pos hMBound (pow_pos hpBound 2)
  have hMAux2 : M = f670928 D v c * N ^ 2 := (div_eq_iff (pow_ne_zero 2 hNBound)).mp hep.symm
  have hComboSwap13 : v (derivativeBracket D c 1 3) = M := by
    rw [← hM]
    exact translated_derivative_bound D v c N hpBound hZero3 hOneMemN hTwoPowBound hThreePow (hM ▸ hMaxLt)
  have h4 : v 4 = v 2 ^ 2 := by rw [← map_pow]; norm_num
  have hpos : p531163 D v c ≤ primaryBoundSquared D v δ c := by
    unfold primaryBoundSquared; exact le_trans (le_max_right _ _) (le_max_left _ _)
  simp only [p531163, hem, one_pow, one_mul, mul_one] at hpos
  have hOLe2 : o097893 v c ≤ v 4 := by
    by_contra hb
    push_neg at hb
    have hNonneg6 : 0 < o097893 v c := lt_of_le_of_lt zero_le' hb
    rw [max_eq_left hb.le, div_le_iff₀ hNonneg6] at hpos
    have : f670928 D v c ^ 4 * o097893 v c ^ 2 < f670928 D v c ^ 4 * o097893 v c ^ 2 := by
      calc f670928 D v c ^ 4 * o097893 v c ^ 2 ≤ primaryBoundSquared D v δ c * o097893 v c := hpos
        _ ≤ (v 2 * f670928 D v c ^ 2) ^ 2 * o097893 v c := mul_le_mul' hEvent le_rfl
        _ = v 4 * f670928 D v c ^ 4 * o097893 v c := by rw [mul_pow, h4, ← pow_mul]
        _ < o097893 v c * f670928 D v c ^ 4 * o097893 v c := by
            refine mul_lt_mul_of_pos_right ?_ hNonneg6
            exact mul_lt_mul_of_pos_right hb (pow_pos hE 4)
        _ = f670928 D v c ^ 4 * o097893 v c ^ 2 := by rw [mul_comm (o097893 v c), mul_assoc, ← pow_two]
    exact lt_irrefl _ this
  have hFourNormSq2 : v (octicDifference c) ≤ v 4 * N ^ 8 := by
    have h := hOLe2
    rw [o097893, hN, div_le_iff₀ (pow_pos hpBound 8)] at h
    exact h
  have sq_le : ∀ x y : Γ, x ^ 2 ≤ y ^ 2 → x ≤ y := fun x y h =>
    not_lt.mp fun hlt => not_le.mpr (pow_lt_pow_left₀ hlt zero_le' (by norm_num)) h
  have hElim2 : v (weightedSymbol D δ c) ≤ v 2 * f670928 D v c ^ 2 := by
    apply sq_le
    refine le_trans ?_ hEvent
    unfold primaryBoundSquared
    rw [if_pos (by rw [hem, one_pow]; exact hnb)]
    exact le_max_right _ _
  have hUnitB2 : octicDifference (swapPairs3 c) = octicDifference c := by rw [← hBNe5]; rfl
  have hOEq : o097893 v (swapPairs3 c) = o097893 v c := by rw [o097893, o097893, hUnitB2, octic_coordinate_valuation_bound]
  have hSymbolLe : v (weightedSymbol D δ (swapPairs3 c)) ≤ v 2 * f670928 D v c ^ 2 := by
    apply sq_le
    refine le_trans ?_ hSquareLt
    unfold primaryBoundSquared
    rw [if_pos (by rw [hNorm4, one_pow, hOEq]; exact hnb)]
    exact le_max_right _ _
  have hLamBound : v (lam D c) = f670928 D v c := by
    have e : derivativeBracket D c 3 1 = -derivativeBracket D c 1 3 := by simp only [derivativeBracket]; ring
    rw [lam, Valuation.map_div, Valuation.map_mul, e, Valuation.map_neg, hOneMemN, hThreePow, hComboSwap13, hep,
      pow_two]
  have hLogDerivEq3 : v (lam D (swapPairs3 c)) = f670928 D v c := by
    rw [lam, Valuation.map_div, Valuation.map_mul]
    show v (derivativeBracket D c 1 3) / (v (c 3) * v (c 1)) = _
    rw [hThreePow, hOneMemN, hComboSwap13, hep, pow_two]
  have hMemA : ∀ i, swapPairs3 c i ≠ 0 := by
    intro i
    fin_cases i
    exacts [hc.ne 2, hc.ne 3, hc.ne 0, hc.ne 1]
  have hmi : m768693 D δ (swapPairs3 c) 2 = m768693 D δ c 0 := by
    have s0 : (2 : Fin 4).succAbove 0 = 0 := by decide
    have s1 : (2 : Fin 4).succAbove 1 = 1 := by decide
    have s2 : (2 : Fin 4).succAbove 2 = 3 := by decide
    have t0 : (0 : Fin 4).succAbove 0 = 1 := by decide
    have t1 : (0 : Fin 4).succAbove 1 = 2 := by decide
    have t2 : (0 : Fin 4).succAbove 2 = 3 := by decide
    simp only [m768693, deletedRowDerivativeMinor, Matrix.det_fin_three, Matrix.of_apply, s0, s1, s2, t0, t1, t2,
      Function.comp_apply]
    have a0 : swapPairs3 c 0 = c 2 := rfl
    have a1 : swapPairs3 c 1 = c 3 := rfl
    have a3 : swapPairs3 c 3 = c 1 := rfl
    simp only [a0, a1, a3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    ring
  have rho_inv_mul_rho := coordinate_bound_of_translation hR K F D v δ h2 hap c hc.ne N (f670928 D v c) hZero3 hOneMemN hThreePow hpBound hFourNormSq2
    hLamBound hE (le_trans (le_max_left _ _) (le_of_lt (hMAux2 ▸ hMaxLt))) hElim2
  have m0 := coordinate_bound_of_translation hR K F D v δ h2 hap (swapPairs3 c) hMemA N (f670928 D v c) hTwoPowBound hThreePow hOneMemN hpBound
    (by rw [hUnitB2]; exact hFourNormSq2) hLogDerivEq3 hE
    (le_trans (le_max_right _ _) (le_of_lt (hMAux2 ▸ hMaxLt))) hSymbolLe
  rw [hmi] at m0
  constructor
  · rw [normalizedCubicMinor, hN, div_le_iff₀ (pow_pos hpBound 3)]
    exact m0
  · rw [normalizedCubicMinor, hN, div_le_iff₀ (pow_pos hpBound 3)]
    exact rho_inv_mul_rho

theorem le_of_mul_le_mul_left_pos {x y z : Γ} (hz : 0 < z) (h : z * x ≤ z * y) : x ≤ y := by
  by_contra hxy
  rw [not_le] at hxy
  exact absurd h (not_le.mpr (mul_lt_mul_of_pos_left hxy hz))

theorem le_of_sq_le_sq2 {x y : Γ} (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  by_contra hxy
  rw [not_le] at hxy
  exact absurd h (not_le.mpr (pow_lt_pow_left₀ hxy zero_le' (by norm_num)))

theorem valuation_scaled_difference_bound2 {F : Type} [Field F] (v : Valuation F Γ) (x u : F) (U : Γ)
    (hu : v u ≤ U) (h : v (x * (x + 2 * u)) ≤ (v 2 * U) ^ 2) : v x ≤ v 2 * U := by
  by_contra hx
  rw [not_le] at hx
  have h2u : v (2 * u) < v x := by
    rw [Valuation.map_mul]
    exact lt_of_le_of_lt (mul_le_mul' le_rfl hu) hx
  rw [Valuation.map_mul, Valuation.map_add_eq_of_lt_left _ h2u, ← pow_two] at h
  exact absurd h (not_le.mpr (pow_lt_pow_left₀ hx zero_le' (by norm_num)))

theorem le_of_mul_le_mul_right_pos {x y z : Γ} (hz : 0 < z) (h : x * z ≤ y * z) : x ≤ y := by
  by_contra hxy
  rw [not_le] at hxy
  exact absurd h (not_le.mpr (mul_lt_mul_of_pos_right hxy hz))

theorem translated_difference_bound (hR : DyadicOcticApproximationBounds) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F)
    (h2 : v 2 < 1) (hap : IsApproximateDerivation2 2 v δ) (c : Fin 4 → F) (hc : NondegenerateSolution D c) (hem : e721402 v c < 1)
    (hpn : normalizedFirstMinor D v c < e721402 v c * f670928 D v c)
    (hEvent : primaryBoundSquared D v δ c ≤ (v 2 * (e721402 v c * f670928 D v c) ^ 2) ^ 2)
    (hPowLe : v 4 * (e721402 v c * f670928 D v c) ^ 2 < o153732 D v c * f670928 D v c)
    (h13 : v (derivativeBracket D c 1 3) = f670928 D v c * n746359 v c ^ 2) :
    o097893 v c ≤ v 4 * e721402 v c ^ 8 ∧ v (derivativeBracket D c 2 3) < v (derivativeBracket D c 0 1) ∧
      normalizedCubicMinor D v δ c 2 ≤ v 2 * (e721402 v c * f670928 D v c) ∧
      normalizedCubicMinor D v δ c 3 ≤ v 2 * (e721402 v c * f670928 D v c) := by
  have := derivation_nat_cast_eq_zero (K := K) (F := F)
  have hn : n746359 v c = max (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) := sup_fin_four_eq_max
  have hProductNonneg4 : p531163 D v c ≤ primaryBoundSquared D v δ c := by
    unfold primaryBoundSquared; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hSymbolSq : o097893 v c < e721402 v c ^ 8 → v (weightedSymbol D δ c) ^ 2 ≤ primaryBoundSquared D v δ c := by
    intro h; unfold primaryBoundSquared; rw [if_pos h]; exact le_max_right _ _
  obtain ⟨N, hN⟩ : ∃ N, n746359 v c = N := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, max (v (c 0)) (v (c 1)) = m := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e721402 v c = e := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, f670928 D v c = E := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, v (derivativeBracket D c 0 1) = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, v (derivativeBracket D c 2 3) = b := ⟨_, rfl⟩
  have hc1 : c 1 ≠ 0 := hc.ne 1
  have hc3 : c 3 ≠ 0 := hc.ne 3
  have hmp : 0 < m := by
    rw [← hm]; exact lt_of_lt_of_le ((Valuation.pos_iff _).mpr hc1) (le_max_right _ _)
  have hmLeN : m ≤ N := by rw [← hm, ← hN, hn]; exact le_max_left _ _
  have hpBound : 0 < N := lt_of_lt_of_le hmp hmLeN
  have hmN : m < N := by
    rw [e721402, hm, hN] at hem; exact (div_lt_one₀ hpBound).mp hem
  have hImageEq13 : m = e * N := by rw [← he, e721402, hm, hN, div_mul_cancel₀ _ (ne_of_gt hpBound)]
  have hep : 0 < e := by rw [← he, e721402, hm, hN]; exact div_pos hmp hpBound
  have hVSpec3 : (0 : Γ) < v 2 := (Valuation.pos_iff _).mpr two_ne_zero
  have h4 : v 4 = v 2 ^ 2 := by rw [← map_pow]; norm_num
  have hMulLe33 : v 8 = v 2 ^ 3 := by rw [← map_pow]; norm_num
  have hFourLtOne : v 4 < 1 := by
    rw [h4, pow_two]
    calc v 2 * v 2 < 1 * v 2 := mul_lt_mul_of_pos_right h2 hVSpec3
      _ = v 2 := one_mul _
      _ < 1 := h2
  have ha0 : 0 < a := by rw [← ha]; exact (Valuation.pos_iff _).mpr (hc.exists_nondegenerate_index 0 1 (by decide))
  have hNonneg6 : 0 < b := by rw [← hb]; exact (Valuation.pos_iff _).mpr (hc.exists_nondegenerate_index 2 3 (by decide))
  have hEstimate13_2 : v (derivativeBracket D c 1 3) = E * N ^ 2 := by rw [h13, hE, hN]
  have hPair : 0 < E := by
    have h := (Valuation.pos_iff v).mpr (hc.exists_nondegenerate_index 1 3 (by decide))
    rw [hEstimate13_2] at h
    exact lt_of_le_of_ne zero_le' (fun h0 => by rw [← h0, zero_mul] at h; exact lt_irrefl _ h)
  rw [he, hE] at hpn hEvent hPowLe
  rw [he] at hSymbolSq
  rw [he, hE]
  have hB1 : o097893 v c ≤ v 4 * e ^ 8 := by
    by_contra hlt
    rw [not_le] at hlt
    have hEvalBNe2 : 0 < o097893 v c := lt_of_le_of_lt zero_le' hlt
    have h := hProductNonneg4.trans hEvent
    rw [p531163, he, hE, max_eq_left hlt.le, div_le_iff₀ (mul_pos (pow_pos hep 4) hEvalBNe2)] at h
    have e1 : (v 2 * (e * E) ^ 2) ^ 2 * (e ^ 4 * o097893 v c) =
        E ^ 4 * o097893 v c * (v 4 * e ^ 8) := by
      rw [h4, show e ^ 8 = e ^ 4 * e ^ 4 from pow_add e 4 4]
      simp only [mul_pow, ← pow_mul, Nat.reduceMul, mul_comm, mul_assoc, mul_left_comm]
    rw [e1] at h
    have h' : E ^ 4 * o097893 v c * o097893 v c ≤ E ^ 4 * o097893 v c * (v 4 * e ^ 8) :=
      calc E ^ 4 * o097893 v c * o097893 v c = E ^ 4 * o097893 v c ^ 2 := by rw [mul_assoc, ← pow_two]
        _ ≤ _ := h
    exact absurd h' (not_le.mpr (mul_lt_mul_of_pos_left hlt (mul_pos (pow_pos hPair 4) hEvalBNe2)))

  have hOLt : o097893 v c < e ^ 8 :=
    lt_of_le_of_lt hB1 (by
      calc v 4 * e ^ 8 < 1 * e ^ 8 := mul_lt_mul_of_pos_right hFourLtOne (pow_pos hep 8)
        _ = e ^ 8 := one_mul _)
  have hbe : v (octicDifference c) ≤ v 4 * m ^ 8 := by
    have h := hB1
    rw [o097893, hN, div_le_iff₀ (pow_pos hpBound 8)] at h
    rw [hImageEq13, mul_pow, ← mul_assoc]; exact h
  have hUnitLt2 : v (octicDifference c) < m ^ 8 :=
    lt_of_le_of_lt hbe (by
      calc v 4 * m ^ 8 < 1 * m ^ 8 := mul_lt_mul_of_pos_right hFourLtOne (pow_pos hmp 8)
        _ = m ^ 8 := one_mul _)
  have hBNe5 : c 2 ^ 8 - c 3 ^ 8 = octicDifference c := by
    simp only [octicDifference]; linear_combination (-1 : F) * hc.eq
  obtain ⟨hConstOne, hOneLeM3, -⟩ := valuation_two_adic_difference v h2 (c 0) (c 1) m hc1 hm hUnitLt2
  have hMax23_2 : max (v (c 2)) (v (c 3)) = N := by
    rcases le_total m (max (v (c 2)) (v (c 3))) with h | h
    · rw [← hN, hn, hm, max_eq_right h]
    · exfalso; rw [← hN, hn, hm, max_eq_left h] at hmN; exact lt_irrefl _ hmN
  obtain ⟨hTwoPowBound, hThreePow, -⟩ := valuation_two_adic_difference v h2 (c 2) (c 3) N hc3 hMax23_2 (by
    rw [hBNe5]; exact hUnitLt2.trans (pow_lt_pow_left₀ hmN zero_le' (by norm_num)))
  have hGeomLe : v 4 * m ^ 2 * E < max a b := by
    rw [o153732, hN, ha, hb, div_mul_eq_mul_div, lt_div_iff₀ (pow_pos hpBound 2)] at hPowLe
    have e1 : v 4 * (e * E) ^ 2 * N ^ 2 = v 4 * m ^ 2 * E * E := by
      rw [hImageEq13]; simp only [pow_two, mul_comm, mul_assoc, mul_left_comm]
    rw [e1] at hPowLe
    exact lt_of_mul_lt_mul_right hPowLe zero_le'
  have hsum : c 2 ^ 7 * c 1 * derivativeBracket D c 2 3 =
      c 0 ^ 7 * c 3 * derivativeBracket D c 0 1 + octicDifference c * derivativeBracket D c 1 3 := by
    linear_combination derivation_root_of_unity_eq_zero D c hc.eq
  have hVal2 : N ^ 7 * m * b ≤ max (m ^ 7 * N * a) (v (octicDifference c) * (E * N ^ 2)) := by
    have h := Valuation.map_add v (c 0 ^ 7 * c 3 * derivativeBracket D c 0 1) (octicDifference c * derivativeBracket D c 1 3)
    rw [← hsum] at h
    simpa only [Valuation.map_mul, map_pow, hTwoPowBound, hOneLeM3, hConstOne, hThreePow, hEstimate13_2, ha, hb] using h
  have hab : b < a := by
    by_contra hba
    rw [not_lt] at hba
    rw [max_eq_right hba] at hGeomLe
    rcases le_max_iff.mp hVal2 with h | h
    · have h1 : m ^ 7 * N * a ≤ m ^ 7 * N * b := mul_le_mul' le_rfl hba
      have h3 : m ^ 7 * N * b < N ^ 7 * m * b := by
        have e1 : m ^ 7 * N * b = m ^ 6 * (m * N * b) := by
          rw [show m ^ 7 = m ^ 6 * m from pow_succ m 6]
          simp only [mul_comm, mul_assoc, mul_left_comm]
        have e2 : N ^ 7 * m * b = N ^ 6 * (m * N * b) := by
          rw [show N ^ 7 = N ^ 6 * N from pow_succ N 6]
          simp only [mul_comm, mul_assoc, mul_left_comm]
        rw [e1, e2]
        exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hmN zero_le' (by norm_num))
          (mul_pos (mul_pos hmp hpBound) hNonneg6)
      exact lt_irrefl _ (lt_of_le_of_lt (h.trans h1) h3)
    · have h1 : v (octicDifference c) * (E * N ^ 2) ≤ v 4 * m ^ 8 * (E * N ^ 2) := mul_le_mul' hbe le_rfl
      have e1 : v 4 * m ^ 8 * (E * N ^ 2) = v 4 * m ^ 2 * E * (m ^ 5 * (m * N ^ 2)) := by
        rw [show m ^ 8 = m ^ 2 * m ^ 6 from pow_add m 2 6,
          show m ^ 6 = m ^ 5 * m from pow_succ m 5]; simp only [mul_comm, mul_assoc, mul_left_comm]
      have e2 : N ^ 7 * m * b = b * (N ^ 5 * (m * N ^ 2)) := by
        rw [show N ^ 7 = N ^ 5 * N ^ 2 from pow_add N 5 2]
        simp only [mul_comm, mul_assoc, mul_left_comm]
      have h3 : v 4 * m ^ 2 * E * (m ^ 5 * (m * N ^ 2)) < b * (N ^ 5 * (m * N ^ 2)) :=
        calc v 4 * m ^ 2 * E * (m ^ 5 * (m * N ^ 2)) < b * (m ^ 5 * (m * N ^ 2)) :=
              mul_lt_mul_of_pos_right hGeomLe
                (mul_pos (pow_pos hmp 5) (mul_pos hmp (pow_pos hpBound 2)))
          _ ≤ b * (N ^ 5 * (m * N ^ 2)) :=
              mul_le_mul' le_rfl (mul_le_mul' (pow_le_pow_left₀ zero_le' hmN.le 5) le_rfl)
      rw [← e1, ← e2] at h3
      exact lt_irrefl _ (lt_of_le_of_lt (h.trans h1) h3)

  have hLBound : lam D c ≠ 0 := by
    simp only [lam]; exact div_ne_zero (hc.exists_nondegenerate_index 3 1 (by decide)) (mul_ne_zero hc1 hc3)
  have h31 : v (derivativeBracket D c 3 1) = E * N ^ 2 := by
    have e : derivativeBracket D c 3 1 = -derivativeBracket D c 1 3 := by simp only [derivativeBracket]; ring
    rw [e, Valuation.map_neg, hEstimate13_2]
  obtain ⟨L, hL⟩ : ∃ L, v (lam D c) = L := ⟨_, rfl⟩
  have hLp : 0 < L := by rw [← hL]; exact (Valuation.pos_iff _).mpr hLBound
  have hLProperty : m * L = E * N := by
    have h : L * (m * N) = E * N ^ 2 := by
      rw [← hL, lam, Valuation.map_div, Valuation.map_mul, h31, hOneLeM3, hThreePow,
        div_mul_cancel₀ _ (mul_ne_zero (ne_of_gt hmp) (ne_of_gt hpBound))]
    apply mul_right_cancel₀ (ne_of_gt hpBound)
    calc m * L * N = L * (m * N) := by simp only [mul_comm, mul_assoc, mul_left_comm]
      _ = E * N ^ 2 := h
      _ = E * N * N := by rw [pow_two, mul_assoc]
  have hSymbolBound : v (weightedSymbol D δ c) ≤ v 2 * (e * E) ^ 2 :=
    le_of_sq_le_sq2 ((hSymbolSq hOLt).trans hEvent)
  have hSymbolMul : v (weightedSymbol D δ c) * N ^ 2 ≤ v 2 * m ^ 2 * E ^ 2 :=
    calc v (weightedSymbol D δ c) * N ^ 2 ≤ v 2 * (e * E) ^ 2 * N ^ 2 := mul_le_mul' hSymbolBound le_rfl
      _ = v 2 * m ^ 2 * E ^ 2 := by
        rw [hImageEq13]; simp only [mul_pow, mul_comm, mul_assoc, mul_left_comm]
  have hB := quadratic_bound_of_translation hR K F D v δ h2 hap c hc.ne (hConstOne.trans hOneLeM3.symm)
    (by rw [hOneLeM3]; exact hbe) hLBound
  obtain ⟨placesFour, hSFour⟩ : ∃ placesFour, v (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)) = placesFour := ⟨_, rfl⟩
  rw [hThreePow, hOneLeM3, hL, hSFour] at hB
  have hPowLeS : m * placesFour ≤ v 2 * E * N := by
    rcases le_max_iff.mp hB with h | h
    · have h' : m * placesFour * (m ^ 4 * L) ≤ v 2 * E * N * (m ^ 4 * L) :=
        calc m * placesFour * (m ^ 4 * L)
            ≤ m * (v (weightedSymbol D δ c) * N ^ 4 / (m ^ 4 * L)) * (m ^ 4 * L) :=
              mul_le_mul' (mul_le_mul' le_rfl h) le_rfl
          _ = m * (v (weightedSymbol D δ c) * N ^ 4) := by
              rw [mul_assoc m, div_mul_cancel₀ _ (ne_of_gt (mul_pos (pow_pos hmp 4) hLp))]
          _ = (m * N ^ 2) * (v (weightedSymbol D δ c) * N ^ 2) := by
              rw [show N ^ 4 = N ^ 2 * N ^ 2 from pow_add N 2 2]
              simp only [mul_comm, mul_assoc, mul_left_comm]
          _ ≤ (m * N ^ 2) * (v 2 * m ^ 2 * E ^ 2) := mul_le_mul' le_rfl hSymbolMul
          _ = v 2 * E * N * (m ^ 3 * (E * N)) := by
              rw [show m ^ 3 = m ^ 2 * m from pow_succ m 2, pow_two E, pow_two N]
              simp only [mul_comm, mul_assoc, mul_left_comm]
          _ = v 2 * E * N * (m ^ 4 * L) := by
              rw [← hLProperty, show m ^ 4 = m ^ 3 * m from pow_succ m 3]
              simp only [mul_comm, mul_assoc, mul_left_comm]
      exact le_of_mul_le_mul_right_pos (mul_pos (pow_pos hmp 4) hLp) h'
    · calc m * placesFour ≤ m * (v 2 * L) := mul_le_mul' le_rfl h
        _ = v 2 * (m * L) := by simp only [mul_comm, mul_assoc, mul_left_comm]
        _ = v 2 * E * N := by rw [hLProperty, mul_assoc]
  have hpa : a < m * E * N := by
    rw [normalizedFirstMinor, hN, ha, div_lt_iff₀ (pow_pos hpBound 2)] at hpn
    calc a < e * E * N ^ 2 := hpn
      _ = m * E * N := by rw [hImageEq13, pow_two]; simp only [mul_comm, mul_assoc, mul_left_comm]
  have hC := coordinate_derivative_identity D v δ hap c hc.ne
  rw [hConstOne, hOneLeM3, hThreePow, hSFour, hL, ha] at hC
  have hEightLe5 : v 8 ≤ v 2 := by
    rw [hMulLe33, pow_succ]
    calc v 2 ^ 2 * v 2 ≤ 1 * v 2 := mul_le_mul' (by rw [← h4]; exact hFourLtOne.le) le_rfl
      _ = v 2 := one_mul _
  have hmM : m * max placesFour (v 8 * max L (a / (m * m))) ≤ v 2 * E * N := by
    rcases max_choice placesFour (v 8 * max L (a / (m * m))) with h | h <;> rw [h]
    · exact hPowLeS
    · rcases max_choice L (a / (m * m)) with h' | h' <;> rw [h']
      · calc m * (v 8 * L) ≤ m * (v 2 * L) := mul_le_mul' le_rfl (mul_le_mul' hEightLe5 le_rfl)
          _ = v 2 * (m * L) := by simp only [mul_comm, mul_assoc, mul_left_comm]
          _ = v 2 * E * N := by rw [hLProperty, mul_assoc]
      · have h'' : m * (v 8 * (a / (m * m))) * m ≤ v 2 * E * N * m :=
          calc m * (v 8 * (a / (m * m))) * m ≤ m * (v 2 * (a / (m * m))) * m :=
                mul_le_mul' (mul_le_mul' le_rfl (mul_le_mul' hEightLe5 le_rfl)) le_rfl
            _ = v 2 * (a / (m * m) * (m * m)) := by simp only [mul_comm, mul_assoc, mul_left_comm]
            _ = v 2 * a := by rw [div_mul_cancel₀ _ (ne_of_gt (mul_pos hmp hmp))]
            _ ≤ v 2 * (m * E * N) := mul_le_mul' le_rfl hpa.le
            _ = v 2 * E * N * m := by simp only [mul_comm, mul_assoc, mul_left_comm]
        exact le_of_mul_le_mul_right_pos hmp h''
  have hUpperBound : v (m768693 D δ c 2) ≤ v 2 * m * E * N ^ 2 :=
    calc v (m768693 D δ c 2) ≤ m * m * N * max placesFour (v 8 * max L (a / (m * m))) := hC
      _ = (m * N) * (m * max placesFour (v 8 * max L (a / (m * m)))) := by
        simp only [mul_comm, mul_assoc, mul_left_comm]
      _ ≤ (m * N) * (v 2 * E * N) := mul_le_mul' le_rfl hmM
      _ = v 2 * m * E * N ^ 2 := by rw [pow_two]; simp only [mul_comm, mul_assoc, mul_left_comm]
  have hconv : ∀ x : F, v x ≤ v 2 * m * E * N ^ 2 → v x / N ^ 3 ≤ v 2 * (e * E) := by
    intro x hx
    rw [div_le_iff₀ (pow_pos hpBound 3)]
    calc v x ≤ v 2 * m * E * N ^ 2 := hx
      _ = v 2 * (e * E) * N ^ 3 := by
        rw [hImageEq13, show N ^ 3 = N ^ 2 * N from pow_succ N 2]
        simp only [mul_comm, mul_assoc, mul_left_comm]

  have hD : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) = c 1 ^ 7 * D (c 1) + c 2 ^ 7 * D (c 2) := by
    have hScoreEq := congrArg D hc.eq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at hScoreEq
    have hInvPow8 : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ hInvPow8
    norm_num at hScoreEq
    linear_combination hScoreEq
  have auxiliaryBlockCompatibility := coordinate_differential_bound D δ c hc3 hc.eq hD
  generalize hQ : 4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) -
    c 2 ^ 7 * δ (c 2)) = Q at auxiliaryBlockCompatibility
  have hrel := (hR K F v δ h2 hap).1 c hc.eq
  rw [hQ, hN] at hrel
  have hxBound : v (c 0 ^ 4 - c 1 ^ 4) ≤ v 2 * N ^ 4 := by
    apply valuation_scaled_difference_bound2 v _ (c 1 ^ 4) (N ^ 4)
    · rw [map_pow, hOneLeM3]; exact pow_le_pow_left₀ zero_le' hmLeN 4
    · have e : (c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 1 ^ 4 + 2 * c 1 ^ 4) = octicDifference c := by
        simp only [octicDifference]; ring
      rw [e, mul_pow, show (N ^ 4) ^ 2 = N ^ 8 from (pow_mul N 4 2).symm, ← h4]
      exact hbe.trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le' hmLeN 8))
  have hFourth : v (c 3 ^ 4 - c 2 ^ 4) ≤ v 2 * N ^ 4 := by
    apply valuation_scaled_difference_bound2 v _ (c 2 ^ 4) (N ^ 4)
    · exact le_of_eq (by rw [map_pow, hTwoPowBound])
    · have e : (c 3 ^ 4 - c 2 ^ 4) * (c 3 ^ 4 - c 2 ^ 4 + 2 * c 2 ^ 4) = -octicDifference c := by
        simp only [octicDifference]; linear_combination hc.eq
      rw [e, Valuation.map_neg, mul_pow, show (N ^ 4) ^ 2 = N ^ 8 from (pow_mul N 4 2).symm,
        ← h4]
      exact hbe.trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le' hmLeN 8))
  have hEpsilonFour : v (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ≤ v 2 * N ^ 4 := by
    have e : c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4 =
        (c 0 ^ 4 - c 1 ^ 4) + (c 3 ^ 4 - c 2 ^ 4) := by ring
    rw [e]; exact (Valuation.map_add _ _ _).trans (max_le hxBound hFourth)
  have hq : v ((c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2) ≤ v 2 * N ^ 8 := by
    rw [Valuation.map_div, map_pow, div_le_iff₀ hVSpec3]
    calc v (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 ≤ (v 2 * N ^ 4) ^ 2 :=
          pow_le_pow_left₀ zero_le' hEpsilonFour 2
      _ = v 2 * N ^ 8 * v 2 := by
          rw [mul_pow, show (N ^ 4) ^ 2 = N ^ 8 from (pow_mul N 4 2).symm, pow_two]
          simp only [mul_comm, mul_assoc, mul_left_comm]
  have hQAux2 : v Q ≤ v 2 * N ^ 8 := by
    have e : Q = (Q + (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2) -
        (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2 := by ring
    rw [e]; exact (Valuation.map_sub _ _ _).trans (max_le hrel hq)
  have h7 : N ^ 7 * v (m768693 D δ c 3) ≤ N ^ 7 * (v 2 * m * E * N ^ 2) := by
    have h := Valuation.map_sub v (c 3 ^ 7 * m768693 D δ c 2) (derivativeBracket D c 0 1 * Q)
    rw [← auxiliaryBlockCompatibility, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, map_pow, map_pow,
      hTwoPowBound, hThreePow, ha] at h
    refine h.trans (max_le (mul_le_mul' le_rfl hUpperBound) ?_)
    calc a * v Q ≤ (m * E * N) * (v 2 * N ^ 8) := mul_le_mul' hpa.le hQAux2
      _ = N ^ 7 * (v 2 * m * E * N ^ 2) := by
        rw [show N ^ 8 = N ^ 7 * N from pow_succ N 7, pow_two]
        simp only [mul_comm, mul_assoc, mul_left_comm]
  have hTLe : v (m768693 D δ c 3) ≤ v 2 * m * E * N ^ 2 := le_of_mul_le_mul_left_pos (pow_pos hpBound 7) h7
  refine ⟨hB1, by rw [ha, hb]; exact hab, ?_, ?_⟩
  · rw [normalizedCubicMinor, hN]; exact hconv _ hUpperBound
  · rw [normalizedCubicMinor, hN]; exact hconv _ hTLe

theorem translated_product_bound (hR : DyadicOcticApproximationBounds) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F) (h2 : v 2 < 1)
    (hap : IsApproximateDerivation2 2 v δ) (c : Fin 4 → F) (hc : NondegenerateSolution D c) (hem : e721402 v c < 1)
    (hpn : normalizedFirstMinor D v c < e721402 v c * f670928 D v c)
    (hEvent : primaryBoundSquared D v δ c ≤ (v 2 * (e721402 v c * f670928 D v c) ^ 2) ^ 2)
    (hPowLe : v 4 * (e721402 v c * f670928 D v c) ^ 2 < o153732 D v c * f670928 D v c)
    (h13 : v (derivativeBracket D c 1 3) = f670928 D v c * n746359 v c ^ 2) :
    o097893 v c ≤ v 4 * e721402 v c ^ 8 ∧ v (derivativeBracket D c 2 3) < v (derivativeBracket D c 0 1) ∧
      normalizedCubicMinor D v δ c 2 ≤ v 2 * (e721402 v c * f670928 D v c) ∧ normalizedCubicMinor D v δ c 3 ≤ v 2 * (e721402 v c * f670928 D v c) :=
  translated_difference_bound hR K F D v δ h2 hap c hc hem hpn hEvent hPowLe h13

theorem valuation_three_term_bound {F : Type} [Field F] (v : Valuation F Γ) {x y z A B C : F}
    (h : x * A = y * B + z * C) (hlt : v (z * C) < v (x * A)) (hxy : v x = v y) (hx : x ≠ 0) :
    v B = v A := by
  have e : v (y * B) = v (x * A) := by
    have e1 : y * B = x * A + -(z * C) := by linear_combination -h
    rw [e1, Valuation.map_add_eq_of_lt_left _ (by rwa [Valuation.map_neg])]
  rw [Valuation.map_mul, Valuation.map_mul, ← hxy] at e
  exact mul_left_cancel₀ ((Valuation.ne_zero_iff _).mpr hx) e

theorem valuation_three_term_strict_bound {F : Type} [Field F] (v : Valuation F Γ) {x y z A B C : F} {n : Γ}
    (h : x * A = y * B + z * C) (hx : v x = n) (hy : v y = n) (hz : v z = n) (hn : 0 < n) :
    v A ≤ max (v B) (v C) := by
  have e := congrArg v h
  rw [Valuation.map_mul, hx] at e
  rw [← mul_le_mul_iff_right₀ hn, e, ← max_mul_mul_left]
  calc v (y * B + z * C) ≤ max (v (y * B)) (v (z * C)) := Valuation.map_add _ _ _
    _ = max (n * v B) (n * v C) := by rw [Valuation.map_mul, Valuation.map_mul, hy, hz]

theorem dim_bound_of_three_terms {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) {T M A B : F} (h : T = A + M + B) (hA : S.projectedUnitValuation A < S.projectedUnitValuation M)
    (hB : S.projectedUnitValuation B < S.projectedUnitValuation M) (d : S.Dir) : S.w d T = S.w d M := by
  apply Valuation.map_eq_of_sub_lt
  apply dim_le_of_asymptotic_bound S _ d
  rw [show T - M = A + B by rw [h]; ring]
  exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hA hB)

theorem derivative_three_term_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) : m768693 D δ (swapPairs3 c) 2 = m768693 D δ c 0 := by
  unfold m768693 deletedRowDerivativeMinor
  congr 1
  rw [Matrix.det_fin_three, Matrix.det_fin_three]
  simp [swapPairs3, Fin.succAbove, Fin.lt_def]
  ring

theorem differential_three_term_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (c : Fin 4 → F) (B : Γ) (hPair2 : v (derivativeBracket D c 0 1) ≤ B)
    (hNondeg9 : v (derivativeBracket D c 0 2) ≤ B) (hLt03 : v (derivativeBracket D c 0 3) ≤ B) (h12 : v (derivativeBracket D c 1 2) ≤ B)
    (h13 : v (derivativeBracket D c 1 3) ≤ B) (h23 : v (derivativeBracket D c 2 3) ≤ B) (i j : Fin 4) :
    v (derivativeBracket D c i j) ≤ B := by
  have hsym : ∀ i j, v (derivativeBracket D c i j) ≤ B → v (derivativeBracket D c j i) ≤ B := fun i j h => by
    rw [show derivativeBracket D c j i = -derivativeBracket D c i j by simp only [derivativeBracket]; ring, Valuation.map_neg]; exact h
  have hdiag : ∀ i, v (derivativeBracket D c i i) ≤ B := fun i => by simp [derivativeBracket]
  fin_cases i <;> fin_cases j
  all_goals first
    | exact hdiag _
    | exact hPair2 | exact hNondeg9 | exact hLt03 | exact h12 | exact h13 | exact h23
    | exact hsym _ _ hPair2 | exact hsym _ _ hNondeg9 | exact hsym _ _ hLt03
    | exact hsym _ _ h12 | exact hsym _ _ h13 | exact hsym _ _ h23

theorem valuation_pair_product_bound2 {F : Type} [Field F] (v : Valuation F Γ) {x y P Q : F} (hx : x ≠ 0)
    (hyx : v y ≤ v x) (h : v (y ^ 6 * Q) = v (x ^ 6 * P)) : v P ≤ v Q := by
  by_contra hlt
  rw [not_le] at hlt
  have hx0 : 0 < v x := (Valuation.pos_iff _).mpr hx
  rw [Valuation.map_mul, Valuation.map_mul, map_pow, map_pow] at h
  have : v y ^ 6 * v Q < v x ^ 6 * v P :=
    lt_of_le_of_lt (mul_le_mul_left (pow_le_pow_left₀ zero_le' hyx 6) _)
      (mul_lt_mul_of_pos_left hlt (pow_pos hx0 6))
  exact absurd h (ne_of_lt this)

theorem mu_bound_of_cubic_scale {μ t E n N : Γ} (hμ : μ ≤ t * E * N ^ 3)
    (hPowLe : t ^ 2 * E ^ 2 < n * E) (hN : 0 < N) :
    N ^ 7 * μ ^ 2 < E * N ^ 2 * (N ^ 8 * N * (n * N ^ 2)) := by
  calc N ^ 7 * μ ^ 2 ≤ N ^ 7 * (t * E * N ^ 3) ^ 2 :=
        mul_le_mul_right (pow_le_pow_left₀ zero_le' hμ 2) _
    _ = t ^ 2 * E ^ 2 * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    _ < n * E * N ^ 13 := mul_lt_mul_of_pos_right hPowLe (pow_pos hN 13)
    _ = E * N ^ 2 * (N ^ 8 * N * (n * N ^ 2)) := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem mu_bound_of_power_comparison {μ t E n N : Γ} (hμ : μ ≤ t * E * N ^ 3)
    (hPowLe : t ^ 2 * E ^ 2 < n * E) (hN : 0 < N) :
    μ ^ 2 < N * N * (E * N ^ 2) * (n * N ^ 2) := by
  calc μ ^ 2 ≤ (t * E * N ^ 3) ^ 2 := pow_le_pow_left₀ zero_le' hμ 2
    _ = t ^ 2 * E ^ 2 * N ^ 6 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    _ < n * E * N ^ 6 := mul_lt_mul_of_pos_right hPowLe (pow_pos hN 6)
    _ = N * N * (E * N ^ 2) * (n * N ^ 2) := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem scaled_strict_bound_of_mul_lt {b E n N : Γ} (hlt : b * E < n) (hE : 0 < E) (hN : 0 < N) :
    E * N ^ 2 * (b * N ^ 8 * N * (E * N ^ 2)) < E * N ^ 2 * (N ^ 8 * N * (n * N ^ 2)) := by
  calc E * N ^ 2 * (b * N ^ 8 * N * (E * N ^ 2)) = b * E * (E * N ^ 13) := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    _ < n * (E * N ^ 13) := mul_lt_mul_of_pos_right hlt (mul_pos hE (pow_pos hN 13))
    _ = E * N ^ 2 * (N ^ 8 * N * (n * N ^ 2)) := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem octic_derivative_scale_bound {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (c : Fin 4 → F) (hc : NondegenerateSolution D c)
    (hem : e721402 S.projectedUnitValuation c = 1) (hNorm4 : e721402 S.projectedUnitValuation (swapPairs3 c) = 1) (hnb : o097893 S.projectedUnitValuation c < 1)
    (hnn : o153732 D S.projectedUnitValuation c < f670928 D S.projectedUnitValuation c) (hlt : o097893 S.projectedUnitValuation c * f670928 D S.projectedUnitValuation c < o153732 D S.projectedUnitValuation c)
    (hmi : normalizedCubicMinor D S.projectedUnitValuation S.δ0 c 0 ≤ S.projectedUnitValuation 2 * f670928 D S.projectedUnitValuation c ∧ normalizedCubicMinor D S.projectedUnitValuation S.δ0 c 2 ≤ S.projectedUnitValuation 2 * f670928 D S.projectedUnitValuation c)
    (hPowLe : S.projectedUnitValuation 4 * f670928 D S.projectedUnitValuation c ^ 2 < o153732 D S.projectedUnitValuation c * f670928 D S.projectedUnitValuation c) (d : S.Dir) :
    o153732 D (S.w d) c * f670928 D (S.w d) c ≤ chartBoundSup D (S.w d) (S.δ d) c := by
  have hn : ∀ v : Valuation F Γ,
      n746359 v c = max (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) := fun v => sup_fin_four_eq_max
  have hc0 : c 0 ≠ 0 := hc.ne 0
  have hc1 : c 1 ≠ 0 := hc.ne 1
  have hcBound3 : c 2 ≠ 0 := hc.ne 2
  have hc3 : c 3 ≠ 0 := hc.ne 3
  have hneg : ∀ (v : Valuation F Γ) (i j : Fin 4), v (derivativeBracket D c j i) = v (derivativeBracket D c i j) := by
    intro v i j
    rw [show derivativeBracket D c j i = -derivativeBracket D c i j by simp only [derivativeBracket]; ring, Valuation.map_neg]
  obtain ⟨N, hN⟩ : ∃ N, n746359 S.projectedUnitValuation c = N := ⟨_, rfl⟩
  have hNBound : N ≠ 0 := by
    rw [← hN, hn]
    exact ne_of_gt (lt_of_lt_of_le ((Valuation.pos_iff _).mpr hc1)
      (le_trans (le_max_right _ _) (le_max_left _ _)))
  have hpBound : 0 < N := lt_of_le_of_ne zero_le' (Ne.symm hNBound)
  have hMEq5 : max (S.projectedUnitValuation (c 0)) (S.projectedUnitValuation (c 1)) = N := by
    have h := hem
    rw [e721402, hN] at h
    exact (div_eq_one_iff_eq hNBound).mp h
  have hMaxLast : max (S.projectedUnitValuation (c 2)) (S.projectedUnitValuation (c 3)) = N := by
    have h := hNorm4
    rw [e721402, octic_coordinate_valuation_bound, hN] at h
    exact (div_eq_one_iff_eq hNBound).mp h
  have hbe : S.projectedUnitValuation (octicDifference c) < N ^ 8 := by
    have h := hnb
    rw [o097893, hN] at h
    exact (div_lt_one₀ (pow_pos hpBound 8)).mp h
  have hBNe5 : c 2 ^ 8 - c 3 ^ 8 = octicDifference c := by
    simp only [octicDifference]; linear_combination (-1 : F) * hc.eq
  obtain ⟨hZero3, hOneMemN, huZeroOne⟩ := valuation_two_adic_difference S.projectedUnitValuation S.small (c 0) (c 1) N hc1 hMEq5 hbe
  obtain ⟨hTwoPowBound, hThreePow, hCombo23Scaled⟩ :=
    valuation_two_adic_difference S.projectedUnitValuation S.small (c 2) (c 3) N hc3 hMaxLast (by rw [hBNe5]; exact hbe)
  have hPair01 : 0 < S.projectedUnitValuation (derivativeBracket D c 0 1) := (Valuation.pos_iff _).mpr (hc.exists_nondegenerate_index 0 1 (by decide))
  obtain ⟨r, -, hr⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => S.projectedUnitValuation (derivativeBracket D c q.1 q.2))
  have hsup : ∀ i j, S.projectedUnitValuation (derivativeBracket D c i j) ≤ S.projectedUnitValuation (derivativeBracket D c r.1 r.2) := fun i j => by
    rw [← hr]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.projectedUnitValuation (derivativeBracket D c q.1 q.2))
      (Finset.mem_univ (i, j))
  obtain ⟨m, hmDef⟩ : ∃ m, max (S.projectedUnitValuation (derivativeBracket D c 0 1)) (S.projectedUnitValuation (derivativeBracket D c 2 3)) = m := ⟨_, rfl⟩
  have hLe01 : S.projectedUnitValuation (derivativeBracket D c 0 1) ≤ m := hmDef ▸ le_max_left _ _
  have hLe23 : S.projectedUnitValuation (derivativeBracket D c 2 3) ≤ m := hmDef ▸ le_max_right _ _
  have hm : 0 < m := lt_of_lt_of_le hPair01 hLe01
  have hAux : S.projectedUnitValuation (octicDifference c) * S.projectedUnitValuation (derivativeBracket D c r.1 r.2) < m * N ^ 8 := by
    have h := hlt
    rw [o097893, f670928, o153732, hN, hr, hmDef, div_mul_div_comm, div_lt_div_iff₀ (mul_pos (pow_pos hpBound 8)
      (pow_pos hpBound 2)) (pow_pos hpBound 2), ← mul_assoc] at h
    exact lt_of_mul_lt_mul_right h zero_le'
  have t1 : S.projectedUnitValuation (octicDifference c * derivativeBracket D c 1 3) < m * N ^ 8 := by
    rw [Valuation.map_mul]
    exact lt_of_le_of_lt (mul_le_mul_right (hsup 1 3) _) hAux
  have t2 := valuation_product_error_bound S.projectedUnitValuation (c 1) (c 3) (c 2) (derivativeBracket D c 2 3) N m hOneMemN hThreePow hc3 hLe23 hm hpBound hCombo23Scaled
  have hEstimate13 := valuation_product_error_bound S.projectedUnitValuation (c 3) (c 1) (c 0) (derivativeBracket D c 0 1) N m hThreePow hOneMemN hc1 hLe01 hm hpBound huZeroOne
  have auxiliaryBlockCompatibility : c 1 * c 3 * (c 3 ^ 6 * derivativeBracket D c 2 3 - c 1 ^ 6 * derivativeBracket D c 0 1) =
      octicDifference c * derivativeBracket D c 1 3 - c 1 * derivativeBracket D c 2 3 * (c 2 ^ 7 - c 3 ^ 7) +
        c 3 * derivativeBracket D c 0 1 * (c 0 ^ 7 - c 1 ^ 7) := by
    linear_combination derivation_root_of_unity_eq_zero D c hc.eq
  have hdiff : S.projectedUnitValuation (c 3 ^ 6 * derivativeBracket D c 2 3 - c 1 ^ 6 * derivativeBracket D c 0 1) < m * N ^ 6 := by
    have h := Valuation.map_add_lt S.projectedUnitValuation (Valuation.map_sub_lt S.projectedUnitValuation t1 t2) hEstimate13
    rw [← auxiliaryBlockCompatibility, Valuation.map_mul, Valuation.map_mul, hOneMemN, hThreePow] at h
    have e : m * N ^ 8 = m * N ^ 6 * (N * N) := by rw [mul_assoc, ← pow_two, ← pow_add]
    rw [e, mul_comm (N * N)] at h
    exact lt_of_mul_lt_mul_right h zero_le'
  have hWitness : S.projectedUnitValuation (derivativeBracket D c 0 1) = m ∧ S.projectedUnitValuation (derivativeBracket D c 2 3) = m := by
    rcases lt_trichotomy (S.projectedUnitValuation (derivativeBracket D c 0 1)) (S.projectedUnitValuation (derivativeBracket D c 2 3)) with h | h | h
    · exfalso
      have hEq23_2 : S.projectedUnitValuation (derivativeBracket D c 2 3) = m := by rw [← hmDef, max_eq_right h.le]
      have hStrict : S.projectedUnitValuation (c 1 ^ 6 * derivativeBracket D c 0 1) < S.projectedUnitValuation (c 3 ^ 6 * derivativeBracket D c 2 3) := by
        rw [Valuation.map_mul, Valuation.map_mul, map_pow, map_pow, hOneMemN, hThreePow]
        exact mul_lt_mul_of_pos_left h (pow_pos hpBound 6)
      rw [Valuation.map_sub_eq_of_lt_left _ hStrict, Valuation.map_mul, map_pow, hThreePow, hEq23_2,
        mul_comm] at hdiff
      exact lt_irrefl _ hdiff
    · have hMaxBound : max (S.projectedUnitValuation (derivativeBracket D c 0 1)) (S.projectedUnitValuation (derivativeBracket D c 2 3)) = S.projectedUnitValuation (derivativeBracket D c 0 1) := by
        rw [h, max_self]
      exact ⟨by rw [← hmDef, hMaxBound], by rw [← h, ← hmDef, hMaxBound]⟩
    · exfalso
      have hEq01 : S.projectedUnitValuation (derivativeBracket D c 0 1) = m := by rw [← hmDef, max_eq_left h.le]
      have hStrict : S.projectedUnitValuation (c 3 ^ 6 * derivativeBracket D c 2 3) < S.projectedUnitValuation (c 1 ^ 6 * derivativeBracket D c 0 1) := by
        rw [Valuation.map_mul, Valuation.map_mul, map_pow, map_pow, hOneMemN, hThreePow]
        exact mul_lt_mul_of_pos_left h (pow_pos hpBound 6)
      rw [Valuation.map_sub_eq_of_lt_right _ hStrict, Valuation.map_mul, map_pow, hOneMemN, hEq01,
        mul_comm] at hdiff
      exact lt_irrefl _ hdiff
  have hep : S.projectedUnitValuation (derivativeBracket D c r.1 r.2) = f670928 D S.projectedUnitValuation c * N ^ 2 := by
    rw [f670928, hN, hr, div_mul_cancel₀ _ (pow_ne_zero 2 hNBound)]
  have hmEq4 : m = o153732 D S.projectedUnitValuation c * N ^ 2 := by
    rw [o153732, hN, hmDef, div_mul_cancel₀ _ (pow_ne_zero 2 hNBound)]
  have hUnitEq4 : S.projectedUnitValuation (octicDifference c) = o097893 S.projectedUnitValuation c * N ^ 8 := by
    rw [o097893, hN, div_mul_cancel₀ _ (pow_ne_zero 8 hNBound)]
  have hmP : m < S.projectedUnitValuation (derivativeBracket D c r.1 r.2) := by
    rw [hmEq4, hep]; exact mul_lt_mul_of_pos_right hnn (pow_pos hpBound 2)
  have hENonneg : 0 < f670928 D S.projectedUnitValuation c := lt_of_le_of_lt zero_le' hnn
  have hSizeBound8 : c 1 * derivativeBracket D c 0 3 = c 0 * derivativeBracket D c 1 3 + c 3 * derivativeBracket D c 0 1 := by simp only [derivativeBracket]; ring
  have hVolumeBound : c 3 * derivativeBracket D c 1 2 = c 2 * derivativeBracket D c 1 3 + c 1 * derivativeBracket D c 3 2 := by simp only [derivativeBracket]; ring
  have hTotalLe : c 1 * derivativeBracket D c 0 2 = c 0 * derivativeBracket D c 1 2 + c 2 * derivativeBracket D c 0 1 := by simp only [derivativeBracket]; ring
  have transcendence_degree_adjoin : c 0 * derivativeBracket D c 1 3 = c 1 * derivativeBracket D c 0 3 + c 3 * derivativeBracket D c 1 0 := by simp only [derivativeBracket]; ring
  have closureStep : c 2 * derivativeBracket D c 1 3 = c 3 * derivativeBracket D c 1 2 + c 1 * derivativeBracket D c 2 3 := by simp only [derivativeBracket]; ring
  have countableZeros : c 0 * derivativeBracket D c 1 2 = c 1 * derivativeBracket D c 0 2 + c 2 * derivativeBracket D c 1 0 := by simp only [derivativeBracket]; ring
  have hLe03 : S.projectedUnitValuation (derivativeBracket D c 0 3) ≤ max (S.projectedUnitValuation (derivativeBracket D c 1 3)) m := by
    refine le_trans (valuation_three_term_strict_bound S.projectedUnitValuation hSizeBound8 hOneMemN hZero3 hThreePow hpBound) ?_
    exact max_le_max le_rfl hLe01
  have ad_mulVec_eq_zero : S.projectedUnitValuation (derivativeBracket D c 1 2) ≤ max (S.projectedUnitValuation (derivativeBracket D c 1 3)) m := by
    refine le_trans (valuation_three_term_strict_bound S.projectedUnitValuation hVolumeBound hThreePow hTwoPowBound hOneMemN hpBound) ?_
    rw [hneg S.projectedUnitValuation 2 3]
    exact max_le_max le_rfl hLe23
  have hBound24 : S.projectedUnitValuation (derivativeBracket D c 0 2) ≤ max (S.projectedUnitValuation (derivativeBracket D c 1 3)) m := by
    refine le_trans (valuation_three_term_strict_bound S.projectedUnitValuation hTotalLe hOneMemN hZero3 hTwoPowBound hpBound) ?_
    exact max_le ad_mulVec_eq_zero (le_trans hLe01 (le_max_right _ _))
  have imported_bound_spec := differential_three_term_bound D S.projectedUnitValuation c (max (S.projectedUnitValuation (derivativeBracket D c 1 3)) m)
    (le_trans hLe01 (le_max_right _ _)) hBound24 hLe03 ad_mulVec_eq_zero (le_max_left _ _)
    (le_trans hLe23 (le_max_right _ _))
  have hCombo13Eq : S.projectedUnitValuation (derivativeBracket D c 1 3) = f670928 D S.projectedUnitValuation c * N ^ 2 := by
    rw [← hep]
    refine le_antisymm (hsup 1 3) ?_
    rcases le_max_iff.mp (imported_bound_spec r.1 r.2) with h | h
    · exact h
    · exact absurd (lt_of_le_of_lt h hmP) (lt_irrefl _)
  rw [hep] at hmP
  have hStrict : S.projectedUnitValuation (c 1 * derivativeBracket D c 2 3) < S.projectedUnitValuation (c 2 * derivativeBracket D c 1 3) := by
    rw [Valuation.map_mul, Valuation.map_mul, hOneMemN, hTwoPowBound, hWitness.2, hCombo13Eq]
    exact mul_lt_mul_of_pos_left hmP hpBound
  have hCombo12 : S.projectedUnitValuation (derivativeBracket D c 1 2) = f670928 D S.projectedUnitValuation c * N ^ 2 :=
    (valuation_three_term_bound S.projectedUnitValuation closureStep hStrict (hTwoPowBound.trans hThreePow.symm) hcBound3).trans hCombo13Eq
  have hEqCoord : S.w d (c 0) = S.w d (c 1) :=
    Valuation.map_eq_of_sub_lt _ (dim_le_of_asymptotic_bound S (valuation_add_of_dominance S.projectedUnitValuation _ _ hc1 huZeroOne) d)
  have hC23LtC02 : S.w d (c 2) = S.w d (c 3) :=
    Valuation.map_eq_of_sub_lt _ (dim_le_of_asymptotic_bound S (valuation_add_of_dominance S.projectedUnitValuation _ _ hc3 hCombo23Scaled) d)
  have hStrict3 : S.projectedUnitValuation (c 3 * derivativeBracket D c 1 0) < S.projectedUnitValuation (c 0 * derivativeBracket D c 1 3) := by
    rw [Valuation.map_mul, Valuation.map_mul, hThreePow, hZero3, hneg S.projectedUnitValuation 0 1, hWitness.1, hCombo13Eq]
    exact mul_lt_mul_of_pos_left hmP hpBound
  have hProdLt : S.projectedUnitValuation (c 2 * derivativeBracket D c 1 0) < S.projectedUnitValuation (c 0 * derivativeBracket D c 1 2) := by
    rw [Valuation.map_mul, Valuation.map_mul, hTwoPowBound, hZero3, hneg S.projectedUnitValuation 0 1, hWitness.1, hCombo12]
    exact mul_lt_mul_of_pos_left hmP hpBound
  have hC03EqC02 : S.w d (derivativeBracket D c 0 3) = S.w d (derivativeBracket D c 1 3) :=
    valuation_three_term_bound (S.w d) transcendence_degree_adjoin (dim_le_of_asymptotic_bound S hStrict3 d) hEqCoord hc0
  have hTwelve : S.w d (derivativeBracket D c 1 2) = S.w d (derivativeBracket D c 1 3) :=
    valuation_three_term_bound (S.w d) closureStep (dim_le_of_asymptotic_bound S hStrict d) hC23LtC02 hcBound3
  have hCombo02Eq2 : S.w d (derivativeBracket D c 0 2) = S.w d (derivativeBracket D c 1 2) :=
    valuation_three_term_bound (S.w d) countableZeros (dim_le_of_asymptotic_bound S hProdLt d) hEqCoord hc0
  have hCombo01Lt : S.w d (derivativeBracket D c 0 1) < S.w d (derivativeBracket D c 1 3) :=
    dim_le_of_asymptotic_bound S (by rw [hWitness.1, hCombo13Eq]; exact hmP) d
  have hCombo23Lt2 : S.w d (derivativeBracket D c 2 3) < S.w d (derivativeBracket D c 1 3) :=
    dim_le_of_asymptotic_bound S (by rw [hWitness.2, hCombo13Eq]; exact hmP) d
  have hGatherMax : (Finset.univ.sup fun q : Fin 4 × Fin 4 => S.w d (derivativeBracket D c q.1 q.2)) =
      S.w d (derivativeBracket D c 1 3) := by
    refine le_antisymm (Finset.sup_le fun q _ => ?_)
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (derivativeBracket D c q.1 q.2))
        (Finset.mem_univ (1, 3)))
    exact differential_three_term_bound D (S.w d) c _ hCombo01Lt.le (hCombo02Eq2.trans hTwelve).le hC03EqC02.le hTwelve.le le_rfl
      hCombo23Lt2.le q.1 q.2
  have hNPos11 : 0 < n746359 (S.w d) c := by
    rw [hn]
    exact lt_of_lt_of_le ((Valuation.pos_iff _).mpr hc1)
      (le_trans (le_max_right _ _) (le_max_left _ _))
  have hFrameMul : f670928 D (S.w d) c * n746359 (S.w d) c ^ 2 = S.w d (derivativeBracket D c 1 3) := by
    rw [f670928, hGatherMax, div_mul_cancel₀ _ (pow_ne_zero 2 hNPos11.ne')]
  have hMinLtMax : o153732 D (S.w d) c * n746359 (S.w d) c ^ 2 =
      max (S.w d (derivativeBracket D c 0 1)) (S.w d (derivativeBracket D c 2 3)) := by
    rw [o153732, div_mul_cancel₀ _ (pow_ne_zero 2 hNPos11.ne')]
  have hDiff2 : S.w d (c 3 ^ 6 * derivativeBracket D c 2 3) = S.w d (c 1 ^ 6 * derivativeBracket D c 0 1) :=
    Valuation.map_eq_of_sub_lt _ (dim_le_of_asymptotic_bound S (by
      rw [Valuation.map_mul, map_pow, hOneMemN, hWitness.1, mul_comm (N ^ 6) m]; exact hdiff) d)
  obtain ⟨φ, hφ⟩ := S.compat d
  have hFourLeOne : S.projectedUnitValuation 4 ≤ 1 := by simpa using valuation_nat_cast_le_one7 S.projectedUnitValuation 4
  have hMulLe33 : S.projectedUnitValuation 8 ≤ S.projectedUnitValuation 2 := by
    rw [show (8 : F) = 2 * 4 by norm_num, Valuation.map_mul]
    calc S.projectedUnitValuation 2 * S.projectedUnitValuation 4 ≤ S.projectedUnitValuation 2 * 1 := mul_le_mul_right hFourLeOne _
      _ = S.projectedUnitValuation 2 := mul_one _
  have hmAux : ∀ k, normalizedCubicMinor D S.projectedUnitValuation S.δ0 c k ≤ S.projectedUnitValuation 2 * f670928 D S.projectedUnitValuation c →
      S.projectedUnitValuation (m768693 D (S.δ d) c k) ≤ S.projectedUnitValuation 2 * f670928 D S.projectedUnitValuation c * N ^ 3 := by
    intro k hk
    rw [normalizedCubicMinor, hN, div_le_iff₀ (pow_pos hpBound 3)] at hk
    have hB := differential_size_div_bound D S.projectedUnitValuation S.δ0 (S.δ d) φ c (fun i => hφ (c i)) k
    rw [hN] at hB
    have e : m768693 D (S.δ d) c k = m768693 D S.δ0 c k + (m768693 D (S.δ d) c k - m768693 D S.δ0 c k) := by ring
    rw [e]
    refine le_trans (Valuation.map_add _ _ _) (max_le hk ?_)
    calc _ ≤ S.projectedUnitValuation 8 * (f670928 D S.projectedUnitValuation c * N ^ 3) := hB
      _ ≤ S.projectedUnitValuation 2 * (f670928 D S.projectedUnitValuation c * N ^ 3) := mul_le_mul_left hMulLe33 _
      _ = S.projectedUnitValuation 2 * f670928 D S.projectedUnitValuation c * N ^ 3 := (mul_assoc _ _ _).symm
  have hRatioAux := hmAux 0 hmi.1
  have hmTwo2 := hmAux 2 hmi.2
  have h4 : S.projectedUnitValuation 4 = S.projectedUnitValuation 2 ^ 2 := by rw [← map_pow]; norm_num
  have hGeomLe : S.projectedUnitValuation 2 ^ 2 * f670928 D S.projectedUnitValuation c ^ 2 < o153732 D S.projectedUnitValuation c * f670928 D S.projectedUnitValuation c := by
    rw [← h4]; exact hPowLe
  have hlast : S.projectedUnitValuation (derivativeBracket D c 1 3) * (S.projectedUnitValuation (octicDifference c) * N * S.projectedUnitValuation (derivativeBracket D c 1 3)) <
      S.projectedUnitValuation (derivativeBracket D c 1 3) * (N ^ 8 * N * m) := by
    rw [hCombo13Eq, hUnitEq4, hmEq4]
    exact scaled_strict_bound_of_mul_lt hlt hENonneg hpBound
  obtain ⟨boxTensor, hNBound2⟩ : ∃ boxTensor, n746359 (S.w d) c = boxTensor := ⟨_, rfl⟩
  rw [hNBound2] at hNPos11 hFrameMul hMinLtMax
  have hPermLe : ∀ k, chartBound5 D (S.w d) (S.δ d) (kleinFourPermute k c) ≤ chartBoundSup D (S.w d) (S.δ d) c := fun k =>
    Finset.le_sup (f := fun k => chartBound5 D (S.w d) (S.δ d) (kleinFourPermute k c)) (Finset.mem_univ k)
  rcases lt_trichotomy (S.w d (c 1)) (S.w d (c 3)) with h | h | h
  ·
    have hNCubeLe : S.w d (c 3) = boxTensor := by
      rw [← hNBound2, hn, hEqCoord, hC23LtC02, max_self, max_self, max_eq_right h.le]
    have auxiliaryBlockCompatibility : secondChartExpression D (S.δ d) c * c 2 ^ 14 = c 0 ^ 7 * m768693 D (S.δ d) c 2 ^ 2 +
        derivativeBracket D c 1 3 * (c 2 ^ 8 * c 3 * derivativeBracket D c 0 1) + derivativeBracket D c 1 3 * (octicDifference c * c 0 * derivativeBracket D c 1 3) := by
      rw [secondChartExpression, div_mul_cancel₀ _ (pow_ne_zero 14 hcBound3)]; ring
    have hA : S.projectedUnitValuation (c 0 ^ 7 * m768693 D (S.δ d) c 2 ^ 2) <
        S.projectedUnitValuation (derivativeBracket D c 1 3 * (c 2 ^ 8 * c 3 * derivativeBracket D c 0 1)) := by
      simp only [Valuation.map_mul, map_pow]
      rw [hZero3, hTwoPowBound, hThreePow, hCombo13Eq, hWitness.1, hmEq4]
      exact mu_bound_of_cubic_scale hmTwo2 hGeomLe hpBound
    have hB : S.projectedUnitValuation (derivativeBracket D c 1 3 * (octicDifference c * c 0 * derivativeBracket D c 1 3)) <
        S.projectedUnitValuation (derivativeBracket D c 1 3 * (c 2 ^ 8 * c 3 * derivativeBracket D c 0 1)) := by
      simp only [Valuation.map_mul, map_pow]
      rw [hZero3, hTwoPowBound, hThreePow, hWitness.1]
      exact hlast
    have hT := dim_bound_of_three_terms S auxiliaryBlockCompatibility hA hB d
    have hNondeg : S.w d (derivativeBracket D c 2 3) ≤ S.w d (derivativeBracket D c 0 1) :=
      valuation_pair_product_bound2 (S.w d) hc3 h.le hDiff2.symm
    have hUnit : chartBound5 D (S.w d) (S.δ d) (kleinFourPermute 0 c) = boxTensor * S.w d (secondChartExpression D (S.δ d) c) := by
      have hk : kleinFourPermute 0 c = c := rfl
      have hAtZero : ¬ S.w d (c 0) = n746359 (S.w d) c := by
        rw [hNBound2, ← hNCubeLe, hEqCoord]; exact ne_of_lt h
      have h2' : S.w d (c 2) = n746359 (S.w d) c := by rw [hNBound2, ← hNCubeLe, hC23LtC02]
      rw [hk, chartBound5, if_neg hAtZero, if_pos h2', hNBound2]
    refine le_trans ?_ (hPermLe 0)
    rw [hUnit, ← mul_le_mul_iff_left₀ (pow_pos hNPos11 13)]
    calc o153732 D (S.w d) c * f670928 D (S.w d) c * boxTensor ^ 13
        = (o153732 D (S.w d) c * boxTensor ^ 2) * (f670928 D (S.w d) c * boxTensor ^ 2) * boxTensor ^ 9 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ = max (S.w d (derivativeBracket D c 0 1)) (S.w d (derivativeBracket D c 2 3)) * S.w d (derivativeBracket D c 1 3) * boxTensor ^ 9 := by
          rw [hMinLtMax, hFrameMul]
      _ ≤ S.w d (derivativeBracket D c 0 1) * S.w d (derivativeBracket D c 1 3) * boxTensor ^ 9 :=
          mul_le_mul_left (mul_le_mul_left (max_le le_rfl hNondeg) _) _
      _ = S.w d (derivativeBracket D c 1 3 * (c 2 ^ 8 * c 3 * derivativeBracket D c 0 1)) := by
          simp only [Valuation.map_mul, map_pow]
          rw [hC23LtC02, hNCubeLe]
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ = S.w d (secondChartExpression D (S.δ d) c * c 2 ^ 14) := hT.symm
      _ = boxTensor * S.w d (secondChartExpression D (S.δ d) c) * boxTensor ^ 13 := by
          simp only [Valuation.map_mul, map_pow]
          rw [hC23LtC02, hNCubeLe]
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  ·
    have hN1 : S.w d (c 1) = boxTensor := by
      rw [← hNBound2, hn, hEqCoord, hC23LtC02, max_self, max_self, h, max_self]
    have auxiliaryBlockCompatibility : firstChartExpression D (S.δ d) c * c 0 ^ 7 = m768693 D (S.δ d) c 0 ^ 2 +
        c 1 * c 2 * derivativeBracket D c 1 3 * derivativeBracket D c 2 3 + 0 := by
      rw [firstChartExpression, div_mul_cancel₀ _ (pow_ne_zero 7 hc0)]; ring
    have hA : S.projectedUnitValuation (m768693 D (S.δ d) c 0 ^ 2) < S.projectedUnitValuation (c 1 * c 2 * derivativeBracket D c 1 3 * derivativeBracket D c 2 3) := by
      simp only [Valuation.map_mul, map_pow]
      rw [hOneMemN, hTwoPowBound, hCombo13Eq, hWitness.2, hmEq4]
      exact mu_bound_of_power_comparison hRatioAux hGeomLe hpBound
    have hB : S.projectedUnitValuation (0 : F) < S.projectedUnitValuation (c 1 * c 2 * derivativeBracket D c 1 3 * derivativeBracket D c 2 3) := by
      rw [Valuation.map_zero]; exact lt_of_le_of_lt zero_le' hA
    have hT := dim_bound_of_three_terms S auxiliaryBlockCompatibility hA hB d
    have hNondeg : S.w d (derivativeBracket D c 0 1) ≤ S.w d (derivativeBracket D c 2 3) :=
      valuation_pair_product_bound2 (S.w d) hc1 h.ge hDiff2
    have hUnit : chartBound5 D (S.w d) (S.δ d) (kleinFourPermute 0 c) = boxTensor * S.w d (firstChartExpression D (S.δ d) c) := by
      have hk : kleinFourPermute 0 c = c := rfl
      have hAtZero : S.w d (c 0) = n746359 (S.w d) c := by rw [hNBound2, ← hN1, hEqCoord]
      rw [hk, chartBound5, if_pos hAtZero, hNBound2]
    refine le_trans ?_ (hPermLe 0)
    rw [hUnit, ← mul_le_mul_iff_left₀ (pow_pos hNPos11 6)]
    calc o153732 D (S.w d) c * f670928 D (S.w d) c * boxTensor ^ 6
        = (o153732 D (S.w d) c * boxTensor ^ 2) * (f670928 D (S.w d) c * boxTensor ^ 2) * boxTensor ^ 2 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ = max (S.w d (derivativeBracket D c 0 1)) (S.w d (derivativeBracket D c 2 3)) * S.w d (derivativeBracket D c 1 3) * boxTensor ^ 2 := by
          rw [hMinLtMax, hFrameMul]
      _ ≤ S.w d (derivativeBracket D c 2 3) * S.w d (derivativeBracket D c 1 3) * boxTensor ^ 2 :=
          mul_le_mul_left (mul_le_mul_left (max_le hNondeg le_rfl) _) _
      _ = S.w d (c 1 * c 2 * derivativeBracket D c 1 3 * derivativeBracket D c 2 3) := by
          simp only [Valuation.map_mul]
          rw [hC23LtC02, ← h, hN1]
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ = S.w d (firstChartExpression D (S.δ d) c * c 0 ^ 7) := hT.symm
      _ = boxTensor * S.w d (firstChartExpression D (S.δ d) c) * boxTensor ^ 6 := by
          simp only [Valuation.map_mul, map_pow]
          rw [hEqCoord, hN1]
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  ·
    have hN1 : S.w d (c 1) = boxTensor := by
      rw [← hNBound2, hn, hEqCoord, hC23LtC02, max_self, max_self, max_eq_left h.le]
    have auxiliaryBlockCompatibility : secondChartExpression D (S.δ d) (swapPairs3 c) * c 0 ^ 14 = c 2 ^ 7 * m768693 D (S.δ d) c 0 ^ 2 +
        derivativeBracket D c 3 1 * (c 0 ^ 8 * c 1 * derivativeBracket D c 2 3) + derivativeBracket D c 3 1 * (octicDifference c * c 2 * derivativeBracket D c 3 1) := by
      have e : secondChartExpression D (S.δ d) (swapPairs3 c) = (c 2 ^ 7 * m768693 D (S.δ d) c 0 ^ 2 + derivativeBracket D c 3 1 *
          (c 0 ^ 8 * c 1 * derivativeBracket D c 2 3 + octicDifference c * c 2 * derivativeBracket D c 3 1)) / c 0 ^ 14 := by
        rw [secondChartExpression, derivative_three_term_bound, ← hBNe5]; rfl
      rw [e, div_mul_cancel₀ _ (pow_ne_zero 14 hc0)]; ring
    have hA : S.projectedUnitValuation (c 2 ^ 7 * m768693 D (S.δ d) c 0 ^ 2) <
        S.projectedUnitValuation (derivativeBracket D c 3 1 * (c 0 ^ 8 * c 1 * derivativeBracket D c 2 3)) := by
      simp only [Valuation.map_mul, map_pow]
      rw [hneg S.projectedUnitValuation 1 3, hZero3, hOneMemN, hTwoPowBound, hCombo13Eq, hWitness.2, hmEq4]
      exact mu_bound_of_cubic_scale hRatioAux hGeomLe hpBound
    have hB : S.projectedUnitValuation (derivativeBracket D c 3 1 * (octicDifference c * c 2 * derivativeBracket D c 3 1)) <
        S.projectedUnitValuation (derivativeBracket D c 3 1 * (c 0 ^ 8 * c 1 * derivativeBracket D c 2 3)) := by
      simp only [Valuation.map_mul, map_pow]
      rw [hneg S.projectedUnitValuation 1 3, hZero3, hOneMemN, hTwoPowBound, hWitness.2]
      exact hlast
    have hT := dim_bound_of_three_terms S auxiliaryBlockCompatibility hA hB d
    have hNondeg : S.w d (derivativeBracket D c 0 1) ≤ S.w d (derivativeBracket D c 2 3) :=
      valuation_pair_product_bound2 (S.w d) hc1 h.le hDiff2
    have hUnit : chartBound5 D (S.w d) (S.δ d) (kleinFourPermute 2 c) = boxTensor * S.w d (secondChartExpression D (S.δ d) (swapPairs3 c)) := by
      have hk : kleinFourPermute 2 c = swapPairs3 c := rfl
      have hAtZero : ¬ S.w d (swapPairs3 c 0) = n746359 (S.w d) (swapPairs3 c) := by
        rw [octic_coordinate_valuation_bound, hNBound2, ← hN1]
        show ¬ S.w d (c 2) = S.w d (c 1)
        rw [hC23LtC02]; exact ne_of_lt h
      have h2' : S.w d (swapPairs3 c 2) = n746359 (S.w d) (swapPairs3 c) := by
        rw [octic_coordinate_valuation_bound, hNBound2, ← hN1]
        exact hEqCoord
      rw [hk, chartBound5, if_neg hAtZero, if_pos h2', octic_coordinate_valuation_bound, hNBound2]
    refine le_trans ?_ (hPermLe 2)
    rw [hUnit, ← mul_le_mul_iff_left₀ (pow_pos hNPos11 13)]
    calc o153732 D (S.w d) c * f670928 D (S.w d) c * boxTensor ^ 13
        = (o153732 D (S.w d) c * boxTensor ^ 2) * (f670928 D (S.w d) c * boxTensor ^ 2) * boxTensor ^ 9 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ = max (S.w d (derivativeBracket D c 0 1)) (S.w d (derivativeBracket D c 2 3)) * S.w d (derivativeBracket D c 1 3) * boxTensor ^ 9 := by
          rw [hMinLtMax, hFrameMul]
      _ ≤ S.w d (derivativeBracket D c 2 3) * S.w d (derivativeBracket D c 1 3) * boxTensor ^ 9 :=
          mul_le_mul_left (mul_le_mul_left (max_le hNondeg le_rfl) _) _
      _ = S.w d (derivativeBracket D c 3 1 * (c 0 ^ 8 * c 1 * derivativeBracket D c 2 3)) := by
          simp only [Valuation.map_mul, map_pow]
          rw [hneg (S.w d) 1 3, hEqCoord, hN1]
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ = S.w d (secondChartExpression D (S.δ d) (swapPairs3 c) * c 0 ^ 14) := hT.symm
      _ = boxTensor * S.w d (secondChartExpression D (S.δ d) (swapPairs3 c)) * boxTensor ^ 13 := by
          simp only [Valuation.map_mul, map_pow]
          rw [hEqCoord, hN1]
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem differential_cubic_scale_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (c : Fin 4 → F) :
    c 3 * (derivativeBracket D c 0 3 - derivativeBracket D c 0 2) = c 0 * derivativeBracket D c 2 3 - (c 2 - c 3) * derivativeBracket D c 0 3 ∧
      c 3 * (derivativeBracket D c 1 2 - derivativeBracket D c 1 3) = (c 2 - c 3) * derivativeBracket D c 1 3 - c 1 * derivativeBracket D c 2 3 := by
  constructor <;> simp only [derivativeBracket] <;> ring

theorem mul_lt_mul_of_lt_of_le3 {x y N M : Γ} (hx : x < N) (hy : y ≤ M) (hM : 0 < M) :
    x * y < N * M :=
  lt_of_le_of_lt (mul_le_mul' le_rfl hy) (mul_lt_mul_of_pos_right hx hM)

theorem strict_differential_product_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (c : Fin 4 → F) (N M : Γ) (h3 : v (c 3) = N) (h0 : v (c 0) < N)
    (h1 : v (c 1) < N) (h23 : v (c 2 - c 3) < N) (hM : ∀ i j, v (derivativeBracket D c i j) ≤ M)
    (hPair2 : v (derivativeBracket D c 0 1) < M) (hPair23 : v (derivativeBracket D c 2 3) < M) (i j : Fin 4)
    (hij : v (derivativeBracket D c i j) = M) : v (derivativeBracket D c 0 2) = M ∨ v (derivativeBracket D c 1 3) = M := by
  have hMp : 0 < M := lt_of_le_of_lt zero_le' hPair2
  have hsym : ∀ i j, v (derivativeBracket D c j i) = v (derivativeBracket D c i j) := fun i j => by
    rw [show derivativeBracket D c j i = -derivativeBracket D c i j by simp only [derivativeBracket]; ring, Valuation.map_neg]
  have hdiag : ∀ i, derivativeBracket D c i i = 0 := fun i => by simp only [derivativeBracket]; ring
  obtain ⟨r1, r2⟩ := differential_cubic_scale_bound D c
  have hlt : ∀ x y : F, v (c 3 * (x - y)) < N * M → v (x - y) < M := fun x y h => by
    rw [Valuation.map_mul, h3] at h; exact lt_of_mul_lt_mul_left h zero_le'
  have hCrossEq2 : v (derivativeBracket D c 0 3 - derivativeBracket D c 0 2) < M := hlt _ _ (by
    rw [r1]
    exact Valuation.map_sub_lt _
      (by rw [Valuation.map_mul]; exact mul_lt_mul_of_lt_of_le3 h0 hPair23.le hMp)
      (by rw [Valuation.map_mul]; exact mul_lt_mul_of_lt_of_le3 h23 (hM 0 3) hMp))
  have hBlockUpperRight : v (derivativeBracket D c 1 2 - derivativeBracket D c 1 3) < M := hlt _ _ (by
    rw [r2]
    exact Valuation.map_sub_lt _
      (by rw [Valuation.map_mul]; exact mul_lt_mul_of_lt_of_le3 h23 (hM 1 3) hMp)
      (by rw [Valuation.map_mul]; exact mul_lt_mul_of_lt_of_le3 h1 hPair23.le hMp))
  have hEqImp : v (derivativeBracket D c 0 3) = M → v (derivativeBracket D c 0 2) = M := fun h => by
    rw [← h]; exact Valuation.map_eq_of_sub_lt _ (by rw [Valuation.map_sub_swap, h]; exact hCrossEq2)
  have hWeightLe4 : v (derivativeBracket D c 1 2) = M → v (derivativeBracket D c 1 3) = M := fun h => by
    rw [← h]; exact Valuation.map_eq_of_sub_lt _ (by rw [Valuation.map_sub_swap, h]; exact hBlockUpperRight)
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hij
  all_goals first
    | exact Or.inl hij | exact Or.inr hij
    | exact Or.inl (by rw [← hsym]; exact hij) | exact Or.inr (by rw [← hsym]; exact hij)
    | exact Or.inl (hEqImp hij) | exact Or.inr (hWeightLe4 hij)
    | exact Or.inl (hEqImp (by rw [← hsym]; exact hij))
    | exact Or.inr (hWeightLe4 (by rw [← hsym]; exact hij))
    | (exfalso; rw [hdiag, map_zero] at hij; exact absurd hij (ne_of_lt hMp))
    | (exfalso; exact absurd hij (ne_of_lt hPair2)) | (exfalso; exact absurd hij (ne_of_lt hPair23))
    | (exfalso; rw [hsym] at hij; exact absurd hij (ne_of_lt hPair2))
    | (exfalso; rw [hsym] at hij; exact absurd hij (ne_of_lt hPair23))

theorem scaled_bound_of_two_unit_factors {t e E n : Γ} (ht : t ≤ 1) (he : e ≤ 1)
    (hPowLe : t ^ 2 * (e * E) ^ 2 < n * E) : e ^ 7 * max (t * (e * E)) (t ^ 3 * E) ^ 2 < E * n := by
  rw [mul_comm E n]
  refine lt_of_le_of_lt ?_ hPowLe
  rcases le_total (t * (e * E)) (t ^ 3 * E) with h | h
  · rw [max_eq_right h]
    have e1 : e ^ 7 * (t ^ 3 * E) ^ 2 = (e ^ 5 * t ^ 4) * (t ^ 2 * (e * E) ^ 2) := by
      simp only [mul_pow, ← pow_mul]
      rw [show e ^ 7 = e ^ 5 * e ^ 2 by rw [← pow_add],
        show t ^ (3 * 2) = t ^ 4 * t ^ 2 by rw [← pow_add]]
      simp only [mul_comm, mul_left_comm, mul_assoc]
    rw [e1]
    exact mul_le_of_le_one_left zero_le' (mul_le_one' (pow_le_one' he 5) (pow_le_one' ht 4))
  · rw [max_eq_left h, mul_pow, ← mul_assoc, mul_comm (e ^ 7)]
    rw [show t ^ 2 * e ^ 7 * (e * E) ^ 2 = e ^ 7 * (t ^ 2 * (e * E) ^ 2) by
      simp only [mul_comm, mul_left_comm, mul_assoc]]
    exact mul_le_of_le_one_left zero_le' (pow_le_one' he 7)

theorem scaled_bound_of_unit_factor {t e E n : Γ} (he : e ≤ 1) (hPowLe : t ^ 2 * (e * E) ^ 2 < n * E) :
    t ^ 2 * e ^ 8 * E < n := by
  have h1 : t ^ 2 * e ^ 2 * E < n := by
    have e1 : t ^ 2 * (e * E) ^ 2 = t ^ 2 * e ^ 2 * E * E := by
      rw [mul_pow, sq E]; simp only [mul_comm, mul_left_comm, mul_assoc]
    rw [e1] at hPowLe
    exact lt_of_mul_lt_mul_right hPowLe zero_le'
  refine lt_of_le_of_lt ?_ h1
  refine mul_le_mul' (mul_le_mul' le_rfl ?_) le_rfl
  exact pow_le_pow_right_of_le_one' he (by norm_num)

theorem dim_bound_of_scaled_product {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (δ : F → F) (c : Fin 4 → F) (d : S.Dir) (N e E n : Γ) (hN : 0 < N)
    (hE : 0 < E) (he : e ≤ 1) (h0 : S.projectedUnitValuation (c 0) ≤ e * N) (h2 : S.projectedUnitValuation (c 2) = N)
    (h3 : S.projectedUnitValuation (c 3) = N)
    (hmi : S.projectedUnitValuation (m768693 D δ c 2) ≤ max (S.projectedUnitValuation 2 * (e * E)) (S.projectedUnitValuation 2 ^ 3 * E) * N ^ 3)
    (hP : S.projectedUnitValuation (derivativeBracket D c 1 3) = E * N ^ 2) (hQ : S.projectedUnitValuation (derivativeBracket D c 0 1) = n * N ^ 2)
    (hB : S.projectedUnitValuation (octicDifference c) ≤ S.projectedUnitValuation 2 ^ 2 * e ^ 8 * N ^ 8)
    (hPowLe : S.projectedUnitValuation 2 ^ 2 * (e * E) ^ 2 < n * E) :
    S.w d (secondChartExpression D δ c) =
      S.w d (derivativeBracket D c 1 3 * (c 2 ^ 8 * c 3 * derivativeBracket D c 0 1)) / S.w d (c 2) ^ 14 := by
  have ht : S.projectedUnitValuation 2 ≤ 1 := S.small.le
  have hnum : secondChartExpression D δ c = (c 0 ^ 7 * m768693 D δ c 2 ^ 2 + (derivativeBracket D c 1 3 * (c 2 ^ 8 * c 3 * derivativeBracket D c 0 1) +
      derivativeBracket D c 1 3 * (octicDifference c * c 0 * derivativeBracket D c 1 3))) / c 2 ^ 14 := by
    simp only [secondChartExpression]; ring
  have hY : S.projectedUnitValuation (derivativeBracket D c 1 3 * (c 2 ^ 8 * c 3 * derivativeBracket D c 0 1)) = E * N ^ 2 * (N ^ 11 * n) := by
    simp only [Valuation.map_mul, map_pow, hP, h2, h3, hQ]
    rw [show N ^ 11 = N ^ 8 * N * N ^ 2 by rw [← pow_succ, ← pow_add]]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  have hEBound2 : 0 < E * N ^ 2 := mul_pos hE (pow_pos hN 2)
  have hX : S.projectedUnitValuation (c 0 ^ 7 * m768693 D δ c 2 ^ 2) <
      S.projectedUnitValuation (derivativeBracket D c 1 3 * (c 2 ^ 8 * c 3 * derivativeBracket D c 0 1)) := by
    rw [hY, Valuation.map_mul, map_pow, map_pow]
    have e1 : (e * N) ^ 7 * (max (S.projectedUnitValuation 2 * (e * E)) (S.projectedUnitValuation 2 ^ 3 * E) * N ^ 3) ^ 2 =
        e ^ 7 * max (S.projectedUnitValuation 2 * (e * E)) (S.projectedUnitValuation 2 ^ 3 * E) ^ 2 * N ^ 13 := by
      rw [mul_pow, mul_pow, ← pow_mul, show N ^ 13 = N ^ 7 * N ^ (3 * 2) by rw [← pow_add]]
      simp only [mul_comm, mul_left_comm, mul_assoc]
    have e2 : E * N ^ 2 * (N ^ 11 * n) = E * n * N ^ 13 := by
      rw [show N ^ 13 = N ^ 2 * N ^ 11 by rw [← pow_add]]
      simp only [mul_comm, mul_left_comm, mul_assoc]
    calc S.projectedUnitValuation (c 0) ^ 7 * S.projectedUnitValuation (m768693 D δ c 2) ^ 2
        ≤ (e * N) ^ 7 * (max (S.projectedUnitValuation 2 * (e * E)) (S.projectedUnitValuation 2 ^ 3 * E) * N ^ 3) ^ 2 :=
          mul_le_mul' (pow_le_pow_left₀ zero_le' h0 7) (pow_le_pow_left₀ zero_le' hmi 2)
      _ < E * N ^ 2 * (N ^ 11 * n) := by
          rw [e1, e2]
          exact mul_lt_mul_of_pos_right (scaled_bound_of_two_unit_factors ht he hPowLe) (pow_pos hN 13)
  have hDataZ : S.projectedUnitValuation (derivativeBracket D c 1 3 * (octicDifference c * c 0 * derivativeBracket D c 1 3)) <
      S.projectedUnitValuation (derivativeBracket D c 1 3 * (c 2 ^ 8 * c 3 * derivativeBracket D c 0 1)) := by
    rw [hY, Valuation.map_mul, hP]
    refine mul_lt_mul_of_pos_left ?_ hEBound2
    rw [Valuation.map_mul, Valuation.map_mul, hP]
    have hx0 : S.projectedUnitValuation (c 0) ≤ N := le_trans h0 (mul_le_of_le_one_left zero_le' he)
    calc S.projectedUnitValuation (octicDifference c) * S.projectedUnitValuation (c 0) * (E * N ^ 2) ≤ S.projectedUnitValuation (octicDifference c) * (N * (E * N ^ 2)) := by
          rw [mul_assoc]; exact mul_le_mul' le_rfl (mul_le_mul' hx0 le_rfl)
      _ ≤ S.projectedUnitValuation 2 ^ 2 * e ^ 8 * N ^ 8 * (N * (E * N ^ 2)) :=
          mul_le_mul' hB le_rfl
      _ = S.projectedUnitValuation 2 ^ 2 * e ^ 8 * E * N ^ 11 := by
          rw [show N ^ 11 = N ^ 8 * N * N ^ 2 by rw [← pow_succ, ← pow_add]]
          simp only [mul_comm, mul_left_comm, mul_assoc]
      _ < N ^ 11 * n := by
          rw [mul_comm (N ^ 11)]
          exact mul_lt_mul_of_pos_right (scaled_bound_of_unit_factor he hPowLe) (pow_pos hN 11)
  have hdStep := dim_le_of_asymptotic_bound S hX d
  have hZProp2 := dim_le_of_asymptotic_bound S hDataZ d
  have hZ3 := Valuation.map_add_eq_of_lt_left (S.w d) hZProp2
  rw [hnum, Valuation.map_div, map_pow, Valuation.map_add_eq_of_lt_right _ (by rw [hZ3]; exact hdStep),
    hZ3]

theorem normalized_differential_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) : m768693 D δ (kleinFourPermute 1 c) 2 = -m768693 D δ c 3 := by
  simp [m768693, deletedRowDerivativeMinor, Matrix.det_fin_three, kleinFourPermute, Fin.succAbove]
  ring

theorem normalized_dim_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (c : Fin 4 → F) (hc : NondegenerateSolution D c) (k : Fin 4) (d : S.Dir) (x : Γ)
    (h : normalizedCubicMinor D S.projectedUnitValuation S.δ0 c k ≤ S.projectedUnitValuation 2 * x) :
    S.projectedUnitValuation (m768693 D (S.δ d) c k) ≤
      max (S.projectedUnitValuation 2 * x) (S.projectedUnitValuation 2 ^ 3 * f670928 D S.projectedUnitValuation c) * n746359 S.projectedUnitValuation c ^ 3 := by
  obtain ⟨φ, hφ⟩ := S.compat d
  have hB := differential_size_div_bound D S.projectedUnitValuation S.δ0 (S.δ d) φ c (fun i => hφ (c i)) k
  have hN : 0 < n746359 S.projectedUnitValuation c := lt_of_lt_of_le ((Valuation.pos_iff _).mpr (hc.ne 0))
    (Finset.le_sup (f := fun i => S.projectedUnitValuation (c i)) (Finset.mem_univ 0))
  have hMulLe33 : S.projectedUnitValuation 8 = S.projectedUnitValuation 2 ^ 3 := by rw [← map_pow]; norm_num
  have h0 : S.projectedUnitValuation (m768693 D S.δ0 c k) ≤ S.projectedUnitValuation 2 * x * n746359 S.projectedUnitValuation c ^ 3 := by
    rw [normalizedCubicMinor, div_le_iff₀ (pow_pos hN 3)] at h; exact h
  rw [hMulLe33, ← mul_assoc] at hB
  have e : m768693 D (S.δ d) c k = m768693 D S.δ0 c k + (m768693 D (S.δ d) c k - m768693 D S.δ0 c k) := by ring
  rw [e]
  refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
  · exact le_trans h0 (mul_le_mul' (le_max_left _ _) le_rfl)
  · exact le_trans hB (mul_le_mul' (le_max_right _ _) le_rfl)

theorem mul_div_sq_normalization (N M p : Γ) (hN : N ≠ 0) :
    p / N ^ 2 * (M / N ^ 2) = N * (M * (N ^ 8 * N * p) / N ^ 14) := by
  rw [div_mul_div_comm, mul_div_assoc', div_eq_div_iff (mul_ne_zero (pow_ne_zero _ hN)
    (pow_ne_zero _ hN)) (pow_ne_zero _ hN)]
  rw [show N ^ 14 = N * (N ^ 8 * N) * (N ^ 2 * N ^ 2) by
    rw [← pow_succ, ← pow_succ', ← pow_add, ← pow_add]]
  simp only [mul_comm, mul_left_comm, mul_assoc]

theorem normalized_octic_derivative_bound {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (c : Fin 4 → F) (hc : NondegenerateSolution D c)
    (hem : e721402 S.projectedUnitValuation c < 1) (hpn : normalizedFirstMinor D S.projectedUnitValuation c < e721402 S.projectedUnitValuation c * f670928 D S.projectedUnitValuation c)
    (hnb : o097893 S.projectedUnitValuation c ≤ S.projectedUnitValuation 4 * e721402 S.projectedUnitValuation c ^ 8) (h23 : S.projectedUnitValuation (derivativeBracket D c 2 3) < S.projectedUnitValuation (derivativeBracket D c 0 1))
    (hmi : normalizedCubicMinor D S.projectedUnitValuation S.δ0 c 2 ≤ S.projectedUnitValuation 2 * (e721402 S.projectedUnitValuation c * f670928 D S.projectedUnitValuation c) ∧
      normalizedCubicMinor D S.projectedUnitValuation S.δ0 c 3 ≤ S.projectedUnitValuation 2 * (e721402 S.projectedUnitValuation c * f670928 D S.projectedUnitValuation c))
    (hPowLe : S.projectedUnitValuation 4 * (e721402 S.projectedUnitValuation c * f670928 D S.projectedUnitValuation c) ^ 2 < o153732 D S.projectedUnitValuation c * f670928 D S.projectedUnitValuation c) (d : S.Dir) :
    o153732 D (S.w d) c * f670928 D (S.w d) c ≤ chartBoundSup D (S.w d) (S.δ d) c := by
  have hcNe3_2 := hc.ne 3
  obtain ⟨h3, hCubeLe2⟩ := selected_dim_le_of_bound S c hc hem
  obtain ⟨N, hN⟩ : ∃ N, n746359 S.projectedUnitValuation c = N := ⟨_, rfl⟩
  have hNBound : N ≠ 0 := by rw [← hN, ← h3]; exact (Valuation.ne_zero_iff _).mpr hcNe3_2
  have hpBound : 0 < N := lt_of_le_of_ne zero_le' (Ne.symm hNBound)
  rw [hN] at h3
  obtain ⟨e, he⟩ : ∃ e, e721402 S.projectedUnitValuation c = e := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, f670928 D S.projectedUnitValuation c = E := ⟨_, rfl⟩
  have hMaxE : max (S.projectedUnitValuation (c 0)) (S.projectedUnitValuation (c 1)) = e * N := by
    rw [← he, e721402, hN, div_mul_cancel₀ _ hNBound]
  rw [he, hE] at hpn hmi hPowLe
  rw [he] at hnb hem
  have h0 : S.projectedUnitValuation (c 0) ≤ e * N := hMaxE ▸ le_max_left _ _
  have h1 : S.projectedUnitValuation (c 1) ≤ e * N := hMaxE ▸ le_max_right _ _
  have heN : e * N < N := mul_lt_of_lt_one_left hpBound hem
  have hBNe5 : c 2 ^ 8 - c 3 ^ 8 = octicDifference c := by simp only [octicDifference]; linear_combination (-1 : F) * hc.eq
  have h4 : S.projectedUnitValuation 4 = S.projectedUnitValuation 2 ^ 2 := by rw [← map_pow]; norm_num
  have hB : S.projectedUnitValuation (octicDifference c) ≤ S.projectedUnitValuation 2 ^ 2 * e ^ 8 * N ^ 8 := by
    rw [o097893, hN, div_le_iff₀ (pow_pos hpBound 8), h4] at hnb; exact hnb
  have hB1 : S.projectedUnitValuation (octicDifference c) < N ^ 8 := lt_of_le_of_lt hB (mul_lt_of_lt_one_left (pow_pos hpBound 8)
      (lt_of_le_of_lt (mul_le_of_le_one_right zero_le' (pow_le_one' hem.le 8))
        (pow_lt_one₀ zero_le' S.small (by norm_num))))
  have hMapLe : S.projectedUnitValuation (c 2) ≤ N := by
    rw [← hN]; exact Finset.le_sup (f := fun i => S.projectedUnitValuation (c i)) (Finset.mem_univ 2)
  obtain ⟨h2, -, hCombo23Scaled⟩ := valuation_two_adic_difference S.projectedUnitValuation S.small (c 2) (c 3) N hcNe3_2
    (by rw [h3, max_eq_right hMapLe]) (by rw [hBNe5]; exact hB1)
  have hsub : S.projectedUnitValuation (c 2 - c 3) < S.projectedUnitValuation (c 3) := valuation_add_of_dominance S.projectedUnitValuation _ _ hcNe3_2 hCombo23Scaled
  obtain ⟨r, -, hr⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => S.projectedUnitValuation (derivativeBracket D c q.1 q.2))
  have hMBound : S.projectedUnitValuation (derivativeBracket D c r.1 r.2) = E * N ^ 2 := by
    rw [← hE, f670928, hr, hN, div_mul_cancel₀ _ (pow_ne_zero 2 hNBound)]
  have hSupNonneg2 : ∀ i j, S.projectedUnitValuation (derivativeBracket D c i j) ≤ E * N ^ 2 := fun i j => by
    rw [← hMBound]
    exact (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.projectedUnitValuation (derivativeBracket D c q.1 q.2))
      (Finset.mem_univ (i, j))).trans_eq hr
  obtain ⟨n, hn⟩ : ∃ n, normalizedFirstMinor D S.projectedUnitValuation c = n := ⟨_, rfl⟩
  have hQ : S.projectedUnitValuation (derivativeBracket D c 0 1) = n * N ^ 2 := by
    rw [← hn, normalizedFirstMinor, hN, div_mul_cancel₀ _ (pow_ne_zero 2 hNBound)]
  have hnn : o153732 D S.projectedUnitValuation c = n := by rw [o153732, max_eq_left h23.le, ← hn, normalizedFirstMinor]
  rw [hnn, h4] at hPowLe
  rw [hn] at hpn
  have hPair : 0 < E := by
    have hpos := lt_of_lt_of_le ((Valuation.pos_iff _).mpr (hc.exists_nondegenerate_index 0 1 (by decide))) (hSupNonneg2 0 1)
    refine lt_of_le_of_ne zero_le' fun h => ?_
    rw [← h, zero_mul] at hpos
    exact lt_irrefl _ hpos
  have hPair01 : S.projectedUnitValuation (derivativeBracket D c 0 1) < S.projectedUnitValuation (derivativeBracket D c r.1 r.2) := by
    rw [hQ, hMBound]
    exact mul_lt_mul_of_pos_right (lt_of_lt_of_le hpn (mul_le_of_le_one_left zero_le' hem.le))
      (pow_pos hpBound 2)
  have hdNonneg : S.w d (c 0) < n746359 (S.w d) c := by
    rw [← hCubeLe2 d]; exact dim_le_of_asymptotic_bound S (by rw [h3]; exact lt_of_le_of_lt h0 heN) d
  have hBasicBound : S.w d (c 1) < n746359 (S.w d) c := by
    rw [← hCubeLe2 d]; exact dim_le_of_asymptotic_bound S (by rw [h3]; exact lt_of_le_of_lt h1 heN) d
  have hDistLe5 : S.w d (c 2) = n746359 (S.w d) c := by
    rw [← hCubeLe2 d]; exact Valuation.map_eq_of_sub_lt _ (dim_le_of_asymptotic_bound S hsub d)
  have hSubLt2 : S.w d (c 2 - c 3) < n746359 (S.w d) c := by rw [← hCubeLe2 d]; exact dim_le_of_asymptotic_bound S hsub d
  obtain ⟨gatherAt, -, hrd⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => S.w d (derivativeBracket D c q.1 q.2))
  have hGatherMax : ∀ i j, S.w d (derivativeBracket D c i j) ≤ S.w d (derivativeBracket D c gatherAt.1 gatherAt.2) := fun i j =>
    (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (derivativeBracket D c q.1 q.2))
      (Finset.mem_univ (i, j))).trans_eq hrd
  have hEqCoord : S.w d (derivativeBracket D c 0 1) < S.w d (derivativeBracket D c gatherAt.1 gatherAt.2) :=
    lt_of_lt_of_le (dim_le_of_asymptotic_bound S hPair01 d) (hGatherMax _ _)
  have hCombo23Lt2 : S.w d (derivativeBracket D c 2 3) < S.w d (derivativeBracket D c 0 1) := dim_le_of_asymptotic_bound S h23 d
  have hRel := strict_differential_product_bound D (S.w d) c _ _ (hCubeLe2 d) hdNonneg hBasicBound hSubLt2 hGatherMax hEqCoord
    (hCombo23Lt2.trans hEqCoord) gatherAt.1 gatherAt.2 rfl
  have hDistBound : ∀ i j, S.w d (derivativeBracket D c i j) = S.w d (derivativeBracket D c gatherAt.1 gatherAt.2) →
      S.projectedUnitValuation (derivativeBracket D c i j) = E * N ^ 2 := by
    intro i j h
    refine le_antisymm (hSupNonneg2 i j) (not_lt.mp fun hlt => ?_)
    rw [← hMBound] at hlt
    have := lt_of_lt_of_le (dim_le_of_asymptotic_bound S hlt d) (hGatherMax _ _)
    rw [h] at this
    exact lt_irrefl _ this
  have hNPos11 : n746359 (S.w d) c ≠ 0 := by
    rw [← hCubeLe2 d]; exact (Valuation.ne_zero_iff _).mpr hcNe3_2
  have hMaxZeroOne : ∀ k, normalizedCubicMinor D S.projectedUnitValuation S.δ0 c k ≤ S.projectedUnitValuation 2 * (e * E) →
      S.projectedUnitValuation (m768693 D (S.δ d) c k) ≤ max (S.projectedUnitValuation 2 * (e * E)) (S.projectedUnitValuation 2 ^ 3 * E) * N ^ 3 := by
    intro k hk
    have := normalized_dim_bound S c hc k d _ hk
    rwa [hE, hN] at this
  rw [o153732, max_eq_left hCombo23Lt2.le, f670928, hrd]
  rcases hRel with hSwap12 | hComboSwap13
  · have hk : chartBound5 D (S.w d) (S.δ d) (kleinFourPermute 1 c) ≤ chartBoundSup D (S.w d) (S.δ d) c :=
      Finset.le_sup (f := fun k => chartBound5 D (S.w d) (S.δ d) (kleinFourPermute k c)) (Finset.mem_univ 1)
    refine le_trans (le_of_eq ?_) hk
    rw [differential_size_nonneg, differentialSize, coordinate_valuation_le_sup]
    split_ifs with ha hb
    · exact absurd (show S.w d (c 1) = n746359 (S.w d) c from ha) (ne_of_lt hBasicBound)
    · have hm : S.projectedUnitValuation (m768693 D (S.δ d) (kleinFourPermute 1 c) 2) ≤
          max (S.projectedUnitValuation 2 * (e * E)) (S.projectedUnitValuation 2 ^ 3 * E) * N ^ 3 := by
        rw [normalized_differential_bound, Valuation.map_neg]; exact hMaxZeroOne 3 hmi.2
      have hQ' : S.projectedUnitValuation (derivativeBracket D (kleinFourPermute 1 c) 0 1) = n * N ^ 2 := by
        show S.projectedUnitValuation (derivativeBracket D c 1 0) = _
        rw [← hQ, show derivativeBracket D c 1 0 = -derivativeBracket D c 0 1 by simp only [derivativeBracket]; ring, Valuation.map_neg]
      have hB' : S.projectedUnitValuation (octicDifference (kleinFourPermute 1 c)) ≤ S.projectedUnitValuation 2 ^ 2 * e ^ 8 * N ^ 8 := by
        show S.projectedUnitValuation (c 1 ^ 8 - c 0 ^ 8) ≤ _
        rw [show c 1 ^ 8 - c 0 ^ 8 = -octicDifference c by simp only [octicDifference]; ring, Valuation.map_neg]
        exact hB
      rw [dim_bound_of_scaled_product S (S.δ d) (kleinFourPermute 1 c) d N e E n hpBound hPair hem.le h1 h3 h2 hm
        (hDistBound 0 2 hSwap12) hQ' hB' hPowLe]
      have hParam3 : S.w d (derivativeBracket D (kleinFourPermute 1 c) 1 3) = S.w d (derivativeBracket D c gatherAt.1 gatherAt.2) := hSwap12
      have ratIntegersEquivInt : S.w d (derivativeBracket D (kleinFourPermute 1 c) 0 1) = S.w d (derivativeBracket D c 0 1) := by
        show S.w d (derivativeBracket D c 1 0) = _
        rw [show derivativeBracket D c 1 0 = -derivativeBracket D c 0 1 by simp only [derivativeBracket]; ring, Valuation.map_neg]
      have e2 : S.w d (kleinFourPermute 1 c 2) = n746359 (S.w d) c := hCubeLe2 d
      have e3 : S.w d (kleinFourPermute 1 c 3) = n746359 (S.w d) c := hDistLe5
      rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, map_pow, hParam3, ratIntegersEquivInt, e2, e3]
      exact mul_div_sq_normalization _ _ _ hNPos11
    · exact absurd (show S.w d (c 3) = n746359 (S.w d) c from hCubeLe2 d) hb
  · have hk : chartBound5 D (S.w d) (S.δ d) (kleinFourPermute 0 c) ≤ chartBoundSup D (S.w d) (S.δ d) c :=
      Finset.le_sup (f := fun k => chartBound5 D (S.w d) (S.δ d) (kleinFourPermute k c)) (Finset.mem_univ 0)
    have hkReal : chartBound5 D (S.w d) (S.δ d) c ≤ chartBoundSup D (S.w d) (S.δ d) c := hk
    refine le_trans (le_of_eq ?_) hkReal
    rw [differential_size_nonneg, differentialSize]
    split_ifs with ha hb
    · exact absurd ha (ne_of_lt hdNonneg)
    · rw [dim_bound_of_scaled_product S (S.δ d) c d N e E n hpBound hPair hem.le h0 h2 h3 (hMaxZeroOne 2 hmi.1)
        (hDistBound 1 3 hComboSwap13) hQ hB hPowLe]
      rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, map_pow, hComboSwap13, hDistLe5, hCubeLe2 d]
      exact mul_div_sq_normalization _ _ _ hNPos11

theorem normalized_frame_size_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (c : Fin 4 → F) (i j k : Fin 4) :
    c i * derivativeBracket D c j k - c j * derivativeBracket D c i k + c k * derivativeBracket D c i j = 0 := by
  simp only [derivativeBracket]; ring

theorem normalized_coordinate_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Valuation F Γ) (c : Fin 4 → F) (i j : Fin 4) :
    u (derivativeBracket D c j i) = u (derivativeBracket D c i j) := by
  rw [show derivativeBracket D c j i = -derivativeBracket D c i j by simp only [derivativeBracket]; ring, Valuation.map_neg]

theorem normalized_product_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (i : Fin 4) : derivativeBracket D c i i = 0 := by
  simp only [derivativeBracket]; ring

theorem normalized_difference_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Valuation F Γ) (c : Fin 4 → F) (X : Γ)
    (hPair2 : u (derivativeBracket D c 0 1) ≤ X) (h12 : u (derivativeBracket D c 1 2) ≤ X) (h13 : u (derivativeBracket D c 1 3) ≤ X)
    (h23 : u (derivativeBracket D c 2 3) ≤ X) (hNondeg9 : u (derivativeBracket D c 0 2) ≤ X) (hLt03 : u (derivativeBracket D c 0 3) ≤ X) :
    ∀ q : Fin 4 × Fin 4, u (derivativeBracket D c q.1 q.2) ≤ X := by
  have hSwap : ∀ i j, u (derivativeBracket D c j i) = u (derivativeBracket D c i j) := normalized_coordinate_bound D u c
  have hd : ∀ i, u (derivativeBracket D c i i) ≤ X := fun i => by rw [normalized_product_bound]; simp
  rintro ⟨i, j⟩
  fin_cases i <;> fin_cases j
  all_goals first
    | exact hd _
    | exact hPair2 | exact hNondeg9 | exact hLt03 | exact h12 | exact h13 | exact h23
    | exact (hSwap 0 1).trans_le hPair2 | exact (hSwap 0 2).trans_le hNondeg9
    | exact (hSwap 0 3).trans_le hLt03 | exact (hSwap 1 2).trans_le h12
    | exact (hSwap 1 3).trans_le h13 | exact (hSwap 2 3).trans_le h23

theorem normalized_derivative_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hm : 0 < e721402 w c) (hE : 0 < f670928 D w c)
    (hEvent : primaryBoundSquared D w δ c ≤ (w 2 * (e721402 w c * f670928 D w c) ^ 2) ^ 2) :
    o097893 w c ≤ w 4 * e721402 w c ^ 8 := by
  have hpos : p531163 D w c ≤ primaryBoundSquared D w δ c := by
    unfold primaryBoundSquared; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have h4 : w 4 = w 2 ^ 2 := by rw [← map_pow]; norm_num
  by_contra hb
  rw [not_le] at hb
  have hNonneg6 : 0 < o097893 w c := lt_of_le_of_lt zero_le' hb
  simp only [p531163] at hpos
  rw [max_eq_left hb.le] at hpos
  have key : f670928 D w c ^ 4 * o097893 w c ^ 2 ≤
      (w 2 * (e721402 w c * f670928 D w c) ^ 2) ^ 2 * (e721402 w c ^ 4 * o097893 w c) := by
    rw [← div_le_iff₀ (mul_pos (pow_pos hm 4) hNonneg6)]
    exact le_trans hpos hEvent
  have : f670928 D w c ^ 4 * o097893 w c ^ 2 < f670928 D w c ^ 4 * o097893 w c ^ 2 := by
    calc f670928 D w c ^ 4 * o097893 w c ^ 2
        ≤ (w 2 * (e721402 w c * f670928 D w c) ^ 2) ^ 2 * (e721402 w c ^ 4 * o097893 w c) := key
      _ = (w 4 * e721402 w c ^ 8) * f670928 D w c ^ 4 * o097893 w c := by
          rw [h4]; simp only [mul_pow, pow_succ, pow_zero, one_mul]; ac_rfl
      _ < o097893 w c * f670928 D w c ^ 4 * o097893 w c := by
          refine mul_lt_mul_of_pos_right ?_ hNonneg6
          exact mul_lt_mul_of_pos_right hb (pow_pos hE 4)
      _ = f670928 D w c ^ 4 * o097893 w c ^ 2 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  exact lt_irrefl _ this

theorem normalized_error_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) :
    secondChartExpression D δ (kleinFourPermute 1 c) = (-(derivativeBracket D c 0 2 * (c 3 ^ 8 * c 2 * derivativeBracket D c 0 1)) +
      (c 1 ^ 7 * m768693 D δ c 3 ^ 2 - derivativeBracket D c 0 2 * (octicDifference c * c 1 * derivativeBracket D c 0 2))) / c 3 ^ 14 := by
  have hmi : m768693 D δ (kleinFourPermute 1 c) 2 = -m768693 D δ c 3 := by
    simp only [m768693, deletedRowDerivativeMinor, Matrix.det_fin_three, Matrix.of_apply, kleinFourPermute, Function.comp_apply]
    simp [Fin.succAbove, Fin.lt_def]
    ring
  rw [secondChartExpression, hmi]
  simp only [kleinFourPermute, octicDifference, derivativeBracket]
  simp
  ring

theorem normalized_frame_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) :
    firstChartExpression D δ (kleinFourPermute 3 c) = (m768693 D δ c 3 ^ 2 + c 2 * c 1 * derivativeBracket D c 0 2 * derivativeBracket D c 0 1) / c 3 ^ 7 := by
  have hmi : m768693 D δ (kleinFourPermute 3 c) 0 = -m768693 D δ c 3 := by
    simp only [m768693, deletedRowDerivativeMinor, Matrix.det_fin_three, Matrix.of_apply, kleinFourPermute, Function.comp_apply]
    simp [Fin.succAbove, Fin.lt_def]
    ring
  rw [firstChartExpression, hmi]
  simp only [kleinFourPermute, derivativeBracket]
  simp
  ring

theorem normalized_bound_of_translation (hR : DyadicOcticApproximationBounds) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (c : Fin 4 → F) (hc : NondegenerateSolution D c)
    (hem : e721402 S.projectedUnitValuation c < 1) (hq : IsAdmissibleBlock D S.projectedUnitValuation S.δ0 c)
    (hEvent : primaryBoundSquared D S.projectedUnitValuation S.δ0 c ≤ (S.projectedUnitValuation 2 * (e721402 S.projectedUnitValuation c * f670928 D S.projectedUnitValuation c) ^ 2) ^ 2)
    (hPowLe : S.projectedUnitValuation 4 * (e721402 S.projectedUnitValuation c * f670928 D S.projectedUnitValuation c) ^ 2 < o153732 D S.projectedUnitValuation c * f670928 D S.projectedUnitValuation c)
    (h13 : S.projectedUnitValuation (derivativeBracket D c 1 3) < f670928 D S.projectedUnitValuation c * n746359 S.projectedUnitValuation c ^ 2) (d : S.Dir)
    (hRAux : IsAdmissibleBlock D (S.w d) (S.δ d) c)
    (hd : ¬ primaryBoundSquared D (S.w d) (S.δ d) c ≤ (S.w d 2 * (e721402 (S.w d) c * f670928 D (S.w d) c) ^ 2) ^ 2) :
    o153732 D (S.w d) c * f670928 D (S.w d) c ≤ chartBoundSup D (S.w d) (S.δ d) c := by
  have := derivation_nat_cast_eq_zero (K := K) (F := F)
  have hNonzero : ∀ i, c i ≠ 0 := hc.ne
  have hpos : ∀ (u : Valuation F Γ) {x : F}, x ≠ 0 → 0 < u x :=
    fun u x hx => (Valuation.pos_iff _).mpr hx
  obtain ⟨h3, hThree2⟩ := selected_dim_le_of_bound S c hc hem
  have h2 : S.projectedUnitValuation 2 < 1 := S.small
  obtain ⟨N, hN⟩ : ∃ N, n746359 S.projectedUnitValuation c = N := ⟨_, rfl⟩
  rw [hN] at h3
  have hpBound : 0 < N := h3 ▸ hpos _ (hNonzero 3)
  have hNBound : N ≠ 0 := hpBound.ne'
  have hle : ∀ i, S.projectedUnitValuation (c i) ≤ N := fun i =>
    hN ▸ Finset.le_sup (f := fun i => S.projectedUnitValuation (c i)) (Finset.mem_univ i)
  obtain ⟨μ, hμ⟩ : ∃ μ, max (S.projectedUnitValuation (c 0)) (S.projectedUnitValuation (c 1)) = μ := ⟨_, rfl⟩
  have hRatioEq9 : e721402 S.projectedUnitValuation c = μ / N := by rw [e721402, hN, hμ]
  have hMuLt2 : μ < N := by have h := hem; rwa [hRatioEq9, div_lt_one₀ hpBound] at h
  have hμp : 0 < μ := hμ ▸ lt_of_lt_of_le (hpos _ (hNonzero 0)) (le_max_left _ _)
  obtain ⟨E, hE⟩ : ∃ E, (Finset.univ.sup fun q : Fin 4 × Fin 4 => S.projectedUnitValuation (derivativeBracket D c q.1 q.2)) = E :=
    ⟨_, rfl⟩
  have hFEq7 : f670928 D S.projectedUnitValuation c = E / N ^ 2 := by rw [f670928, hN, hE]
  have hComboLeE : ∀ i j, S.projectedUnitValuation (derivativeBracket D c i j) ≤ E := fun i j => hE ▸
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.projectedUnitValuation (derivativeBracket D c q.1 q.2)) (Finset.mem_univ (i, j))
  have hPair : 0 < E := lt_of_lt_of_le (hpos _ (hc.exists_nondegenerate_index 0 2 (by decide))) (hComboLeE 0 2)
  have hN2 : 0 < N ^ 2 := pow_pos hpBound 2
  have hbe : S.projectedUnitValuation (octicDifference c) ≤ S.projectedUnitValuation 4 * μ ^ 8 := by
    have h := normalized_derivative_bound D S.projectedUnitValuation S.δ0 c (by rw [hRatioEq9]; exact div_pos hμp hpBound)
      (by rw [hFEq7]; exact div_pos hPair hN2) hEvent
    rw [o097893, hN, hRatioEq9] at h
    field_simp at h

    exact h
  have h4 : S.projectedUnitValuation 4 < 1 := by
    have e : (4 : F) = 2 * 2 := by norm_num
    rw [e, Valuation.map_mul]
    calc S.projectedUnitValuation 2 * S.projectedUnitValuation 2 ≤ S.projectedUnitValuation 2 * 1 := mul_le_mul' le_rfl h2.le
      _ = S.projectedUnitValuation 2 := mul_one _
      _ < 1 := h2
  have hFourth4 : 0 < S.projectedUnitValuation 4 := hpos _ (by norm_num)
  have hUnitB1Bound : S.projectedUnitValuation (octicDifference c) < μ ^ 8 := lt_of_le_of_lt hbe (by
    calc S.projectedUnitValuation 4 * μ ^ 8 < 1 * μ ^ 8 := mul_lt_mul_of_pos_right h4 (pow_pos hμp 8)
      _ = μ ^ 8 := one_mul _)
  obtain ⟨hZeroNeMu, hOneLeAux3, -⟩ := valuation_two_adic_difference S.projectedUnitValuation h2 (c 0) (c 1) μ (hNonzero 1) hμ hUnitB1Bound
  have hUnitBEq : c 2 ^ 8 - c 3 ^ 8 = octicDifference c := by
    simp only [octicDifference]; linear_combination (-1 : F) * hc.eq
  have hUnitBVal : S.projectedUnitValuation (octicDifference c) < N ^ 8 := lt_trans hUnitB1Bound (pow_lt_pow_left₀ hMuLt2 zero_le (by norm_num))
  have hMaxLast : max (S.projectedUnitValuation (c 2)) (S.projectedUnitValuation (c 3)) = N := by rw [h3]; exact max_eq_right (hle 2)
  obtain ⟨hTwoPowBound, -, -⟩ :=
    valuation_two_adic_difference S.projectedUnitValuation h2 (c 2) (c 3) N (hNonzero 3) hMaxLast (by rw [hUnitBEq]; exact hUnitBVal)
  have hSplitData := hq
  rw [IsAdmissibleBlock, if_pos hem] at hSplitData
  have hC01Lt : S.projectedUnitValuation (derivativeBracket D c 0 1) < E := by
    have h := lt_of_lt_of_le hSplitData.1
      (le_of_le_of_eq (mul_le_mul' hem.le le_rfl) (one_mul (f670928 D S.projectedUnitValuation c)))
    rw [normalizedFirstMinor, hN, hFEq7] at h
    field_simp at h
    exact h
  have hC13Lt : S.projectedUnitValuation (derivativeBracket D c 1 3) < E := by
    rw [hFEq7, hN, div_mul_cancel₀ _ hN2.ne'] at h13; exact h13
  have hGeomLe : S.projectedUnitValuation 4 * μ ^ 2 * E <
      max (S.projectedUnitValuation (derivativeBracket D c 0 1)) (S.projectedUnitValuation (derivativeBracket D c 2 3)) * N ^ 2 := by
    have h := hPowLe
    rw [hRatioEq9, hFEq7, o153732, hN] at h
    field_simp at h

    rwa [mul_comm (N ^ 2)] at h
  have hPair01 : 0 < S.projectedUnitValuation (derivativeBracket D c 0 1) := hpos _ (hc.exists_nondegenerate_index 0 1 (by decide))
  have hI2 := derivation_root_of_unity_eq_zero D c hc.eq
  have h23 : S.projectedUnitValuation (derivativeBracket D c 2 3) < S.projectedUnitValuation (derivativeBracket D c 0 1) := by
    by_contra hControl4
    rw [not_lt] at hControl4
    rw [max_eq_right hControl4] at hGeomLe
    have hPair23 : 0 < S.projectedUnitValuation (derivativeBracket D c 2 3) := lt_of_lt_of_le hPair01 hControl4
    have hL : S.projectedUnitValuation (c 2 ^ 7 * c 1 * derivativeBracket D c 2 3) = N ^ 7 * μ * S.projectedUnitValuation (derivativeBracket D c 2 3) := by
      rw [Valuation.map_mul, Valuation.map_mul, map_pow, hTwoPowBound, hOneLeAux3]
    have hA : S.projectedUnitValuation (c 0 ^ 7 * c 3 * derivativeBracket D c 0 1) < N ^ 7 * μ * S.projectedUnitValuation (derivativeBracket D c 2 3) := by
      rw [Valuation.map_mul, Valuation.map_mul, map_pow, hZeroNeMu, h3]
      calc μ ^ 7 * N * S.projectedUnitValuation (derivativeBracket D c 0 1) ≤ μ ^ 7 * N * S.projectedUnitValuation (derivativeBracket D c 2 3) := mul_le_mul' le_rfl hControl4
        _ < N ^ 7 * μ * S.projectedUnitValuation (derivativeBracket D c 2 3) := by
          apply mul_lt_mul_of_pos_right _ hPair23
          calc μ ^ 7 * N = μ ^ 6 * (μ * N) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
            _ < N ^ 6 * (μ * N) := mul_lt_mul_of_pos_right
                (pow_lt_pow_left₀ hMuLt2 zero_le (by norm_num)) (mul_pos hμp hpBound)
            _ = N ^ 7 * μ := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    have hB : S.projectedUnitValuation (octicDifference c * derivativeBracket D c 1 3) ≤ S.projectedUnitValuation 4 * μ ^ 8 * E := by
      rw [Valuation.map_mul]; exact mul_le_mul' hbe (hComboLeE 1 3)
    have hsum : c 2 ^ 7 * c 1 * derivativeBracket D c 2 3 = c 0 ^ 7 * c 3 * derivativeBracket D c 0 1 + octicDifference c * derivativeBracket D c 1 3 := by
      linear_combination hI2
    have hL2 : N ^ 7 * μ * S.projectedUnitValuation (derivativeBracket D c 2 3) ≤ S.projectedUnitValuation 4 * μ ^ 8 * E := by
      have h := Valuation.map_add S.projectedUnitValuation (c 0 ^ 7 * c 3 * derivativeBracket D c 0 1) (octicDifference c * derivativeBracket D c 1 3)
      rw [← hsum, hL] at h
      rcases le_max_iff.mp h with h | h
      · exact absurd h (not_le.mpr hA)
      · exact le_trans h hB
    have hX : S.projectedUnitValuation 4 * μ ^ 2 * E * (N ^ 5 * μ) < S.projectedUnitValuation 4 * μ ^ 2 * E * μ ^ 6 := by
      calc S.projectedUnitValuation 4 * μ ^ 2 * E * (N ^ 5 * μ) < S.projectedUnitValuation (derivativeBracket D c 2 3) * N ^ 2 * (N ^ 5 * μ) :=
            mul_lt_mul_of_pos_right hGeomLe (mul_pos (pow_pos hpBound 5) hμp)
        _ = N ^ 7 * μ * S.projectedUnitValuation (derivativeBracket D c 2 3) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ S.projectedUnitValuation 4 * μ ^ 8 * E := hL2
        _ = S.projectedUnitValuation 4 * μ ^ 2 * E * μ ^ 6 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    have hY : μ ^ 6 < N ^ 5 * μ := by
      calc μ ^ 6 = μ ^ 5 * μ := pow_succ _ _
        _ < N ^ 5 * μ := mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hMuLt2 zero_le (by norm_num)) hμp
    exact absurd (lt_of_mul_lt_mul_left hX zero_le) (not_lt.mpr hY.le)
  rw [max_eq_left h23.le] at hGeomLe
  have hC23Lt : S.projectedUnitValuation (derivativeBracket D c 2 3) < E := h23.trans hC01Lt
  have hC12Lt : S.projectedUnitValuation (derivativeBracket D c 1 2) < E := by
    have e : c 3 * derivativeBracket D c 1 2 = c 2 * derivativeBracket D c 1 3 - c 1 * derivativeBracket D c 2 3 := by
      linear_combination normalized_frame_size_bound D c 1 2 3
    have h : S.projectedUnitValuation (c 3 * derivativeBracket D c 1 2) < N * E := by
      rw [e]
      refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
      · rw [Valuation.map_mul, hTwoPowBound]; exact mul_lt_mul_of_pos_left hC13Lt hpBound
      · rw [Valuation.map_mul, hOneLeAux3]
        calc μ * S.projectedUnitValuation (derivativeBracket D c 2 3) ≤ N * S.projectedUnitValuation (derivativeBracket D c 2 3) := mul_le_mul' hMuLt2.le le_rfl
          _ < N * E := mul_lt_mul_of_pos_left hC23Lt hpBound
    rw [Valuation.map_mul, h3] at h
    exact lt_of_mul_lt_mul_left h zero_le
  have hCrossLt : S.projectedUnitValuation (c 2 * derivativeBracket D c 0 3 - c 3 * derivativeBracket D c 0 2) < N * E := by
    have e : c 2 * derivativeBracket D c 0 3 - c 3 * derivativeBracket D c 0 2 = c 0 * derivativeBracket D c 2 3 := by
      linear_combination -(normalized_frame_size_bound D c 0 2 3)
    rw [e, Valuation.map_mul, hZeroNeMu]
    calc μ * S.projectedUnitValuation (derivativeBracket D c 2 3) ≤ N * S.projectedUnitValuation (derivativeBracket D c 2 3) := mul_le_mul' hMuLt2.le le_rfl
      _ < N * E := mul_lt_mul_of_pos_left hC23Lt hpBound
  have hC02Eq : S.projectedUnitValuation (derivativeBracket D c 0 2) = E := by
    rcases (hComboLeE 0 3).lt_or_eq with hC03Lt | hC03Eq
    · rcases (hComboLeE 0 2).lt_or_eq with hC02Lt | hCombo02Val
      · exfalso
        obtain ⟨X, hX⟩ : ∃ X, max (max (S.projectedUnitValuation (derivativeBracket D c 0 1)) (S.projectedUnitValuation (derivativeBracket D c 1 2)))
            (max (S.projectedUnitValuation (derivativeBracket D c 1 3)) (max (S.projectedUnitValuation (derivativeBracket D c 2 3))
              (max (S.projectedUnitValuation (derivativeBracket D c 0 2)) (S.projectedUnitValuation (derivativeBracket D c 0 3))))) = X := ⟨_, rfl⟩
        have hXE : X < E := hX ▸ max_lt (max_lt hC01Lt hC12Lt)
          (max_lt hC13Lt (max_lt hC23Lt (max_lt hC02Lt hC03Lt)))
        have hs : E ≤ X := hE ▸ Finset.sup_le fun q _ => normalized_difference_bound D S.projectedUnitValuation c X
          (hX ▸ le_max_of_le_left (le_max_left _ _)) (hX ▸ le_max_of_le_left (le_max_right _ _))
          (hX ▸ le_max_of_le_right (le_max_left _ _))
          (hX ▸ le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
          (hX ▸ le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))))
          (hX ▸ le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))) q
        exact lt_irrefl _ (lt_of_le_of_lt hs hXE)
      · exact hCombo02Val
    · have h1 : S.projectedUnitValuation (c 2 * derivativeBracket D c 0 3) = N * E := by rw [Valuation.map_mul, hTwoPowBound, hC03Eq]
      have h2' := Valuation.map_eq_of_sub_lt S.projectedUnitValuation (x :=     c 2 * derivativeBracket D c 0 3) (y := c 3 * derivativeBracket D c 0 2)
        (by rw [h1, ← Valuation.map_neg, neg_sub]; exact         hCrossLt)
      rw [Valuation.map_mul, h3, h1] at h2'
      exact mul_left_cancel₀ hNBound h2'

  have hDistLe5 : S.w d 2 < 1 := by rw [derivation_octic_identity]; exact S.small
  obtain ⟨boxTensor, hNBound2⟩ : ∃ boxTensor, n746359 (S.w d) c = boxTensor := ⟨_, rfl⟩
  have hc3Eq : S.w d (c 3) = boxTensor := (hThree2 d).trans hNBound2
  have hBoxPos : 0 < boxTensor := hc3Eq ▸ hpos _ (hNonzero 3)
  have hCoordLe : ∀ i, S.w d (c i) ≤ boxTensor := fun i =>
    hNBound2 ▸ Finset.le_sup (f := fun i => S.w d (c i)) (Finset.mem_univ i)
  have hOcticLt : S.w d (c 2 ^ 8 - c 3 ^ 8) < boxTensor ^ 8 := by
    rw [← hc3Eq, ← map_pow]
    apply dim_le_of_asymptotic_bound S _ d
    rw [hUnitBEq, map_pow, h3]; exact hUnitBVal
  obtain ⟨hTwoPow, -, -⟩ := valuation_two_adic_difference (S.w d) hDistLe5 (c 2) (c 3) boxTensor (hNonzero 3)
    (by rw [hc3Eq]; exact max_eq_right (hCoordLe 2)) hOcticLt
  have hDerivAux9 : S.w d (c 1) < boxTensor := by
    rw [← hc3Eq]; apply dim_le_of_asymptotic_bound S _ d; rw [hOneLeAux3, h3]; exact hMuLt2
  have hEqCoord : S.w d (derivativeBracket D c 0 1) < S.w d (derivativeBracket D c 0 2) := dim_le_of_asymptotic_bound S (hC01Lt.trans_eq hC02Eq.symm) d
  have hTwelve : S.w d (derivativeBracket D c 1 2) < S.w d (derivativeBracket D c 0 2) := dim_le_of_asymptotic_bound S (hC12Lt.trans_eq hC02Eq.symm) d
  have hThirteen : S.w d (derivativeBracket D c 1 3) < S.w d (derivativeBracket D c 0 2) := dim_le_of_asymptotic_bound S (hC13Lt.trans_eq hC02Eq.symm) d
  have hC23LtC02 : S.w d (derivativeBracket D c 2 3) < S.w d (derivativeBracket D c 0 2) := dim_le_of_asymptotic_bound S (hC23Lt.trans_eq hC02Eq.symm) d
  have hC03EqC02 : S.w d (derivativeBracket D c 0 3) = S.w d (derivativeBracket D c 0 2) := by
    have hlt : S.w d (c 2 * derivativeBracket D c 0 3 - c 3 * derivativeBracket D c 0 2) < S.w d (c 3 * derivativeBracket D c 0 2) := by
      apply dim_le_of_asymptotic_bound S _ d
      rw [Valuation.map_mul, h3, hC02Eq]; exact hCrossLt
    have h := Valuation.map_eq_of_sub_lt (S.w d) hlt
    rw [Valuation.map_mul, Valuation.map_mul, hTwoPow, hc3Eq] at h
    exact mul_left_cancel₀ hBoxPos.ne' h
  have hFrameMul : f670928 D (S.w d) c ≤ S.w d (derivativeBracket D c 0 2) / boxTensor ^ 2 := by
    rw [f670928, hNBound2]
    exact div_le_div_of_nonneg_right (Finset.sup_le fun q _ => normalized_difference_bound D (S.w d) c _
      hEqCoord.le hTwelve.le hThirteen.le hC23LtC02.le le_rfl hC03EqC02.le q) zero_le
  have hMinLtMax : o153732 D (S.w d) c = S.w d (derivativeBracket D c 0 1) / boxTensor ^ 2 := by
    rw [o153732, hNBound2, max_eq_left (dim_le_of_asymptotic_bound S h23 d).le]
  have hLHS : o153732 D (S.w d) c * f670928 D (S.w d) c ≤
      S.w d (derivativeBracket D c 0 1) / boxTensor ^ 2 * (S.w d (derivativeBracket D c 0 2) / boxTensor ^ 2) := by
    rw [hMinLtMax]; exact mul_le_mul' le_rfl hFrameMul
  have hKleinLe : ∀ k, chartBound5 D (S.w d) (S.δ d) (kleinFourPermute k c) ≤ chartBoundSup D (S.w d) (S.δ d) c := fun k =>
    Finset.le_sup (f := fun k => chartBound5 D (S.w d) (S.δ d) (kleinFourPermute k c)) (Finset.mem_univ k)
  have hkBound5 : chartBound5 D (S.w d) (S.δ d) (kleinFourPermute 1 c) = boxTensor * S.w d (secondChartExpression D (S.δ d) (kleinFourPermute 1 c)) := by
    rw [differential_size_nonneg, coordinate_valuation_le_sup, hNBound2, differentialSize, coordinate_valuation_le_sup, hNBound2,
      if_neg (show ¬ S.w d (kleinFourPermute 1 c 0) = boxTensor from hDerivAux9.ne),
      if_pos (show S.w d (kleinFourPermute 1 c 2) = boxTensor from hc3Eq)]
  have hKCube : chartBound5 D (S.w d) (S.δ d) (kleinFourPermute 3 c) = boxTensor * S.w d (firstChartExpression D (S.δ d) (kleinFourPermute 3 c)) := by
    rw [differential_size_nonneg, coordinate_valuation_le_sup, hNBound2, differentialSize, coordinate_valuation_le_sup, hNBound2,
      if_pos (show S.w d (kleinFourPermute 3 c 0) = boxTensor from hc3Eq)]

  obtain ⟨m, hm⟩ : ∃ m, m768693 D (S.δ d) c 3 = m := ⟨_, rfl⟩
  have hMBound : S.projectedUnitValuation (-(derivativeBracket D c 0 2 * (c 3 ^ 8 * c 2 * derivativeBracket D c 0 1))) =
      E * (N ^ 8 * N * S.projectedUnitValuation (derivativeBracket D c 0 1)) := by
    rw [Valuation.map_neg, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, map_pow, h3,
      hTwoPowBound, hC02Eq]
  have hMAux4 : S.w d (-(derivativeBracket D c 0 2 * (c 3 ^ 8 * c 2 * derivativeBracket D c 0 1))) =
      S.w d (derivativeBracket D c 0 2) * (boxTensor ^ 8 * boxTensor * S.w d (derivativeBracket D c 0 1)) := by
    rw [Valuation.map_neg, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, map_pow, hc3Eq,
      hTwoPow]
  by_cases hCases : S.projectedUnitValuation (c 1 ^ 7 * m ^ 2) < S.projectedUnitValuation (-(derivativeBracket D c 0 2 * (c 3 ^ 8 * c 2 * derivativeBracket D c 0 1)))
  ·
    have hTwoLeE : S.projectedUnitValuation (derivativeBracket D c 0 2 * (octicDifference c * c 1 * derivativeBracket D c 0 2)) <
        S.projectedUnitValuation (-(derivativeBracket D c 0 2 * (c 3 ^ 8 * c 2 * derivativeBracket D c 0 1))) := by
      rw [hMBound, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, hC02Eq, hOneLeAux3]
      apply mul_lt_mul_of_pos_left _ hPair
      calc S.projectedUnitValuation (octicDifference c) * μ * E ≤ S.projectedUnitValuation 4 * μ ^ 8 * μ * E :=
            mul_le_mul' (mul_le_mul' hbe le_rfl) le_rfl
        _ = S.projectedUnitValuation 4 * μ ^ 2 * E * μ ^ 7 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ < S.projectedUnitValuation (derivativeBracket D c 0 1) * N ^ 2 * μ ^ 7 := mul_lt_mul_of_pos_right hGeomLe (pow_pos hμp 7)
        _ ≤ S.projectedUnitValuation (derivativeBracket D c 0 1) * N ^ 2 * N ^ 7 :=
            mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hMuLt2.le 7)
        _ = N ^ 8 * N * S.projectedUnitValuation (derivativeBracket D c 0 1) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    have hRBound : S.projectedUnitValuation (c 1 ^ 7 * m ^ 2 - derivativeBracket D c 0 2 * (octicDifference c * c 1 * derivativeBracket D c 0 2)) <
        S.projectedUnitValuation (-(derivativeBracket D c 0 2 * (c 3 ^ 8 * c 2 * derivativeBracket D c 0 1))) :=
      lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hCases hTwoLeE)
    have hNumEq := dim_le_of_asymptotic_bound S hRBound d
    have hnum := Valuation.map_eq_of_sub_lt (S.w d)
      (x := -(derivativeBracket D c 0 2 * (c 3 ^ 8 * c 2 * derivativeBracket D c 0 1)))
      (y := -(derivativeBracket D c 0 2 * (c 3 ^ 8 * c 2 * derivativeBracket D c 0 1)) +
        (c 1 ^ 7 * m ^ 2 - derivativeBracket D c 0 2 * (octicDifference c * c 1 * derivativeBracket D c 0 2)))
      (by rwa [add_sub_cancel_left])
    have hk := hKleinLe 1
    rw [hkBound5, normalized_error_bound, hm, Valuation.map_div, hnum, hMAux4, map_pow, hc3Eq] at hk
    refine le_trans hLHS (le_of_eq_of_le ?_ hk)
    field_simp

  ·
    rw [not_lt, hMBound, Valuation.map_mul, map_pow, map_pow, hOneLeAux3] at hCases
    have hp0 : 0 < N ^ 2 * (E * S.projectedUnitValuation (derivativeBracket D c 0 1)) := mul_pos hN2 (mul_pos hPair hPair01)
    have hmi : N ^ 2 * (E * S.projectedUnitValuation (derivativeBracket D c 0 1)) < S.projectedUnitValuation m ^ 2 := by
      by_contra h
      rw [not_lt] at h
      have : E * (N ^ 8 * N * S.projectedUnitValuation (derivativeBracket D c 0 1)) < E * (N ^ 8 * N * S.projectedUnitValuation (derivativeBracket D c 0 1)) := by
        calc E * (N ^ 8 * N * S.projectedUnitValuation (derivativeBracket D c 0 1)) ≤ μ ^ 7 * S.projectedUnitValuation m ^ 2 := hCases
          _ ≤ μ ^ 7 * (N ^ 2 * (E * S.projectedUnitValuation (derivativeBracket D c 0 1))) := mul_le_mul' le_rfl h
          _ < N ^ 7 * (N ^ 2 * (E * S.projectedUnitValuation (derivativeBracket D c 0 1))) :=
              mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hMuLt2 zero_le (by norm_num)) hp0
          _ = E * (N ^ 8 * N * S.projectedUnitValuation (derivativeBracket D c 0 1)) := by
              simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      exact lt_irrefl _ this
    have h1 : S.projectedUnitValuation (c 3 ^ 2 * (derivativeBracket D c 0 2 * derivativeBracket D c 0 1)) < S.projectedUnitValuation (m ^ 2) := by
      rw [Valuation.map_mul, Valuation.map_mul, map_pow, map_pow, h3, hC02Eq]; exact hmi
    have hTwoPow3 : S.projectedUnitValuation (c 2 * c 1 * derivativeBracket D c 0 2 * derivativeBracket D c 0 1) < S.projectedUnitValuation (m ^ 2) := by
      rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, map_pow, hTwoPowBound, hOneLeAux3, hC02Eq]
      refine lt_trans ?_ hmi
      calc N * μ * E * S.projectedUnitValuation (derivativeBracket D c 0 1) = (μ * N) * (E * S.projectedUnitValuation (derivativeBracket D c 0 1)) := by ac_rfl
        _ < (N * N) * (E * S.projectedUnitValuation (derivativeBracket D c 0 1)) :=
            mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hMuLt2 hpBound) (mul_pos hPair hPair01)
        _ = N ^ 2 * (E * S.projectedUnitValuation (derivativeBracket D c 0 1)) := by rw [pow_two]
    have hnum := Valuation.map_eq_of_sub_lt (S.w d) (x := m ^ 2)
      (y := m ^ 2 + c 2 * c 1 * derivativeBracket D c 0 2 * derivativeBracket D c 0 1)
      (by rw [add_sub_cancel_left]; exact dim_le_of_asymptotic_bound S hTwoPow3 d)
    have hk := hKleinLe 3
    rw [hKCube, normalized_frame_estimate, hm, Valuation.map_div, hnum, map_pow (S.w d) (c 3), hc3Eq] at hk
    refine le_trans hLHS (le_trans ?_ hk)
    calc S.w d (derivativeBracket D c 0 1) / boxTensor ^ 2 * (S.w d (derivativeBracket D c 0 2) / boxTensor ^ 2) =
        boxTensor * (S.w d (c 3 ^ 2 * (derivativeBracket D c 0 2 * derivativeBracket D c 0 1)) / boxTensor ^ 7) := by
          rw [Valuation.map_mul, Valuation.map_mul, map_pow, hc3Eq]
          field_simp
      _ ≤ boxTensor * (S.w d (m ^ 2) / boxTensor ^ 7) :=
          mul_le_mul' le_rfl (div_le_div_of_nonneg_right (dim_le_of_asymptotic_bound S h1 d).le zero_le)

theorem swap_pairs_twice2 {F : Type} (x : Fin 4 → F) : swapPairs3 (swapPairs3 x) = x := by
  funext i; fin_cases i <;> rfl

theorem swap_pairs_selected_frame {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool) :
    selectedColumn a ζ (q.1, !q.2) = swapPairs3 (selectedColumn a ζ q) := by
  obtain ⟨i, b⟩ := q
  cases b <;> simp [selectedColumn, homogeneous_vanish_of_generic, swap_pairs_twice2]

theorem selection_reverse_orientation {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool)
    (s : Bool) : selectedColumn a ζ (q.1, s) = selectedColumn a ζ q ∨ selectedColumn a ζ (q.1, s) = swapPairs3 (selectedColumn a ζ q) := by
  by_cases h : s = q.2
  · left; rw [h]
  · right
    have e : s = !q.2 := by cases s <;> cases hq : q.2 <;> simp_all
    rw [e, swap_pairs_selected_frame]

theorem sup_fin_four_add_two (f : Fin 4 → Γ) :
    (Finset.univ.sup fun k => f (k + 2)) = Finset.univ.sup f := by
  rw [sup_fin_four_eq_max, sup_fin_four_eq_max]
  exact max_comm _ _

theorem reindex_swap_pairs {F : Type} (x : Fin 4 → F) (k : Fin 4) :
    kleinFourPermute k (swapPairs3 x) = kleinFourPermute (k + 2) x := by
  fin_cases k <;> funext i <;> fin_cases i <;> rfl

theorem swap_pairs_derivative_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F) (x : Fin 4 → F) :
    chartBoundSup D v δ (swapPairs3 x) = chartBoundSup D v δ x := by
  unfold chartBoundSup
  simp only [reindex_swap_pairs]
  exact sup_fin_four_add_two (fun k => chartBound5 D v δ (kleinFourPermute k x))

theorem swap_pairs_differential_size {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (x : Fin 4 → F) (k : Fin 4) :
    m768693 D δ (swapPairs3 x) k = m768693 D δ x (k + 2) := by
  unfold m768693
  congr 1
  fin_cases k <;>
    simp [deletedRowDerivativeMinor, Matrix.det_fin_three, swapPairs3, Fin.succAbove, Fin.lt_def] <;> ring

theorem swap_pairs_frame_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (x : Fin 4 → F) :
    normalizedCubicMinorSup D w δ (swapPairs3 x) = normalizedCubicMinorSup D w δ x := by
  have e : normalizedCubicMinor D w δ (swapPairs3 x) = fun k => normalizedCubicMinor D w δ x (k + 2) := by
    funext k
    simp only [normalizedCubicMinor, swap_pairs_differential_size, octic_coordinate_valuation_bound]
  rw [normalizedCubicMinorSup, normalizedCubicMinorSup, e, sup_fin_four_add_two]

theorem swap_pairs_valuation_sup {F : Type} [Field F] (w : Valuation F Γ) (x : Fin 4 → F)
    (heq : x 0 ^ 8 + x 3 ^ 8 = x 1 ^ 8 + x 2 ^ 8) : o097893 w (swapPairs3 x) = o097893 w x := by
  have e : octicDifference (swapPairs3 x) = octicDifference x := by
    simp only [octicDifference, swapPairs3, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (-1 : F) * heq
  rw [o097893, o097893, e, octic_coordinate_valuation_bound]

theorem swap_pairs_coordinate_bound2 {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F) :
    e721402 v c ≤ 1 := by
  rcases eq_or_ne (n746359 v c) 0 with h | h
  · rw [e721402, h, div_zero]; exact zero_le'
  · rw [e721402, div_le_one₀ (lt_of_le_of_ne zero_le' (Ne.symm h)), n746359, sup_fin_four_eq_max]
    exact le_max_left _ _

theorem swap_pairs_differential_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hem : ¬ e721402 w c < 1) (hR : IsAdmissibleBlock D w δ c) :
    IsAdmissibleBlock D w δ (swapPairs3 c) := by
  rw [IsAdmissibleBlock, if_neg hem] at hR
  obtain ⟨hMaxSwap, hnb, hnn, hjm⟩ := hR
  have hRatioSwapOne : e721402 w c = 1 := le_antisymm (swap_pairs_coordinate_bound2 w c) (not_lt.mp hem)
  have hna : ¬ e721402 w (swapPairs3 c) < 1 := by rw [hMaxSwap]; exact lt_irrefl 1
  rw [IsAdmissibleBlock, if_neg hna, swap_pairs_twice2, swap_pairs_valuation_sup w c heq,
    frame_derivative_bound, frame_differential_size_bound, swap_pairs_frame_bound]
  exact ⟨hRatioSwapOne, hnb, hnn, hjm⟩

theorem swap_pairs_dim_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (c : Fin 4 → F) (hc : NondegenerateSolution D c)
    (hem : e721402 S.projectedUnitValuation c < 1) (d : S.Dir) : ¬ IsAdmissibleBlock D (S.w d) (S.δ d) (swapPairs3 c) := by
  obtain ⟨h3, hCubeLe2⟩ := selected_dim_le_of_bound S c hc hem
  have hnNonneg : (0 : Γ) < n746359 S.projectedUnitValuation c := by rw [← h3]; exact (Valuation.pos_iff _).mpr (hc.ne 3)
  have hPair2 : max (S.projectedUnitValuation (c 0)) (S.projectedUnitValuation (c 1)) < S.projectedUnitValuation (c 3) := by
    rw [h3]; exact (div_lt_one₀ hnNonneg).mp hem
  have hdNonneg := dim_le_of_asymptotic_bound S (lt_of_le_of_lt (le_max_left _ _) hPair2) d
  have hBasicBound := dim_le_of_asymptotic_bound S (lt_of_le_of_lt (le_max_right _ _) hPair2) d
  have hnd : (0 : Γ) < n746359 (S.w d) c := by
    rw [← hCubeLe2 d]; exact (Valuation.pos_iff _).mpr (hc.ne 3)
  have hRatioLt : e721402 (S.w d) c < 1 := by
    rw [e721402, div_lt_one₀ hnd, ← hCubeLe2 d]; exact max_lt hdNonneg hBasicBound
  have hNotRatioLt : ¬ e721402 (S.w d) (swapPairs3 c) < 1 := by
    intro h
    rw [e721402, octic_coordinate_valuation_bound, div_lt_one₀ hnd, ← hCubeLe2 d] at h
    exact absurd h (not_lt.mpr (le_max_right (S.w d (c 2)) (S.w d (c 3))))
  intro hR
  rw [IsAdmissibleBlock, if_neg hNotRatioLt, swap_pairs_twice2] at hR
  rw [hR.1] at hRatioLt
  exact lt_irrefl _ hRatioLt

theorem selected_frame_bound_of_translation (hR : DyadicOcticApproximationBounds) (hC : Choice) (hT : SelectionNondegeneracy) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a)
    (hB : IsGlobalPrimaryBound S a (algebraMap K F z) X)
    (hPowLe : S.projectedUnitValuation 2 * X < selectedSecondaryBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z)) (q : Fin 3 × Bool)
    (hq : IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q))
    (hEvent : primaryBoundSquared D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q) ≤
      (S.projectedUnitValuation 2 * (e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) * f670928 D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q)) ^ 2) ^ 2)
    (hElim2 : selectedSecondaryBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) = o153732 D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) * f670928 D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q)) :
    ∀ d s, IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (q.1, s)) →
      ¬ primaryBoundSquared D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (q.1, s)) ≤
        (S.w d 2 * (e721402 (S.w d) (selectedColumn a (algebraMap K F z) (q.1, s)) * f670928 D (S.w d) (selectedColumn a (algebraMap K F z) (q.1, s))) ^ 2) ^ 2 →
      o153732 D (S.w d) (selectedColumn a (algebraMap K F z) q) * f670928 D (S.w d) (selectedColumn a (algebraMap K F z) q) ≤
        max (chartBoundSup D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (q.1, s))) (S.projectedUnitValuation 2 * X) := by
  intro d s hRAux hCoordCond
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hCBound3 := hC K F D S.projectedUnitValuation S.δ0 a _ S.small S.alpha_grade_zero_projection hζ hs q
  have hFourK : NondegenerateSolution D (selectedColumn a (algebraMap K F z) q) := hCBound3.1
  have hA := exists_selection_preserving_dim hC hT K F D S a z X hz hs hB q hq d s hRAux hCoordCond
  have hValid2 := selection_reverse_orientation a (algebraMap K F z) q s
  have hKleinLe : chartBoundSup D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) (q.1, s)) =
      chartBoundSup D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) q) := by
    rcases hValid2 with h | h
    · rw [h]
    · rw [h, swap_pairs_derivative_identity]
  rw [hKleinLe]
  refine le_trans ?_ (le_max_left _ _)
  set c := selectedColumn a (algebraMap K F z) q with hcEq
  have h4 : S.projectedUnitValuation 4 = S.projectedUnitValuation 2 ^ 2 := by rw [← map_pow]; norm_num
  have hFourLt : S.projectedUnitValuation 4 * (e721402 S.projectedUnitValuation c * f670928 D S.projectedUnitValuation c) ^ 2 < o153732 D S.projectedUnitValuation c * f670928 D S.projectedUnitValuation c := by
    rw [← hElim2, h4, pow_two, mul_assoc]
    exact lt_of_le_of_lt (mul_le_mul_right hA _) hPowLe
  have hnNonneg : n746359 S.projectedUnitValuation c ≠ 0 := by
    rw [n746359, sup_fin_four_eq_max]
    exact ne_of_gt (lt_of_lt_of_le ((Valuation.pos_iff _).mpr (hFourK.ne 0))
      (le_trans (le_max_left _ _) (le_max_left _ _)))
  by_cases hem : e721402 S.projectedUnitValuation c < 1
  · have hq' := hq
    rw [IsAdmissibleBlock, if_pos hem] at hq'
    obtain ⟨hpn, -⟩ := hq'
    have hsq : selectedColumn a (algebraMap K F z) (q.1, s) = c := by
      rcases hValid2 with h | h
      · exact h
      · exact absurd (h ▸ hRAux) (swap_pairs_dim_bound S c hFourK hem d)
    rw [hsq] at hRAux hCoordCond
    have hComboSwap13 : S.projectedUnitValuation (derivativeBracket D c 1 3) ≤ f670928 D S.projectedUnitValuation c * n746359 S.projectedUnitValuation c ^ 2 := by
      rw [f670928, div_mul_cancel₀ _ (pow_ne_zero 2 hnNonneg)]
      exact Finset.le_sup (f := fun p : Fin 4 × Fin 4 => S.projectedUnitValuation (derivativeBracket D c p.1 p.2))
        (Finset.mem_univ (1, 3))
    rcases eq_or_lt_of_le hComboSwap13 with h13 | h13
    · obtain ⟨hnb, h23, hGen2Bound, hGen3Bound⟩ :=
        translated_product_bound hR K F D S.projectedUnitValuation S.δ0 S.small S.alpha_grade_zero_projection c hFourK hem hpn hEvent hFourLt h13
      exact normalized_octic_derivative_bound S c hFourK hem hpn hnb h23 ⟨hGen2Bound, hGen3Bound⟩ hFourLt d
    · exact normalized_bound_of_translation hR K F D S c hFourK hem hq hEvent hFourLt h13 d hRAux hCoordCond
  · have hq' := hq
    rw [IsAdmissibleBlock, if_neg hem] at hq'
    obtain ⟨hMaxSwap, hnb, hnn, -⟩ := hq'
    have hRatioSwapOne : e721402 S.projectedUnitValuation c = 1 := le_antisymm (swap_pairs_coordinate_bound2 _ _) (not_lt.mp hem)
    have hBallMem : IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (swapPairs3 c) := swap_pairs_differential_bound D S.projectedUnitValuation S.δ0 c hFourK.eq hem hq
    have hTwoLe7 : selectedColumn a (algebraMap K F z) (q.1, !q.2) = swapPairs3 c := swap_pairs_selected_frame _ _ q
    have hBoxMem4 : IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) (q.1, !q.2)) := by rw [hTwoLe7]; exact hBallMem
    have hz2 := ((hC K F D S.projectedUnitValuation S.δ0 a _ S.small S.alpha_grade_zero_projection hζ hs (q.1, !q.2)).2 hBoxMem4).1
    have hLt := (hCBound3.2 hq).1
    have hzAux : primaryBoundSquared D S.projectedUnitValuation S.δ0 (swapPairs3 c) = primaryBoundSquared D S.projectedUnitValuation S.δ0 c := by
      rw [← hTwoLe7, ← hz2, hLt]
    have hSquaredBound : primaryBoundSquared D S.projectedUnitValuation S.δ0 c ≤ (S.projectedUnitValuation 2 * f670928 D S.projectedUnitValuation c ^ 2) ^ 2 := by
      rw [hRatioSwapOne, one_mul] at hEvent; exact hEvent
    have hmi := translated_coordinate_estimate hR K F D S.projectedUnitValuation S.δ0 S.small S.alpha_grade_zero_projection c hFourK hRatioSwapOne hMaxSwap hnb hnn hSquaredBound
      (by rw [hzAux]; exact hSquaredBound)
    have hE : 0 < f670928 D S.projectedUnitValuation c := by
      rw [f670928]
      refine div_pos (lt_of_lt_of_le ((Valuation.pos_iff _).mpr (hFourK.exists_nondegenerate_index 0 1 (by decide)))
        (Finset.le_sup (f := fun p : Fin 4 × Fin 4 => S.projectedUnitValuation (derivativeBracket D c p.1 p.2))
          (Finset.mem_univ (0, 1)))) (pow_pos (zero_lt_iff.mpr hnNonneg) 2)
    have h2 : (0 : Γ) < S.projectedUnitValuation 2 := by
      have := derivation_nat_cast_eq_zero (K := K) (F := F)
      exact (Valuation.pos_iff _).mpr two_ne_zero
    have hX : primaryBoundSquared D S.projectedUnitValuation S.δ0 c ≤ X ^ 2 := by
      rw [← hLt]; exact hB.2.2.1
    have hlt := differential_product_error_bound D S.projectedUnitValuation S.δ0 c X hRatioSwapOne hE h2 hX (hElim2 ▸ hPowLe) hEvent
    rw [hRatioSwapOne, one_mul] at hFourLt
    exact octic_derivative_scale_bound S c hFourK hRatioSwapOne hMaxSwap hnb hnn hlt hmi hFourLt d

end SelectionEstimates

theorem oriented_selection_bound2 (hR : DyadicOcticApproximationBounds) (hC : Choice) (hT : SelectionNondegeneracy) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (hB : IsGlobalPrimaryBound S a (algebraMap K F z) X)
    (hPowLe : S.projectedUnitValuation 2 * X < selectedSecondaryBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z))
    (hmax : ∀ d, selectedSecondaryBound D (S.w d) (S.δ d) a (algebraMap K F z) ≤ selectedSecondaryBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z))
    (q : Fin 3 × Bool) (hq : IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q))
    (hEvent : primaryBoundSquared D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q) ≤
      (S.projectedUnitValuation 2 * (e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) * f670928 D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q)) ^ 2) ^ 2)
    (hElim2 : selectedSecondaryBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) = o153732 D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) * f670928 D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q)) :
    ∃ (g : F) (k : ℕ), 0 < k ∧ S.projectedUnitValuation g * n746359 S.projectedUnitValuation a ^ k = selectedSecondaryBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) ∧
      ∀ d, S.w d g * n746359 (S.w d) a ^ k ≤ max (selectedSecondaryBound D (S.w d) (S.δ d) a (algebraMap K F z)) (S.projectedUnitValuation 2 * X) := by
  exact selection_with_differential_bound hC hT K F D S a z X hz hs hB hPowLe q hq hEvent hElim2
    (SelectionEstimates.selected_frame_bound_of_translation hR hC hT K F D S a z X hz hs hB hPowLe q hq hEvent hElim2)

def eraseOrderAddHom : (ℝ ×ₗ ℤ) →+ (ℝ ×ₗ ℤ) where
  toFun x := toLex ((ofLex x).1, 0)
  map_zero' := rfl
  map_add' x y := by
    apply (toLex : ℝ × ℤ ≃ _).symm.injective
    simp

def eraseOrder2 : Γ →*₀ Γ := WithZero.map' (AddMonoidHom.toMultiplicative eraseOrderAddHom)

theorem erase_order_monotone2 : Monotone eraseOrder2 := by
  intro x y h
  induction x using WithZero.recZeroCoe with
  | zero => simp
  | coe x =>
    induction y using WithZero.recZeroCoe with
    | zero => exact absurd h (by simp)
    | coe y =>
      simp only [eraseOrder2, WithZero.map'_coe, WithZero.coe_le_coe] at h ⊢
      rw [← Multiplicative.toAdd_le] at h ⊢
      show toLex ((ofLex (Multiplicative.toAdd x)).1, (0:ℤ)) ≤
        toLex ((ofLex (Multiplicative.toAdd y)).1, 0)
      rcases Prod.Lex.le_iff.mp h with h | ⟨h, _⟩
      · exact Prod.Lex.le_iff.mpr (Or.inl h)
      · exact Prod.Lex.le_iff.mpr (Or.inr ⟨h, le_rfl⟩)

theorem erase_order_coe2 (x : Multiplicative (ℝ ×ₗ ℤ)) :
    eraseOrder2 (x : Γ) = ((Multiplicative.ofAdd (toLex ((ofLex (Multiplicative.toAdd x)).1,
      (0:ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl

theorem erase_order_eq_self_of_order_zero {x : Γ} (h : secondaryOrder x = 0) : eraseOrder2 x = x := by
  induction x using WithZero.recZeroCoe with
  | zero => simp
  | coe x =>
    rw [erase_order_coe2]
    simp only [secondaryOrder, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero] at h
    have e : (ofLex (Multiplicative.toAdd x)) = ((ofLex (Multiplicative.toAdd x)).1, 0) :=
      Prod.ext rfl h
    exact congrArg (fun p => ((Multiplicative.ofAdd (toLex p) : Multiplicative (ℝ ×ₗ ℤ)) : Γ))
      e.symm

theorem erase_order_eq_of_dim_eq {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : size2 x = size2 y) :
    eraseOrder2 x = eraseOrder2 y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [size2, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h
  rw [erase_order_coe2, erase_order_coe2, h]

theorem erase_order_asymptotic_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (g : F) : eraseOrder2 (S.w d g) = eraseOrder2 (S.projectedUnitValuation g) := by
  by_cases hg : g = 0
  · simp [hg]
  · exact erase_order_eq_of_dim_eq ((Valuation.ne_zero_iff _).mpr hg)
      ((Valuation.ne_zero_iff _).mpr hg) (S.size d g)

theorem erase_order_differential_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) : S.projectedUnitValuation.map eraseOrder2 erase_order_monotone2 = S.projectedUnitValuation :=
  Valuation.ext fun g => by rw [Valuation.map_apply]; exact erase_order_eq_self_of_order_zero (S.real2 g)

theorem erase_order_selection_eq {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) : (S.w d).map eraseOrder2 erase_order_monotone2 = S.projectedUnitValuation :=
  Valuation.ext fun g => by
    rw [Valuation.map_apply, erase_order_asymptotic_bound]; exact erase_order_eq_self_of_order_zero (S.real2 g)

theorem erase_order_valuation_apply {F : Type} [Field F] (v : Valuation F Γ) (g : F) :
    eraseOrder2 (v g) = v.map eraseOrder2 erase_order_monotone2 g := rfl

theorem erase_order_coordinate_sup {F : Type} [Field F] (v : Valuation F Γ) (x : Fin 4 → F) :
    eraseOrder2 (n746359 v x) = n746359 (v.map eraseOrder2 erase_order_monotone2) x := by
  unfold n746359
  rw [Finset.apply_sup_eq_sup_comp_of_linearOrder _ erase_order_monotone2 rfl]
  rfl

theorem erase_order_frame_size {F : Type} [Field F] (v : Valuation F Γ) (x : Fin 4 → F) :
    eraseOrder2 (e721402 v x) = e721402 (v.map eraseOrder2 erase_order_monotone2) x := by
  unfold e721402
  rw [map_div₀, erase_order_monotone2.map_max, erase_order_coordinate_sup]
  rfl

theorem erase_order_frame_bound {F : Type} [Field F] (v : Valuation F Γ) (x : Fin 4 → F) :
    eraseOrder2 (o097893 v x) = o097893 (v.map eraseOrder2 erase_order_monotone2) x := by
  unfold o097893
  rw [map_div₀, map_pow, erase_order_coordinate_sup]
  rfl

theorem erase_order_derivative_size {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (x : Fin 4 → F) :
    eraseOrder2 (f670928 D v x) = f670928 D (v.map eraseOrder2 erase_order_monotone2) x := by
  unfold f670928
  rw [map_div₀, map_pow, erase_order_coordinate_sup,
    Finset.apply_sup_eq_sup_comp_of_linearOrder _ erase_order_monotone2 rfl]
  rfl

theorem erase_order_differential_size {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (x : Fin 4 → F) :
    eraseOrder2 (o153732 D v x) = o153732 D (v.map eraseOrder2 erase_order_monotone2) x := by
  unfold o153732
  rw [map_div₀, map_pow, erase_order_monotone2.map_max, erase_order_coordinate_sup]
  rfl

theorem erase_order_differential_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (x : Fin 4 → F)
    (hWitness : v.map eraseOrder2 erase_order_monotone2 = v) :
    eraseOrder2 (primaryBoundSquared D v δ x) = primaryBoundSquared D v δ x := by
  unfold primaryBoundSquared p531163
  rw [erase_order_monotone2.map_max, erase_order_monotone2.map_max, apply_ite eraseOrder2, map_zero]
  simp only [map_pow, map_mul, map_div₀, erase_order_monotone2.map_max, erase_order_differential_size,
    erase_order_frame_bound, erase_order_derivative_size, erase_order_frame_size, erase_order_valuation_apply, hWitness]

theorem swap_pairs_swap_pairs {F : Type} (x : Fin 4 → F) : swapPairs3 (swapPairs3 x) = x := by
  funext i; fin_cases i <;> rfl

theorem swap_pairs_eq_comp {F : Type} (x : Fin 4 → F) : swapPairs3 x = x ∘ ![2, 3, 0, 1] := by
  funext i; fin_cases i <;> rfl

theorem swap_pairs_derivative_size {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (y : Fin 4 → F) :
    (Finset.univ.sup fun q : Fin 4 × Fin 4 => v (derivativeBracket D (swapPairs3 y) q.1 q.2)) ≤
      Finset.univ.sup fun q : Fin 4 × Fin 4 => v (derivativeBracket D y q.1 q.2) := by
  refine Finset.sup_le fun p _ => ?_
  rw [swap_pairs_eq_comp]
  exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (derivativeBracket D y q.1 q.2))
    (Finset.mem_univ (![2, 3, 0, 1] p.1, ![2, 3, 0, 1] p.2))

theorem swap_pairs_selection_size {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (x : Fin 4 → F) : f670928 D v (swapPairs3 x) = f670928 D v x := by
  have hA : n746359 v (swapPairs3 x) = n746359 v x := coordinate_valuation_le_sup v x 2
  unfold f670928
  rw [hA]
  congr 1
  apply le_antisymm (swap_pairs_derivative_size D v x)
  have h := swap_pairs_derivative_size D v (swapPairs3 x)
  rwa [swap_pairs_swap_pairs] at h

theorem swap_pairs_selection_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F) (x : Fin 4 → F) :
    chartBoundSup D v δ (swapPairs3 x) = chartBoundSup D v δ x := by
  have h0 : kleinFourPermute 0 (swapPairs3 x) = kleinFourPermute 2 x := rfl
  have h1 : kleinFourPermute 1 (swapPairs3 x) = kleinFourPermute 3 x := by funext i; fin_cases i <;> rfl
  have h2 : kleinFourPermute 2 (swapPairs3 x) = kleinFourPermute 0 x := swap_pairs_swap_pairs x
  have h3 : kleinFourPermute 3 (swapPairs3 x) = kleinFourPermute 1 x := by funext i; fin_cases i <;> rfl
  unfold chartBoundSup
  simp only [sup_fin_four_eq_max, h0, h1, h2, h3]
  exact max_comm _ _

theorem swap_pairs_sup_eq {F : Type} [Field F] (v : Valuation F Γ) (x : Fin 4 → F)
    (hNonzero : ∀ i, x i ≠ 0) : 0 < n746359 v x :=
  lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr (hNonzero 0)))
    (Finset.le_sup (f := fun i => v (x i)) (Finset.mem_univ 0))

theorem swap_pairs_max_eq {F : Type} [Field F] (v : Valuation F Γ) (x : Fin 4 → F)
    (hNonzero : ∀ i, x i ≠ 0) : e721402 v x ≤ 1 := by
  unfold e721402
  rw [div_le_one₀ (swap_pairs_sup_eq v x hNonzero)]
  exact max_le (Finset.le_sup (f := fun i => v (x i)) (Finset.mem_univ 0))
    (Finset.le_sup (f := fun i => v (x i)) (Finset.mem_univ 1))

theorem swap_pairs_valuation_bound {F : Type} [Field F] (v : Valuation F Γ) (x : Fin 4 → F)
    (hNonzero : ∀ i, x i ≠ 0) (h1 : e721402 v x < 1) (h2 : e721402 v (swapPairs3 x) < 1) : False := by
  have hpos := swap_pairs_sup_eq v x hNonzero
  have hA : n746359 v (swapPairs3 x) = n746359 v x := coordinate_valuation_le_sup v x 2
  unfold e721402 at h1 h2
  rw [div_lt_one₀ hpos] at h1
  rw [hA, div_lt_one₀ hpos] at h2
  have h4 : n746359 v x = max (max (v (x 0)) (v (x 1))) (max (v (x 2)) (v (x 3))) := sup_fin_four_eq_max
  have h2' : max (v (x 2)) (v (x 3)) < n746359 v x := h2
  have h5 := max_lt h1 h2'
  rw [← h4] at h5
  exact lt_irrefl _ h5

theorem swap_pairs_selection_identity {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool)
    (s : Bool) : selectedColumn a ζ (q.1, s) = selectedColumn a ζ q ∨ selectedColumn a ζ (q.1, s) = swapPairs3 (selectedColumn a ζ q) := by
  obtain ⟨i, t⟩ := q
  cases s <;> cases t <;> simp [selectedColumn, homogeneous_vanish_of_generic, swap_pairs_swap_pairs]

theorem selection_bound_after_order_erasure (hC : Choice) (hT : SelectionNondegeneracy) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D)
    (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (q : Fin 3 × Bool)
    (hq : IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q))
    (hEvent : ¬ primaryBoundSquared D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q) ≤
      (S.projectedUnitValuation 2 * (e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) *
        f670928 D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q)) ^ 2) ^ 2) (d : S.Dir) :
    selectedSecondaryBound D (S.w d) (S.δ d) a (algebraMap K F z) =
      chartBoundSup D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) q) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hTwoPow : S.w d 2 < 1 := by
    by_contra h
    have h' := erase_order_monotone2 (not_lt.mp h)
    rw [map_one, erase_order_asymptotic_bound, erase_order_eq_self_of_order_zero (S.real2 2)] at h'
    exact absurd S.small (not_lt.mpr h')
  obtain ⟨hFourK, hCNonneg⟩ := hC K F D S.projectedUnitValuation S.δ0 a _ S.small S.alpha_grade_zero_projection hζ hs q
  obtain ⟨hqFst, -, -⟩ := hCNonneg hq
  obtain ⟨hx0, hStepAux3⟩ := hT K F D S a z 1 hz hs
  obtain ⟨hxd, hlg, hFrameCond⟩ := hStepAux3 d
  obtain ⟨s', hs'⟩ := hFrameCond q.1 ⟨q.2, hq⟩
  obtain ⟨-, hCProp⟩ := hC K F D (S.w d) (S.δ d) a _ hTwoPow (S.ap d) hζ hs (q.1, s')
  obtain ⟨hValidFst, hValidSnd, -⟩ := hCProp hs'
  have hValid2 := swap_pairs_selection_identity a (algebraMap K F z) q s'
  set c := selectedColumn a (algebraMap K F z) q with hc
  set c' := selectedColumn a (algebraMap K F z) (q.1, s') with hc'
  have hem : e721402 S.projectedUnitValuation c' = e721402 S.projectedUnitValuation c ∧ f670928 D S.projectedUnitValuation c' = f670928 D S.projectedUnitValuation c := by
    rcases hValid2 with h | h
    · rw [h]; exact ⟨rfl, rfl⟩
    · refine ⟨?_, by rw [h, swap_pairs_selection_size]⟩
      have hA : ¬ e721402 S.projectedUnitValuation c < 1 := by
        intro hlt
        have hLtBound : e721402 (S.w d) c < 1 := by
          by_contra hControl4
          have h' := erase_order_monotone2 (not_lt.mp hControl4)
          rw [map_one, erase_order_frame_size, erase_order_selection_eq] at h'
          exact absurd hlt (not_lt.mpr h')
        have hna : ¬ e721402 (S.w d) (swapPairs3 c) < 1 := swap_pairs_valuation_bound (S.w d) c hFourK.ne hLtBound
        rw [h] at hs'
        unfold IsAdmissibleBlock at hs'
        rw [if_neg hna, swap_pairs_swap_pairs] at hs'
        exact absurd hs'.1 (ne_of_lt hLtBound)
      have hq' := hq
      unfold IsAdmissibleBlock at hq'
      rw [if_neg hA] at hq'
      rw [h, hq'.1]
      exact (le_antisymm (swap_pairs_max_eq S.projectedUnitValuation c hFourK.ne) (not_lt.mp hA)).symm
  have hnd : ¬ primaryBoundSquared D (S.w d) (S.δ d) c' ≤
      (S.w d 2 * (e721402 (S.w d) c' * f670928 D (S.w d) c') ^ 2) ^ 2 := by
    intro hle
    have hm := erase_order_monotone2 hle
    rw [← hValidFst, erase_order_eq_of_dim_eq hxd hx0 hlg, hqFst,
      erase_order_differential_estimate D S.projectedUnitValuation S.δ0 c (erase_order_differential_bound S)] at hm
    simp only [map_pow, map_mul, erase_order_frame_size, erase_order_derivative_size, erase_order_valuation_apply,
      erase_order_selection_eq, hem.1, hem.2] at hm
    exact hEvent hm
  rw [hValidSnd, secondaryBound, if_neg hnd]
  rcases hValid2 with h | h
  · rw [h]
  · rw [h, swap_pairs_selection_bound]

theorem selection_bound_after_pair_swap (hC : Choice) (hT : SelectionNondegeneracy) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (q : Fin 3 × Bool)
    (hq : IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q))
    (hEvent : ¬ primaryBoundSquared D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q) ≤
      (S.projectedUnitValuation 2 * (e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) *
        f670928 D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q)) ^ 2) ^ 2)
    (hElim2 : selectedSecondaryBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) = chartBoundSup D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q))
    (hApproxDist : ∀ hK6 : Fin 4, chartBoundSup D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q) =
      chartBound5 D S.projectedUnitValuation S.δ0 (kleinFourPermute hK6 (selectedColumn a (algebraMap K F z) q)) → ∀ d,
      S.projectedUnitValuation (differentialSize D S.projectedUnitValuation S.δ0 (kleinFourPermute hK6 (selectedColumn a (algebraMap K F z) q)) -
        differentialSize D (S.w d) (S.δ d) (kleinFourPermute hK6 (selectedColumn a (algebraMap K F z) q))) <
      S.projectedUnitValuation (differentialSize D S.projectedUnitValuation S.δ0 (kleinFourPermute hK6 (selectedColumn a (algebraMap K F z) q)))) :
    ∃ (g : F) (k : ℕ), 0 < k ∧ S.projectedUnitValuation g * n746359 S.projectedUnitValuation a ^ k = selectedSecondaryBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) ∧
      ∀ d, S.w d g * n746359 (S.w d) a ^ k ≤
        max (selectedSecondaryBound D (S.w d) (S.δ d) a (algebraMap K F z)) (S.projectedUnitValuation 2 * X) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  obtain ⟨hK6, hkReal⟩ := differential_size_le_of_bounds D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q)
  refine ⟨differentialSize D S.projectedUnitValuation S.δ0 (kleinFourPermute hK6 (selectedColumn a (algebraMap K F z) q)), 1, one_pos, ?_, ?_⟩
  · rw [pow_one, hElim2, hkReal, differential_size_nonneg, coordinate_valuation_le_sup, selected_coordinate_valuation_bound S.projectedUnitValuation a (valuation_root_of_unity S.projectedUnitValuation hζ)]
    exact mul_comm _ _
  · refine weighted_bound_of_directional_approx S a (fun d => max (selectedSecondaryBound D (S.w d) (S.δ d) a (algebraMap K F z))
      (S.projectedUnitValuation 2 * X)) _ 1 fun d => ?_
    refine ⟨differentialSize D (S.w d) (S.δ d) (kleinFourPermute hK6 (selectedColumn a (algebraMap K F z) q)), ?_, hApproxDist hK6 hkReal d⟩
    have h1 := differential_size_nonneg D (S.w d) (S.δ d) (kleinFourPermute hK6 (selectedColumn a (algebraMap K F z) q))
    rw [coordinate_valuation_le_sup, selected_coordinate_valuation_bound (S.w d) a (valuation_root_of_unity (S.w d) hζ)] at h1
    rw [pow_one, mul_comm (S.w d _), ← h1, selection_bound_after_order_erasure hC hT K F D S a z hz hs q hq hEvent d]
    exact le_trans (Finset.le_sup (f := fun k => chartBound5 D (S.w d) (S.δ d)
      (kleinFourPermute k (selectedColumn a (algebraMap K F z) q))) (Finset.mem_univ hK6)) (le_max_left _ _)

theorem differential_dim_comparison {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (b : Fin 4 → F) (d : S.Dir)
    (hSumBound : S.projectedUnitValuation (differentialSize D S.projectedUnitValuation S.δ0 b - differentialSize D (S.w d) S.δ0 b) < S.projectedUnitValuation (differentialSize D S.projectedUnitValuation S.δ0 b))
    (hdl : S.projectedUnitValuation (differentialSize D (S.w d) S.δ0 b - differentialSize D (S.w d) (S.δ d) b) <
      S.projectedUnitValuation (differentialSize D S.projectedUnitValuation S.δ0 b)) :
    S.projectedUnitValuation (differentialSize D S.projectedUnitValuation S.δ0 b - differentialSize D (S.w d) (S.δ d) b) < S.projectedUnitValuation (differentialSize D S.projectedUnitValuation S.δ0 b) := by
  have h := Valuation.map_add S.projectedUnitValuation (differentialSize D S.projectedUnitValuation S.δ0 b - differentialSize D (S.w d) S.δ0 b)
    (differentialSize D (S.w d) S.δ0 b - differentialSize D (S.w d) (S.δ d) b)
  rw [sub_add_sub_cancel] at h
  exact lt_of_le_of_lt h (max_lt hSumBound hdl)

def frameDifferentialSize {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) : F :=
  derivativeBracket D b 1 3 ^ 2 * (16 * (b 0 ^ 7 * δ (b 0) + b 3 ^ 7 * δ (b 3) - b 1 ^ 7 * δ (b 1) - b 2 ^ 7 * δ (b 2)) ^ 2 - octicDifference b * (b 0 ^ 8 - b 2 ^ 8)) / (b 0 ^ 7 * b 2 ^ 14) -
    8 * (b 0 ^ 7 * δ (b 0) + b 3 ^ 7 * δ (b 3) - b 1 ^ 7 * δ (b 1) - b 2 ^ 7 * δ (b 2)) * m768693 D δ b 2 * derivativeBracket D b 1 3 / b 2 ^ 14

namespace QuarticEstimates

theorem frame_differential_size_eq {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (hD : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2)) :
    firstChartExpression D δ b - secondChartExpression D δ b = frameDifferentialSize D δ b := by
  have h0 := hb 0
  have h2 := hb 2
  have hSucc00 : (0 : Fin 4).succAbove 0 = 1 := rfl
  have ite_mem2 : (0 : Fin 4).succAbove 1 = 2 := rfl
  have hSucc02 : (0 : Fin 4).succAbove 2 = 3 := rfl
  have hSucc20 : (2 : Fin 4).succAbove 0 = 0 := rfl
  have hSucc21 : (2 : Fin 4).succAbove 1 = 1 := rfl
  have hSucc22 : (2 : Fin 4).succAbove 2 = 3 := rfl
  rw [← sub_eq_zero]
  have hk : firstChartExpression D δ b - secondChartExpression D δ b - frameDifferentialSize D δ b =
      ((
        32 * b 0 ^ 8 * b 1 * D (b 1) * δ (b 3) ^ 2
        - 32 * b 0 ^ 8 * b 1 * D (b 3) * δ (b 1) * δ (b 3)
        + 16 * b 0 ^ 8 * b 3 * D (b 3) * δ (b 1) ^ 2
        - 16 * b 0 ^ 7 * b 1 ^ 2 * D (b 0) * δ (b 3) ^ 2
        + 32 * b 0 ^ 7 * b 1 * b 3 * D (b 0) * δ (b 1) * δ (b 3)
        - 16 * b 0 ^ 7 * b 3 ^ 2 * D (b 0) * δ (b 1) ^ 2 - 16 * b 1 ^ 9 * D (b 1) * δ (b 3) ^ 2
        + 32 * b 1 ^ 9 * D (b 3) * δ (b 1) * δ (b 3)
        - 32 * b 1 ^ 8 * b 3 * D (b 1) * δ (b 1) * δ (b 3)
        - 16 * b 1 ^ 8 * b 3 * D (b 3) * δ (b 1) ^ 2
        + 16 * b 1 ^ 7 * b 3 ^ 2 * D (b 1) * δ (b 1) ^ 2 + b 1 ^ 2 * b 2 ^ 8 * b 3 * D (b 3)
        - 16 * b 1 ^ 2 * b 2 ^ 7 * D (b 2) * δ (b 3) ^ 2
        + 32 * b 1 ^ 2 * b 2 ^ 7 * D (b 3) * δ (b 2) * δ (b 3)
        - 16 * b 1 ^ 2 * b 3 ^ 7 * D (b 3) * δ (b 3) ^ 2 - b 1 * b 2 ^ 8 * b 3 ^ 2 * D (b 1)
        - 32 * b 1 * b 2 ^ 7 * b 3 * D (b 1) * δ (b 2) * δ (b 3)
        + 32 * b 1 * b 2 ^ 7 * b 3 * D (b 2) * δ (b 1) * δ (b 3)
        - 32 * b 1 * b 2 ^ 7 * b 3 * D (b 3) * δ (b 1) * δ (b 2)
        + 32 * b 1 * b 3 ^ 8 * D (b 1) * δ (b 3) ^ 2
        - 32 * b 2 ^ 8 * b 3 * D (b 1) * δ (b 1) * δ (b 3)
        + 16 * b 2 ^ 8 * b 3 * D (b 3) * δ (b 1) ^ 2
        + 32 * b 2 ^ 7 * b 3 ^ 2 * D (b 1) * δ (b 1) * δ (b 2)
        - 16 * b 2 ^ 7 * b 3 ^ 2 * D (b 2) * δ (b 1) ^ 2
        ) * ((b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3)) -
          (b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2))) + (
        -16 * b 0 ^ 8 * D (b 1) ^ 2 * δ (b 3) ^ 2
        + 32 * b 0 ^ 8 * D (b 1) * D (b 3) * δ (b 1) * δ (b 3)
        - 16 * b 0 ^ 8 * D (b 3) ^ 2 * δ (b 1) ^ 2
        - 32 * b 0 ^ 7 * b 3 * D (b 0) * D (b 1) * δ (b 1) * δ (b 3)
        + 16 * b 0 ^ 7 * b 3 * D (b 0) * D (b 3) * δ (b 1) ^ 2
        + 16 * b 1 ^ 8 * D (b 1) ^ 2 * δ (b 3) ^ 2
        - 32 * b 1 ^ 8 * D (b 1) * D (b 3) * δ (b 1) * δ (b 3)
        + 16 * b 1 ^ 8 * D (b 3) ^ 2 * δ (b 1) ^ 2
        + 32 * b 1 ^ 7 * b 3 * D (b 1) ^ 2 * δ (b 1) * δ (b 3)
        - 16 * b 1 ^ 7 * b 3 * D (b 1) * D (b 3) * δ (b 1) ^ 2 - b 1 ^ 2 * b 2 ^ 8 * D (b 3) ^ 2
        + b 1 * b 2 ^ 8 * b 3 * D (b 1) * D (b 3)
        + 32 * b 1 * b 2 ^ 7 * D (b 1) * D (b 2) * δ (b 3) ^ 2
        - 32 * b 1 * b 2 ^ 7 * D (b 1) * D (b 3) * δ (b 2) * δ (b 3)
        - 32 * b 1 * b 2 ^ 7 * D (b 2) * D (b 3) * δ (b 1) * δ (b 3)
        + 32 * b 1 * b 2 ^ 7 * D (b 3) ^ 2 * δ (b 1) * δ (b 2)
        - 16 * b 2 ^ 8 * D (b 1) ^ 2 * δ (b 3) ^ 2
        + 32 * b 2 ^ 8 * D (b 1) * D (b 3) * δ (b 1) * δ (b 3)
        - 16 * b 2 ^ 8 * D (b 3) ^ 2 * δ (b 1) ^ 2
        + 32 * b 2 ^ 7 * b 3 * D (b 1) ^ 2 * δ (b 2) * δ (b 3)
        - 32 * b 2 ^ 7 * b 3 * D (b 1) * D (b 3) * δ (b 1) * δ (b 2)
        + 16 * b 2 ^ 7 * b 3 * D (b 2) * D (b 3) * δ (b 1) ^ 2
        - 16 * b 3 ^ 8 * D (b 1) ^ 2 * δ (b 3) ^ 2
        ) * ((b 0 ^ 8 + b 3 ^ 8) - (b 1 ^ 8 + b 2 ^ 8))) / (b 0 ^ 7 * b 2 ^ 14) := by
    simp only [firstChartExpression, secondChartExpression, frameDifferentialSize, m768693, deletedRowDerivativeMinor, derivativeBracket, octicDifference, Matrix.det_fin_three,
      Matrix.of_apply, Function.comp_apply, hSucc00, ite_mem2, hSucc02, hSucc20, hSucc21, hSucc22, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    field_simp
    ring
  rw [hk, sub_eq_zero.mpr hD, sub_eq_zero.mpr heq]
  simp

theorem pair_difference_identity {F : Type} [Field F] (h2 : (2 : F) ≠ 0) (projectedUnitValuation hWidthBound two_mul_dist_le_of_geodesics hMul7 : F)
    (heq : projectedUnitValuation ^ 2 + hMul7 ^ 2 = hWidthBound ^ 2 + two_mul_dist_le_of_geodesics ^ 2) :
    (projectedUnitValuation + hMul7 - hWidthBound - two_mul_dist_le_of_geodesics) ^ 2 / 2 = (projectedUnitValuation - hWidthBound) * (projectedUnitValuation - two_mul_dist_le_of_geodesics) + (projectedUnitValuation + hMul7 - hWidthBound - two_mul_dist_le_of_geodesics) * hMul7 ∧
      ((projectedUnitValuation + hMul7 - hWidthBound - two_mul_dist_le_of_geodesics) ^ 2 / 2) ^ 2 - (projectedUnitValuation ^ 2 - hWidthBound ^ 2) * (projectedUnitValuation ^ 2 - two_mul_dist_le_of_geodesics ^ 2) =
        2 * ((projectedUnitValuation + hMul7 - hWidthBound - two_mul_dist_le_of_geodesics) ^ 2 / 2 * hMul7 ^ 2 + (projectedUnitValuation - hWidthBound) * (projectedUnitValuation - two_mul_dist_le_of_geodesics) *
          ((projectedUnitValuation + hMul7 - hWidthBound - two_mul_dist_le_of_geodesics) * hMul7 + projectedUnitValuation * ((projectedUnitValuation - hWidthBound) + (projectedUnitValuation - two_mul_dist_le_of_geodesics)))) -
          4 * (projectedUnitValuation ^ 2 * ((projectedUnitValuation - hWidthBound) * (projectedUnitValuation - two_mul_dist_le_of_geodesics))) := by
  have hsq : (projectedUnitValuation + hMul7 - hWidthBound - two_mul_dist_le_of_geodesics) ^ 2 =
      2 * ((projectedUnitValuation - hWidthBound) * (projectedUnitValuation - two_mul_dist_le_of_geodesics) + (projectedUnitValuation + hMul7 - hWidthBound - two_mul_dist_le_of_geodesics) * hMul7) := by
    linear_combination (-1 : F) * heq
  have h1 : (projectedUnitValuation + hMul7 - hWidthBound - two_mul_dist_le_of_geodesics) ^ 2 / 2 = (projectedUnitValuation - hWidthBound) * (projectedUnitValuation - two_mul_dist_le_of_geodesics) + (projectedUnitValuation + hMul7 - hWidthBound - two_mul_dist_le_of_geodesics) * hMul7 := by
    rw [hsq, mul_div_cancel_left₀ _ h2]
  refine ⟨h1, ?_⟩
  rw [h1]
  linear_combination (-(hMul7 ^ 2)) * heq

theorem valuation_pair_difference_bound3 {F : Type} [Field F] (v : Valuation F Γ) (h2 : (2 : F) ≠ 0)
    (projectedUnitValuation hWidthBound two_mul_dist_le_of_geodesics hMul7 : F) (Q : Γ) (h3 : v hMul7 = Q)
    (heq : projectedUnitValuation ^ 2 + hMul7 ^ 2 = hWidthBound ^ 2 + two_mul_dist_le_of_geodesics ^ 2) :
    v ((projectedUnitValuation + hMul7 - hWidthBound - two_mul_dist_le_of_geodesics) ^ 2 / 2) ≤ max (v ((projectedUnitValuation - hWidthBound) * (projectedUnitValuation - two_mul_dist_le_of_geodesics))) (v 2 * Q ^ 2) := by
  have auxiliaryBlockCompatibility := (pair_difference_identity h2 projectedUnitValuation hWidthBound two_mul_dist_le_of_geodesics hMul7 heq).1
  have hy2 : v ((projectedUnitValuation + hMul7 - hWidthBound - two_mul_dist_le_of_geodesics) ^ 2 / 2) * v 2 = v (projectedUnitValuation + hMul7 - hWidthBound - two_mul_dist_le_of_geodesics) ^ 2 := by
    rw [← map_mul, ← map_pow, div_mul_cancel₀ _ h2]
  rcases le_or_gt (v ((projectedUnitValuation + hMul7 - hWidthBound - two_mul_dist_le_of_geodesics) ^ 2 / 2)) (v ((projectedUnitValuation - hWidthBound) * (projectedUnitValuation - two_mul_dist_le_of_geodesics))) with hc | hc
  · exact le_max_of_le_left hc
  · apply le_max_of_le_right
    have hle : v ((projectedUnitValuation + hMul7 - hWidthBound - two_mul_dist_le_of_geodesics) ^ 2 / 2) ≤ v (projectedUnitValuation + hMul7 - hWidthBound - two_mul_dist_le_of_geodesics) * Q := by
      have h := v.map_add ((projectedUnitValuation - hWidthBound) * (projectedUnitValuation - two_mul_dist_le_of_geodesics)) ((projectedUnitValuation + hMul7 - hWidthBound - two_mul_dist_le_of_geodesics) * hMul7)
      rw [← auxiliaryBlockCompatibility, map_mul (v) (projectedUnitValuation + hMul7 - hWidthBound - two_mul_dist_le_of_geodesics) hMul7, h3] at h
      rcases le_max_iff.mp h with h | h
      · exact absurd h (not_le.mpr hc)
      · exact h
    have hRealization : v (projectedUnitValuation + hMul7 - hWidthBound - two_mul_dist_le_of_geodesics) ≤ v 2 * Q := by
      rcases eq_or_ne (v (projectedUnitValuation + hMul7 - hWidthBound - two_mul_dist_le_of_geodesics)) 0 with hMulNeZero | hMulNeZero
      · rw [hMulNeZero]; exact zero_le
      · apply le_of_mul_le_mul_left _ (zero_lt_iff.mpr hMulNeZero)
        calc v (projectedUnitValuation + hMul7 - hWidthBound - two_mul_dist_le_of_geodesics) * v (projectedUnitValuation + hMul7 - hWidthBound - two_mul_dist_le_of_geodesics) = v (projectedUnitValuation + hMul7 - hWidthBound - two_mul_dist_le_of_geodesics) ^ 2 :=
              (sq _).symm
          _ = v ((projectedUnitValuation + hMul7 - hWidthBound - two_mul_dist_le_of_geodesics) ^ 2 / 2) * v 2 := hy2.symm
          _ ≤ v (projectedUnitValuation + hMul7 - hWidthBound - two_mul_dist_le_of_geodesics) * Q * v 2 := mul_le_mul' hle le_rfl
          _ = v (projectedUnitValuation + hMul7 - hWidthBound - two_mul_dist_le_of_geodesics) * (v 2 * Q) := by ac_rfl
    calc v ((projectedUnitValuation + hMul7 - hWidthBound - two_mul_dist_le_of_geodesics) ^ 2 / 2) ≤ v (projectedUnitValuation + hMul7 - hWidthBound - two_mul_dist_le_of_geodesics) * Q := hle
      _ ≤ v 2 * Q * Q := mul_le_mul' hRealization le_rfl
      _ = v 2 * Q ^ 2 := by rw [sq, mul_assoc]

theorem valuation_pair_bound_of_max {F : Type} [Field F] (v : Valuation F Γ) (x y : F) (M : Γ)
    (h1 : v (x + y) ≤ M) (h2 : v y ≤ M) : v x ≤ M := by
  have h := v.map_sub_le h1 h2
  rwa [add_sub_cancel_right] at h

theorem valuation_linear_error_bound {F : Type} [Field F] (v : Valuation F Γ) (g y e projectedUnitValuation hMul7 P R : F)
    (N M : Γ) (htLower : v 2 ≤ 1) (hPRLe : v (P * R) ≤ M) (hScaleBound : v 2 * N ^ 8 ≤ M)
    (hg : v g ≤ v 2 * N ^ 8) (hy : v y ≤ M) (he : v e ≤ N ^ 4) (hw0 : v projectedUnitValuation = N ^ 4)
    (hPowBound : v hMul7 = N ^ 4) (hs : v (P + R) ≤ N ^ 4) :
    v (g ^ 2 - 2 * y * g + (2 * (y * hMul7 ^ 2 + P * R * (e * hMul7 + projectedUnitValuation * (P + R))) -
      4 * (projectedUnitValuation ^ 2 * (P * R)))) ≤ v 2 * (M * N ^ 8) := by
  have hEightLower : (N ^ 4) ^ 2 = N ^ 8 := by rw [← pow_mul]
  have hBounds2 : v (e * hMul7 + projectedUnitValuation * (P + R)) ≤ N ^ 8 := by
    rw [← hEightLower, sq]
    refine v.map_add_le ?_ ?_
    · rw [map_mul, hPowBound]; exact mul_le_mul' he le_rfl
    · rw [map_mul, hw0]; exact mul_le_mul' le_rfl hs
  have hS : v (y * hMul7 ^ 2 + P * R * (e * hMul7 + projectedUnitValuation * (P + R))) ≤ M * N ^ 8 := by
    refine v.map_add_le ?_ ?_
    · rw [map_mul, map_pow, hPowBound, hEightLower]; exact mul_le_mul' hy le_rfl
    · rw [map_mul (v) (P * R)]; exact mul_le_mul' hPRLe hBounds2
  have h4 : v (4 : F) ≤ v 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    calc v 2 * v 2 ≤ v 2 * 1 := mul_le_mul' le_rfl htLower
      _ = v 2 := mul_one _
  refine v.map_add_le (v.map_sub_le ?_ ?_) (v.map_sub_le ?_ ?_)
  · rw [map_pow, sq]
    calc v g * v g ≤ (v 2 * N ^ 8) * M := mul_le_mul' hg (hg.trans hScaleBound)
      _ = v 2 * (M * N ^ 8) := by ac_rfl
  · rw [map_mul, map_mul]
    calc v 2 * v y * v g ≤ v 2 * M * (v 2 * N ^ 8) := mul_le_mul' (mul_le_mul' le_rfl hy) hg
      _ ≤ 1 * M * (v 2 * N ^ 8) := mul_le_mul' (mul_le_mul' htLower le_rfl) le_rfl
      _ = v 2 * (M * N ^ 8) := by rw [one_mul]; ac_rfl
  · rw [map_mul]; exact mul_le_mul' le_rfl hS
  · rw [map_mul, map_mul (v) (projectedUnitValuation ^ 2), map_pow, hw0, hEightLower]
    calc v 4 * (N ^ 8 * v (P * R)) ≤ v 2 * (N ^ 8 * M) := mul_le_mul' h4 (mul_le_mul' le_rfl hPRLe)
      _ = v 2 * (M * N ^ 8) := by ac_rfl

theorem valuation_coordinate_error_bound {F : Type} [Field F] (v : Valuation F Γ) (p X H m c0 c2 hParamEq : F)
    (N E M : Γ) (hN : 0 < N) (hc0 : v c0 = N) (hcBound3 : v c2 = N) (hp : v p ≤ E * N ^ 2)
    (hm : v m ≤ E * N ^ 3) (hM : M ≤ max (v hParamEq / N ^ 8) (v 2) * N ^ 8)
    (hX : v X ≤ v 2 * (M * N ^ 8)) (hH : v (4 * H) ≤ M) :
    N * v (p ^ 2 * X / (c0 ^ 7 * c2 ^ 14) - 8 * H * m * p / c2 ^ 14) ≤
      v 2 * E ^ 2 * max (v hParamEq / N ^ 8) (v 2) := by
  have hA : N ^ 9 * v (p ^ 2 * X / (c0 ^ 7 * c2 ^ 14)) ≤ v 2 * E ^ 2 * M := by
    simp only [map_div₀, map_mul, map_pow, hc0, hcBound3]
    rw [← mul_div_assoc, div_le_iff₀ (mul_pos (pow_pos hN 7) (pow_pos hN 14))]
    calc N ^ 9 * (v p ^ 2 * v X) = N ^ 9 * (v p * v p * v X) := by rw [sq]
      _ ≤ N ^ 9 * (E * N ^ 2 * (E * N ^ 2) * (v 2 * (M * N ^ 8))) :=
          mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul' hp hp) hX)
      _ = v 2 * E ^ 2 * M * (N ^ 7 * N ^ 14) := by
          rw [sq E, show N ^ 7 * N ^ 14 = N ^ 9 * (N ^ 2 * (N ^ 2 * N ^ 8)) by
            simp only [← pow_add]]
          ac_rfl
  have hMulLe33 : v (8 : F) * v H = v 2 * v (4 * H) := by
    rw [show (8 : F) = 2 * 4 by norm_num, map_mul, map_mul (v) 4 H, mul_assoc]
  have hB : N ^ 9 * v (8 * H * m * p / c2 ^ 14) ≤ v 2 * E ^ 2 * M := by
    simp only [map_div₀, map_mul, map_pow, hcBound3]
    rw [← mul_div_assoc, div_le_iff₀ (pow_pos hN 14), hMulLe33]
    calc N ^ 9 * (v 2 * v (4 * H) * v m * v p) ≤ N ^ 9 * (v 2 * M * (E * N ^ 3) * (E * N ^ 2)) :=
          mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hH) hm) hp)
      _ = v 2 * E ^ 2 * M * N ^ 14 := by
          rw [show N ^ 14 = N ^ 9 * (N ^ 3 * N ^ 2) by rw [← pow_add, ← pow_add], sq E]
          ac_rfl
  have hR : v 2 * E ^ 2 * M ≤ v 2 * E ^ 2 * max (v hParamEq / N ^ 8) (v 2) * N ^ 8 := by
    rw [mul_assoc (v 2 * E ^ 2)]
    exact mul_le_mul' le_rfl hM
  have hEightLower : 0 < N ^ 8 := pow_pos hN 8
  have key : N ^ 9 * v (p ^ 2 * X / (c0 ^ 7 * c2 ^ 14) - 8 * H * m * p / c2 ^ 14) ≤
      v 2 * E ^ 2 * M := by
    refine (mul_le_mul' le_rfl (Valuation.map_sub _ _ _)).trans ?_
    rcases le_total (v (p ^ 2 * X / (c0 ^ 7 * c2 ^ 14))) (v (8 * H * m * p / c2 ^ 14)) with h | h
    · rw [max_eq_right h]; exact hB
    · rw [max_eq_left h]; exact hA
  apply le_of_mul_le_mul_left _ hEightLower
  rw [← mul_assoc, ← pow_succ, mul_comm (N ^ 8)]
  exact key.trans hR


theorem frame_coordinate_error_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (h2 : (2 : F) ≠ 0) (hb : ∀ i, b i ≠ 0)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (imported_bound_spec : ∀ i, v (b i) = n746359 v b)
    (hrel : v (4 * (b 0 ^ 7 * δ (b 0) + b 3 ^ 7 * δ (b 3) - b 1 ^ 7 * δ (b 1) - b 2 ^ 7 * δ (b 2)) + (b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4) ^ 2 / 2) ≤ v 2 * n746359 v b ^ 8)
    (hjm : normalizedCubicMinorSup D v δ b ≤ f670928 D v b) :
    n746359 v b * v (frameDifferentialSize D δ b) ≤
      v 2 * f670928 D v b ^ 2 * max (v ((b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4)) / n746359 v b ^ 8) (v 2) := by
  have hNBound : 0 < n746359 v b := by
    rw [← imported_bound_spec 0]; exact zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr (hb 0))
  have htLower : v (2 : F) ≤ 1 := by
    have h := v.map_add (1 : F) 1
    rwa [one_add_one_eq_two, map_one, max_self] at h
  have hw : ∀ i, v (b i ^ 4) = n746359 v b ^ 4 := fun i => by rw [map_pow, imported_bound_spec]
  have hSumZero8 : (b 0 ^ 4) ^ 2 + (b 3 ^ 4) ^ 2 = (b 1 ^ 4) ^ 2 + (b 2 ^ 4) ^ 2 := by
    simp only [← pow_mul]; exact heq
  have hEightLower : (n746359 v b ^ 4) ^ 2 = n746359 v b ^ 8 := by rw [← pow_mul]
  have hy := valuation_pair_difference_bound3 v h2 _ _ _ _ _ (hw 3) hSumZero8
  rw [hEightLower] at hy
  have auxiliaryBlockCompatibility := (pair_difference_identity h2 _ _ _ _ hSumZero8).2
  have hValE : v (b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4) ≤ n746359 v b ^ 4 :=
    v.map_sub_le (v.map_sub_le (v.map_add_le (hw 0).le (hw 3).le) (hw 1).le) (hw 2).le
  have hs : v ((b 0 ^ 4 - b 1 ^ 4) + (b 0 ^ 4 - b 2 ^ 4)) ≤ n746359 v b ^ 4 :=
    v.map_add_le (v.map_sub_le (hw 0).le (hw 1).le) (v.map_sub_le (hw 0).le (hw 2).le)
  have hLabelBound : v (derivativeBracket D b 1 3) ≤ f670928 D v b * n746359 v b ^ 2 := by
    unfold f670928
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hNBound.ne')]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (derivativeBracket D b q.1 q.2))
      (Finset.mem_univ (1, 3))
  have hmi : v (m768693 D δ b 2) ≤ f670928 D v b * n746359 v b ^ 3 := by
    have h := (Finset.le_sup (f := normalizedCubicMinor D v δ b) (Finset.mem_univ 2)).trans hjm
    unfold normalizedCubicMinor at h
    rwa [div_le_iff₀ (pow_pos hNBound 3)] at h
  have hbe : octicDifference b * (b 0 ^ 8 - b 2 ^ 8) =
      ((b 0 ^ 4) ^ 2 - (b 1 ^ 4) ^ 2) * ((b 0 ^ 4) ^ 2 - (b 2 ^ 4) ^ 2) := by
    unfold octicDifference; ring
  have hsplit : ∀ H y X : F,
      16 * H ^ 2 - X = (4 * H + y) ^ 2 - 2 * y * (4 * H + y) + (y ^ 2 - X) :=
    fun H y X => by ring
  have hH := valuation_pair_bound_of_max v _ _ _ (hrel.trans (le_max_right _ _)) hy
  have hM : max (v ((b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4))) (v 2 * n746359 v b ^ 8) ≤
      max (v ((b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4)) / n746359 v b ^ 8) (v 2) * n746359 v b ^ 8 := by
    refine max_le ?_ (mul_le_mul' (le_max_right _ _) le_rfl)
    rw [← div_le_iff₀ (pow_pos hNBound 8)]
    exact le_max_left _ _
  rw [frameDifferentialSize, hbe, hsplit _ ((b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4) ^ 2 / 2), auxiliaryBlockCompatibility]
  exact valuation_coordinate_error_bound v _ _ _ _ _ _ _ _ _ _ hNBound (imported_bound_spec 0) (imported_bound_spec 2) hLabelBound hmi hM
    (valuation_linear_error_bound v _ _ _ _ _ _ _ _ _ htLower (le_max_left _ _) (le_max_right _ _) hrel hy hValE
      (hw 0) (hw 3) hs) hH

theorem valuation_pair_bound_with_error {F : Type} [Field F] (v : Valuation F Γ) (x y : F) (M E : Γ)
    (hM : M ≠ 0) (hy : v y = M) :
    (E * max (v (x - y) / M) (v 2)) ^ 2 ≤
      max (E ^ 2 * (v (x ^ 2 - y ^ 2) / M ^ 2) ^ 2 / max (v (x ^ 2 - y ^ 2) / M ^ 2) (v 4))
        ((v 2 * E) ^ 2) := by
  by_cases hp : v (x - y) / M ≤ v 2
  · rw [max_eq_right hp, mul_comm E]
    exact le_max_right _ _
  · rw [not_le] at hp
    have hp0 : v (x - y) / M ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hp)
    have hxy : v (x - y) = v (x - y) / M * M := by rw [div_mul_cancel₀ _ hM]
    have hTwo2 : v (2 * y) < v (x - y) := by
      rw [map_mul, hy, hxy]
      exact mul_lt_mul_of_pos_right hp (zero_lt_iff.mpr hM)
    have hsum : v (x + y) = v (x - y) := by
      have e : x + y = (x - y) + 2 * y := by ring
      rw [e]
      exact Valuation.map_add_eq_of_lt_left v hTwo2
    have hsq : v (x ^ 2 - y ^ 2) / M ^ 2 = (v (x - y) / M) ^ 2 := by
      have e : x ^ 2 - y ^ 2 = (x - y) * (x + y) := by ring
      rw [e, map_mul, hsum, ← pow_two, div_pow]
    have hFourth2 : v 4 ≤ (v (x - y) / M) ^ 2 := by
      rw [show (4 : F) = 2 ^ 2 by norm_num, map_pow]
      exact pow_le_pow_left' hp.le 2
    rw [hsq, max_eq_left hFourth2, max_eq_left hp.le, mul_div_assoc, sq ((v (x - y) / M) ^ 2),
      mul_div_cancel_right₀ _ (pow_ne_zero 2 hp0), mul_pow]
    exact le_max_left _ _

theorem frame_differential_error_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (c : Fin 4 → F) (hc : ∀ i, c i ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (imported_bound_spec : ∀ i, v (c i) = n746359 v c) :
    (f670928 D v c ^ 2 * max (v (c 0 ^ 4 - c 1 ^ 4) / n746359 v c ^ 4) (v 2)) ^ 2 ≤
             max (p531163 D v c) ((v 2 * f670928 D v c ^ 2) ^ 2) ∧
      (f670928 D v c ^ 2 * max (v (c 2 ^ 4 - c 3 ^ 4) / n746359 v c ^ 4) (v 2)) ^ 2 ≤
        max (p531163 D v c) ((v 2 * f670928 D v c ^ 2) ^ 2) := by
  have hN : n746359 v c ≠ 0 := by
    rw [← imported_bound_spec 0]
    exact (Valuation.ne_zero_iff v).mpr (hc 0)
  have hem : e721402 v c = 1 := by
    unfold e721402
    rw [imported_bound_spec 0, imported_bound_spec 1, max_self, div_self hN]
  have hpos : p531163 D v c = (f670928 D v c ^ 2) ^ 2 * (v (octicDifference c) / (n746359 v c ^ 4) ^ 2) ^ 2 /
      max (v (octicDifference c) / (n746359 v c ^ 4) ^ 2) (v 4) := by
    unfold p531163 o097893
    rw [hem, ← pow_mul, ← pow_mul]
    simp only [one_pow, one_mul, mul_one]
  have hx : ∀ i, v (c i ^ 4) = n746359 v c ^ 4 := fun i => by rw [map_pow, imported_bound_spec]
  have e1 : (c 0 ^ 4) ^ 2 - (c 1 ^ 4) ^ 2 = octicDifference c := by
    unfold octicDifference
    ring
  have e2 : (c 2 ^ 4) ^ 2 - (c 3 ^ 4) ^ 2 = octicDifference c := by
    unfold octicDifference
    linear_combination -heq
  rw [hpos]
  constructor
  · have h := valuation_pair_bound_with_error v (c 0 ^ 4) (c 1 ^ 4) (n746359 v c ^ 4) (f670928 D v c ^ 2)
      (pow_ne_zero 4 hN) (hx 1)
    rwa [e1] at h
  · have h := valuation_pair_bound_with_error v (c 2 ^ 4) (c 3 ^ 4) (n746359 v c ^ 4) (f670928 D v c ^ 2)
      (pow_ne_zero 4 hN) (hx 3)
    rwa [e2] at h

theorem sup_comp_perm {ι : Type} [Fintype ι] (f : ι → Γ) (σ : Equiv.Perm ι) :
    (Finset.univ.sup fun i => f (σ i)) = Finset.univ.sup f := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := f) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun i => f (σ i)) (Finset.mem_univ (σ.symm i))
    simpa using h

theorem frame_size_comp_perm {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (a c : Fin 4 → F) (σ : Equiv.Perm (Fin 4))
    (k : Fin 4) : v (deletedRowDerivativeMinor D (a ∘ σ) (c ∘ σ) k) = v (deletedRowDerivativeMinor D a c (σ k)) := by
  have hNonzero : ∀ i : Fin 3, σ (k.succAbove i) ≠ σ k := fun i h =>
    Fin.succAbove_ne k i (σ.injective h)
  choose τ hτ using fun i => Fin.exists_succAbove_eq (hNonzero i)
  have hinj : Function.Injective τ := by
    intro i j h
    have h' := congrArg (σ k).succAbove h
    rw [hτ, hτ] at h'
    exact Fin.succAbove_right_injective (σ.injective h')
  let permTau : Equiv.Perm (Fin 3) := Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hinj)
  have hm : (Matrix.of fun (i j : Fin 3) => ![(a ∘ σ) (k.succAbove i),
        D ((a ∘ σ) (k.succAbove i)), (c ∘ σ) (k.succAbove i)] j) =
      (Matrix.of fun (i j : Fin 3) => ![a ((σ k).succAbove i), D (a ((σ k).succAbove i)),
        c ((σ k).succAbove i)] j).submatrix permTau id := by
    ext i j
    simp [permTau, hτ]
  unfold deletedRowDerivativeMinor
  rw [hm, Matrix.det_permute, map_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign permTau) with h | h <;> simp [h]

theorem frame_differential_size_comp_perm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    n746359 v (b ∘ σ) = n746359 v b ∧ f670928 D v (b ∘ σ) = f670928 D v b ∧ normalizedCubicMinorSup D v δ (b ∘ σ) = normalizedCubicMinorSup D v δ b := by
  have hA : n746359 v (b ∘ σ) = n746359 v b := sup_comp_perm (fun i => v (b i)) σ
  refine ⟨hA, ?_, ?_⟩
  · unfold f670928
    rw [hA]
    congr 1
    exact sup_comp_perm (fun q : Fin 4 × Fin 4 => v (derivativeBracket D b q.1 q.2)) (σ.prodCongr σ)
  · have h : ∀ k, normalizedCubicMinor D v δ (b ∘ σ) k = normalizedCubicMinor D v δ b (σ k) := by
      intro k
      simp only [normalizedCubicMinor, hA]
      congr 1
      show v (4 * deletedRowDerivativeMinor D (b ∘ σ) ((δ ∘ b) ∘ σ) k) = v (4 * deletedRowDerivativeMinor D b (δ ∘ b) (σ k))
      rw [map_mul, map_mul, frame_size_comp_perm]
    unfold normalizedCubicMinorSup
    rw [show normalizedCubicMinor D v δ (b ∘ σ) = fun k => normalizedCubicMinor D v δ b (σ k) from funext h]
    exact sup_comp_perm _ σ

theorem valuation_pair_bound_of_scale {F : Type} [Field F] (v : Valuation F Γ) (x y : F) (N : Γ)
    (hm : max (v x) (v y) = N) (hs : v (x ^ 8 - y ^ 8) < N ^ 8) : v x = N ∧ v y = N := by
  have key : ∀ x y : F, max (v x) (v y) = N → v (x ^ 8 - y ^ 8) < N ^ 8 → v x = N := by
    intro x y hm hs
    by_contra hNonzero
    have hlt : v x < N := lt_of_le_of_ne (hm ▸ le_max_left _ _) hNonzero
    have hClosed3 : v y = N := by
      rcases max_choice (v x) (v y) with h | h
      · rw [h] at hm; exact absurd hm (ne_of_lt hlt)
      · rw [h] at hm; exact hm
    have hMulLe33 : v (x ^ 8) < v (y ^ 8) := by
      rw [map_pow, map_pow, hClosed3]; exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right v hMulLe33, map_pow, hClosed3] at hs
    exact lt_irrefl _ hs
  refine ⟨key x y hm hs, key y x (by rw [max_comm]; exact hm) ?_⟩
  rw [Valuation.map_sub_swap]; exact hs

theorem reindexed_coordinate_sup_bound {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F)
    (hc : ∀ i, c i ≠ 0) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (h1 : e721402 v c = 1)
    (h2 : e721402 v (swapPairs3 c) = 1) (hnb : o097893 v c < 1) : ∀ i, v (c i) = n746359 v c := by
  have hpos := swap_pairs_sup_eq v c hc
  have hA : n746359 v (swapPairs3 c) = n746359 v c := coordinate_valuation_le_sup v c 2
  unfold e721402 at h1 h2
  unfold o097893 octicDifference at hnb
  rw [div_eq_one_iff_eq hpos.ne'] at h1
  rw [hA, div_eq_one_iff_eq hpos.ne'] at h2
  change max (v (c 2)) (v (c 3)) = n746359 v c at h2
  rw [div_lt_one₀ (pow_pos hpos 8)] at hnb
  have hb : c 0 ^ 8 - c 1 ^ 8 = c 2 ^ 8 - c 3 ^ 8 := by linear_combination heq
  obtain ⟨e0, e1⟩ := valuation_pair_bound_of_scale v (c 0) (c 1) _ h1 hnb
  obtain ⟨e2, e3⟩ := valuation_pair_bound_of_scale v (c 2) (c 3) _ h2 (hb ▸ hnb)
  intro i; fin_cases i
  · exact e0
  · exact e1
  · exact e2
  · exact e3

theorem exists_perm_reindex {F : Type} (c : Fin 4 → F) (k : Fin 4) :
    ∃ σ : Equiv.Perm (Fin 4), kleinFourPermute k c = c ∘ σ := by
  fin_cases k
  · exact ⟨1, rfl⟩
  · exact ⟨Equiv.swap 0 1 * Equiv.swap 2 3, by funext i; fin_cases i <;> rfl⟩
  · exact ⟨Equiv.swap 0 2 * Equiv.swap 1 3, by funext i; fin_cases i <;> rfl⟩
  · exact ⟨Equiv.swap 0 3 * Equiv.swap 1 2, by funext i; fin_cases i <;> rfl⟩

theorem octic_eq_reindex {F : Type} [Field F] (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (k : Fin 4) :
    kleinFourPermute k c 0 ^ 8 + kleinFourPermute k c 3 ^ 8 = kleinFourPermute k c 1 ^ 8 + kleinFourPermute k c 2 ^ 8 := by
  fin_cases k
  · exact heq
  · change c 1 ^ 8 + c 2 ^ 8 = c 0 ^ 8 + c 3 ^ 8; exact heq.symm
  · change c 2 ^ 8 + c 1 ^ 8 = c 3 ^ 8 + c 0 ^ 8; linear_combination -heq
  · change c 3 ^ 8 + c 0 ^ 8 = c 2 ^ 8 + c 1 ^ 8; linear_combination heq

theorem valuation_reindex_bound {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F) (k : Fin 4) :
    v (kleinFourPermute k c 0 ^ 4 - kleinFourPermute k c 1 ^ 4) = v (c 0 ^ 4 - c 1 ^ 4) ∨
      v (kleinFourPermute k c 0 ^ 4 - kleinFourPermute k c 1 ^ 4) = v (c 2 ^ 4 - c 3 ^ 4) := by
  fin_cases k
  · exact Or.inl rfl
  · exact Or.inl (Valuation.map_sub_swap v (c 1 ^ 4) (c 0 ^ 4))
  · exact Or.inr rfl
  · exact Or.inr (Valuation.map_sub_swap v (c 3 ^ 4) (c 2 ^ 4))

theorem reindex_derivative_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (σ : Equiv.Perm (Fin 4))
    (hc : ∀ i, c i ≠ 0) (imported_bound_spec : ∀ i, v (c i) = n746359 v c) (hjm : normalizedCubicMinorSup D v δ c < f670928 D v c) :
    (∀ i, (c ∘ σ) i ≠ 0) ∧ (∀ i, v ((c ∘ σ) i) = n746359 v (c ∘ σ)) ∧
      normalizedCubicMinorSup D v δ (c ∘ σ) ≤ f670928 D v (c ∘ σ) ∧ n746359 v (c ∘ σ) = n746359 v c ∧ f670928 D v (c ∘ σ) = f670928 D v c := by
  obtain ⟨h1, h2, h3⟩ := frame_differential_size_comp_perm D v δ c σ
  exact ⟨fun i => hc (σ i), fun i => by rw [h1]; exact imported_bound_spec (σ i), by rw [h3, h2]; exact hjm.le,
    h1, h2⟩

theorem reindex_differential_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) : firstChartExpression D δ ![b 0, b 2, b 1, b 3] = firstChartExpression D δ b := by
  simp [firstChartExpression, m768693, deletedRowDerivativeMinor, derivativeBracket, Matrix.det_fin_three, Fin.succAbove]
  ring

theorem valuation_frame_comparison {F : Type} [Field F] (v : Valuation F Γ) (b c : Fin 4 → F)
    (N E Y : Γ) (hN : 0 < N) (hNonneg6 : v (b 0) = N) (hb2 : v (b 2) = N)
    (hP : v (b 0 ^ 4 - b 1 ^ 4) = v (c 0 ^ 4 - c 1 ^ 4) ∨
      v (b 0 ^ 4 - b 1 ^ 4) = v (c 2 ^ 4 - c 3 ^ 4))
    (hOneLe2 : (E ^ 2 * max (v (c 0 ^ 4 - c 1 ^ 4) / N ^ 4) (v 2)) ^ 2 ≤ Y ^ 2)
    (hCTwoLe : (E ^ 2 * max (v (c 2 ^ 4 - c 3 ^ 4) / N ^ 4) (v 2)) ^ 2 ≤ Y ^ 2) :
    E ^ 2 * max (v ((b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4)) / N ^ 8) (v 2) ≤ Y := by
  have hR : v (b 0 ^ 4 - b 2 ^ 4) ≤ N ^ 4 :=
    (Valuation.map_sub v _ _).trans (by rw [map_pow, map_pow, hNonneg6, hb2, max_self])
  have hRatioBound : v ((b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4)) / N ^ 8 ≤
      v (b 0 ^ 4 - b 1 ^ 4) / N ^ 4 := by
    rw [map_mul, show N ^ 8 = N ^ 4 * N ^ 4 by rw [← pow_add], mul_div_mul_comm]
    exact mul_le_of_le_one_right' ((div_le_one₀ (pow_pos hN 4)).mpr hR)
  have hsq : (E ^ 2 * max (v (b 0 ^ 4 - b 1 ^ 4) / N ^ 4) (v 2)) ^ 2 ≤ Y ^ 2 := by
    rcases hP with h | h
    · rw [h]; exact hOneLe2
    · rw [h]; exact hCTwoLe
  have hle : E ^ 2 * max (v (b 0 ^ 4 - b 1 ^ 4) / N ^ 4) (v 2) ≤ Y := by
    by_contra hlt
    exact absurd hsq (not_le.mpr (pow_lt_pow_left₀ (not_le.mp hlt) zero_le (by norm_num)))
  exact le_trans (mul_le_mul_right (max_le (le_max_of_le_left hRatioBound) (le_max_right _ _)) _) hle

theorem reindexed_bound_of_translation (hR : DyadicOcticApproximationBounds) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F)
    (hTwoVal : v 2 < 1) (hap : IsApproximateDerivation2 2 v δ) (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (imported_bound_spec : ∀ i, v (b i) = n746359 v b)
    (hjm : normalizedCubicMinorSup D v δ b ≤ f670928 D v b) (Y : Γ)
    (hY : f670928 D v b ^ 2 * max (v ((b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4)) / n746359 v b ^ 8) (v 2) ≤ Y)
    (hPowLe : v 2 * Y < n746359 v b * v (firstChartExpression D δ b)) :
    v (firstChartExpression D δ b - secondChartExpression D δ b) < v (firstChartExpression D δ b) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have hD : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2) := by
    have h := congrArg D heq
    simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul] at h
    have hMulLe33 : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ hMulLe33
    norm_num at h
    linear_combination h
  have hrel := (hR K F v δ hTwoVal hap).1 b heq
  have hA := frame_differential_size_eq D δ b hb heq hD
  have hB := frame_coordinate_error_bound D v δ b h2 hb heq imported_bound_spec hrel hjm
  rw [hA]
  by_contra hControl4
  have h1 : n746359 v b * v (firstChartExpression D δ b) ≤ n746359 v b * v (frameDifferentialSize D δ b) :=
    mul_le_mul_right (not_lt.mp hControl4) _
  have h3 : v 2 * f670928 D v b ^ 2 *
      max (v ((b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4)) / n746359 v b ^ 8) (v 2) ≤ v 2 * Y := by
    rw [mul_assoc]; exact mul_le_mul_right hY _
  exact lt_irrefl _ (lt_of_lt_of_le hPowLe (h1.trans (hB.trans h3)))

theorem selected_reindexed_frame_bound (hR : DyadicOcticApproximationBounds) (hC : Choice) (hT : SelectionNondegeneracy) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (hB : IsGlobalPrimaryBound S a (algebraMap K F z) X)
    (hPowLe : S.projectedUnitValuation 2 * X < selectedSecondaryBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z))
    (hmax : ∀ d, selectedSecondaryBound D (S.w d) (S.δ d) a (algebraMap K F z) ≤ selectedSecondaryBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z))
    (q : Fin 3 × Bool) (hq : IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q))
    (hEvent : ¬ primaryBoundSquared D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q) ≤
      (S.projectedUnitValuation 2 * (e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) * f670928 D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q)) ^ 2) ^ 2)
    (hElim2 : selectedSecondaryBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) = chartBoundSup D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q))
    (hK6 : Fin 4) (hkReal : chartBoundSup D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q) =
      chartBound5 D S.projectedUnitValuation S.δ0 (kleinFourPermute hK6 (selectedColumn a (algebraMap K F z) q))) (d : S.Dir)
    (hem : ¬ e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) :
    S.projectedUnitValuation (differentialSize D S.projectedUnitValuation S.δ0 (kleinFourPermute hK6 (selectedColumn a (algebraMap K F z) q)) - differentialSize D (S.w d) S.δ0 (kleinFourPermute hK6 (selectedColumn a (algebraMap K F z) q))) <
      S.projectedUnitValuation (differentialSize D S.projectedUnitValuation S.δ0 (kleinFourPermute hK6 (selectedColumn a (algebraMap K F z) q))) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  obtain ⟨hFourK, hCNonneg⟩ := hC K F D S.projectedUnitValuation S.δ0 a _ S.small S.alpha_grade_zero_projection hζ hs q
  obtain ⟨hxi, -, -⟩ := hCNonneg hq
  set c := selectedColumn a (algebraMap K F z) q with hc
  have hRatioSwapOne : e721402 S.projectedUnitValuation c = 1 := le_antisymm (swap_pairs_max_eq S.projectedUnitValuation c hFourK.ne) (not_lt.mp hem)
  have hq' := hq
  unfold IsAdmissibleBlock at hq'
  rw [if_neg hem] at hq'
  obtain ⟨hMaxSwap, hnb, -, hjm⟩ := hq'
  have imported_bound_spec := reindexed_coordinate_sup_bound S.projectedUnitValuation c hFourK.ne hFourK.eq hRatioSwapOne hMaxSwap hnb
  have hN := swap_pairs_sup_eq S.projectedUnitValuation c hFourK.ne
  have hReduction30 : primaryBoundSquared D S.projectedUnitValuation S.δ0 c ≤ X ^ 2 := by rw [← hxi]; exact hB.2.2.1
  have hProductNonneg4 : p531163 D S.projectedUnitValuation c ≤ X ^ 2 :=
    le_trans (by unfold primaryBoundSquared; exact le_max_of_le_left (le_max_right _ _)) hReduction30
  have hDeg5 : (S.projectedUnitValuation 2 * f670928 D S.projectedUnitValuation c ^ 2) ^ 2 ≤ X ^ 2 := by
    have h := not_le.mp hEvent
    rw [hRatioSwapOne, one_mul] at h
    exact h.le.trans hReduction30
  obtain ⟨hOneLe2, hCTwoLe⟩ := frame_differential_error_bound D S.projectedUnitValuation c hFourK.ne hFourK.eq imported_bound_spec
  have hScaleBound41 := hOneLe2.trans (max_le hProductNonneg4 hDeg5)
  have hChain10 := hCTwoLe.trans (max_le hProductNonneg4 hDeg5)
  have hOcticEq := octic_eq_reindex c hFourK.eq hK6
  have hPb := valuation_reindex_bound S.projectedUnitValuation c hK6
  obtain ⟨σ, hσ⟩ := exists_perm_reindex c hK6
  generalize hbDef : kleinFourPermute hK6 c = b at hkReal hOcticEq hPb hσ ⊢
  subst hσ
  obtain ⟨hb, hball, hPermSize, hbAux, hPermFrame⟩ := reindex_derivative_bound D S.projectedUnitValuation S.δ0 c σ hFourK.ne imported_bound_spec hjm
  have hYNonneg := valuation_frame_comparison S.projectedUnitValuation (c ∘ σ) c (n746359 S.projectedUnitValuation c) (f670928 D S.projectedUnitValuation c) X hN
    ((hball 0).trans hbAux) ((hball 2).trans hbAux) hPb hScaleBound41 hChain10
  have hY := hYNonneg
  rw [← hbAux, ← hPermFrame] at hY
  have hF0 : differentialSize D S.projectedUnitValuation S.δ0 (c ∘ σ) = firstChartExpression D S.δ0 (c ∘ σ) := by
    unfold differentialSize; rw [if_pos (hball 0)]
  have hGeomLe : S.projectedUnitValuation 2 * X < n746359 S.projectedUnitValuation (c ∘ σ) * S.projectedUnitValuation (firstChartExpression D S.δ0 (c ∘ σ)) := by
    rw [← hF0, ← differential_size_nonneg, ← hkReal, ← hElim2]; exact hPowLe
  have hAux := reindexed_bound_of_translation hR K F D S.projectedUnitValuation S.δ0 S.small S.alpha_grade_zero_projection (c ∘ σ) hb hOcticEq hball hPermSize X
    hY hGeomLe
  rw [hF0]
  unfold differentialSize
  split_ifs with h1 h2
  · rw [sub_self, map_zero]
    exact zero_lt_iff.mpr fun h0 => by rw [h0, mul_zero] at hGeomLe; exact not_lt_zero' hGeomLe
  · exact hAux
  · have hb' : (![(c ∘ σ) 0, (c ∘ σ) 2, (c ∘ σ) 1, (c ∘ σ) 3] : Fin 4 → F) =
        c ∘ ⇑((Equiv.swap 1 2).trans σ) := by
      funext i; fin_cases i <;> rfl
    obtain ⟨hb2, hPart1_2, hPart2_2, hPart3, hPart4⟩ :=
      reindex_derivative_bound D S.projectedUnitValuation S.δ0 c ((Equiv.swap 1 2).trans σ) hFourK.ne imported_bound_spec hjm
    rw [← reindex_differential_bound D S.δ0 (c ∘ σ), hb']
    refine reindexed_bound_of_translation hR K F D S.projectedUnitValuation S.δ0 S.small S.alpha_grade_zero_projection _ hb2 ?_ hPart1_2 hPart2_2 X ?_ ?_
    · rw [← hb']
      change (c ∘ σ) 0 ^ 8 + (c ∘ σ) 3 ^ 8 = (c ∘ σ) 2 ^ 8 + (c ∘ σ) 1 ^ 8
      rw [hOcticEq, add_comm]
    · rw [hPart4, hPart3, ← hb']
      change f670928 D S.projectedUnitValuation c ^ 2 * max (S.projectedUnitValuation (((c ∘ σ) 0 ^ 4 - (c ∘ σ) 2 ^ 4) *
        ((c ∘ σ) 0 ^ 4 - (c ∘ σ) 1 ^ 4)) / n746359 S.projectedUnitValuation c ^ 8) (S.projectedUnitValuation 2) ≤ X
      rw [mul_comm ((c ∘ σ) 0 ^ 4 - (c ∘ σ) 2 ^ 4)]
      exact hYNonneg
    · rw [hPart3, ← hbAux, ← hb', reindex_differential_bound]
      exact hGeomLe

theorem octic_valuation_max_bound {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (h : max (v (c 0)) (v (c 1)) < max (v (c 2)) (v (c 3))) : v (c 2) = v (c 3) := by
  have hd : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination (-1 : F) * heq
  have hs : v (c 0 ^ 8 - c 1 ^ 8) < max (v (c 2)) (v (c 3)) ^ 8 := by
    refine Valuation.map_sub_lt v ?_ ?_
    · rw [map_pow]
      exact pow_lt_pow_left₀ (lt_of_le_of_lt (le_max_left _ _) h) zero_le (by norm_num)
    · rw [map_pow]
      exact pow_lt_pow_left₀ (lt_of_le_of_lt (le_max_right _ _) h) zero_le (by norm_num)
  rcases lt_trichotomy (v (c 2)) (v (c 3)) with hlt | he | hgt
  · have hMulLe33 : v (c 2 ^ 8) < v (c 3 ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
    have hWitness := Valuation.map_sub_eq_of_lt_right v hMulLe33
    rw [hd, map_pow] at hWitness
    rw [max_eq_right (le_of_lt hlt), ← hWitness] at hs
    exact absurd hs (lt_irrefl _)
  · exact he
  · have hMulLe33 : v (c 3 ^ 8) < v (c 2 ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hgt zero_le (by norm_num)
    have hWitness := Valuation.map_sub_eq_of_lt_left v hMulLe33
    rw [hd, map_pow] at hWitness
    rw [max_eq_left (le_of_lt hgt), ← hWitness] at hs
    exact absurd hs (lt_irrefl _)

theorem octic_valuation_pair_bound {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (h : max (v (c 0)) (v (c 1)) < max (v (c 2)) (v (c 3))) :
    v (c 0) < n746359 v c ∧ v (c 1) < n746359 v c ∧ v (c 2) = n746359 v c ∧ v (c 3) = n746359 v c := by
  have h23 := octic_valuation_max_bound v c heq h
  have h4 : n746359 v c = max (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) := sup_fin_four_eq_max
  rw [max_eq_right (le_of_lt h), ← h23, max_self] at h4
  rw [← h23, max_self] at h
  refine ⟨?_, ?_, h4.symm, by rw [← h23, h4]⟩
  · rw [h4]; exact lt_of_le_of_lt (le_max_left _ _) h
  · rw [h4]; exact lt_of_le_of_lt (le_max_right _ _) h

theorem octic_differential_pair_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v v' : Valuation F Γ) (δ : F → F) (c : Fin 4 → F)
    (hWitness : v (c 0) < n746359 v c ∧ v (c 1) < n746359 v c ∧ v (c 2) = n746359 v c ∧ v (c 3) = n746359 v c)
    (hv' : v' (c 0) < n746359 v' c ∧ v' (c 1) < n746359 v' c ∧ v' (c 2) = n746359 v' c ∧ v' (c 3) = n746359 v' c)
    (k : Fin 4) : differentialSize D v' δ (kleinFourPermute k c) = differentialSize D v δ (kleinFourPermute k c) := by
  obtain ⟨h0, h1, h2, h3⟩ := hWitness
  obtain ⟨hAtZero, hFirst, h2', hTLe⟩ := hv'
  unfold differentialSize
  rw [coordinate_valuation_le_sup, coordinate_valuation_le_sup]
  fin_cases k <;>
    simp [kleinFourPermute, swapPairs3, h2, h3, h2', hTLe, ne_of_lt h0, ne_of_lt h1, ne_of_lt hAtZero, ne_of_lt hFirst]

theorem selected_octic_pair_bound (hR : DyadicOcticApproximationBounds) (hC : Choice) (hT : SelectionNondegeneracy) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (hB : IsGlobalPrimaryBound S a (algebraMap K F z) X)
    (hPowLe : S.projectedUnitValuation 2 * X < selectedSecondaryBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z))
    (hmax : ∀ d, selectedSecondaryBound D (S.w d) (S.δ d) a (algebraMap K F z) ≤ selectedSecondaryBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z))
    (q : Fin 3 × Bool) (hq : IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q))
    (hEvent : ¬ primaryBoundSquared D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q) ≤
      (S.projectedUnitValuation 2 * (e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) * f670928 D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q)) ^ 2) ^ 2)
    (hElim2 : selectedSecondaryBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) = chartBoundSup D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q))
    (hK6 : Fin 4) (hkReal : chartBoundSup D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q) =
      chartBound5 D S.projectedUnitValuation S.δ0 (kleinFourPermute hK6 (selectedColumn a (algebraMap K F z) q))) (d : S.Dir)
    (hem : e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) :
    S.projectedUnitValuation (differentialSize D S.projectedUnitValuation S.δ0 (kleinFourPermute hK6 (selectedColumn a (algebraMap K F z) q)) - differentialSize D (S.w d) S.δ0 (kleinFourPermute hK6 (selectedColumn a (algebraMap K F z) q))) <
      S.projectedUnitValuation (differentialSize D S.projectedUnitValuation S.δ0 (kleinFourPermute hK6 (selectedColumn a (algebraMap K F z) q))) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  obtain ⟨hFourK, -⟩ := hC K F D S.projectedUnitValuation S.δ0 a _ S.small S.alpha_grade_zero_projection hζ hs q
  set c := selectedColumn a (algebraMap K F z) q with hc
  have hpos := swap_pairs_sup_eq S.projectedUnitValuation c hFourK.ne
  have hm : max (S.projectedUnitValuation (c 0)) (S.projectedUnitValuation (c 1)) < n746359 S.projectedUnitValuation c := by
    unfold e721402 at hem
    rwa [div_lt_one₀ hpos] at hem
  have h4 : n746359 S.projectedUnitValuation c = max (max (S.projectedUnitValuation (c 0)) (S.projectedUnitValuation (c 1))) (max (S.projectedUnitValuation (c 2)) (S.projectedUnitValuation (c 3))) :=
    sup_fin_four_eq_max
  have hm0 : max (S.projectedUnitValuation (c 0)) (S.projectedUnitValuation (c 1)) < max (S.projectedUnitValuation (c 2)) (S.projectedUnitValuation (c 3)) := by
    rw [h4] at hm
    rcases lt_max_iff.mp hm with h | h
    · exact absurd h (lt_irrefl _)
    · exact h
  have hs0 := octic_valuation_pair_bound S.projectedUnitValuation c hFourK.eq hm0
  have h0 := hs0.1
  have h1 := hs0.2.1
  have h2 := hs0.2.2.1
  have hMulLe : max (S.w d (c 0)) (S.w d (c 1)) < max (S.w d (c 2)) (S.w d (c 3)) := by
    refine lt_of_lt_of_le (max_lt ?_ ?_) (le_max_left _ _)
    · exact dim_le_of_asymptotic_bound S (by rw [h2]; exact h0) d
    · exact dim_le_of_asymptotic_bound S (by rw [h2]; exact h1) d
  rw [octic_differential_pair_bound D S.projectedUnitValuation (S.w d) S.δ0 c hs0 (octic_valuation_pair_bound (S.w d) c hFourK.eq hMulLe) hK6,
    sub_self, map_zero]
  have hn := differential_size_nonneg D S.projectedUnitValuation S.δ0 (kleinFourPermute hK6 c)
  rw [← hkReal, ← hElim2] at hn
  have hp : 0 < selectedSecondaryBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) := lt_of_le_of_lt zero_le hPowLe
  rw [hn] at hp
  refine zero_lt_iff.mpr fun hAtZero => ?_
  rw [hAtZero, mul_zero] at hp
  exact lt_irrefl _ hp

theorem valuation_scaled_pair_sum_bound {F : Type} [Field F] (v : Valuation F Γ) (N : Γ) (g h : F)
    (hmax : max (v g) (v h) = N) (hd : v (g ^ 8 - h ^ 8) < N ^ 8) : v g = N := by
  have hg : v g ≤ N := hmax ▸ le_max_left _ _
  by_contra hNonzero
  have hlt : v g < N := lt_of_le_of_ne hg hNonzero
  have hhN : v h = N := by
    rcases le_total (v g) (v h) with h1 | h1
    · rwa [max_eq_right h1] at hmax
    · rw [max_eq_left h1] at hmax; exact absurd hmax (ne_of_lt hlt)
  have hMulLe33 : v (g ^ 8) < N ^ 8 := by
    rw [map_pow]; exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
  have e : h ^ 8 = g ^ 8 - (g ^ 8 - h ^ 8) := by ring
  have hs := Valuation.map_sub v (g ^ 8) (g ^ 8 - h ^ 8)
  rw [← e, map_pow, hhN] at hs
  exact lt_irrefl _ (lt_of_le_of_lt hs (max_lt hMulLe33 hd))

theorem valuation_scaled_pair_diff_bound {F : Type} [Field F] (v : Valuation F Γ) (N : Γ) (g h : F)
    (hmax : max (v g) (v h) = N) (hd : v (g ^ 8 - h ^ 8) < N ^ 8) : v g = N ∧ v h = N :=
  ⟨valuation_scaled_pair_sum_bound v N g h hmax hd,
    valuation_scaled_pair_sum_bound v N h g (by rw [max_comm]; exact hmax)
      (by rw [Valuation.map_sub_swap]; exact hd)⟩

theorem valuation_frame_scale_bound {F : Type} [Field F] (v : Valuation F Γ) (x : Fin 4 → F)
    (heq : x 0 ^ 8 + x 3 ^ 8 = x 1 ^ 8 + x 2 ^ 8) (hN : n746359 v x ≠ 0) (h1 : e721402 v x = 1)
    (h2 : e721402 v (swapPairs3 x) = 1) (hnb : o097893 v x < 1) : ∀ i, v (x i) = n746359 v x := by
  have hA : n746359 v (swapPairs3 x) = n746359 v x := coordinate_valuation_le_sup v x 2
  unfold e721402 at h1 h2
  rw [hA] at h2
  rw [div_eq_one_iff_eq hN] at h1 h2
  have h2' : max (v (x 2)) (v (x 3)) = n746359 v x := h2
  unfold o097893 at hnb
  rw [div_lt_one₀ (pow_pos (zero_lt_iff.mpr hN) 8)] at hnb
  have hDistLe5 : v (x 2 ^ 8 - x 3 ^ 8) < n746359 v x ^ 8 := by
    have e : x 2 ^ 8 - x 3 ^ 8 = octicDifference x := by unfold octicDifference; linear_combination (-1 : F) * heq
    rw [e]; exact hnb
  obtain ⟨a0, a1⟩ := valuation_scaled_pair_diff_bound v _ _ _ h1 hnb
  obtain ⟨a2, a3⟩ := valuation_scaled_pair_diff_bound v _ _ _ h2' hDistLe5
  intro i
  fin_cases i
  · exact a0
  · exact a1
  · exact a2
  · exact a3

theorem exists_perm_realizing_frame {F : Type} (c : Fin 4 → F) (k : Fin 4) :
    ∃ σ : Equiv.Perm (Fin 4), kleinFourPermute k c = c ∘ σ := by
  fin_cases k
  · exact ⟨1, rfl⟩
  · exact ⟨Equiv.swap 0 1 * Equiv.swap 2 3, by funext i; fin_cases i <;> rfl⟩
  · exact ⟨Equiv.swap 0 2 * Equiv.swap 1 3, by funext i; fin_cases i <;> rfl⟩
  · exact ⟨Equiv.swap 0 3 * Equiv.swap 1 2, by funext i; fin_cases i <;> rfl⟩

theorem frame_scale_derivative_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ δ' : F → F) (φ : F) (x : Fin 4 → F)
    (hφ : ∀ i, v (δ' (x i) - δ (x i) - φ * D (x i)) ≤ v 2 * v (x i))
    (hN : n746359 v x ≠ 0) (h2 : v 2 ≤ 1) (hjm : normalizedCubicMinorSup D v δ x ≤ f670928 D v x) (k : Fin 4) :
    v (m768693 D δ x k ^ 2 - m768693 D δ' x k ^ 2) ≤ v 8 * f670928 D v x ^ 2 * n746359 v x ^ 6 := by
  have hB := differential_size_div_bound D v δ δ' φ x hφ k
  have hMulLe33 : v 8 ≤ 1 := by
    rw [show (8 : F) = 2 ^ 3 by norm_num, map_pow]; exact pow_le_one' h2 3
  have hm : v (m768693 D δ x k) ≤ f670928 D v x * n746359 v x ^ 3 := by
    have h1 : normalizedCubicMinor D v δ x k ≤ normalizedCubicMinorSup D v δ x := Finset.le_sup (f := normalizedCubicMinor D v δ x) (Finset.mem_univ k)
    have h3 : v (m768693 D δ x k) = normalizedCubicMinor D v δ x k * n746359 v x ^ 3 := by
      unfold normalizedCubicMinor; rw [div_mul_cancel₀ _ (pow_ne_zero 3 hN)]
    rw [h3]; exact mul_le_mul_left (h1.trans hjm) _
  have hd : v (m768693 D δ' x k - m768693 D δ x k) ≤ f670928 D v x * n746359 v x ^ 3 :=
    hB.trans (mul_le_of_le_one_left' hMulLe33)
  have hs : v (m768693 D δ x k + m768693 D δ' x k) ≤ f670928 D v x * n746359 v x ^ 3 := by
    have e : m768693 D δ x k + m768693 D δ' x k = 2 * m768693 D δ x k + (m768693 D δ' x k - m768693 D δ x k) := by ring
    rw [e]
    refine (Valuation.map_add v _ _).trans (max_le ?_ hd)
    rw [map_mul]; exact (mul_le_of_le_one_left' h2).trans hm
  have e : m768693 D δ x k ^ 2 - m768693 D δ' x k ^ 2 =
      (m768693 D δ x k - m768693 D δ' x k) * (m768693 D δ x k + m768693 D δ' x k) := by ring
  rw [e, map_mul, Valuation.map_sub_swap]
  calc v (m768693 D δ' x k - m768693 D δ x k) * v (m768693 D δ x k + m768693 D δ' x k)
        ≤ (v 8 * (f670928 D v x * n746359 v x ^ 3)) * (f670928 D v x * n746359 v x ^ 3) := mul_le_mul' hB hs
    _ = v 8 * f670928 D v x ^ 2 * n746359 v x ^ 6 := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem bound_of_inverse_seventh_power (N E e M R : Γ) (hR : R * N ^ 7 = 1) (hM : M ≤ e * N ^ 6)
    (he : e < N * E) : M * R < E := by
  by_contra h
  replace h := not_lt.mp h
  have h1 : N * E ≤ N * (M * R) := mul_le_mul_right h N
  have h2 : N * (M * R) ≤ N * (e * N ^ 6 * R) := mul_le_mul_right (mul_le_mul_left hM R) N
  have h3 : N * (e * N ^ 6 * R) = e := by
    calc N * (e * N ^ 6 * R) = e * (R * (N ^ 6 * N)) := by ac_rfl
      _ = e := by rw [← pow_succ, hR, mul_one]
  exact lt_irrefl _ (he.trans_le (h1.trans (h2.trans h3.le)))

theorem inverse_scale_differential_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ δ' : F → F) (x : Fin 4 → F) :
    v (firstChartExpression D δ x - firstChartExpression D δ' x) = v (m768693 D δ x 0 ^ 2 - m768693 D δ' x 0 ^ 2) * (v (x 0) ^ 7)⁻¹ := by
  have e : firstChartExpression D δ x - firstChartExpression D δ' x = (m768693 D δ x 0 ^ 2 - m768693 D δ' x 0 ^ 2) * (x 0 ^ 7)⁻¹ := by
    unfold firstChartExpression; ring
  rw [e, map_mul, map_inv₀, map_pow]

theorem frame_scale_error_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ δ' : F → F) (x : Fin 4 → F) :
    v (secondChartExpression D δ x - secondChartExpression D δ' x) =
      v (m768693 D δ x 2 ^ 2 - m768693 D δ' x 2 ^ 2) * (v (x 0) ^ 7 / v (x 2) ^ 14) := by
  have e : secondChartExpression D δ x - secondChartExpression D δ' x =
      (m768693 D δ x 2 ^ 2 - m768693 D δ' x 2 ^ 2) * (x 0 ^ 7 / x 2 ^ 14) := by
    unfold secondChartExpression; ring
  rw [e, map_mul, map_div₀, map_pow, map_pow]

theorem selected_frame_scale_bound (hR : DyadicOcticApproximationBounds) (hC : Choice) (hT : SelectionNondegeneracy) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (hB : IsGlobalPrimaryBound S a (algebraMap K F z) X)
    (hPowLe : S.projectedUnitValuation 2 * X < selectedSecondaryBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z))
    (hmax : ∀ d, selectedSecondaryBound D (S.w d) (S.δ d) a (algebraMap K F z) ≤ selectedSecondaryBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z))
    (q : Fin 3 × Bool) (hq : IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q))
    (hEvent : ¬ primaryBoundSquared D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q) ≤
      (S.projectedUnitValuation 2 * (e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) * f670928 D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q)) ^ 2) ^ 2)
    (hElim2 : selectedSecondaryBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) = chartBoundSup D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q))
    (hK6 : Fin 4) (hkReal : chartBoundSup D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q) =
      chartBound5 D S.projectedUnitValuation S.δ0 (kleinFourPermute hK6 (selectedColumn a (algebraMap K F z) q))) (d : S.Dir)
    (hem : ¬ e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) :
    S.projectedUnitValuation (differentialSize D (S.w d) S.δ0 (kleinFourPermute hK6 (selectedColumn a (algebraMap K F z) q)) - differentialSize D (S.w d) (S.δ d) (kleinFourPermute hK6 (selectedColumn a (algebraMap K F z) q))) <
      S.projectedUnitValuation (differentialSize D S.projectedUnitValuation S.δ0 (kleinFourPermute hK6 (selectedColumn a (algebraMap K F z) q))) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  obtain ⟨hFourK, hCNonneg⟩ := hC K F D S.projectedUnitValuation S.δ0 a _ S.small S.alpha_grade_zero_projection hζ hs q
  obtain ⟨hxi, -, -⟩ := hCNonneg hq
  obtain ⟨φ, hφ⟩ := S.compat d
  set c := selectedColumn a (algebraMap K F z) q with hc
  set b := kleinFourPermute hK6 c with hb
  have h2 : S.projectedUnitValuation 2 ≤ 1 := by
    have h := S.small; simp only [Nat.cast_ofNat] at h; exact h.le
  have hφ' : ∀ g, S.projectedUnitValuation (S.δ d g - S.δ0 g - φ * D g) ≤ S.projectedUnitValuation 2 * S.projectedUnitValuation g := by
    intro g; have h := hφ g; simp only [Nat.cast_ofNat] at h; exact h
  have hN : n746359 S.projectedUnitValuation c ≠ 0 := ne_of_gt (swap_pairs_sup_eq S.projectedUnitValuation c hFourK.ne)
  have hR := hq
  unfold IsAdmissibleBlock at hR
  rw [if_neg hem] at hR
  obtain ⟨hMaxSwap, hnb, -, hjm⟩ := hR
  have hRatioSwapOne : e721402 S.projectedUnitValuation c = 1 := le_antisymm (swap_pairs_max_eq S.projectedUnitValuation c hFourK.ne) (not_lt.mp hem)
  have imported_bound_spec := valuation_frame_scale_bound S.projectedUnitValuation c hFourK.eq hN hRatioSwapOne hMaxSwap hnb
  have hE : S.projectedUnitValuation 8 * f670928 D S.projectedUnitValuation c ^ 2 < n746359 S.projectedUnitValuation c * S.projectedUnitValuation (differentialSize D S.projectedUnitValuation S.δ0 b) := by
    have hCoverEq : selectedSecondaryBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) = n746359 S.projectedUnitValuation c * S.projectedUnitValuation (differentialSize D S.projectedUnitValuation S.δ0 b) := by
      rw [hElim2, hkReal, differential_size_nonneg, coordinate_valuation_le_sup]
    have hX : S.projectedUnitValuation 2 * f670928 D S.projectedUnitValuation c ^ 2 < X := by
      apply lt_of_pow_lt_pow_left₀ 2 zero_le
      rw [hRatioSwapOne, one_mul] at hEvent
      refine lt_of_lt_of_le (not_le.mp hEvent) ?_
      rw [← hxi]; exact hB.2.2.1
    have hMulLe33 : S.projectedUnitValuation 8 * f670928 D S.projectedUnitValuation c ^ 2 = S.projectedUnitValuation 2 * (S.projectedUnitValuation 2 * (S.projectedUnitValuation 2 * f670928 D S.projectedUnitValuation c ^ 2)) := by
      rw [show (8 : F) = 2 * 2 * 2 by norm_num, map_mul, map_mul]; simp only [mul_assoc]
    rw [hMulLe33, ← hCoverEq]
    refine lt_of_le_of_lt ?_ hPowLe
    exact mul_le_mul_right ((mul_le_of_le_one_left' h2).trans hX.le) _
  obtain ⟨σ, hσ⟩ := exists_perm_realizing_frame c hK6
  rw [← hb] at hσ
  obtain ⟨hbAux, hPermFrame, hPermSize⟩ := frame_differential_size_comp_perm D S.projectedUnitValuation S.δ0 c σ
  rw [← hσ] at hbAux hPermFrame hPermSize
  have hball : ∀ i, S.projectedUnitValuation (b i) = n746359 S.projectedUnitValuation c := by
    intro i; rw [hσ]; exact imported_bound_spec (σ i)
  have hNormNe5 : n746359 S.projectedUnitValuation b ≠ 0 := by rw [hbAux]; exact hN
  have hCVarLe : normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 b ≤ f670928 D S.projectedUnitValuation b := by rw [hPermSize, hPermFrame]; exact hjm.le
  have hPowCancel2 : n746359 S.projectedUnitValuation c ^ 7 / n746359 S.projectedUnitValuation c ^ 14 * n746359 S.projectedUnitValuation c ^ 7 = 1 := by
    rw [div_mul_eq_mul_div, ← pow_add]; exact div_self (pow_ne_zero _ hN)
  generalize S.projectedUnitValuation (differentialSize D S.projectedUnitValuation S.δ0 b) = G at hE ⊢
  unfold differentialSize
  split_ifs with hi1 hDivUpper
  · rw [inverse_scale_differential_bound, hball 0]
    have hsq := frame_scale_derivative_bound D S.projectedUnitValuation S.δ0 (S.δ d) φ b (fun i => hφ' (b i)) hNormNe5 h2 hCVarLe 0
    rw [hPermFrame, hbAux] at hsq
    exact bound_of_inverse_seventh_power _ _ _ _ _ (inv_mul_cancel₀ (pow_ne_zero 7 hN)) hsq hE
  · rw [frame_scale_error_bound, hball 0, hball 2]
    have hsq := frame_scale_derivative_bound D S.projectedUnitValuation S.δ0 (S.δ d) φ b (fun i => hφ' (b i)) hNormNe5 h2 hCVarLe 2
    rw [hPermFrame, hbAux] at hsq
    exact bound_of_inverse_seventh_power _ _ _ _ _ hPowCancel2 hsq hE
  · have hb' : ![b 0, b 2, b 1, b 3] = b ∘ Equiv.swap 1 2 := by
      funext i; fin_cases i <;> rfl
    obtain ⟨hxFamily, hSwapFrame, hSwapSize⟩ := frame_differential_size_comp_perm D S.projectedUnitValuation S.δ0 b (Equiv.swap 1 2)
    rw [hb', frame_scale_error_bound]
    have hx0 : S.projectedUnitValuation ((b ∘ Equiv.swap 1 2) 0) = n746359 S.projectedUnitValuation c := hball _
    have hx2 : S.projectedUnitValuation ((b ∘ Equiv.swap 1 2) 2) = n746359 S.projectedUnitValuation c := hball _
    rw [hx0, hx2]
    have hsq := frame_scale_derivative_bound D S.projectedUnitValuation S.δ0 (S.δ d) φ (b ∘ Equiv.swap 1 2)
      (fun i => hφ' _) (by rw [hxFamily]; exact hNormNe5) h2 (by rw [hSwapSize, hSwapFrame]; exact hCVarLe) 2
    rw [hSwapFrame, hxFamily, hPermFrame, hbAux] at hsq
    exact bound_of_inverse_seventh_power _ _ _ _ _ hPowCancel2 hsq hE

theorem dominant_coordinate_derivative_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ δ' : F → F) (φ : F) (c : Fin 4 → F) :
    m768693 D δ' c 2 - m768693 D δ c 2 = 4 * ((δ' (c 0) - δ (c 0) - φ * D (c 0)) * derivativeBracket D c 1 3 -
      (δ' (c 1) - δ (c 1) - φ * D (c 1)) * derivativeBracket D c 0 3 +
      (δ' (c 3) - δ (c 3) - φ * D (c 3)) * derivativeBracket D c 0 1) := by
  have h0 : (2 : Fin 4).succAbove 0 = 0 := rfl
  have h1 : (2 : Fin 4).succAbove 1 = 1 := rfl
  have h2 : (2 : Fin 4).succAbove 2 = 3 := rfl
  simp [m768693, deletedRowDerivativeMinor, derivativeBracket, Matrix.det_fin_three, h0, h1, h2]
  ring

theorem dominant_pair_differential_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) : m768693 D δ (swapPairs3 c) 0 = m768693 D δ c 2 := by
  have h0 : (2 : Fin 4).succAbove 0 = 0 := rfl
  have h1 : (2 : Fin 4).succAbove 1 = 1 := rfl
  have h2 : (2 : Fin 4).succAbove 2 = 3 := rfl
  unfold m768693
  congr 1
  simp [deletedRowDerivativeMinor, swapPairs3, Matrix.det_fin_three, h0, h1, h2]
  ring

theorem dominant_coordinate_valuation {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F)
    (h : v (c 2 ^ 8 - c 3 ^ 8) < v (c 3 ^ 8)) : v (c 2) = v (c 3) := by
  have hMulLe33 := Valuation.map_eq_of_sub_lt v h
  rw [map_pow, map_pow] at hMulLe33
  exact (pow_left_inj₀ zero_le zero_le (by norm_num)).mp hMulLe33

theorem dominant_pair_valuation_bound {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F)
    (h0 : v (c 0) < v (c 2)) (h1 : v (c 1) < v (c 2))
    (h23 : v (c 2 ^ 8 - c 3 ^ 8) < v (c 3 ^ 8)) :
    v (c 2) = v (c 3) ∧ n746359 v c = v (c 2) := by
  have e := dominant_coordinate_valuation v c h23
  refine ⟨e, ?_⟩
  have h4 : n746359 v c = max (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) := sup_fin_four_eq_max
  rw [h4, ← e, max_self]
  exact max_eq_right (max_le h0.le h1.le)

theorem selected_dominant_pair_bound (hR : DyadicOcticApproximationBounds) (hC : Choice) (hT : SelectionNondegeneracy) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (hB : IsGlobalPrimaryBound S a (algebraMap K F z) X)
    (hPowLe : S.projectedUnitValuation 2 * X < selectedSecondaryBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z))
    (hmax : ∀ d, selectedSecondaryBound D (S.w d) (S.δ d) a (algebraMap K F z) ≤ selectedSecondaryBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z))
    (q : Fin 3 × Bool) (hq : IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q))
    (hEvent : ¬ primaryBoundSquared D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q) ≤
      (S.projectedUnitValuation 2 * (e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) * f670928 D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q)) ^ 2) ^ 2)
    (hElim2 : selectedSecondaryBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) = chartBoundSup D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q))
    (hK6 : Fin 4) (hkReal : chartBoundSup D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q) =
      chartBound5 D S.projectedUnitValuation S.δ0 (kleinFourPermute hK6 (selectedColumn a (algebraMap K F z) q))) (d : S.Dir)
    (hem : e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) (hk : hK6 = 0 ∨ hK6 = 2) :
    S.projectedUnitValuation (differentialSize D (S.w d) S.δ0 (kleinFourPermute hK6 (selectedColumn a (algebraMap K F z) q)) - differentialSize D (S.w d) (S.δ d) (kleinFourPermute hK6 (selectedColumn a (algebraMap K F z) q))) <
      S.projectedUnitValuation (differentialSize D S.projectedUnitValuation S.δ0 (kleinFourPermute hK6 (selectedColumn a (algebraMap K F z) q))) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  obtain ⟨hFourK, hCNonneg⟩ := hC K F D S.projectedUnitValuation S.δ0 a _ S.small S.alpha_grade_zero_projection hζ hs q
  have hxi := (hCNonneg hq).1
  have hX2 := hB.2.2.1
  set c := selectedColumn a (algebraMap K F z) q with hc
  have hTwoLt : S.projectedUnitValuation 2 < 1 := by exact_mod_cast S.small
  have hTwoLe2 : S.projectedUnitValuation 2 ≤ 1 := hTwoLt.le
  have hNPos : 0 < n746359 S.projectedUnitValuation c := swap_pairs_sup_eq S.projectedUnitValuation c hFourK.ne
  have hNBound : n746359 S.projectedUnitValuation c ≠ 0 := hNPos.ne'
  have hle : ∀ i, S.projectedUnitValuation (c i) ≤ n746359 S.projectedUnitValuation c := fun i =>
    Finset.le_sup (f := fun i => S.projectedUnitValuation (c i)) (Finset.mem_univ i)
  have hMax01Lt : max (S.projectedUnitValuation (c 0)) (S.projectedUnitValuation (c 1)) < n746359 S.projectedUnitValuation c := by
    have h := hem
    unfold e721402 at h
    rwa [div_lt_one₀ hNPos] at h
  have h0 : S.projectedUnitValuation (c 0) < n746359 S.projectedUnitValuation c := lt_of_le_of_lt (le_max_left _ _) hMax01Lt
  have h1 : S.projectedUnitValuation (c 1) < n746359 S.projectedUnitValuation c := lt_of_le_of_lt (le_max_right _ _) hMax01Lt
  have h4 : n746359 S.projectedUnitValuation c = max (max (S.projectedUnitValuation (c 0)) (S.projectedUnitValuation (c 1))) (max (S.projectedUnitValuation (c 2)) (S.projectedUnitValuation (c 3))) :=
    sup_fin_four_eq_max
  have hNLeMax23 : n746359 S.projectedUnitValuation c ≤ max (S.projectedUnitValuation (c 2)) (S.projectedUnitValuation (c 3)) := by
    by_contra hcon
    have h5 := max_lt hMax01Lt (not_le.mp hcon)
    rw [← h4] at h5
    exact lt_irrefl _ h5
  have hOcticDiffLt : S.projectedUnitValuation (c 2 ^ 8 - c 3 ^ 8) < n746359 S.projectedUnitValuation c ^ 8 := by
    have e : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination (-1 : F) * hFourK.eq
    rw [e]
    exact Valuation.map_sub_lt _ (by rw [map_pow]; exact pow_lt_pow_left₀ h0 zero_le (by norm_num))
      (by rw [map_pow]; exact pow_lt_pow_left₀ h1 zero_le (by norm_num))
  have hEighthDiffLt : S.projectedUnitValuation (c 2 ^ 8 - c 3 ^ 8) < S.projectedUnitValuation (c 3 ^ 8) := by
    rcases le_max_iff.mp hNLeMax23 with h | h
    · have e2 : S.projectedUnitValuation (c 2 ^ 8) = n746359 S.projectedUnitValuation c ^ 8 := by rw [map_pow, le_antisymm (hle 2) h]
      have e3 : S.projectedUnitValuation (c 3 ^ 8) = S.projectedUnitValuation (c 2 ^ 8) := by
        have h6 := Valuation.map_sub_eq_of_lt_left S.projectedUnitValuation    (x := c 2 ^ 8) (y := c 2 ^ 8 - c 3 ^ 8)
          (by rw [e2]; exact hOcticDiffLt)
        rwa [sub_sub_cancel] at h6
      rw [e3, e2]
      exact hOcticDiffLt
    · rw [map_pow, le_antisymm (hle 3) h]
      exact hOcticDiffLt
  have hPP23Eq := dominant_coordinate_valuation S.projectedUnitValuation c hEighthDiffLt
  have hcBound3 : S.projectedUnitValuation (c 2) = n746359 S.projectedUnitValuation c := by
    rw [← hPP23Eq, max_self] at hNLeMax23
    exact le_antisymm (hle 2) hNLeMax23
  have hAtZero : S.projectedUnitValuation (c 0) < S.projectedUnitValuation (c 2) := by rw [hcBound3]; exact h0
  have hFirst : S.projectedUnitValuation (c 1) < S.projectedUnitValuation (c 2) := by rw [hcBound3]; exact h1
  obtain ⟨-, hDistLe5⟩ := dominant_pair_valuation_bound (S.w d) c (dim_le_of_asymptotic_bound S hAtZero d) (dim_le_of_asymptotic_bound S hFirst d) (dim_le_of_asymptotic_bound S hEighthDiffLt d)
  have hdNonneg : S.w d (c 0) ≠ n746359 (S.w d) c := by rw [hDistLe5]; exact (dim_le_of_asymptotic_bound S hAtZero d).ne
  have hR := hq
  unfold IsAdmissibleBlock at hR
  rw [if_pos hem] at hR
  obtain ⟨hpn, hmn⟩ := hR
  have hMBound : S.projectedUnitValuation (c 0) ≤ e721402 S.projectedUnitValuation c * n746359 S.projectedUnitValuation c := by
    unfold e721402; rw [div_mul_cancel₀ _ hNBound]; exact le_max_left _ _
  have hM1 : S.projectedUnitValuation (c 1) ≤ e721402 S.projectedUnitValuation c * n746359 S.projectedUnitValuation c := by
    unfold e721402; rw [div_mul_cancel₀ _ hNBound]; exact le_max_right _ _
  have hLabelBound : ∀ i j, S.projectedUnitValuation (derivativeBracket D c i j) ≤ f670928 D S.projectedUnitValuation c * n746359 S.projectedUnitValuation c ^ 2 := fun i j => by
    unfold f670928
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hNBound)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.projectedUnitValuation (derivativeBracket D c q.1 q.2))
      (Finset.mem_univ (i, j))
  have hPair01 : S.projectedUnitValuation (derivativeBracket D c 0 1) ≤ e721402 S.projectedUnitValuation c * f670928 D S.projectedUnitValuation c * n746359 S.projectedUnitValuation c ^ 2 := by
    unfold normalizedFirstMinor at hpn
    rw [← div_mul_cancel₀ (S.projectedUnitValuation (derivativeBracket D c 0 1)) (pow_ne_zero 2 hNBound)]
    exact mul_le_mul' hpn.le le_rfl
  have hm : S.projectedUnitValuation (m768693 D S.δ0 c 2) ≤ e721402 S.projectedUnitValuation c * f670928 D S.projectedUnitValuation c * n746359 S.projectedUnitValuation c ^ 3 := by
    unfold normalizedCubicMinor at hmn
    rw [← div_mul_cancel₀ (S.projectedUnitValuation (m768693 D S.δ0 c 2)) (pow_ne_zero 3 hNBound)]
    exact mul_le_mul' hmn.le le_rfl
  obtain ⟨φ, hφ⟩ := S.compat d
  have hφ' : ∀ g, S.projectedUnitValuation (S.δ d g - S.δ0 g - φ * D g) ≤ S.projectedUnitValuation 2 * S.projectedUnitValuation g := fun g => by
    exact_mod_cast hφ g
  have h3 : n746359 S.projectedUnitValuation c ^ 3 = n746359 S.projectedUnitValuation c * n746359 S.projectedUnitValuation c ^ 2 := pow_succ' _ 2
  have hTriZeroOne : ∀ i j k, S.projectedUnitValuation (c i) ≤ e721402 S.projectedUnitValuation c * n746359 S.projectedUnitValuation c →
      S.projectedUnitValuation ((S.δ d (c i) - S.δ0 (c i) - φ * D (c i)) * derivativeBracket D c j k) ≤
        S.projectedUnitValuation 2 * (e721402 S.projectedUnitValuation c * f670928 D S.projectedUnitValuation c * n746359 S.projectedUnitValuation c ^ 3) := by
    intro i j k hi
    rw [map_mul]
    calc _ ≤ (S.projectedUnitValuation 2 * (e721402 S.projectedUnitValuation c * n746359 S.projectedUnitValuation c)) * (f670928 D S.projectedUnitValuation c * n746359 S.projectedUnitValuation c ^ 2) :=
          mul_le_mul' (le_trans (hφ' _) (mul_le_mul' le_rfl hi)) (hLabelBound j k)
      _ = _ := by rw [h3]; ac_rfl
  have hEstimate13 : S.projectedUnitValuation ((S.δ d (c 3) - S.δ0 (c 3) - φ * D (c 3)) * derivativeBracket D c 0 1) ≤
      S.projectedUnitValuation 2 * (e721402 S.projectedUnitValuation c * f670928 D S.projectedUnitValuation c * n746359 S.projectedUnitValuation c ^ 3) := by
    rw [map_mul]
    calc _ ≤ (S.projectedUnitValuation 2 * n746359 S.projectedUnitValuation c) * (e721402 S.projectedUnitValuation c * f670928 D S.projectedUnitValuation c * n746359 S.projectedUnitValuation c ^ 2) :=
          mul_le_mul' (le_trans (hφ' _) (mul_le_mul' le_rfl (hle 3))) hPair01
      _ = _ := by rw [h3]; ac_rfl
  have hMulLe33 : S.projectedUnitValuation 8 = S.projectedUnitValuation 4 * S.projectedUnitValuation 2 := by rw [← map_mul]; norm_num
  have hFour2 : S.projectedUnitValuation 4 = S.projectedUnitValuation 2 * S.projectedUnitValuation 2 := by rw [← map_mul]; norm_num
  have hEightLe5 : S.projectedUnitValuation 8 ≤ 1 := by
    rw [hMulLe33, hFour2]
    exact mul_le_one' (mul_le_one' hTwoLe2 hTwoLe2) hTwoLe2
  have hdm : S.projectedUnitValuation (m768693 D (S.δ d) c 2 - m768693 D S.δ0 c 2) ≤
      S.projectedUnitValuation 8 * (e721402 S.projectedUnitValuation c * f670928 D S.projectedUnitValuation c * n746359 S.projectedUnitValuation c ^ 3) := by
    rw [dominant_coordinate_derivative_bound D S.δ0 (S.δ d) φ c, map_mul, hMulLe33, mul_assoc]
    refine mul_le_mul' le_rfl ?_
    exact Valuation.map_add_le _ (Valuation.map_sub_le _ (hTriZeroOne 0 1 3 hMBound) (hTriZeroOne 1 0 3 hM1)) hEstimate13
  have hm' : S.projectedUnitValuation (m768693 D (S.δ d) c 2) ≤ e721402 S.projectedUnitValuation c * f670928 D S.projectedUnitValuation c * n746359 S.projectedUnitValuation c ^ 3 := by
    have e : m768693 D (S.δ d) c 2 = m768693 D S.δ0 c 2 + (m768693 D (S.δ d) c 2 - m768693 D S.δ0 c 2) := by ring
    rw [e]
    exact Valuation.map_add_le _ hm (le_trans hdm (mul_le_of_le_one_left' hEightLe5))
  have hsq : S.projectedUnitValuation (m768693 D S.δ0 c 2 ^ 2 - m768693 D (S.δ d) c 2 ^ 2) ≤
      S.projectedUnitValuation 8 * (e721402 S.projectedUnitValuation c * f670928 D S.projectedUnitValuation c * n746359 S.projectedUnitValuation c ^ 3) *
        (e721402 S.projectedUnitValuation c * f670928 D S.projectedUnitValuation c * n746359 S.projectedUnitValuation c ^ 3) := by
    have e : m768693 D S.δ0 c 2 ^ 2 - m768693 D (S.δ d) c 2 ^ 2 =
        -(m768693 D (S.δ d) c 2 - m768693 D S.δ0 c 2) * (m768693 D S.δ0 c 2 + m768693 D (S.δ d) c 2) := by ring
    rw [e, map_mul, Valuation.map_neg]
    exact mul_le_mul' hdm (Valuation.map_add_le _ hm hm')
  have hEvalEq6 : selectedSecondaryBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) =
      n746359 S.projectedUnitValuation c * S.projectedUnitValuation (differentialSize D S.projectedUnitValuation S.δ0 (kleinFourPermute hK6 c)) := by
    rw [hElim2, hkReal, differential_size_nonneg, coordinate_valuation_le_sup]
  have hXE : S.projectedUnitValuation 2 * (e721402 S.projectedUnitValuation c * f670928 D S.projectedUnitValuation c) ^ 2 < X := by
    refine lt_of_pow_lt_pow_left₀ 2 zero_le (lt_of_lt_of_le (not_le.mp hEvent) ?_)
    rw [← hxi]
    exact hX2
  have hEightLt2 : S.projectedUnitValuation 8 * (e721402 S.projectedUnitValuation c * f670928 D S.projectedUnitValuation c) ^ 2 < selectedSecondaryBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) := by
    refine lt_of_le_of_lt ?_ hPowLe
    rw [hMulLe33, hFour2, mul_assoc, mul_assoc]
    refine mul_le_mul' le_rfl ?_
    exact le_trans (mul_le_of_le_one_left' hTwoLe2) hXE.le
  have hKey5 : S.projectedUnitValuation ((m768693 D S.δ0 c 2 ^ 2 - m768693 D (S.δ d) c 2 ^ 2) / c 2 ^ 7) <
      S.projectedUnitValuation (differentialSize D S.projectedUnitValuation S.δ0 (kleinFourPermute hK6 c)) := by
    rw [map_div₀, map_pow, hcBound3, div_lt_iff₀ (pow_pos hNPos 7)]
    have h6 : n746359 S.projectedUnitValuation c ^ 6 = n746359 S.projectedUnitValuation c ^ 3 * n746359 S.projectedUnitValuation c ^ 3 := pow_add _ 3 3
    have h7 : n746359 S.projectedUnitValuation c ^ 7 = n746359 S.projectedUnitValuation c * n746359 S.projectedUnitValuation c ^ 6 := pow_succ' _ 6
    calc _ ≤ _ := hsq
      _ = S.projectedUnitValuation 8 * (e721402 S.projectedUnitValuation c * f670928 D S.projectedUnitValuation c) ^ 2 * n746359 S.projectedUnitValuation c ^ 6 := by rw [h6, sq]; ac_rfl
      _ < selectedSecondaryBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) * n746359 S.projectedUnitValuation c ^ 6 :=
          mul_lt_mul_of_pos_right hEightLt2 (pow_pos hNPos 6)
      _ = _ := by rw [hEvalEq6, h7]; ac_rfl
  rcases hk with rfl | rfl
  ·
    have hkCast : kleinFourPermute 0 c = c := rfl
    rw [hkCast] at hKey5 ⊢
    have hDAux11 : S.w d (c 2) = n746359 (S.w d) c := hDistLe5.symm
    have f1 : ∀ δ, differentialSize D (S.w d) δ c = secondChartExpression D δ c := fun δ => by
      unfold differentialSize
      rw [if_neg hdNonneg, if_pos hDAux11]
    rw [f1, f1]
    have e : secondChartExpression D S.δ0 c - secondChartExpression D (S.δ d) c =
        (c 0 / c 2) ^ 7 * ((m768693 D S.δ0 c 2 ^ 2 - m768693 D (S.δ d) c 2 ^ 2) / c 2 ^ 7) := by
      have hcBound2 : c 2 ≠ 0 := hFourK.ne 2
      unfold secondChartExpression
      field_simp
      ring
    rw [e, map_mul, map_pow]
    refine lt_of_le_of_lt (mul_le_of_le_one_left' (pow_le_one₀ zero_le ?_)) hKey5
    rw [map_div₀, div_le_one₀ (lt_of_le_of_lt zero_le hAtZero)]
    exact hAtZero.le
  ·
    have hkBound6 : kleinFourPermute 2 c = swapPairs3 c := rfl
    rw [hkBound6] at hKey5 ⊢
    have hdBound : S.w d (swapPairs3 c 0) = n746359 (S.w d) (swapPairs3 c) := by
      have hA : n746359 (S.w d) (swapPairs3 c) = n746359 (S.w d) c := coordinate_valuation_le_sup (S.w d) c 2
      rw [hA]
      exact hDistLe5.symm
    have f1 : ∀ δ, differentialSize D (S.w d) δ (swapPairs3 c) = firstChartExpression D δ (swapPairs3 c) := fun δ => by
      unfold differentialSize
      rw [if_pos hdBound]
    rw [f1, f1]
    have e : firstChartExpression D S.δ0 (swapPairs3 c) - firstChartExpression D (S.δ d) (swapPairs3 c) =
        (m768693 D S.δ0 c 2 ^ 2 - m768693 D (S.δ d) c 2 ^ 2) / swapPairs3 c 0 ^ 7 := by
      unfold firstChartExpression
      rw [dominant_pair_differential_bound, dominant_pair_differential_bound]
      ring
    rw [e]
    exact hKey5

theorem mul_lt_mul_right_of_ne_zero4 {x y c : Γ} (h : x < y) (hc : c ≠ 0) : x * c < y * c := by
  by_contra h'
  have h3 : y * c ≤ x * c := not_lt.mp h'
  have h2 : y * c * c⁻¹ ≤ x * c * c⁻¹ := by gcongr
  rw [mul_assoc, mul_assoc, mul_inv_cancel₀ hc, mul_one, mul_one] at h2
  exact absurd h (not_lt.mpr h2)

theorem valuation_linear_combination_bound {F : Type} [Field F] (v : Valuation F Γ) (A P B x y : F) (N M : Γ)
    (hB : B ≠ 0) (hY : M < v ((A * x ^ 2 + P) / B) * N)
    (h1 : v A * v (x - y) ^ 2 * N ≤ M * v B)
    (h2 : v A * v (x - y) ^ 2 * v P * N ^ 2 ≤ M ^ 2 * v B ^ 2) :
    v ((A * x ^ 2 + P) / B - (A * y ^ 2 + P) / B) < v ((A * x ^ 2 + P) / B) := by
  have hBMem : v B ≠ 0 := (Valuation.ne_zero_iff v).mpr hB
  have hd : (A * x ^ 2 + P) / B - (A * y ^ 2 + P) / B = A * ((x - y) * (x + y)) / B := by
    field_simp; ring
  have hY' : v ((A * x ^ 2 + P) / B) * v B = v (A * x ^ 2 + P) := by
    rw [map_div₀, div_mul_cancel₀ _ hBMem]
  have hD' : v ((A * x ^ 2 + P) / B - (A * y ^ 2 + P) / B) * v B =
      v A * (v (x - y) * v (x + y)) := by
    rw [hd, map_div₀, div_mul_cancel₀ _ hBMem, map_mul, map_mul]
  have hxy : v (x + y) ≤ max (v x) (v (x - y)) := by
    have e1 : x + y = x + (x - (x - y)) := by ring
    have e2 := Valuation.map_add v x (x - (x - y))
    have e3 := Valuation.map_sub v x (x - y)
    rw [← e1] at e2
    exact le_trans e2 (max_le (le_max_left _ _) e3)
  set Y := v ((A * x ^ 2 + P) / B)
  set Δ := v ((A * x ^ 2 + P) / B - (A * y ^ 2 + P) / B)
  set t := v (x - y)
  have key : ∀ Z : Γ, Z * v B * N ≤ M * v B → Z < Y := by
    intro Z hDataZ
    have h3 : M * v B < Y * N * v B := mul_lt_mul_right_of_ne_zero4 hY hBMem
    have h4 : Z * (v B * N) < Y * (v B * N) := by
      calc Z * (v B * N) = Z * v B * N := by rw [mul_assoc]
        _ ≤ M * v B := hDataZ
        _ < Y * N * v B := h3
        _ = Y * (v B * N) := by rw [mul_assoc, mul_comm N]
    exact lt_of_mul_lt_mul_right' h4
  rcases le_or_gt (v x) t with hx | hx
  · apply key
    have : v (x + y) ≤ t := le_trans hxy (max_le hx le_rfl)
    calc Δ * v B * N = v A * (t * v (x + y)) * N := by rw [hD']
      _ ≤ v A * (t * t) * N := by gcongr
      _ = v A * t ^ 2 * N := by simp only [sq]
      _ ≤ M * v B := h1
  · have hxy' : v (x + y) ≤ v x := le_trans hxy (max_le le_rfl hx.le)
    have hΔ : Δ * v B ≤ v A * t * v x := by
      rw [hD', ← mul_assoc]; gcongr
    rcases lt_or_ge (v P) (v (A * x ^ 2)) with hP | hP
    · have hsum : v (A * x ^ 2 + P) = v (A * x ^ 2) := Valuation.map_add_eq_of_lt_left v hP
      rw [map_mul, map_pow] at hsum hP
      have hA : v A * v x ≠ 0 := by
        intro h0
        rw [sq, ← mul_assoc, h0, zero_mul] at hP
        exact absurd hP (not_lt.mpr zero_le')
      have h5 : Δ * v B < Y * v B := by
        rw [hY', hsum]
        calc Δ * v B ≤ v A * t * v x := hΔ
          _ = t * (v A * v x) := by ac_rfl
          _ < v x * (v A * v x) := mul_lt_mul_right_of_ne_zero4 hx hA
          _ = v A * v x ^ 2 := by simp only [sq]; ac_rfl
      exact lt_of_mul_lt_mul_right' h5
    · rw [map_mul, map_pow] at hP
      apply key
      have h6 : (Δ * v B * N) ^ 2 ≤ (M * v B) ^ 2 := by
        calc (Δ * v B * N) ^ 2 = (Δ * v B) ^ 2 * N ^ 2 := by rw [mul_pow]
          _ ≤ (v A * t * v x) ^ 2 * N ^ 2 := by gcongr
          _ = v A * t ^ 2 * (v A * v x ^ 2) * N ^ 2 := by
            simp only [sq]; ac_rfl
          _ ≤ v A * t ^ 2 * v P * N ^ 2 := by gcongr
          _ ≤ M ^ 2 * v B ^ 2 := h2
          _ = (M * v B) ^ 2 := by rw [mul_pow]
      by_contra h7
      have hMulLe33 := pow_lt_pow_left₀ (not_le.mp h7) zero_le' (n := 2) (by norm_num)
      exact absurd h6 (not_le.mpr hMulLe33)

theorem valuation_two_factor_bound {F : Type} [Field F] (v : Valuation F Γ) (P B x y : F) (N M : Γ)
    (hB : B ≠ 0) (hY : M < v ((x ^ 2 + P) / B) * N) (h1 : v (x - y) ^ 2 * N ≤ M * v B)
    (h2 : v (x - y) ^ 2 * v P * N ^ 2 ≤ M ^ 2 * v B ^ 2) :
    v ((x ^ 2 + P) / B - (y ^ 2 + P) / B) < v ((x ^ 2 + P) / B) := by
  have h := valuation_linear_combination_bound v 1 P B x y N M hB (by rwa [one_mul])
    (by rwa [map_one, one_mul]) (by rwa [map_one, one_mul])
  simp only [one_mul] at h
  exact h

theorem derivative_linear_combination_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) :
    m768693 D δ (kleinFourPermute 1 c) 2 =
        4 * (δ (c 1) * derivativeBracket D c 0 2 - δ (c 0) * derivativeBracket D c 1 2 + δ (c 2) * derivativeBracket D c 1 0) ∧
      m768693 D δ (kleinFourPermute 3 c) 0 =
        4 * (δ (c 1) * derivativeBracket D c 0 2 - δ (c 0) * derivativeBracket D c 1 2 + δ (c 2) * derivativeBracket D c 1 0) := by
  constructor <;>
  · unfold m768693 deletedRowDerivativeMinor
    simp only [Matrix.det_fin_three, Matrix.of_apply]
    simp [kleinFourPermute, swapPairs3, Fin.succAbove, derivativeBracket, Fin.lt_def]
    left; ring

theorem differential_two_factor_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ δ' : F → F) (φ : F) (c : Fin 4 → F) (T : Γ)
    (hφ : ∀ g, v (δ' g - δ g - φ * D g) ≤ v 2 * v g)
    (h0 : v (c 0) * v (derivativeBracket D c 1 2) ≤ T) (h1 : v (c 1) * v (derivativeBracket D c 0 2) ≤ T)
    (h2 : v (c 2) * v (derivativeBracket D c 1 0) ≤ T) :
    v (4 * (δ (c 1) * derivativeBracket D c 0 2 - δ (c 0) * derivativeBracket D c 1 2 + δ (c 2) * derivativeBracket D c 1 0) -
      4 * (δ' (c 1) * derivativeBracket D c 0 2 - δ' (c 0) * derivativeBracket D c 1 2 + δ' (c 2) * derivativeBracket D c 1 0)) ≤
      v 2 ^ 3 * T := by
  have auxiliaryBlockCompatibility : 4 * (δ (c 1) * derivativeBracket D c 0 2 - δ (c 0) * derivativeBracket D c 1 2 + δ (c 2) * derivativeBracket D c 1 0) -
      4 * (δ' (c 1) * derivativeBracket D c 0 2 - δ' (c 0) * derivativeBracket D c 1 2 + δ' (c 2) * derivativeBracket D c 1 0) =
      -(2 * 2) * ((δ' (c 1) - δ (c 1) - φ * D (c 1)) * derivativeBracket D c 0 2 -
        (δ' (c 0) - δ (c 0) - φ * D (c 0)) * derivativeBracket D c 1 2 +
        (δ' (c 2) - δ (c 2) - φ * D (c 2)) * derivativeBracket D c 1 0) := by
    simp only [derivativeBracket]; ring
  have hFourth2 : v (-(2 * 2) : F) = v 2 ^ 2 := by rw [Valuation.map_neg, map_mul, sq]
  have hb : ∀ i j k, v (c i) * v (derivativeBracket D c j k) ≤ T →
      v ((δ' (c i) - δ (c i) - φ * D (c i)) * derivativeBracket D c j k) ≤ v 2 * T := by
    intro i j k h
    rw [map_mul]
    calc v (δ' (c i) - δ (c i) - φ * D (c i)) * v (derivativeBracket D c j k)
        ≤ v 2 * v (c i) * v (derivativeBracket D c j k) := by gcongr; exact hφ (c i)
      _ = v 2 * (v (c i) * v (derivativeBracket D c j k)) := mul_assoc _ _ _
      _ ≤ v 2 * T := by gcongr
  rw [auxiliaryBlockCompatibility, map_mul, hFourth2]
  have hs := le_trans (Valuation.map_add v _ _) (max_le (le_trans (Valuation.map_sub v _ _)
      (max_le (hb 1 0 2 h1) (hb 0 1 2 h0))) (hb 2 1 0 h2))
  calc v 2 ^ 2 * _ ≤ v 2 ^ 2 * (v 2 * T) := by gcongr
    _ = v 2 ^ 3 * T := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]

theorem frame_valuation_scale_comparison {F : Type} [Field F] (u : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (h0 : u (c 0) < n746359 u c)
    (h1 : u (c 1) < n746359 u c) : u (c 2) = n746359 u c ∧ u (c 3) = n746359 u c := by
  have hN : n746359 u c = max (max (u (c 0)) (u (c 1))) (max (u (c 2)) (u (c 3))) := by
    unfold n746359; exact sup_fin_four_eq_max
  have h23 : max (u (c 2)) (u (c 3)) = n746359 u c := by
    rcases le_total (max (u (c 0)) (u (c 1))) (max (u (c 2)) (u (c 3))) with h | h
    · rw [hN, max_eq_right h]
    · exfalso
      have := hN ▸ (max_eq_left h)
      rw [this] at h0 h1
      exact absurd (max_lt h0 h1) (lt_irrefl _)
  have hOff2 : u (c 2 ^ 8 - c 3 ^ 8) < n746359 u c ^ 8 := by
    have e : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination (-1 : F) * heq
    rw [e]
    refine lt_of_le_of_lt (Valuation.map_sub u _ _) (max_lt ?_ ?_) <;> rw [map_pow] <;>
      exact pow_lt_pow_left₀ (by assumption) zero_le' (by norm_num)
  have hc23Eq : u (c 2) = u (c 3) := by
    by_contra hNonzero
    rcases lt_or_gt_of_ne hNonzero with h | h
    · have hm : max (u (c 2)) (u (c 3)) = u (c 3) := max_eq_right h.le
      have : u (c 2 ^ 8 - c 3 ^ 8) = u (c 3) ^ 8 := by
        rw [Valuation.map_sub_swap, ← map_pow, Valuation.map_sub_eq_of_lt_left]
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le' (by norm_num)
      rw [this, ← hm, h23] at hOff2; exact lt_irrefl _ hOff2
    · have hm : max (u (c 2)) (u (c 3)) = u (c 2) := max_eq_left h.le
      have : u (c 2 ^ 8 - c 3 ^ 8) = u (c 2) ^ 8 := by
        rw [← map_pow, Valuation.map_sub_eq_of_lt_left]
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le' (by norm_num)
      rw [this, ← hm, h23] at hOff2; exact lt_irrefl _ hOff2
  rw [← hc23Eq, max_self] at h23
  exact ⟨h23, hc23Eq ▸ h23⟩

theorem weighted_bound_with_coordinate (two_mul_dist_le_of_geodesics em f670928 N c1 t P : Γ) (hw : two_mul_dist_le_of_geodesics ≤ 1) (hc1 : c1 ≤ em * N)
    (hcOneBound2 : c1 ≤ N) (ht : t ≤ two_mul_dist_le_of_geodesics ^ 3 * (em * f670928 * N ^ 3)) (hP : P ≤ f670928 * (em * f670928) * N ^ 13) :
    c1 ^ 7 * t ^ 2 * N ≤ two_mul_dist_le_of_geodesics * (two_mul_dist_le_of_geodesics * (em * f670928) ^ 2) * N ^ 14 ∧
      c1 ^ 7 * t ^ 2 * P * N ^ 2 ≤ (two_mul_dist_le_of_geodesics * (two_mul_dist_le_of_geodesics * (em * f670928) ^ 2)) ^ 2 * (N ^ 14) ^ 2 := by
  have hFourth4 : two_mul_dist_le_of_geodesics ^ 4 ≤ 1 := pow_le_one₀ zero_le' hw
  have hWeightAux4 : two_mul_dist_le_of_geodesics ^ 2 ≤ 1 := pow_le_one₀ zero_le' hw
  constructor
  · calc c1 ^ 7 * t ^ 2 * N ≤ N ^ 7 * (two_mul_dist_le_of_geodesics ^ 3 * (em * f670928 * N ^ 3)) ^ 2 * N := by gcongr
      _ = two_mul_dist_le_of_geodesics * (two_mul_dist_le_of_geodesics * (em * f670928) ^ 2) * N ^ 14 * two_mul_dist_le_of_geodesics ^ 4 := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ two_mul_dist_le_of_geodesics * (two_mul_dist_le_of_geodesics * (em * f670928) ^ 2) * N ^ 14 * 1 := by gcongr
      _ = _ := mul_one _
  · have hSeventhBound : c1 ^ 7 ≤ em * N * N ^ 6 := by
      rw [pow_succ']; gcongr
    calc c1 ^ 7 * t ^ 2 * P * N ^ 2 ≤ em * N * N ^ 6 * (two_mul_dist_le_of_geodesics ^ 3 * (em * f670928 * N ^ 3)) ^ 2 *
          (f670928 * (em * f670928) * N ^ 13) * N ^ 2 := by gcongr
      _ = (two_mul_dist_le_of_geodesics * (two_mul_dist_le_of_geodesics * (em * f670928) ^ 2)) ^ 2 * (N ^ 14) ^ 2 * two_mul_dist_le_of_geodesics ^ 2 := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ (two_mul_dist_le_of_geodesics * (two_mul_dist_le_of_geodesics * (em * f670928) ^ 2)) ^ 2 * (N ^ 14) ^ 2 * 1 := by gcongr
      _ = _ := mul_one _

theorem weighted_bound_of_scale (two_mul_dist_le_of_geodesics em f670928 N t P : Γ) (hw : two_mul_dist_le_of_geodesics ≤ 1)
    (ht : t ≤ two_mul_dist_le_of_geodesics ^ 3 * (em * f670928 * N ^ 3)) (hP : P ≤ (em * f670928) ^ 2 * N ^ 6) :
    t ^ 2 * N ≤ two_mul_dist_le_of_geodesics * (two_mul_dist_le_of_geodesics * (em * f670928) ^ 2) * N ^ 7 ∧
      t ^ 2 * P * N ^ 2 ≤ (two_mul_dist_le_of_geodesics * (two_mul_dist_le_of_geodesics * (em * f670928) ^ 2)) ^ 2 * (N ^ 7) ^ 2 := by
  have hFourth4 : two_mul_dist_le_of_geodesics ^ 4 ≤ 1 := pow_le_one₀ zero_le' hw
  have hWeightAux4 : two_mul_dist_le_of_geodesics ^ 2 ≤ 1 := pow_le_one₀ zero_le' hw
  constructor
  · calc t ^ 2 * N ≤ (two_mul_dist_le_of_geodesics ^ 3 * (em * f670928 * N ^ 3)) ^ 2 * N := by gcongr
      _ = two_mul_dist_le_of_geodesics * (two_mul_dist_le_of_geodesics * (em * f670928) ^ 2) * N ^ 7 * two_mul_dist_le_of_geodesics ^ 4 := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ two_mul_dist_le_of_geodesics * (two_mul_dist_le_of_geodesics * (em * f670928) ^ 2) * N ^ 7 * 1 := by gcongr
      _ = _ := mul_one _
  · calc t ^ 2 * P * N ^ 2
          ≤ (two_mul_dist_le_of_geodesics ^ 3 * (em * f670928 * N ^ 3)) ^ 2 * ((em * f670928) ^ 2 * N ^ 6) * N ^ 2 := by gcongr
      _ = (two_mul_dist_le_of_geodesics * (two_mul_dist_le_of_geodesics * (em * f670928) ^ 2)) ^ 2 * (N ^ 7) ^ 2 * two_mul_dist_le_of_geodesics ^ 2 := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ (two_mul_dist_le_of_geodesics * (two_mul_dist_le_of_geodesics * (em * f670928) ^ 2)) ^ 2 * (N ^ 7) ^ 2 * 1 := by gcongr
      _ = _ := mul_one _

theorem selected_weighted_coordinate_bound (hR : DyadicOcticApproximationBounds) (hC : Choice) (hT : SelectionNondegeneracy) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (hB : IsGlobalPrimaryBound S a (algebraMap K F z) X)
    (hPowLe : S.projectedUnitValuation 2 * X < selectedSecondaryBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z))
    (hmax : ∀ d, selectedSecondaryBound D (S.w d) (S.δ d) a (algebraMap K F z) ≤ selectedSecondaryBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z))
    (q : Fin 3 × Bool) (hq : IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q))
    (hEvent : ¬ primaryBoundSquared D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q) ≤
      (S.projectedUnitValuation 2 * (e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) * f670928 D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q)) ^ 2) ^ 2)
    (hElim2 : selectedSecondaryBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) = chartBoundSup D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q))
    (hK6 : Fin 4) (hkReal : chartBoundSup D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q) =
      chartBound5 D S.projectedUnitValuation S.δ0 (kleinFourPermute hK6 (selectedColumn a (algebraMap K F z) q))) (d : S.Dir)
    (hem : e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) (hk : hK6 = 1 ∨ hK6 = 3) :
    S.projectedUnitValuation (differentialSize D (S.w d) S.δ0 (kleinFourPermute hK6 (selectedColumn a (algebraMap K F z) q)) - differentialSize D (S.w d) (S.δ d) (kleinFourPermute hK6 (selectedColumn a (algebraMap K F z) q))) <
      S.projectedUnitValuation (differentialSize D S.projectedUnitValuation S.δ0 (kleinFourPermute hK6 (selectedColumn a (algebraMap K F z) q))) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  obtain ⟨hFourK, hCNonneg⟩ := hC K F D S.projectedUnitValuation S.δ0 a _ S.small S.alpha_grade_zero_projection hζ hs q
  obtain ⟨hqFst, -, -⟩ := hCNonneg hq
  set c := selectedColumn a (algebraMap K F z) q with hc
  have hNonzero := hFourK.ne
  have hN : n746359 S.projectedUnitValuation c ≠ 0 := (swap_pairs_sup_eq S.projectedUnitValuation c hNonzero).ne'
  have hWeightAux4 : S.projectedUnitValuation 2 ≤ 1 := by
    have h := S.small.le
    rwa [Nat.cast_ofNat] at h
  have hRatioMul2 : e721402 S.projectedUnitValuation c * n746359 S.projectedUnitValuation c = max (S.projectedUnitValuation (c 0)) (S.projectedUnitValuation (c 1)) := by
    unfold e721402; exact div_mul_cancel₀ _ hN
  have hc0 : S.projectedUnitValuation (c 0) ≤ e721402 S.projectedUnitValuation c * n746359 S.projectedUnitValuation c := by rw [hRatioMul2]; exact le_max_left _ _
  have hc1 : S.projectedUnitValuation (c 1) ≤ e721402 S.projectedUnitValuation c * n746359 S.projectedUnitValuation c := by rw [hRatioMul2]; exact le_max_right _ _
  have hRatioMulLt : e721402 S.projectedUnitValuation c * n746359 S.projectedUnitValuation c < n746359 S.projectedUnitValuation c := by
    simpa using mul_lt_mul_right_of_ne_zero4 hem hN
  have hAuxBound15 : S.projectedUnitValuation (c 0) < n746359 S.projectedUnitValuation c := lt_of_le_of_lt hc0 hRatioMulLt
  have hStrict3 : S.projectedUnitValuation (c 1) < n746359 S.projectedUnitValuation c := lt_of_le_of_lt hc1 hRatioMulLt
  have hLeading : ∀ i, S.projectedUnitValuation (c i) ≤ n746359 S.projectedUnitValuation c := fun i =>
    Finset.le_sup (f := fun i => S.projectedUnitValuation (c i)) (Finset.mem_univ i)
  have hLabelBound : ∀ i j, S.projectedUnitValuation (derivativeBracket D c i j) ≤ f670928 D S.projectedUnitValuation c * n746359 S.projectedUnitValuation c ^ 2 := by
    intro i j
    have h := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.projectedUnitValuation (derivativeBracket D c q.1 q.2))
      (Finset.mem_univ (i, j))
    unfold f670928
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hN)]
    exact h
  have hSplitData := hq
  unfold IsAdmissibleBlock at hSplitData
  rw [if_pos hem] at hSplitData
  have hC10Le : S.projectedUnitValuation (derivativeBracket D c 1 0) ≤ e721402 S.projectedUnitValuation c * f670928 D S.projectedUnitValuation c * n746359 S.projectedUnitValuation c ^ 2 := by
    have h := hSplitData.1.le
    unfold normalizedFirstMinor at h
    have e : derivativeBracket D c 1 0 = -derivativeBracket D c 0 1 := by simp only [derivativeBracket]; ring
    rw [e, Valuation.map_neg]
    calc S.projectedUnitValuation (derivativeBracket D c 0 1) = S.projectedUnitValuation (derivativeBracket D c 0 1) / n746359 S.projectedUnitValuation c ^ 2 * n746359 S.projectedUnitValuation c ^ 2 :=
          (div_mul_cancel₀ _ (pow_ne_zero 2 hN)).symm
      _ ≤ _ := by gcongr
  have hTopPos := frame_valuation_scale_comparison S.projectedUnitValuation c hFourK.eq hAuxBound15 hStrict3
  have hScaledSymbolDiffLt : ∀ i, S.projectedUnitValuation (c i) < n746359 S.projectedUnitValuation c → S.w d (c i) < n746359 (S.w d) c := by
    intro i h
    by_contra h'
    have h2 := erase_order_monotone2 (not_lt.mp h')
    rw [erase_order_coordinate_sup, erase_order_valuation_apply, erase_order_selection_eq] at h2
    exact absurd h (not_lt.mpr h2)
  have hRoots11 := frame_valuation_scale_comparison (S.w d) c hFourK.eq (hScaledSymbolDiffLt 0 hAuxBound15) (hScaledSymbolDiffLt 1 hStrict3)
  have hSumBound : ∀ (u : Valuation F Γ) (δ : F → F), u (c 1) < n746359 u c → u (c 3) = n746359 u c →
      differentialSize D u δ (kleinFourPermute 1 c) = secondChartExpression D δ (kleinFourPermute 1 c) ∧
        differentialSize D u δ (kleinFourPermute 3 c) = firstChartExpression D δ (kleinFourPermute 3 c) := by
    intro u δ h1 h3
    constructor
    · unfold differentialSize
      rw [if_neg (by rw [coordinate_valuation_le_sup, show kleinFourPermute 1 c 0 = c 1 by simp [kleinFourPermute]]; exact h1.ne),
        if_pos (by rw [coordinate_valuation_le_sup, show kleinFourPermute 1 c 2 = c 3 by simp [kleinFourPermute]]; exact h3)]
    · unfold differentialSize
      rw [if_pos (by rw [coordinate_valuation_le_sup, show kleinFourPermute 3 c 0 = c 3 by simp [kleinFourPermute]]; exact h3)]
  have hExprNonneg := fun δ => hSumBound S.projectedUnitValuation δ hStrict3 hTopPos.2
  have hRootFun := fun δ => hSumBound (S.w d) δ (hScaledSymbolDiffLt 1 hStrict3) hRoots11.2
  have hY : S.projectedUnitValuation 2 * (S.projectedUnitValuation 2 * (e721402 S.projectedUnitValuation c * f670928 D S.projectedUnitValuation c) ^ 2) <
      S.projectedUnitValuation (differentialSize D S.projectedUnitValuation S.δ0 (kleinFourPermute hK6 c)) * n746359 S.projectedUnitValuation c := by
    have h1 := differential_size_nonneg D S.projectedUnitValuation S.δ0 (kleinFourPermute hK6 c)
    rw [coordinate_valuation_le_sup] at h1
    rw [mul_comm (S.projectedUnitValuation (differentialSize D S.projectedUnitValuation S.δ0 (kleinFourPermute hK6 c))), ← h1, ← hkReal, ← hElim2]
    refine lt_of_le_of_lt ?_ hPowLe
    gcongr
    by_contra hX
    apply hEvent
    rw [← hqFst]
    exact le_trans hB.2.2.1 (pow_le_pow_left₀ zero_le' (not_le.mp hX).le 2)
  obtain ⟨φ, hφ⟩ := S.compat d
  have hφ' : ∀ g, S.projectedUnitValuation (S.δ d g - S.δ0 g - φ * D g) ≤ S.projectedUnitValuation 2 * S.projectedUnitValuation g := fun g => by
    have h := hφ g
    rwa [Nat.cast_ofNat] at h
  have hDist8 := differential_two_factor_bound D S.projectedUnitValuation S.δ0 (S.δ d) φ c
    (e721402 S.projectedUnitValuation c * f670928 D S.projectedUnitValuation c * n746359 S.projectedUnitValuation c ^ 3) hφ'
    (by calc S.projectedUnitValuation (c 0) * S.projectedUnitValuation (derivativeBracket D c 1 2)
          ≤ e721402 S.projectedUnitValuation c * n746359 S.projectedUnitValuation c * (f670928 D S.projectedUnitValuation c * n746359 S.projectedUnitValuation c ^ 2) := by gcongr; exact hLabelBound 1 2
        _ = _ := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl)
    (by calc S.projectedUnitValuation (c 1) * S.projectedUnitValuation (derivativeBracket D c 0 2)
          ≤ e721402 S.projectedUnitValuation c * n746359 S.projectedUnitValuation c * (f670928 D S.projectedUnitValuation c * n746359 S.projectedUnitValuation c ^ 2) := by gcongr; exact hLabelBound 0 2
        _ = _ := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl)
    (by calc S.projectedUnitValuation (c 2) * S.projectedUnitValuation (derivativeBracket D c 1 0)
          ≤ n746359 S.projectedUnitValuation c * (e721402 S.projectedUnitValuation c * f670928 D S.projectedUnitValuation c * n746359 S.projectedUnitValuation c ^ 2) := by gcongr; exact hLeading 2
        _ = _ := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl)
  rcases hk with rfl | rfl
  ·
    rw [(hExprNonneg S.δ0).1] at hY ⊢
    rw [(hRootFun S.δ0).1, (hRootFun (S.δ d)).1]
    unfold secondChartExpression at hY ⊢
    have hNonneg6 : kleinFourPermute 1 c 0 = c 1 := by simp [kleinFourPermute]
    have hb2 : kleinFourPermute 1 c 2 = c 3 := by simp [kleinFourPermute]
    have hB0 : kleinFourPermute 1 c 2 ^ 14 ≠ 0 := pow_ne_zero _ (by rw [hb2]; exact hNonzero 3)
    have hP : S.projectedUnitValuation (derivativeBracket D (kleinFourPermute 1 c) 1 3 * (kleinFourPermute 1 c 2 ^ 8 * kleinFourPermute 1 c 3 * derivativeBracket D (kleinFourPermute 1 c) 0 1 +
        octicDifference (kleinFourPermute 1 c) * kleinFourPermute 1 c 0 * derivativeBracket D (kleinFourPermute 1 c) 1 3)) ≤
        f670928 D S.projectedUnitValuation c * (e721402 S.projectedUnitValuation c * f670928 D S.projectedUnitValuation c) * n746359 S.projectedUnitValuation c ^ 13 := by
      have e : derivativeBracket D (kleinFourPermute 1 c) 1 3 * (kleinFourPermute 1 c 2 ^ 8 * kleinFourPermute 1 c 3 * derivativeBracket D (kleinFourPermute 1 c) 0 1 +
          octicDifference (kleinFourPermute 1 c) * kleinFourPermute 1 c 0 * derivativeBracket D (kleinFourPermute 1 c) 1 3) =
          derivativeBracket D c 0 2 * (c 3 ^ 8 * c 2 * derivativeBracket D c 1 0 + (c 1 ^ 8 - c 0 ^ 8) * c 1 * derivativeBracket D c 0 2) := by
        simp [kleinFourPermute, derivativeBracket, octicDifference]
      rw [e, map_mul]
      have hbe : S.projectedUnitValuation (c 1 ^ 8 - c 0 ^ 8) ≤ n746359 S.projectedUnitValuation c ^ 8 := by
        refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_) <;> rw [map_pow] <;>
          exact pow_le_pow_left₀ zero_le' (hLeading _) 8
      have hs : S.projectedUnitValuation (c 3 ^ 8 * c 2 * derivativeBracket D c 1 0 + (c 1 ^ 8 - c 0 ^ 8) * c 1 * derivativeBracket D c 0 2) ≤
          e721402 S.projectedUnitValuation c * f670928 D S.projectedUnitValuation c * n746359 S.projectedUnitValuation c ^ 11 := by
        refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
        · rw [map_mul, map_mul, map_pow]
          calc S.projectedUnitValuation (c 3) ^ 8 * S.projectedUnitValuation (c 2) * S.projectedUnitValuation (derivativeBracket D c 1 0)
              ≤ n746359 S.projectedUnitValuation c ^ 8 * n746359 S.projectedUnitValuation c * (e721402 S.projectedUnitValuation c * f670928 D S.projectedUnitValuation c * n746359 S.projectedUnitValuation c ^ 2) := by
                gcongr
                · exact hLeading 3
                · exact hLeading 2
            _ = _ := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        · rw [map_mul, map_mul]
          calc S.projectedUnitValuation (c 1 ^ 8 - c 0 ^ 8) * S.projectedUnitValuation (c 1) * S.projectedUnitValuation (derivativeBracket D c 0 2)
              ≤ n746359 S.projectedUnitValuation c ^ 8 * (e721402 S.projectedUnitValuation c * n746359 S.projectedUnitValuation c) * (f670928 D S.projectedUnitValuation c * n746359 S.projectedUnitValuation c ^ 2) := by
                gcongr
                exact hLabelBound 0 2
            _ = _ := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      calc S.projectedUnitValuation (derivativeBracket D c 0 2) *
            S.projectedUnitValuation (c 3 ^ 8 * c 2 * derivativeBracket D c 1 0 + (c 1 ^ 8 - c 0 ^ 8) * c 1 * derivativeBracket D c 0 2)
          ≤ f670928 D S.projectedUnitValuation c * n746359 S.projectedUnitValuation c ^ 2 * (e721402 S.projectedUnitValuation c * f670928 D S.projectedUnitValuation c * n746359 S.projectedUnitValuation c ^ 11) := by
            gcongr
            exact hLabelBound 0 2
        _ = _ := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    have hm := (derivative_linear_combination_bound D S.δ0 c).1
    have hMulLe := (derivative_linear_combination_bound D (S.δ d) c).1
    have ht : S.projectedUnitValuation (m768693 D S.δ0 (kleinFourPermute 1 c) 2 - m768693 D (S.δ d) (kleinFourPermute 1 c) 2) ≤
        S.projectedUnitValuation 2 ^ 3 * (e721402 S.projectedUnitValuation c * f670928 D S.projectedUnitValuation c * n746359 S.projectedUnitValuation c ^ 3) := by
      rw [hm, hMulLe]; exact hDist8
    obtain ⟨one_le_I_two, alpha_add_three_le_two_pow_I_two⟩ := weighted_bound_with_coordinate (S.projectedUnitValuation 2) (e721402 S.projectedUnitValuation c) (f670928 D S.projectedUnitValuation c) (n746359 S.projectedUnitValuation c)
      (S.projectedUnitValuation (c 1)) _ _ hWeightAux4 hc1 (hLeading 1) ht hP
    refine valuation_linear_combination_bound S.projectedUnitValuation _ _ _ _ _ (n746359 S.projectedUnitValuation c) _ hB0 hY ?_ ?_
    · rw [map_pow, map_pow, hNonneg6, hb2, hTopPos.2]; exact one_le_I_two
    · rw [map_pow, map_pow, hNonneg6, hb2, hTopPos.2]; exact alpha_add_three_le_two_pow_I_two
  ·
    rw [(hExprNonneg S.δ0).2] at hY ⊢
    rw [(hRootFun S.δ0).2, (hRootFun (S.δ d)).2]
    unfold firstChartExpression at hY ⊢
    have hNonneg6 : kleinFourPermute 3 c 0 = c 3 := by simp [kleinFourPermute]
    have hB0 : kleinFourPermute 3 c 0 ^ 7 ≠ 0 := pow_ne_zero _ (by rw [hNonneg6]; exact hNonzero 3)
    have hP : S.projectedUnitValuation (kleinFourPermute 3 c 1 * kleinFourPermute 3 c 2 * derivativeBracket D (kleinFourPermute 3 c) 1 3 * derivativeBracket D (kleinFourPermute 3 c) 2 3) ≤
        (e721402 S.projectedUnitValuation c * f670928 D S.projectedUnitValuation c) ^ 2 * n746359 S.projectedUnitValuation c ^ 6 := by
      have e : kleinFourPermute 3 c 1 * kleinFourPermute 3 c 2 * derivativeBracket D (kleinFourPermute 3 c) 1 3 * derivativeBracket D (kleinFourPermute 3 c) 2 3 =
          c 2 * c 1 * derivativeBracket D c 2 0 * derivativeBracket D c 1 0 := by
        simp [kleinFourPermute, derivativeBracket]
      rw [e, map_mul, map_mul, map_mul]
      calc S.projectedUnitValuation (c 2) * S.projectedUnitValuation (c 1) * S.projectedUnitValuation (derivativeBracket D c 2 0) * S.projectedUnitValuation (derivativeBracket D c 1 0)
          ≤ n746359 S.projectedUnitValuation c * (e721402 S.projectedUnitValuation c * n746359 S.projectedUnitValuation c) * (f670928 D S.projectedUnitValuation c * n746359 S.projectedUnitValuation c ^ 2) *
            (e721402 S.projectedUnitValuation c * f670928 D S.projectedUnitValuation c * n746359 S.projectedUnitValuation c ^ 2) := by
            gcongr
            · exact hLeading 2
            · exact hLabelBound 2 0
        _ = _ := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    have hm := (derivative_linear_combination_bound D S.δ0 c).2
    have hMulLe := (derivative_linear_combination_bound D (S.δ d) c).2
    have ht : S.projectedUnitValuation (m768693 D S.δ0 (kleinFourPermute 3 c) 0 - m768693 D (S.δ d) (kleinFourPermute 3 c) 0) ≤
        S.projectedUnitValuation 2 ^ 3 * (e721402 S.projectedUnitValuation c * f670928 D S.projectedUnitValuation c * n746359 S.projectedUnitValuation c ^ 3) := by
      rw [hm, hMulLe]; exact hDist8
    obtain ⟨one_le_I_two, alpha_add_three_le_two_pow_I_two⟩ := weighted_bound_of_scale (S.projectedUnitValuation 2) (e721402 S.projectedUnitValuation c) (f670928 D S.projectedUnitValuation c) (n746359 S.projectedUnitValuation c)
      _ _ hWeightAux4 ht hP
    refine valuation_two_factor_bound S.projectedUnitValuation _ _ _ _ (n746359 S.projectedUnitValuation c) _ hB0 hY ?_ ?_
    · rw [map_pow, hNonneg6, hTopPos.2]; exact one_le_I_two
    · rw [map_pow, hNonneg6, hTopPos.2]; exact alpha_add_three_le_two_pow_I_two

end QuarticEstimates

theorem selected_weighted_frame_bound (hR : DyadicOcticApproximationBounds) (hC : Choice) (hT : SelectionNondegeneracy) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (hB : IsGlobalPrimaryBound S a (algebraMap K F z) X)
    (hPowLe : S.projectedUnitValuation 2 * X < selectedSecondaryBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z))
    (hmax : ∀ d, selectedSecondaryBound D (S.w d) (S.δ d) a (algebraMap K F z) ≤ selectedSecondaryBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z))
    (q : Fin 3 × Bool) (hq : IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q))
    (hEvent : ¬ primaryBoundSquared D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q) ≤
      (S.projectedUnitValuation 2 * (e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) * f670928 D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q)) ^ 2) ^ 2)
    (hElim2 : selectedSecondaryBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) = chartBoundSup D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q)) :
    ∃ (g : F) (k : ℕ), 0 < k ∧ S.projectedUnitValuation g * n746359 S.projectedUnitValuation a ^ k = selectedSecondaryBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) ∧
      ∀ d, S.w d g * n746359 (S.w d) a ^ k ≤ max (selectedSecondaryBound D (S.w d) (S.δ d) a (algebraMap K F z)) (S.projectedUnitValuation 2 * X) := by
  exact selection_bound_after_pair_swap hC hT K F D S a z X hz hs q hq hEvent hElim2 fun hK6 hkReal d => by
    by_cases hem : e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1
    · refine differential_dim_comparison S _ d (QuarticEstimates.selected_octic_pair_bound hR hC hT K F D S a z X hz
        hs hB hPowLe hmax q hq hEvent hElim2 hK6 hkReal d hem) ?_
      by_cases hk : hK6 = 0 ∨ hK6 = 2
      · exact QuarticEstimates.selected_dominant_pair_bound hR hC hT K F D S a z X hz hs hB hPowLe hmax q hq hEvent hElim2
          hK6 hkReal d hem hk
      · have key : ∀ k : Fin 4, ¬ (k = 0 ∨ k = 2) → k = 1 ∨ k = 3 := by decide
        exact QuarticEstimates.selected_weighted_coordinate_bound hR hC hT K F D S a z X hz hs hB            hPowLe hmax q hq hEvent hElim2
          hK6 hkReal d hem (key hK6 hk)
    · exact differential_dim_comparison S _ d (QuarticEstimates.selected_reindexed_frame_bound hR hC hT K F D S a z X hz
        hs hB hPowLe hmax q hq hEvent hElim2 hK6 hkReal d hem) (QuarticEstimates.selected_frame_scale_bound hR hC hT K F D S
        a z X hz hs hB hPowLe hmax q hq hEvent hElim2 hK6 hkReal d hem)

def selectionIndex2 (q : Fin 3 × Bool) : Fin 4 → Fin 4 :=
  if q.2 then ![![2, 3, 0, 1], ![1, 3, 0, 2], ![2, 1, 0, 3]] q.1
  else ![![0, 1, 2, 3], ![0, 2, 1, 3], ![0, 3, 2, 1]] q.1

def selectionFactor2 {F : Type} [Field F] (ζ : F) (q : Fin 3 × Bool) (i : Fin 4) : F :=
  if q.1 = 2 ∧ (i = 1 ∨ i = 3) then ζ else 1

theorem selection_eq_factor_mul_coordinate2 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool)
    (i : Fin 4) : selectedColumn a ζ q i = selectionFactor2 ζ q i * a (selectionIndex2 q i) := by
  obtain ⟨j, s⟩ := q
  fin_cases j <;> cases s <;> fin_cases i <;>
    simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, selectionFactor2, selectionIndex2]

theorem valuation_selection_coordinate {F : Type} [Field F] (v : Valuation F Γ) (a : Fin 4 → F) {ζ : F}
    (hζ : v ζ = 1) (q : Fin 3 × Bool) (i : Fin 4) :
    v (selectedColumn a ζ q i) = v (a (selectionIndex2 q i)) := by
  rw [selection_eq_factor_mul_coordinate2, map_mul]; unfold selectionFactor2; split_ifs <;> simp [hζ]

theorem derivative_selection_coordinate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a : Fin 4 → F) (ζ : F) (hD : D ζ = 0) (q : Fin 3 × Bool) (i j : Fin 4) :
    derivativeBracket D (selectedColumn a ζ q) i j = selectionFactor2 ζ q i * selectionFactor2 ζ q j *
        derivativeBracket D a (selectionIndex2 q i) (selectionIndex2 q j) := by
  have hu : ∀ k, D (selectionFactor2 ζ q k) = 0 := by
    intro k; unfold selectionFactor2; split_ifs
    · exact hD
    · simp
  simp only [derivativeBracket, selection_eq_factor_mul_coordinate2, Derivation.leibniz, hu, smul_eq_mul]; ring

theorem differential_selection_coordinate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hD : D ζ = 0) (hWitness : v ζ = 1)
    (q : Fin 3 × Bool) (i j : Fin 4) : v (derivativeBracket D (selectedColumn a ζ q) i j) =
      v (derivativeBracket D a (selectionIndex2 q i) (selectionIndex2 q j)) := by
  rw [derivative_selection_coordinate D a ζ hD, map_mul, map_mul]; unfold selectionFactor2; split_ifs <;> simp [hWitness]

theorem selection_index_max_comparison (f : Fin 4 → Γ) (N : Γ) (q q' : Fin 3 × Bool)
    (h0 : f (selectionIndex2 q 0) < N) (h1 : f (selectionIndex2 q 1) < N)
    (e0 : f (selectionIndex2 q' 0) = N) (e1 : f (selectionIndex2 q' 1) = N)
    (hPP23Eq : f (selectionIndex2 q' 2) = N ∨ f (selectionIndex2 q' 3) = N) : q' = q := by
  obtain ⟨i, s⟩ := q
  obtain ⟨j, t⟩ := q'
  fin_cases i <;> fin_cases j <;> cases s <;> cases t <;>
    simp [selectionIndex2] at h0 h1 e0 e1 hPP23Eq ⊢ <;> rcases hPP23Eq with e | e <;> simp_all

theorem selection_coordinate_max_bound {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hm : max (v (c 0)) (v (c 1)) < n746359 v c) :
    v (c 2) = n746359 v c ∧ v (c 3) = n746359 v c := by
  have hs : n746359 v c = max (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) := sup_fin_four_eq_max
  have h23 : max (v (c 2)) (v (c 3)) = n746359 v c := by
    rcases le_total (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) with h | h
    · rw [hs, max_eq_right h]
    · rw [hs, max_eq_left h] at hm; exact absurd hm (lt_irrefl _)
  have hd : v (c 3 ^ 8 - c 2 ^ 8) < n746359 v c ^ 8 := by
    have : c 3 ^ 8 - c 2 ^ 8 = c 1 ^ 8 - c 0 ^ 8 := by linear_combination heq
    rw [this]
    apply Valuation.map_sub_lt
    · rw [map_pow]
      exact pow_lt_pow_left₀ (lt_of_le_of_lt (le_max_right _ _) hm) zero_le' (by norm_num)
    · rw [map_pow]
      exact pow_lt_pow_left₀ (lt_of_le_of_lt (le_max_left _ _) hm) zero_le' (by norm_num)
  rcases lt_trichotomy (v (c 2)) (v (c 3)) with h | h | h
  · exfalso
    have h3 : v (c 3) = n746359 v c := by rw [← h23, max_eq_right h.le]
    have hMulLe33 : v (c 2 ^ 8) < v (c 3 ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le' (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left v hMulLe33, map_pow, h3] at hd
    exact lt_irrefl _ hd
  · exact ⟨by rw [← h23, ← h, max_self], by rw [← h23, h, max_self]⟩
  · exfalso
    have h2 : v (c 2) = n746359 v c := by rw [← h23, max_eq_left h.le]
    have hMulLe33 : v (c 3 ^ 8) < v (c 2 ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le' (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right v hMulLe33, map_pow, h2] at hd
    exact lt_irrefl _ hd

theorem selection_pair_max_bound {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F)
    (hc : c 0 ≠ 0) : 0 < n746359 v c :=
  lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr hc))
    (Finset.le_sup (f := fun i => v (c i)) (Finset.mem_univ 0))

theorem selection_complement_bound {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F) :
    max (v (c 0)) (v (c 1)) ≤ n746359 v c :=
  max_le (Finset.le_sup (f := fun i => v (c i)) (Finset.mem_univ 0))
    (Finset.le_sup (f := fun i => v (c i)) (Finset.mem_univ 1))

theorem selection_valuation_comparison {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F)
    (hc : 0 < n746359 v c) : e721402 v c < 1 ↔ max (v (c 0)) (v (c 1)) < n746359 v c := by
  unfold e721402; rw [div_lt_iff₀ hc, one_mul]

theorem selection_differential_comparison {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hz : ζ ^ 8 = -1) (hs : NondegenerateSolution D a)
    (q q' : Fin 3 × Bool) (hq : e721402 v (selectedColumn a ζ q) < 1) (hr : IsAdmissibleBlock D v δ (selectedColumn a ζ q')) :
    q' = q := by
  have hWitness : v ζ = 1 := valuation_root_of_unity v hz
  have hN : ∀ q, n746359 v (selectedColumn a ζ q) = n746359 v a := selected_coordinate_valuation_bound v a hWitness
  have hpos : 0 < n746359 v a := selection_pair_max_bound v a (hs.ne 0)
  unfold IsAdmissibleBlock at hr
  split_ifs at hr with h
  · exact differential_size_frame_bound D v a _ hz hs q' q h hq
  · obtain ⟨he, hb, -, -⟩ := hr
    have hTwoLe7 := (selection_valuation_comparison v _ (by rw [hN]; exact hpos)).mp hq
    rw [hN] at hTwoLe7
    set c := selectedColumn a ζ q' with hc
    have hm : max (v (c 0)) (v (c 1)) = n746359 v a := by
      rw [selection_valuation_comparison v c (by rw [hN]; exact hpos), hN] at h
      exact le_antisymm (by rw [← hN q']; exact selection_complement_bound v c) (not_lt.mp h)
    have hPair2 : v (c 0) = v (c 1) := by
      by_contra hNonzero
      unfold o097893 at hb
      rw [div_lt_iff₀ (pow_pos (by rw [hN]; exact hpos) 8), one_mul, hN] at hb
      rcases lt_or_gt_of_ne hNonzero with hl | hl
      · have hMulLe33 : v (c 0 ^ 8) < v (c 1 ^ 8) := by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hl zero_le' (by norm_num)
        rw [octicDifference, Valuation.map_sub_eq_of_lt_right v hMulLe33, map_pow, ← hm, max_eq_right hl.le] at hb
        exact lt_irrefl _ hb
      · have hMulLe33 : v (c 1 ^ 8) < v (c 0 ^ 8) := by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hl zero_le' (by norm_num)
        rw [octicDifference, Valuation.map_sub_eq_of_lt_left v hMulLe33, map_pow, ← hm, max_eq_left hl.le] at hb
        exact lt_irrefl _ hb
    have haAux3 : n746359 v (swapPairs3 c) = n746359 v c := by simpa [kleinFourPermute] using coordinate_valuation_le_sup v c 2
    have heBound2 : max (v (c 2)) (v (c 3)) = n746359 v a := by
      unfold e721402 at he
      rw [div_eq_one_iff_eq (ne_of_gt (by rw [haAux3, hN]; exact hpos)), haAux3, hN] at he
      simpa [swapPairs3] using he
    have e0 : v (c 0) = n746359 v a := by rw [← hm, ← hPair2, max_self]
    have e1 : v (c 1) = n746359 v a := by rw [← hPair2]; exact e0
    refine selection_index_max_comparison (fun i => v (a i)) (n746359 v a) q q' ?_ ?_ ?_ ?_ ?_
    · show v (a _) < _
      rw [← valuation_selection_coordinate v a hWitness]; exact lt_of_le_of_lt (le_max_left _ _) hTwoLe7
    · show v (a _) < _
      rw [← valuation_selection_coordinate v a hWitness]; exact lt_of_le_of_lt (le_max_right _ _) hTwoLe7
    · show v (a _) = _
      rw [← valuation_selection_coordinate v a hWitness]; exact e0
    · show v (a _) = _
      rw [← valuation_selection_coordinate v a hWitness]; exact e1
    · show v (a _) = _ ∨ v (a _) = _
      rw [← valuation_selection_coordinate v a hWitness, ← valuation_selection_coordinate v a hWitness]
      rcases max_choice (v (c 2)) (v (c 3)) with h' | h'
      · left; rw [← h']; exact heBound2
      · right; rw [← h']; exact heBound2

theorem dim_le_of_le16 {x y : Γ} (hx : x ≠ 0) (h : x ≤ y) : size2 x ≤ size2 y := by
  have hy : y ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hx) h)
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [size2, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le] at h
  rcases Prod.Lex.le_iff.mp h with h | ⟨h, -⟩
  · exact h.le
  · exact h.le

theorem dim_mul_of_ne_zero4 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : size2 (x * y) = size2 x + size2 y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  simp only [size2, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.fst_add]

theorem selection_coordinate_dim_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b f : Fin 4 → F) : deletedRowDerivativeMinor D b f 0 = f 1 * derivativeBracket D b 2 3 - f 2 * derivativeBracket D b 1 3 + f 3 * derivativeBracket D b 1 2 := by
  simp [deletedRowDerivativeMinor, Matrix.det_fin_three, derivativeBracket]; ring

theorem selection_pair_dim_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b f : Fin 4 → F) : deletedRowDerivativeMinor D b f 2 = f 0 * derivativeBracket D b 1 3 - f 1 * derivativeBracket D b 0 3 + f 3 * derivativeBracket D b 0 1 := by
  simp [deletedRowDerivativeMinor, Matrix.det_fin_three, derivativeBracket, Fin.succAbove]; ring

theorem selection_product_dim_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ δ' : F → F) (φ : F) (b : Fin 4 → F) : m768693 D δ' b 0 - m768693 D δ b 0 =
      4 * ((δ' (b 1) - δ (b 1) - φ * D (b 1)) * derivativeBracket D b 2 3 -
        (δ' (b 2) - δ (b 2) - φ * D (b 2)) * derivativeBracket D b 1 3 +
          (δ' (b 3) - δ (b 3) - φ * D (b 3)) * derivativeBracket D b 1 2) := by
  simp only [m768693, selection_coordinate_dim_bound, Function.comp]; unfold derivativeBracket; ring

theorem selection_frame_dim_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ δ' : F → F) (φ : F) (b : Fin 4 → F) : m768693 D δ' b 2 - m768693 D δ b 2 =
      4 * ((δ' (b 0) - δ (b 0) - φ * D (b 0)) * derivativeBracket D b 1 3 -
        (δ' (b 1) - δ (b 1) - φ * D (b 1)) * derivativeBracket D b 0 3 +
          (δ' (b 3) - δ (b 3) - φ * D (b 3)) * derivativeBracket D b 0 1) := by
  simp only [m768693, selection_pair_dim_bound, Function.comp]; unfold derivativeBracket; ring

theorem valuation_triple_bound {F : Type} [Field F] (v : Valuation F Γ) (x y z : F) (B : Γ)
    (hx : v x ≤ B) (hy : v y ≤ B) (hz : v z ≤ B) : v (4 * (x - y + z)) ≤ v 4 * B := by
  rw [map_mul]; exact mul_le_mul_right (Valuation.map_add_le v (Valuation.map_sub_le v hx hy) hz) _

theorem valuation_error_product_bound {F : Type} [Field F] (v : Valuation F Γ) (e b p : F) (B : Γ)
    (he : v e ≤ v 2 * v b) (hb : v b * v p ≤ B) : v (e * p) ≤ v 2 * B := by
  rw [map_mul]
  calc v e * v p ≤ v 2 * v b * v p := mul_le_mul_left he _
    _ = v 2 * (v b * v p) := mul_assoc _ _ _
    _ ≤ v 2 * B := mul_le_mul_right hb _

theorem valuation_product_difference_bound2 {F : Type} [Field F] (v : Valuation F Γ) (p m m' r : F) (t : Γ)
    (h2 : v 2 < 1) (ht : v (m' - m) ≤ t) (ha : v p * t ^ 2 < v (p * m ^ 2 + r))
    (hb : v 2 * v r < v (p * m ^ 2 + r)) :
    v ((p * m' ^ 2 + r) - (p * m ^ 2 + r)) < v (p * m ^ 2 + r) := by
  have hG : 0 < v (p * m ^ 2 + r) := lt_of_le_of_lt zero_le' hb
  have hk : (p * m' ^ 2 + r) - (p * m ^ 2 + r) = p * (m' - m) * ((m' - m) + 2 * m) := by ring
  rw [hk, map_mul, map_mul]
  rcases le_total (v (2 * m)) (v (m' - m)) with h | h
  · have h1 : v ((m' - m) + 2 * m) ≤ t := le_trans (Valuation.map_add_le v le_rfl h) ht
    calc v p * v (m' - m) * v ((m' - m) + 2 * m) ≤ v p * t * t :=
          mul_le_mul' (mul_le_mul_right ht _) h1
      _ = v p * t ^ 2 := by rw [mul_assoc, ← pow_two]
      _ < _ := ha
  · have h1 : v ((m' - m) + 2 * m) ≤ v (2 * m) := Valuation.map_add_le v h le_rfl
    have hpPow : v (p * m ^ 2) ≤ max (v (p * m ^ 2 + r)) (v r) := by
      have := Valuation.map_sub v (p * m ^ 2 + r) r
      rwa [add_sub_cancel_right] at this
    have hPowTwentyTwo : v 2 * (v 2 * max (v (p * m ^ 2 + r)) (v r)) < v (p * m ^ 2 + r) := by
      rcases le_total (v (p * m ^ 2 + r)) (v r) with h' | h'
      · rw [max_eq_right h']
        exact lt_of_le_of_lt (mul_le_of_le_one_left' h2.le) hb
      · rw [max_eq_left h']
        exact lt_of_le_of_lt (mul_le_of_le_one_left' h2.le) (mul_lt_of_lt_one_left hG h2)
    calc v p * v (m' - m) * v ((m' - m) + 2 * m) ≤ v p * v (2 * m) * v (2 * m) :=
          mul_le_mul' (mul_le_mul_right h _) h1
      _ = v 2 * (v 2 * v (p * m ^ 2)) := by simp only [map_mul, map_pow, pow_two]; ac_rfl
      _ ≤ v 2 * (v 2 * max (v (p * m ^ 2 + r)) (v r)) :=
          mul_le_mul_right (mul_le_mul_right hpPow _) _
      _ < _ := hPowTwentyTwo

def reindexMap2 (k : Fin 4) : Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]] k

theorem reindex_apply3 {F : Type} [Field F] (c : Fin 4 → F) (k i : Fin 4) :
    kleinFourPermute k c i = c (reindexMap2 k i) := by
  fin_cases k <;> fin_cases i <;> simp [kleinFourPermute, swapPairs3, reindexMap2]

theorem reindex_derivative_apply {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (c : Fin 4 → F) (k i j : Fin 4) :
    derivativeBracket D (kleinFourPermute k c) i j = derivativeBracket D c (reindexMap2 k i) (reindexMap2 k j) := by
  simp only [derivativeBracket, reindex_apply3]

theorem reindex_frame_size_eq {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ δ' : F → F) (φ : F) (b : Fin 4 → F) (N s T X : Γ) (h2 : v 2 < 1)
    (hc : ∀ i, v (δ' (b i) - δ (b i) - φ * D (b i)) ≤ v 2 * v (b i))
    (h0 : v (b 0) ≤ s) (h1 : v (b 1) ≤ s) (hb2 : v (b 2) = N) (hBBound : v (b 3) = N)
    (hsN : s ≤ N) (hT : ∀ i j, v (derivativeBracket D b i j) ≤ T) (hP : N * v (derivativeBracket D b 0 1) ≤ s * T)
    (hX1 : (s * T) ^ 2 ≤ X * N ^ 6) (hX2 : v (derivativeBracket D b 0 1) * T ≤ X * N ^ 4)
    (hg : v 2 * X < v (secondChartExpression D δ b) * N) : v (secondChartExpression D δ' b - secondChartExpression D δ b) < v (secondChartExpression D δ b) := by
  have hN : 0 < N := by
    rcases (zero_le' : 0 ≤ N).lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hg; exact absurd hg (not_lt.mpr zero_le')
  have hFourth2 : v 4 = v 2 ^ 2 := by rw [← map_pow]; norm_num
  set m := m768693 D δ b 2
  set m' := m768693 D δ' b 2
  set R := derivativeBracket D b 1 3 * (b 2 ^ 8 * b 3 * derivativeBracket D b 0 1 + octicDifference b * b 0 * derivativeBracket D b 1 3)
  have e : secondChartExpression D δ b = (b 0 ^ 7 * m ^ 2 + R) / b 2 ^ 14 := rfl
  have e' : secondChartExpression D δ' b = (b 0 ^ 7 * m' ^ 2 + R) / b 2 ^ 14 := rfl
  have hd : secondChartExpression D δ' b - secondChartExpression D δ b =
      ((b 0 ^ 7 * m' ^ 2 + R) - (b 0 ^ 7 * m ^ 2 + R)) / b 2 ^ 14 := by rw [e, e', div_sub_div_same]
  have hb2Pow : v (b 2 ^ 14) = N ^ 14 := by rw [map_pow, hb2]
  have hG : v (b 0 ^ 7 * m ^ 2 + R) = v (secondChartExpression D δ b) * N ^ 14 := by
    rw [e, map_div₀, hb2Pow, div_mul_cancel₀ _ (pow_pos hN 14).ne']
  have ht : v (m' - m) ≤ v 4 * (v 2 * (s * T)) := by
    rw [selection_frame_dim_bound]
    apply valuation_triple_bound
    · exact valuation_error_product_bound v _ _ _ _ (hc 0) (mul_le_mul' h0 (hT 1 3))
    · exact valuation_error_product_bound v _ _ _ _ (hc 1) (mul_le_mul' h1 (hT 0 3))
    · exact valuation_error_product_bound v _ _ _ _ (hc 3) (by rw [hBBound]; exact hP)
  have hlt : v 2 * X * N ^ 13 < v (b 0 ^ 7 * m ^ 2 + R) := by
    rw [hG]
    calc v 2 * X * N ^ 13 < v (secondChartExpression D δ b) * N * N ^ 13 :=
          mul_lt_mul_of_pos_right hg (pow_pos hN 13)
      _ = v (secondChartExpression D δ b) * N ^ 14 := by rw [mul_assoc, ← pow_succ']
  have ha : v (b 0 ^ 7) * (v 4 * (v 2 * (s * T))) ^ 2 < v (b 0 ^ 7 * m ^ 2 + R) := by
    refine lt_of_le_of_lt ?_ hlt
    calc v (b 0 ^ 7) * (v 4 * (v 2 * (s * T))) ^ 2 = v (b 0) ^ 7 * v 2 ^ 6 * (s * T) ^ 2 := by
          rw [map_pow, hFourth2]; simp only [mul_pow, ← pow_mul, ← mul_assoc]
          rw [mul_assoc (v (b 0) ^ 7) (v 2 ^ 4), ← pow_add]
      _ ≤ N ^ 7 * v 2 * (X * N ^ 6) :=
          mul_le_mul' (mul_le_mul' (pow_le_pow_left₀ zero_le' (h0.trans hsN) 7)
            (pow_le_of_le_one zero_le' h2.le (by norm_num))) hX1
      _ = v 2 * X * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hR : v R ≤ X * N ^ 13 := by
    have hR' : R = derivativeBracket D b 1 3 * (b 2 ^ 8 * b 3 * derivativeBracket D b 0 1) +
        derivativeBracket D b 1 3 * (octicDifference b * b 0 * derivativeBracket D b 1 3) := by rw [← mul_add]
    rw [hR']
    apply Valuation.map_add_le
    · rw [map_mul, map_mul, map_mul, map_pow, hb2, hBBound]
      calc v (derivativeBracket D b 1 3) * (N ^ 8 * N * v (derivativeBracket D b 0 1))
          = N ^ 9 * (v (derivativeBracket D b 0 1) * v (derivativeBracket D b 1 3)) := by
            simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ N ^ 9 * (X * N ^ 4) := mul_le_mul_right (le_trans
            (mul_le_mul_right (hT 1 3) _) hX2) _
        _ = X * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · have hbe : v (octicDifference b) ≤ s ^ 8 := by
        unfold octicDifference
        apply Valuation.map_sub_le <;> rw [map_pow]
        · exact pow_le_pow_left₀ zero_le' h0 8
        · exact pow_le_pow_left₀ zero_le' h1 8
      rw [map_mul, map_mul, map_mul]
      calc v (derivativeBracket D b 1 3) * (v (octicDifference b) * v (b 0) * v (derivativeBracket D b 1 3))
          ≤ T * (s ^ 8 * s * T) :=
            mul_le_mul' (hT 1 3) (mul_le_mul' (mul_le_mul' hbe h0) (hT 1 3))
        _ = s ^ 7 * (s * T) ^ 2 := by simp only [pow_succ, pow_zero, one_mul, mul_pow]; ac_rfl
        _ ≤ N ^ 7 * (X * N ^ 6) := mul_le_mul' (pow_le_pow_left₀ zero_le' hsN 7) hX1
        _ = X * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hb : v 2 * v R < v (b 0 ^ 7 * m ^ 2 + R) := by
    refine lt_of_le_of_lt ?_ hlt
    rw [mul_assoc]; exact mul_le_mul_right hR _
  have hc' := valuation_product_difference_bound2 v (b 0 ^ 7) m m' R _ h2 ht ha hb
  rw [hd, map_div₀, hb2Pow, e, map_div₀, hb2Pow]
  exact (div_lt_div_iff_of_pos_right (pow_pos hN 14)).mpr hc'

theorem reindex_differential_size_eq {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ δ' : F → F) (φ : F) (b : Fin 4 → F) (N s T X : Γ) (h2 : v 2 < 1)
    (hc : ∀ i, v (δ' (b i) - δ (b i) - φ * D (b i)) ≤ v 2 * v (b i))
    (hNonneg6 : v (b 0) = N) (hb1 : v (b 1) = N) (h2s : v (b 2) ≤ s) (h3 : v (b 3) ≤ s)
    (hsN : s ≤ N) (hT : ∀ i j, v (derivativeBracket D b i j) ≤ T) (hP : N * v (derivativeBracket D b 2 3) ≤ s * T)
    (hX1 : (s * T) ^ 2 ≤ X * N ^ 6) (hX2 : v (derivativeBracket D b 2 3) * T ≤ X * N ^ 4)
    (hg : v 2 * X < v (firstChartExpression D δ b) * N) : v (firstChartExpression D δ' b - firstChartExpression D δ b) < v (firstChartExpression D δ b) := by
  have hN : 0 < N := by
    rcases (zero_le' : 0 ≤ N).lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hg; exact absurd hg (not_lt.mpr zero_le')
  have hFourth2 : v 4 = v 2 ^ 2 := by rw [← map_pow]; norm_num
  set m := m768693 D δ b 0
  set m' := m768693 D δ' b 0
  set R := b 1 * b 2 * derivativeBracket D b 1 3 * derivativeBracket D b 2 3
  have e : firstChartExpression D δ b = (1 * m ^ 2 + R) / b 0 ^ 7 := by rw [one_mul]; rfl
  have e' : firstChartExpression D δ' b = (1 * m' ^ 2 + R) / b 0 ^ 7 := by rw [one_mul]; rfl
  have hd : firstChartExpression D δ' b - firstChartExpression D δ b = ((1 * m' ^ 2 + R) - (1 * m ^ 2 + R)) / b 0 ^ 7 := by
    rw [e, e', div_sub_div_same]
  have hPowAux : v (b 0 ^ 7) = N ^ 7 := by rw [map_pow, hNonneg6]
  have hG : v (1 * m ^ 2 + R) = v (firstChartExpression D δ b) * N ^ 7 := by
    rw [e, map_div₀, hPowAux, div_mul_cancel₀ _ (pow_pos hN 7).ne']
  have ht : v (m' - m) ≤ v 4 * (v 2 * (s * T)) := by
    rw [selection_product_dim_bound]
    apply valuation_triple_bound
    · exact valuation_error_product_bound v _ _ _ _ (hc 1) (by rw [hb1]; exact hP)
    · exact valuation_error_product_bound v _ _ _ _ (hc 2) (mul_le_mul' h2s (hT 1 3))
    · exact valuation_error_product_bound v _ _ _ _ (hc 3) (mul_le_mul' h3 (hT 1 2))
  have hlt : v 2 * X * N ^ 6 < v (1 * m ^ 2 + R) := by
    rw [hG]
    calc v 2 * X * N ^ 6 < v (firstChartExpression D δ b) * N * N ^ 6 :=
          mul_lt_mul_of_pos_right hg (pow_pos hN 6)
      _ = v (firstChartExpression D δ b) * N ^ 7 := by rw [mul_assoc, ← pow_succ']
  have ha : v 1 * (v 4 * (v 2 * (s * T))) ^ 2 < v (1 * m ^ 2 + R) := by
    refine lt_of_le_of_lt ?_ hlt
    calc v 1 * (v 4 * (v 2 * (s * T))) ^ 2 = v 2 ^ 6 * (s * T) ^ 2 := by
          rw [map_one, one_mul, hFourth2]; simp only [mul_pow, ← pow_mul, ← mul_assoc, ← pow_add]
      _ ≤ v 2 * (X * N ^ 6) :=
          mul_le_mul' (pow_le_of_le_one zero_le' h2.le (by norm_num)) hX1
      _ = v 2 * X * N ^ 6 := (mul_assoc _ _ _).symm
  have hR : v R ≤ X * N ^ 6 := by
    rw [map_mul, map_mul, map_mul, hb1]
    calc N * v (b 2) * v (derivativeBracket D b 1 3) * v (derivativeBracket D b 2 3)
          = N * v (b 2) * (v (derivativeBracket D b 2 3) * v (derivativeBracket D b 1 3)) := by ac_rfl
      _ ≤ N * N * (v (derivativeBracket D b 2 3) * T) :=
          mul_le_mul' (mul_le_mul_right (h2s.trans hsN) N) (mul_le_mul_right (hT 1 3) _)
      _ ≤ N * N * (X * N ^ 4) := mul_le_mul_right hX2 _
      _ = X * N ^ 6 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hb : v 2 * v R < v (1 * m ^ 2 + R) := by
    refine lt_of_le_of_lt ?_ hlt
    rw [mul_assoc]; exact mul_le_mul_right hR _
  have hc' := valuation_product_difference_bound2 v 1 m m' R _ h2 ht ha hb
  rw [hd, map_div₀, hPowAux, e, map_div₀, hPowAux]
  exact (div_lt_div_iff_of_pos_right (pow_pos hN 7)).mpr hc'

theorem reindex_product_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (h0 : v (b 0) < n746359 v b)
    (h2 : v (b 2) = n746359 v b) : differentialSize D v δ b = secondChartExpression D δ b := by
  unfold differentialSize; rw [if_neg h0.ne, if_pos h2]

theorem reindex_error_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (h0 : v (b 0) = n746359 v b) :
    differentialSize D v δ b = firstChartExpression D δ b := by
  unfold differentialSize; rw [if_pos h0]

theorem div_mul_div_sq_eq_div_cube (x y n : Γ) : x / n * (y / n ^ 2) = x * y / n ^ 3 := by
  rw [div_mul_div_comm, ← pow_succ']

theorem selected_reindex_error_bound (hR : DyadicOcticApproximationBounds) (hC : Choice) (hT : SelectionNondegeneracy) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (hB : IsGlobalPrimaryBound S a (algebraMap K F z) X)
    (hPowLe : S.projectedUnitValuation 2 * X < selectedSecondaryBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z))
    (hmax : ∀ d, selectedSecondaryBound D (S.w d) (S.δ d) a (algebraMap K F z) ≤ selectedSecondaryBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z))
    (hno : ¬ ∃ q, IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q))
    (q : Fin 3 × Bool) (hq : e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1)
    (hElim2 : selectedSecondaryBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) = chartBoundSup D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q)) :
    ∃ (g : F) (k : ℕ), 0 < k ∧ S.projectedUnitValuation g * n746359 S.projectedUnitValuation a ^ k = selectedSecondaryBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) ∧
      ∀ d, S.w d g * n746359 (S.w d) a ^ k ≤ max (selectedSecondaryBound D (S.w d) (S.δ d) a (algebraMap K F z)) (S.projectedUnitValuation 2 * X) := by
  have hT' := hT K F D S a z X hz hs
  have hz8 : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  generalize algebraMap K F z = ζ at hT' hz8 hD hB hPowLe hmax hno hq hElim2 ⊢
  have hWitness : ∀ v : Valuation F Γ, v ζ = 1 := fun v => valuation_root_of_unity v hz8
  have hFourK : NondegenerateSolution D (selectedColumn a ζ q) := (hC K F D S.projectedUnitValuation S.δ0 a ζ S.small S.alpha_grade_zero_projection hz8 hs q).1
  have hN : ∀ v : Valuation F Γ, n746359 v (selectedColumn a ζ q) = n746359 v a := fun v => selected_coordinate_valuation_bound v a (hWitness v) q
  have hNLeK : ∀ (v : Valuation F Γ) k, n746359 v (kleinFourPermute k (selectedColumn a ζ q)) = n746359 v a :=
    fun v k => by rw [coordinate_valuation_le_sup, hN]
  have hpos : ∀ v : Valuation F Γ, 0 < n746359 v a := fun v => selection_pair_max_bound v a (hs.ne 0)
  have hOff2 : ∀ v : Valuation F Γ, e721402 v (selectedColumn a ζ q) < 1 →
      max (v (selectedColumn a ζ q 0)) (v (selectedColumn a ζ q 1)) < n746359 v a ∧ v (selectedColumn a ζ q 2) = n746359 v a ∧
        v (selectedColumn a ζ q 3) = n746359 v a := by
    intro v h
    have h1 := (selection_valuation_comparison v _ (by rw [hN]; exact hpos v)).mp h
    rw [hN] at h1
    obtain ⟨e2, e3⟩ := selection_coordinate_max_bound v _ hFourK.eq (by rw [hN]; exact h1)
    rw [hN] at e2 e3
    exact ⟨h1, e2, e3⟩
  obtain ⟨hm0, hb02, hq3_2⟩ := hOff2 S.projectedUnitValuation hq
  have hqBound : ∀ d, e721402 (S.w d) (selectedColumn a ζ q) < 1 := by
    intro d
    rw [selection_valuation_comparison _ _ (by rw [hN]; exact hpos _), hN]
    have u : S.w d (selectedColumn a ζ q 2) ≤ n746359 (S.w d) a := by
      rw [← hN (S.w d)]
      exact Finset.le_sup (f := fun i => S.w d (selectedColumn a ζ q i)) (Finset.mem_univ 2)
    have relativeMass : S.projectedUnitValuation (selectedColumn a ζ q 0) < S.projectedUnitValuation (selectedColumn a ζ q 2) := by
      rw [hb02]; exact lt_of_le_of_lt (le_max_left _ _) hm0
    have l1 : S.projectedUnitValuation (selectedColumn a ζ q 1) < S.projectedUnitValuation (selectedColumn a ζ q 2) := by
      rw [hb02]; exact lt_of_le_of_lt (le_max_right _ _) hm0
    exact max_lt ((dim_le_of_asymptotic_bound S relativeMass d).trans_le u) ((dim_le_of_asymptotic_bound S l1 d).trans_le u)
  set c := selectedColumn a ζ q with hcEq
  set N := n746359 S.projectedUnitValuation a with hNSpec
  set s := max (S.projectedUnitValuation (c 0)) (S.projectedUnitValuation (c 1)) with hsDef
  set T := Finset.univ.sup fun p : Fin 4 × Fin 4 => S.projectedUnitValuation (derivativeBracket D c p.1 p.2) with hTDef
  set isChartTangent := Finset.univ.sup fun p : Fin 4 × Fin 4 => S.projectedUnitValuation (derivativeBracket D a p.1 p.2) with hSupDef
  have hpBound : 0 < N := hpos S.projectedUnitValuation
  have hsN : s ≤ N := hm0.le
  have hCountBound : ∀ i j, S.projectedUnitValuation (derivativeBracket D c i j) ≤ T := fun i j =>
    Finset.le_sup (f := fun p : Fin 4 × Fin 4 => S.projectedUnitValuation (derivativeBracket D c p.1 p.2)) (Finset.mem_univ (i, j))
  have hTLeSup : T ≤ isChartTangent := Finset.sup_le fun p _ => by
    show S.projectedUnitValuation (derivativeBracket D c p.1 p.2) ≤ isChartTangent
    rw [hcEq, differential_selection_coordinate D S.projectedUnitValuation a ζ hD (hWitness _)]
    exact Finset.le_sup (f := fun p : Fin 4 × Fin 4 => S.projectedUnitValuation (derivativeBracket D a p.1 p.2))
      (Finset.mem_univ (selectionIndex2 q p.1, selectionIndex2 q p.2))
  have hP : N * S.projectedUnitValuation (derivativeBracket D c 0 1) ≤ s * T := by
    have auxiliaryBlockCompatibility : c 2 * derivativeBracket D c 0 1 = c 0 * derivativeBracket D c 2 1 - c 1 * derivativeBracket D c 2 0 := by unfold derivativeBracket; ring
    have h := congrArg S.projectedUnitValuation auxiliaryBlockCompatibility
    rw [map_mul, hb02] at h
    rw [h]
    apply Valuation.map_sub_le <;> rw [map_mul]
    · exact mul_le_mul' (le_max_left _ _) (hCountBound 2 1)
    · exact mul_le_mul' (le_max_right _ _) (hCountBound 2 0)
  have hC10Eq : S.projectedUnitValuation (derivativeBracket D c 1 0) = S.projectedUnitValuation (derivativeBracket D c 0 1) := by
    rw [show derivativeBracket D c 1 0 = -derivativeBracket D c 0 1 by unfold derivativeBracket; ring, Valuation.map_neg]
  have hex : ∃ q', e721402 S.projectedUnitValuation (selectedColumn a ζ q') < 1 := ⟨q, hq⟩
  have hx0 : selectedPrimaryBoundSquared D S.projectedUnitValuation S.δ0 a ζ =
      max (normalizedFirstMinor D S.projectedUnitValuation c * f670928 D S.projectedUnitValuation a) (normalizedCubicMinor D S.projectedUnitValuation S.δ0 c 2 ^ 2) ^ 2 := by
    rw [selectedPrimaryBoundSquared, dif_neg hno, dif_pos hex, differential_size_frame_bound D S.projectedUnitValuation a ζ hz8 hs _ q hex.choose_spec hq]
  have hMaxBound : max (normalizedFirstMinor D S.projectedUnitValuation c * f670928 D S.projectedUnitValuation a) (normalizedCubicMinor D S.projectedUnitValuation S.δ0 c 2 ^ 2) ≤ X := by
    have h := hB.2.2.1; rw [hx0] at h
    exact le_of_pow_le_pow_left₀ two_ne_zero zero_le' (h.trans_eq (by rfl))
  have hOrderCond : e721402 S.projectedUnitValuation c * f670928 D S.projectedUnitValuation c ≤ normalizedFirstMinor D S.projectedUnitValuation c ∨
      e721402 S.projectedUnitValuation c * f670928 D S.projectedUnitValuation c ≤ normalizedCubicMinor D S.projectedUnitValuation S.δ0 c 2 := by
    by_contra h
    simp only [not_or, not_le] at h
    exact hno ⟨q, by unfold IsAdmissibleBlock; rw [if_pos hq]; exact h⟩
  have hem : e721402 S.projectedUnitValuation c = s / N := by unfold e721402; rw [hN]
  have hFEq8 : f670928 D S.projectedUnitValuation c = T / N ^ 2 := by unfold f670928; rw [hN]
  have hFDef5 : f670928 D S.projectedUnitValuation a = isChartTangent / N ^ 2 := rfl
  have hpn : normalizedFirstMinor D S.projectedUnitValuation c = S.projectedUnitValuation (derivativeBracket D c 0 1) / N ^ 2 := by unfold normalizedFirstMinor; rw [hN]
  have hmn : normalizedCubicMinor D S.projectedUnitValuation S.δ0 c 2 = S.projectedUnitValuation (m768693 D S.δ0 c 2) / N ^ 3 := by unfold normalizedCubicMinor; rw [hN]
  have hu : (e721402 S.projectedUnitValuation c * f670928 D S.projectedUnitValuation c) ^ 2 ≤
      max (normalizedFirstMinor D S.projectedUnitValuation c * f670928 D S.projectedUnitValuation a) (normalizedCubicMinor D S.projectedUnitValuation S.δ0 c 2 ^ 2) := by
    have hFLe7 : f670928 D S.projectedUnitValuation c ≤ f670928 D S.projectedUnitValuation a := by
      rw [hFEq8, hFDef5]; exact (div_le_div_iff_of_pos_right (pow_pos hpBound 2)).mpr hTLeSup
    have hRatioSwapOne : e721402 S.projectedUnitValuation c * f670928 D S.projectedUnitValuation c ≤ f670928 D S.projectedUnitValuation a :=
      le_trans (mul_le_of_le_one_left' hq.le) hFLe7
    rcases hOrderCond with h | h
    · exact le_trans (by rw [pow_two]; exact mul_le_mul' h hRatioSwapOne) (le_max_left _ _)
    · exact le_trans (pow_le_pow_left₀ zero_le' h 2) (le_max_right _ _)
  have hX2 : S.projectedUnitValuation (derivativeBracket D c 0 1) * T ≤ X * N ^ 4 := by
    have h := (le_max_left _ _).trans hMaxBound
    rw [hpn, hFDef5, div_mul_div_comm, ← pow_add, div_le_iff₀ (pow_pos hpBound _)] at h
    exact (mul_le_mul_right hTLeSup _).trans h
  have hX1 : (s * T) ^ 2 ≤ X * N ^ 6 := by
    rw [hem, hFEq8, hpn, hmn, div_mul_div_sq_eq_div_cube] at hOrderCond
    rcases hOrderCond with h | h
    · have h' : s * T ≤ S.projectedUnitValuation (derivativeBracket D c 0 1) * N := by
        rw [← mul_div_mul_right (S.projectedUnitValuation (derivativeBracket D c 0 1)) (N ^ 2) hpBound.ne', ← pow_succ] at h
        exact (div_le_div_iff_of_pos_right (pow_pos hpBound 3)).mp h
      calc (s * T) ^ 2 = (s * T) * (s * T) := pow_two _
        _ ≤ (S.projectedUnitValuation (derivativeBracket D c 0 1) * N) * (N * T) := mul_le_mul' h' (mul_le_mul_left hsN T)
        _ = N ^ 2 * (S.projectedUnitValuation (derivativeBracket D c 0 1) * T) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ N ^ 2 * (X * N ^ 4) := mul_le_mul_right hX2 _
        _ = X * N ^ 6 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · have h' : s * T ≤ S.projectedUnitValuation (m768693 D S.δ0 c 2) :=
        (div_le_div_iff_of_pos_right (pow_pos hpBound 3)).mp h
      have hHalfBound := (le_max_right _ _).trans hMaxBound
      rw [hmn, div_pow, ← pow_mul, div_le_iff₀ (pow_pos hpBound _)] at hHalfBound
      exact (pow_le_pow_left₀ zero_le' h' 2).trans hHalfBound
  have hOrderOne2 : secondaryOrder 1 = 0 := by have h := S.real2 1; rwa [map_one] at h
  have hLamBound2 : size2 1 = 0 := by
    have h := dim_mul_of_ne_zero4 (x := 1) (y := 1) one_ne_zero one_ne_zero
    rw [mul_one] at h; linarith
  have hFourNeZero : (4 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 4]; exact (map_ne_zero _).mpr (by norm_num)
  have hFourth4 : S.projectedUnitValuation 4 = S.projectedUnitValuation 2 ^ 2 := by rw [← map_pow]; norm_num
  have hLogBound4 : size2 (S.projectedUnitValuation 4) < 0 := by
    have h4 : S.projectedUnitValuation 4 < 1 := by rw [hFourth4]; exact pow_lt_one₀ zero_le' S.small two_ne_zero
    have hFourNe : S.projectedUnitValuation 4 ≠ 0 := (Valuation.ne_zero_iff _).mpr hFourNeZero
    have h := dim_lt_of_lt_of_valuation_order_eq2 hFourNe one_ne_zero (by rw [S.real2, hOrderOne2]) h4
    rw [hLamBound2] at h; exact h
  have productConfig : ∀ d, chartBoundSup D (S.w d) (S.δ d) c ≤ selectedSecondaryBound D (S.w d) (S.δ d) a ζ := by
    intro d
    obtain ⟨hMulLe, hMulLe40, hThird8⟩ := hOff2 (S.w d) (hqBound d)
    unfold selectedSecondaryBound
    split_ifs with h1 h2
    · have hqLower : h1.choose = q :=
        selection_differential_comparison D (S.w d) (S.δ d) a ζ hz8 hs q _ (hqBound d) h1.choose_spec
      rw [hqLower]
      unfold secondaryBound
      split_ifs with hEvent
      · exfalso
        obtain ⟨-, hStepAux3⟩ := hT'
        obtain ⟨hFirstD, hlg, -⟩ := hStepAux3 d
        have hxd : selectedPrimaryBoundSquared D (S.w d) (S.δ d) a ζ = primaryBoundSquared D (S.w d) (S.δ d) c := by
          rw [selectedPrimaryBoundSquared, dif_pos h1, hqLower]
        obtain ⟨i, hIdx3, hi⟩ : ∃ i : Fin 4, (i = 0 ∨ i = 1) ∧
            max (S.w d (c 0)) (S.w d (c 1)) = S.w d (c i) := by
          rcases max_choice (S.w d (c 0)) (S.w d (c 1)) with h | h
          · exact ⟨0, Or.inl rfl, h⟩
          · exact ⟨1, Or.inr rfl, h⟩
        obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
          (fun p : Fin 4 × Fin 4 => S.w d (derivativeBracket D c p.1 p.2))
        have hComboNe2 : derivativeBracket D c p.1 p.2 ≠ 0 := by
          intro h0
          have hPair2 : S.w d (derivativeBracket D c 0 1) ≤ S.w d (derivativeBracket D c p.1 p.2) := by
            rw [← hp]
            exact Finset.le_sup (f := fun p : Fin 4 × Fin 4 => S.w d (derivativeBracket D c p.1 p.2))
              (Finset.mem_univ (0, 1))
          rw [h0, map_zero] at hPair2
          exact hFourK.exists_nondegenerate_index 0 1 (by decide) ((Valuation.zero_iff _).mp (le_antisymm hPair2 zero_le'))
        obtain ⟨y, hy⟩ : ∃ y, y = c i * derivativeBracket D c p.1 p.2 / c 2 ^ 3 := ⟨_, rfl⟩
        have hy0 : y ≠ 0 := by
          rw [hy]; exact div_ne_zero (mul_ne_zero (hFourK.ne i) hComboNe2) (pow_ne_zero _ (hFourK.ne 2))
        have hyStep : S.w d y = e721402 (S.w d) c * f670928 D (S.w d) c := by
          unfold e721402 f670928
          rw [hN, ← hMulLe40, hi, hp, div_mul_div_sq_eq_div_cube, hy, map_div₀, map_mul, map_pow]
        have hiBound3 : S.projectedUnitValuation (c i) ≤ s := by
          rcases hIdx3 with rfl | rfl
          · exact le_max_left _ _
          · exact le_max_right _ _
        have hyLe2 : S.projectedUnitValuation y ≤ e721402 S.projectedUnitValuation c * f670928 D S.projectedUnitValuation c := by
          rw [hem, hFEq8, div_mul_div_sq_eq_div_cube, hy, map_div₀, map_mul, map_pow, hb02]
          exact (div_le_div_iff_of_pos_right (pow_pos hpBound 3)).mpr (mul_le_mul' hiBound3 (hCountBound _ _))
        have hA : selectedPrimaryBoundSquared D (S.w d) (S.δ d) a ζ ≤ S.w d (4 * y ^ 4) := by
          rw [hxd, map_mul, map_pow, hyStep, show (4 : F) = 2 ^ 2 by norm_num, map_pow]
          refine hEvent.trans (le_of_eq ?_)
          rw [mul_pow, ← pow_mul]
        have hB0 : S.projectedUnitValuation (y ^ 4) ≤ selectedPrimaryBoundSquared D S.projectedUnitValuation S.δ0 a ζ := by
          rw [hx0, map_pow]
          calc S.projectedUnitValuation y ^ 4 ≤ (e721402 S.projectedUnitValuation c * f670928 D S.projectedUnitValuation c) ^ 4 := pow_le_pow_left₀ zero_le' hyLe2 4
            _ = ((e721402 S.projectedUnitValuation c * f670928 D S.projectedUnitValuation c) ^ 2) ^ 2 := by rw [← pow_mul]
            _ ≤ _ := pow_le_pow_left₀ zero_le' hu 2
        have hFourth : S.projectedUnitValuation (y ^ 4) ≠ 0 := (Valuation.ne_zero_iff _).mpr (pow_ne_zero _ hy0)
        have e1 := dim_le_of_le16 hFirstD hA
        rw [S.size, map_mul, dim_mul_of_ne_zero4 ((Valuation.ne_zero_iff _).mpr hFourNeZero) hFourth] at e1
        have e2 := dim_le_of_le16 hFourth hB0
        linarith
      · exact le_rfl
    · rw [differential_size_frame_bound D (S.w d) a ζ hz8 hs _ q h2.choose_spec (hqBound d)]
    · exact absurd ⟨q, hqBound d⟩ h2
  obtain ⟨hK6, hkReal⟩ := differential_size_le_of_bounds D S.projectedUnitValuation S.δ0 c
  have hE : S.projectedUnitValuation (differentialSize D S.projectedUnitValuation S.δ0 (kleinFourPermute hK6 c)) * N = selectedSecondaryBound D S.projectedUnitValuation S.δ0 a ζ := by
    rw [hElim2, hkReal, differential_size_nonneg, hNLeK, mul_comm]
  refine ⟨differentialSize D S.projectedUnitValuation S.δ0 (kleinFourPermute hK6 c), 1, one_pos, by rw [pow_one]; exact hE, ?_⟩
  refine weighted_bound_of_directional_approx S a (fun d => max (selectedSecondaryBound D (S.w d) (S.δ d) a ζ) (S.projectedUnitValuation 2 * X)) _ 1 fun d => ?_
  refine ⟨differentialSize D (S.w d) (S.δ d) (kleinFourPermute hK6 c), ?_, ?_⟩
  · calc S.w d (differentialSize D (S.w d) (S.δ d) (kleinFourPermute hK6 c)) * n746359 (S.w d) a ^ 1
        = chartBound5 D (S.w d) (S.δ d) (kleinFourPermute hK6 c) := by rw [differential_size_nonneg, hNLeK, pow_one, mul_comm]
      _ ≤ chartBoundSup D (S.w d) (S.δ d) c :=
          Finset.le_sup (f := fun k => chartBound5 D (S.w d) (S.δ d) (kleinFourPermute k c)) (Finset.mem_univ hK6)
      _ ≤ selectedSecondaryBound D (S.w d) (S.δ d) a ζ := productConfig d
      _ ≤ _ := le_max_left _ _
  obtain ⟨φ, hφ⟩ := S.compat d
  obtain ⟨hMulLe, hMulLe40, hThird8⟩ := hOff2 (S.w d) (hqBound d)
  have hg : S.projectedUnitValuation 2 * X < S.projectedUnitValuation (differentialSize D S.projectedUnitValuation S.δ0 (kleinFourPermute hK6 c)) * N := hE ▸ hPowLe
  have hBoundAux4 : ∀ k i j, S.projectedUnitValuation (derivativeBracket D (kleinFourPermute k c) i j) ≤ T := fun k i j => by
    rw [reindex_derivative_apply]; exact hCountBound _ _
  have hc0 : ∀ v : Valuation F Γ, max (v (c 0)) (v (c 1)) < n746359 v a → v (c 0) < n746359 v a :=
    fun v h => lt_of_le_of_lt (le_max_left _ _) h
  have hc1 : ∀ v : Valuation F Γ, max (v (c 0)) (v (c 1)) < n746359 v a → v (c 1) < n746359 v a :=
    fun v h => lt_of_le_of_lt (le_max_right _ _) h
  rw [Valuation.map_sub_swap]
  have hk : hK6 = 0 ∨ hK6 = 1 ∨ hK6 = 2 ∨ hK6 = 3 := by fin_cases hK6 <;> simp
  rcases hk with rfl | rfl | rfl | rfl
  · have e0 : ∀ (v : Valuation F Γ) (δ : F → F), v (c 0) < n746359 v a → v (c 2) = n746359 v a →
        differentialSize D v δ (kleinFourPermute 0 c) = secondChartExpression D δ (kleinFourPermute 0 c) := fun v δ h0 h2 =>
      reindex_product_bound D v δ _ (by rw [hNLeK]; exact h0) (by rw [hNLeK]; exact h2)
    rw [e0 S.projectedUnitValuation S.δ0 (hc0 _ hm0) hb02] at hg ⊢
    rw [e0 (S.w d) (S.δ d) (hc0 _ hMulLe) hMulLe40]
    exact reindex_frame_size_eq D S.projectedUnitValuation S.δ0 (S.δ d) φ (kleinFourPermute 0 c) N s T X S.small (fun i => hφ _)
      (by show S.projectedUnitValuation (c 0) ≤ s; exact le_max_left _ _)
      (by show S.projectedUnitValuation (c 1) ≤ s; exact le_max_right _ _)
      (by show S.projectedUnitValuation (c 2) = N; exact hb02) (by show S.projectedUnitValuation (c 3) = N; exact hq3_2) hsN (hBoundAux4 0)
      (by show N * S.projectedUnitValuation (derivativeBracket D c 0 1) ≤ s * T; exact hP) hX1
      (by show S.projectedUnitValuation (derivativeBracket D c 0 1) * T ≤ X * N ^ 4; exact hX2) hg
  · have e0 : ∀ (v : Valuation F Γ) (δ : F → F), v (c 1) < n746359 v a → v (c 3) = n746359 v a →
        differentialSize D v δ (kleinFourPermute 1 c) = secondChartExpression D δ (kleinFourPermute 1 c) := fun v δ h0 h2 =>
      reindex_product_bound D v δ _ (by rw [hNLeK]; exact h0) (by rw [hNLeK]; exact h2)
    rw [e0 S.projectedUnitValuation S.δ0 (hc1 _ hm0) hq3_2] at hg ⊢
    rw [e0 (S.w d) (S.δ d) (hc1 _ hMulLe) hThird8]
    exact reindex_frame_size_eq D S.projectedUnitValuation S.δ0 (S.δ d) φ (kleinFourPermute 1 c) N s T X S.small (fun i => hφ _)
      (by show S.projectedUnitValuation (c 1) ≤ s; exact le_max_right _ _)
      (by show S.projectedUnitValuation (c 0) ≤ s; exact le_max_left _ _)
      (by show S.projectedUnitValuation (c 3) = N; exact hq3_2) (by show S.projectedUnitValuation (c 2) = N; exact hb02) hsN (hBoundAux4 1)
      (by show N * S.projectedUnitValuation (derivativeBracket D c 1 0) ≤ s * T; rw [hC10Eq]; exact hP) hX1
      (by show S.projectedUnitValuation (derivativeBracket D c 1 0) * T ≤ X * N ^ 4; rw [hC10Eq]; exact hX2) hg
  · have e0 : ∀ (v : Valuation F Γ) (δ : F → F), v (c 2) = n746359 v a →
        differentialSize D v δ (kleinFourPermute 2 c) = firstChartExpression D δ (kleinFourPermute 2 c) := fun v δ h0 =>
      reindex_error_bound D v δ _ (by rw [hNLeK]; exact h0)
    rw [e0 S.projectedUnitValuation S.δ0 hb02] at hg ⊢
    rw [e0 (S.w d) (S.δ d) hMulLe40]
    exact reindex_differential_size_eq D S.projectedUnitValuation S.δ0 (S.δ d) φ (kleinFourPermute 2 c) N s T X S.small (fun i => hφ _)
      (by show S.projectedUnitValuation (c 2) = N; exact hb02) (by show S.projectedUnitValuation (c 3) = N; exact hq3_2)
      (by show S.projectedUnitValuation (c 0) ≤ s; exact le_max_left _ _)
      (by show S.projectedUnitValuation (c 1) ≤ s; exact le_max_right _ _) hsN (hBoundAux4 2)
      (by show N * S.projectedUnitValuation (derivativeBracket D c 0 1) ≤ s * T; exact hP) hX1
      (by show S.projectedUnitValuation (derivativeBracket D c 0 1) * T ≤ X * N ^ 4; exact hX2) hg
  · have e0 : ∀ (v : Valuation F Γ) (δ : F → F), v (c 3) = n746359 v a →
        differentialSize D v δ (kleinFourPermute 3 c) = firstChartExpression D δ (kleinFourPermute 3 c) := fun v δ h0 =>
      reindex_error_bound D v δ _ (by rw [hNLeK]; exact h0)
    rw [e0 S.projectedUnitValuation S.δ0 hq3_2] at hg ⊢
    rw [e0 (S.w d) (S.δ d) hThird8]
    exact reindex_differential_size_eq D S.projectedUnitValuation S.δ0 (S.δ d) φ (kleinFourPermute 3 c) N s T X S.small (fun i => hφ _)
      (by show S.projectedUnitValuation (c 3) = N; exact hq3_2) (by show S.projectedUnitValuation (c 2) = N; exact hb02)
      (by show S.projectedUnitValuation (c 1) ≤ s; exact le_max_right _ _)
      (by show S.projectedUnitValuation (c 0) ≤ s; exact le_max_left _ _) hsN (hBoundAux4 3)
      (by show N * S.projectedUnitValuation (derivativeBracket D c 1 0) ≤ s * T; rw [hC10Eq]; exact hP) hX1
      (by show S.projectedUnitValuation (derivativeBracket D c 1 0) * T ≤ X * N ^ 4; rw [hC10Eq]; exact hX2) hg

theorem octic_frame_derivative_identity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b : Fin 4 → F) (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    8 * (b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) - b 1 ^ 7 * D (b 1) - b 2 ^ 7 * D (b 2)) = 0 := by
  have h := congrArg D hE
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h
  push_cast at h
  linear_combination h

def quarticDifferential {F : Type} [Field F] (δ : F → F) (b : Fin 4 → F) : F :=
  4 * (b 0 ^ 7 * δ (b 0) + b 3 ^ 7 * δ (b 3) - b 1 ^ 7 * δ (b 1) - b 2 ^ 7 * δ (b 2))

def quarticSum {F : Type} [Field F] (b : Fin 4 → F) : F := b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4

def quarticDifferenceProduct {F : Type} [Field F] (b : Fin 4 → F) : F :=
  (b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4) + quarticSum b * b 3 ^ 4

def quarticDifferenceForm {F : Type} [Field F] (b : Fin 4 → F) : F :=
  (b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4) * quarticSum b * b 3 ^ 4 + quarticDifferenceProduct b * b 3 ^ 8 -
    (b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4) * ((b 0 ^ 4 - b 1 ^ 4) * b 2 ^ 4 +
      (b 0 ^ 4 - b 2 ^ 4) * b 1 ^ 4) -
    2 * (b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4) * b 1 ^ 4 * b 2 ^ 4

theorem quartic_identity_of_octic_eq {F : Type} [Field F] (b : Fin 4 → F)
    (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    quarticSum b ^ 2 = 2 * quarticDifferenceProduct b := by
  unfold quarticDifferenceProduct quarticSum
  linear_combination (-1 : F) * hE

theorem derivation_quartic_sum {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (h0 : b 0 ≠ 0)
    (h2 : b 2 ≠ 0) (hMulLe33 : (8 : F) ≠ 0) :
    firstChartExpression D δ b - secondChartExpression D δ b = (derivativeBracket D b 1 3 ^ 2 * (quarticDifferential δ b ^ 2 - octicDifference b * (b 0 ^ 8 - b 2 ^ 8)) -
      2 * b 0 ^ 7 * quarticDifferential δ b * m768693 D δ b 2 * derivativeBracket D b 1 3) / (b 0 ^ 7 * b 2 ^ 14) := by
  have hD := octic_frame_derivative_identity D b hE
  have hTwoLeE : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) - b 1 ^ 7 * D (b 1) - b 2 ^ 7 * D (b 2) = 0 := by
    rcases mul_eq_zero.mp hD with h | h
    · exact absurd h hMulLe33
    · exact h
  have hI2 : b 0 ^ 7 * m768693 D δ b 2 + b 2 ^ 7 * m768693 D δ b 0 = quarticDifferential δ b * derivativeBracket D b 1 3 := by
    simp only [m768693, deletedRowDerivativeMinor, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply, derivativeBracket,
      quarticDifferential]
    simp [Fin.succAbove, Fin.lt_def]
    linear_combination (4 * (D (b 1) * δ (b 3) - D (b 3) * δ (b 1))) * hE -
      (4 * (b 1 * δ (b 3) - b 3 * δ (b 1))) * hTwoLeE
  have hP : b 1 * b 2 ^ 7 * derivativeBracket D b 2 3 - b 0 ^ 7 * b 3 * derivativeBracket D b 0 1 = octicDifference b * derivativeBracket D b 1 3 := by
    simp only [derivativeBracket, octicDifference]
    linear_combination (-(b 1 * D (b 3))) * hE + (b 1 * b 3) * hTwoLeE
  have hA : firstChartExpression D δ b * b 0 ^ 7 = m768693 D δ b 0 ^ 2 + b 1 * b 2 * derivativeBracket D b 1 3 * derivativeBracket D b 2 3 :=
    div_mul_cancel₀ _ (pow_ne_zero _ h0)
  have hB : secondChartExpression D δ b * b 2 ^ 14 = b 0 ^ 7 * m768693 D δ b 2 ^ 2 +
      derivativeBracket D b 1 3 * (b 2 ^ 8 * b 3 * derivativeBracket D b 0 1 + octicDifference b * b 0 * derivativeBracket D b 1 3) :=
    div_mul_cancel₀ _ (pow_ne_zero _ h2)
  rw [eq_div_iff (by positivity)]
  linear_combination b 2 ^ 14 * hA - b 0 ^ 7 * hB + ((b 2 ^ 7 * m768693 D δ b 0 +
    quarticDifferential δ b * derivativeBracket D b 1 3 - b 0 ^ 7 * m768693 D δ b 2) * hI2 + derivativeBracket D b 1 3 * b 2 ^ 8 * hP)

theorem quartic_differential_of_octic_eq {F : Type} [Field F] (δ : F → F) (b : Fin 4 → F)
    (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    quarticDifferential δ b ^ 2 - octicDifference b * (b 0 ^ 8 - b 2 ^ 8) =
      (quarticDifferential δ b + quarticDifferenceProduct b) ^ 2 -
        2 * (quarticDifferential δ b + quarticDifferenceProduct b) * quarticDifferenceProduct b +
        2 * quarticDifferenceForm b := by
  have h := quartic_identity_of_octic_eq b hE
  unfold quarticDifferenceForm octicDifference
  unfold quarticDifferenceProduct at h ⊢
  linear_combination (b 3 ^ 8) * h

theorem valuation_quartic_sum_bound {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (i : Fin 4) :
    w (b i) ≤ n746359 w b :=
  Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)

theorem valuation_pow_difference_bound {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {n : Γ} {i j : ℕ}
    (hx : w x ≤ n ^ i) (hy : w y ≤ n ^ j) : w (x * y) ≤ n ^ (i + j) := by
  rw [map_mul, pow_add]; exact mul_le_mul' hx hy

theorem valuation_quartic_difference_bound {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (i : Fin 4)
    (k : ℕ) : w (b i ^ k) ≤ n746359 w b ^ k := by
  rw [map_pow]; exact pow_le_pow_left' (valuation_quartic_sum_bound w b i) k

theorem quartic_sum_derivative_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (b : Fin 4 → F) (hn : n746359 w b ≠ 0) (i j : Fin 4) :
    w (derivativeBracket D b i j) ≤ f670928 D w b * n746359 w b ^ 2 := by
  unfold f670928
  rw [div_mul_cancel₀ _ (pow_ne_zero _ hn)]
  exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D b q.1 q.2)) (Finset.mem_univ (i, j))

theorem quartic_difference_derivative_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (hn : n746359 w b ≠ 0) (k : Fin 4) :
    w (m768693 D δ b k) ≤ normalizedCubicMinorSup D w δ b * n746359 w b ^ 3 := by
  have h : normalizedCubicMinor D w δ b k ≤ normalizedCubicMinorSup D w δ b := Finset.le_sup (f := normalizedCubicMinor D w δ b) (Finset.mem_univ k)
  unfold normalizedCubicMinor at h
  calc w (m768693 D δ b k) = w (m768693 D δ b k) / n746359 w b ^ 3 * n746359 w b ^ 3 :=
        (div_mul_cancel₀ _ (pow_ne_zero _ hn)).symm
    _ ≤ normalizedCubicMinorSup D w δ b * n746359 w b ^ 3 := mul_le_mul' h le_rfl

theorem valuation_quartic_product_bound {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (i j : Fin 4) :
    w (b i ^ 4 - b j ^ 4) ≤ n746359 w b ^ 4 :=
  Valuation.map_sub_le _ (valuation_quartic_difference_bound w b i 4) (valuation_quartic_difference_bound w b j 4)

theorem valuation_quartic_form_bound {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    w (quarticSum b) ≤ n746359 w b ^ 4 :=
  Valuation.map_sub_le _ (Valuation.map_sub_le _ (Valuation.map_add_le _ (valuation_quartic_difference_bound w b 0 4)
    (valuation_quartic_difference_bound w b 3 4)) (valuation_quartic_difference_bound w b 1 4)) (valuation_quartic_difference_bound w b 2 4)

theorem valuation_quartic_cross_bound {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    w (quarticDifferenceProduct b) ≤ n746359 w b ^ 8 :=
  Valuation.map_add_le _ (valuation_pow_difference_bound w (valuation_quartic_product_bound w b 0 1) (valuation_quartic_product_bound w b 0 2))
    (valuation_pow_difference_bound w (valuation_quartic_form_bound w b) (valuation_quartic_difference_bound w b 3 4))

theorem valuation_quartic_error_bound {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (h2 : w 2 ≤ 1) :
    w (quarticDifferenceForm b) ≤ n746359 w b ^ 16 := by
  have hPR := valuation_pow_difference_bound w (valuation_quartic_product_bound w b 0 1) (valuation_quartic_product_bound w b 0 2)
  unfold quarticDifferenceForm
  refine Valuation.map_sub_le _ (Valuation.map_sub_le _ (Valuation.map_add_le _ ?_ ?_) ?_) ?_
  · exact valuation_pow_difference_bound w (valuation_pow_difference_bound w hPR (valuation_quartic_form_bound w b)) (valuation_quartic_difference_bound w b 3 4)
  · exact valuation_pow_difference_bound w (valuation_quartic_cross_bound w b) (valuation_quartic_difference_bound w b 3 8)
  · exact valuation_pow_difference_bound w hPR (Valuation.map_add_le _
      (valuation_pow_difference_bound w (valuation_quartic_product_bound w b 0 1) (valuation_quartic_difference_bound w b 2 4))
      (valuation_pow_difference_bound w (valuation_quartic_product_bound w b 0 2) (valuation_quartic_difference_bound w b 1 4)))
  · have h := valuation_pow_difference_bound w (valuation_pow_difference_bound w hPR (valuation_quartic_difference_bound w b 1 4))
      (valuation_quartic_difference_bound w b 2 4)
    have e : 2 * (b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4) * b 1 ^ 4 * b 2 ^ 4 =
        2 * ((b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4) * b 1 ^ 4 * b 2 ^ 4) := by ring
    rw [e, map_mul]
    calc _ ≤ 1 * n746359 w b ^ (4 + 4 + 4 + 4) := mul_le_mul' h2 h
      _ = n746359 w b ^ 16 := by rw [one_mul]

theorem octic_quartic_derivative_identity {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] (m : ℕ)
    (hm : m ≠ 0) : (m : F) ≠ 0 := by
  have h : algebraMap K F (m : K) ≠ 0 := (map_ne_zero _).mpr (Nat.cast_ne_zero.mpr hm)
  simpa using h

theorem quartic_sum_bound_of_translation (hR : DyadicOcticApproximationBounds) (K : Type) {F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ)
    (b : Fin 4 → F) (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    w (quarticDifferential δ b + quarticDifferenceProduct b) ≤ w 2 * n746359 w b ^ 8 := by
  have h := (hR K F w δ hw hap).1 b hE
  have h2 : (2 : F) ≠ 0 := by exact_mod_cast octic_quartic_derivative_identity (K := K) (F := F) 2 (by norm_num)
  have hY : quarticDifferenceProduct b = quarticSum b ^ 2 / 2 := by
    rw [quartic_identity_of_octic_eq b hE]; field_simp
  rw [hY]
  exact h

theorem quartic_product_bound_of_translation (hR : DyadicOcticApproximationBounds) (K : Type) {F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ)
    (b : Fin 4 → F) (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    w (quarticDifferential δ b) ≤ n746359 w b ^ 8 := by
  have h := quartic_sum_bound_of_translation hR K w δ hw hap b hE
  have e : quarticDifferential δ b = (quarticDifferential δ b + quarticDifferenceProduct b) - quarticDifferenceProduct b := by ring
  rw [e]
  exact Valuation.map_sub_le _ (le_trans h (mul_le_of_le_one_left' hw.le)) (valuation_quartic_cross_bound w b)

theorem quartic_form_bound_of_translation (hR : DyadicOcticApproximationBounds) (K : Type) {F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ)
    (b : Fin 4 → F) (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    w (quarticDifferential δ b ^ 2 - octicDifference b * (b 0 ^ 8 - b 2 ^ 8)) ≤ w 2 * n746359 w b ^ 16 := by
  have he := quartic_sum_bound_of_translation hR K w δ hw hap b hE
  have hY := valuation_quartic_cross_bound w b
  have hDataZ := valuation_quartic_error_bound w b hw.le
  have h1 : w 2 ≤ 1 := hw.le
  rw [quartic_differential_of_octic_eq δ b hE]
  refine Valuation.map_add_le _ (Valuation.map_sub_le _ ?_ ?_) ?_
  · rw [map_pow]
    calc w (quarticDifferential δ b + quarticDifferenceProduct b) ^ 2 ≤ (w 2 * n746359 w b ^ 8) ^ 2 := pow_le_pow_left' he 2
      _ = w 2 * (w 2 * n746359 w b ^ 16) := by rw [mul_pow, ← pow_mul, sq, mul_assoc]
      _ ≤ w 2 * n746359 w b ^ 16 := mul_le_mul' le_rfl (mul_le_of_le_one_left' h1)
  · rw [map_mul, map_mul]
    calc w 2 * w (quarticDifferential δ b + quarticDifferenceProduct b) * w (quarticDifferenceProduct b)
        ≤ w 2 * (w 2 * n746359 w b ^ 8) * n746359 w b ^ 8 := mul_le_mul' (mul_le_mul' le_rfl he) hY
      _ = w 2 * (w 2 * n746359 w b ^ 16) := by rw [mul_assoc, mul_assoc, ← pow_add]
      _ ≤ w 2 * n746359 w b ^ 16 := mul_le_mul' le_rfl (mul_le_of_le_one_left' h1)
  · rw [map_mul]; exact mul_le_mul' le_rfl hDataZ

theorem quartic_error_bound_of_translation (hR : DyadicOcticApproximationBounds) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (hw : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ) (b : Fin 4 → F)
    (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (hn : n746359 w b ≠ 0) (h0 : w (b 0) = n746359 w b)
    (h2 : w (b 2) = n746359 w b) :
    w (firstChartExpression D δ b - secondChartExpression D δ b) * n746359 w b ≤ w 2 * max (f670928 D w b) (normalizedCubicMinorSup D w δ b) ^ 2 := by
  set n := n746359 w b with hnEq2
  set T := max (f670928 D w b) (normalizedCubicMinorSup D w δ b)
  have hNonneg6 : b 0 ≠ 0 := fun h => hn (by rw [← h0, h, map_zero])
  have hb2 : b 2 ≠ 0 := fun h => hn (by rw [← h2, h, map_zero])
  have hMulLe33 : (8 : F) ≠ 0 := by exact_mod_cast octic_quartic_derivative_identity (K := K) (F := F) 8 (by norm_num)
  have hp := quartic_sum_derivative_bound D w b hn 1 3
  have hm := quartic_difference_derivative_bound D w δ b hn 2
  have hH := quartic_product_bound_of_translation hR K w δ hw hap b hE
  have het := quartic_form_bound_of_translation hR K w δ hw hap b hE
  have hep : f670928 D w b ≤ T := le_max_left _ _
  have hjm : normalizedCubicMinorSup D w δ b ≤ T := le_max_right _ _
  have hnum : w (derivativeBracket D b 1 3 ^ 2 * (quarticDifferential δ b ^ 2 - octicDifference b * (b 0 ^ 8 - b 2 ^ 8)) -
      2 * b 0 ^ 7 * quarticDifferential δ b * m768693 D δ b 2 * derivativeBracket D b 1 3) ≤ w 2 * T ^ 2 * n ^ 20 := by
    refine Valuation.map_sub_le _ ?_ ?_
    · rw [map_mul, map_pow]
      calc w (derivativeBracket D b 1 3) ^ 2 * w (quarticDifferential δ b ^ 2 - octicDifference b * (b 0 ^ 8 - b 2 ^ 8))
          ≤ (T * n ^ 2) ^ 2 * (w 2 * n ^ 16) :=
            mul_le_mul' (pow_le_pow_left' (le_trans hp (mul_le_mul' hep le_rfl)) 2) het
        _ = w 2 * T ^ 2 * n ^ 20 := by
          rw [mul_pow, ← pow_mul, show n ^ 20 = n ^ (2 * 2) * n ^ 16 by rw [← pow_add]]
          simp only [mul_comm, mul_left_comm, mul_assoc]
    · rw [map_mul, map_mul, map_mul, map_mul, map_pow, h0]
      calc w 2 * n ^ 7 * w (quarticDifferential δ b) * w (m768693 D δ b 2) * w (derivativeBracket D b 1 3)
          ≤ w 2 * n ^ 7 * n ^ 8 * (T * n ^ 3) * (T * n ^ 2) :=
            mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hH) (le_trans hm (mul_le_mul' hjm le_rfl)))
              (le_trans hp (mul_le_mul' hep le_rfl))
        _ = w 2 * T ^ 2 * n ^ 20 := by
          rw [show n ^ 20 = n ^ 7 * n ^ 8 * n ^ 3 * n ^ 2 by simp only [← pow_add]]
          simp only [sq, mul_comm, mul_left_comm, mul_assoc]
  rw [derivation_quartic_sum D δ b hE hNonneg6 hb2 hMulLe33, map_div₀, map_mul, map_pow, map_pow, h0, h2] at *
  have hPowNe6 : n ^ 20 ≠ 0 := pow_ne_zero _ hn
  have key : w (derivativeBracket D b 1 3 ^ 2 * (quarticDifferential δ b ^ 2 - octicDifference b * (b 0 ^ 8 - b 2 ^ 8)) -
      2 * b 0 ^ 7 * quarticDifferential δ b * m768693 D δ b 2 * derivativeBracket D b 1 3) / (n ^ 7 * n ^ 14) * n =
      w (derivativeBracket D b 1 3 ^ 2 * (quarticDifferential δ b ^ 2 - octicDifference b * (b 0 ^ 8 - b 2 ^ 8)) -
      2 * b 0 ^ 7 * quarticDifferential δ b * m768693 D δ b 2 * derivativeBracket D b 1 3) / n ^ 20 := by
    rw [show n ^ 7 * n ^ 14 = n ^ 20 * n by rw [← pow_add, ← pow_succ], div_mul_eq_mul_div,
      mul_div_mul_right _ _ hn]
  rw [key, div_le_iff₀ (zero_lt_iff.mpr hPowNe6)]
  exact hnum

theorem valuation_double_le_of_two_le_one {F : Type} [Field F] (w : Valuation F Γ) (hw : w 2 ≤ 1) : w 8 ≤ w 2 := by
  have e : (8 : F) = 2 * 2 * 2 := by norm_num
  rw [e, map_mul, map_mul]
  exact mul_le_of_le_one_left' (mul_le_one' hw hw)

theorem quartic_differential_sum_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ δ' : F → F) (φ : F) (b : Fin 4 → F) (hw : w 2 ≤ 1) (hn : n746359 w b ≠ 0)
    (h : ∀ i, w (δ' (b i) - δ (b i) - φ * D (b i)) ≤ w 2 * w (b i)) (k : Fin 4) :
    w (m768693 D δ' b k ^ 2 - m768693 D δ b k ^ 2) ≤
      w 8 * max (f670928 D w b) (normalizedCubicMinorSup D w δ b) ^ 2 * n746359 w b ^ 6 := by
  set n := n746359 w b
  set T := max (f670928 D w b) (normalizedCubicMinorSup D w δ b)
  have hMulLe33 : w 8 ≤ 1 := le_trans (valuation_double_le_of_two_le_one w hw) hw
  have hd := differential_size_div_bound D w δ δ' φ b h k
  have hd' : w (m768693 D δ' b k - m768693 D δ b k) ≤ w 8 * (T * n ^ 3) :=
    le_trans hd (mul_le_mul' le_rfl (mul_le_mul' (le_max_left _ _) le_rfl))
  have hm : w (m768693 D δ b k) ≤ T * n ^ 3 :=
    le_trans (quartic_difference_derivative_bound D w δ b hn k) (mul_le_mul' (le_max_right _ _) le_rfl)
  have hs : w (m768693 D δ' b k + m768693 D δ b k) ≤ T * n ^ 3 := by
    have e : m768693 D δ' b k + m768693 D δ b k = (m768693 D δ' b k - m768693 D δ b k) + 2 * m768693 D δ b k := by ring
    rw [e]
    refine Valuation.map_add_le _ (le_trans hd' (mul_le_of_le_one_left' hMulLe33)) ?_
    rw [map_mul]; exact le_trans (mul_le_of_le_one_left' hw) hm
  have e : m768693 D δ' b k ^ 2 - m768693 D δ b k ^ 2 =
      (m768693 D δ' b k - m768693 D δ b k) * (m768693 D δ' b k + m768693 D δ b k) := by ring
  rw [e, map_mul]
  calc _ ≤ w 8 * (T * n ^ 3) * (T * n ^ 3) := mul_le_mul' hd' hs
    _ = w 8 * T ^ 2 * n ^ 6 := by
      rw [show n ^ 6 = n ^ 3 * n ^ 3 by rw [← pow_add]]
      simp only [sq, mul_comm, mul_left_comm, mul_assoc]

theorem quartic_differential_product_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ δ' : F → F) (φ : F) (b : Fin 4 → F) (hw : w 2 ≤ 1) (hn : n746359 w b ≠ 0)
    (h : ∀ i, w (δ' (b i) - δ (b i) - φ * D (b i)) ≤ w 2 * w (b i)) (h0 : w (b 0) = n746359 w b) :
    w (firstChartExpression D δ' b - firstChartExpression D δ b) * n746359 w b ≤ w 8 * max (f670928 D w b) (normalizedCubicMinorSup D w δ b) ^ 2 := by
  have hs := quartic_differential_sum_bound D w δ δ' φ b hw hn h 0
  have e : firstChartExpression D δ' b - firstChartExpression D δ b = (m768693 D δ' b 0 ^ 2 - m768693 D δ b 0 ^ 2) / b 0 ^ 7 := by
    unfold firstChartExpression; rw [div_sub_div_same]; congr 1; ring
  rw [e, map_div₀, map_pow, h0, div_mul_eq_mul_div,
    show n746359 w b ^ 7 = n746359 w b ^ 6 * n746359 w b by rw [← pow_succ], mul_div_mul_right _ _ hn,
    div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hn))]
  exact hs

theorem quartic_differential_form_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ δ' : F → F) (φ : F) (b : Fin 4 → F) (hw : w 2 ≤ 1) (hn : n746359 w b ≠ 0)
    (h : ∀ i, w (δ' (b i) - δ (b i) - φ * D (b i)) ≤ w 2 * w (b i)) (h2 : w (b 2) = n746359 w b) :
    w (secondChartExpression D δ' b - secondChartExpression D δ b) * n746359 w b ≤ w 8 * max (f670928 D w b) (normalizedCubicMinorSup D w δ b) ^ 2 := by
  have hs := quartic_differential_sum_bound D w δ δ' φ b hw hn h 2
  have e : secondChartExpression D δ' b - secondChartExpression D δ b = b 0 ^ 7 * (m768693 D δ' b 2 ^ 2 - m768693 D δ b 2 ^ 2) / b 2 ^ 14 := by
    unfold secondChartExpression; rw [div_sub_div_same]; congr 1; ring
  have hb := valuation_quartic_difference_bound w b 0 7
  rw [e, map_div₀, map_mul, map_pow w (b 2), h2, div_mul_eq_mul_div,
    div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hn))]
  calc w (b 0 ^ 7) * w (m768693 D δ' b 2 ^ 2 - m768693 D δ b 2 ^ 2) * n746359 w b
      ≤ n746359 w b ^ 7 * (w 8 * max (f670928 D w b) (normalizedCubicMinorSup D w δ b) ^ 2 * n746359 w b ^ 6) * n746359 w b :=
        mul_le_mul' (mul_le_mul' hb hs) le_rfl
    _ = w 8 * max (f670928 D w b) (normalizedCubicMinorSup D w δ b) ^ 2 * n746359 w b ^ 14 := by
      rw [show n746359 w b ^ 14 = n746359 w b ^ 7 * n746359 w b ^ 6 * n746359 w b by rw [← pow_add, ← pow_succ]]
      simp only [mul_comm, mul_left_comm, mul_assoc]

def swapMiddle {F : Type} (b : Fin 4 → F) : Fin 4 → F := ![b 0, b 2, b 1, b 3]

theorem swap_middle_derivative_identity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) : firstChartExpression D δ (swapMiddle b) = firstChartExpression D δ b := by
  simp only [firstChartExpression, m768693, deletedRowDerivativeMinor, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply, derivativeBracket,
    swapMiddle]
  simp [Fin.succAbove, Fin.lt_def]
  ring

theorem swap_middle_differential_size {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) : m768693 D δ (swapMiddle b) 2 = m768693 D δ b 1 := by
  simp only [m768693, deletedRowDerivativeMinor, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply, swapMiddle]
  simp [Fin.succAbove, Fin.lt_def]

theorem swap_middle_quartic_product {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b : Fin 4 → F) (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (hMulLe33 : (8 : F) ≠ 0) :
    b 1 ^ 7 * derivativeBracket D b 1 3 + b 2 ^ 7 * derivativeBracket D b 2 3 = b 0 ^ 7 * derivativeBracket D b 0 3 := by
  have hD := octic_frame_derivative_identity D b hE
  have hTwoLeE : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) - b 1 ^ 7 * D (b 1) - b 2 ^ 7 * D (b 2) = 0 := by
    rcases mul_eq_zero.mp hD with h | h
    · exact absurd h hMulLe33
    · exact h
  simp only [derivativeBracket]
  linear_combination (-(D (b 3))) * hE + (b 3) * hTwoLeE

theorem swap_middle_quartic_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (h0 : b 0 ≠ 0)
    (h1 : b 1 ≠ 0) (h2 : b 2 ≠ 0) (hMulLe33 : (8 : F) ≠ 0) :
    secondChartExpression D δ (swapMiddle b) - secondChartExpression D δ b =
      (quarticDifferential δ b ^ 2 - octicDifference b * (b 0 ^ 8 - b 2 ^ 8)) * derivativeBracket D b 0 3 *
        (derivativeBracket D b 1 3 * b 1 ^ 7 - derivativeBracket D b 2 3 * b 2 ^ 7) / (b 1 ^ 14 * b 2 ^ 14) -
      2 * quarticDifferential δ b *
        (m768693 D δ b 2 * derivativeBracket D b 1 3 / b 2 ^ 14 - m768693 D δ b 1 * derivativeBracket D b 2 3 / b 1 ^ 14) := by
  have hEPrime : swapMiddle b 0 ^ 8 + swapMiddle b 3 ^ 8 =
      swapMiddle b 1 ^ 8 + swapMiddle b 2 ^ 8 := by
    simp only [swapMiddle]; simp; linear_combination hE
  have k1_2 := derivation_quartic_sum D δ b hE h0 h2 hMulLe33
  have k2 := derivation_quartic_sum D δ (swapMiddle b) hEPrime (by simpa [swapMiddle] using h0)
    (by simpa [swapMiddle] using h1) hMulLe33
  rw [swap_middle_derivative_identity, swap_middle_differential_size] at k2
  have hH : quarticDifferential δ (swapMiddle b) = quarticDifferential δ b := by
    unfold quarticDifferential swapMiddle
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    ring
  have hLabelBound : derivativeBracket D (swapMiddle b) 1 3 = derivativeBracket D b 2 3 := by simp [derivativeBracket, swapMiddle]
  have hbe : octicDifference (swapMiddle b) = b 0 ^ 8 - b 2 ^ 8 := by simp [octicDifference, swapMiddle]
  have hb : swapMiddle b 0 = b 0 ∧ swapMiddle b 2 = b 1 := by simp [swapMiddle]
  rw [hH, hLabelBound, hbe, hb.1, hb.2] at k2
  have hPowLe3 := swap_middle_quartic_product D b hE hMulLe33
  have key : secondChartExpression D δ (swapMiddle b) - secondChartExpression D δ b =
      (firstChartExpression D δ b - secondChartExpression D δ b) - (firstChartExpression D δ b - secondChartExpression D δ (swapMiddle b)) := by ring
  rw [key, k1_2, k2, ← sub_eq_zero]
  have e : (derivativeBracket D b 1 3 ^ 2 * (quarticDifferential δ b ^ 2 - octicDifference b * (b 0 ^ 8 - b 2 ^ 8)) -
        2 * b 0 ^ 7 * quarticDifferential δ b * m768693 D δ b 2 * derivativeBracket D b 1 3) / (b 0 ^ 7 * b 2 ^ 14) -
      (derivativeBracket D b 2 3 ^ 2 * (quarticDifferential δ b ^ 2 - (b 0 ^ 8 - b 2 ^ 8) * (b 0 ^ 8 - b 1 ^ 8)) -
        2 * b 0 ^ 7 * quarticDifferential δ b * m768693 D δ b 1 * derivativeBracket D b 2 3) / (b 0 ^ 7 * b 1 ^ 14) -
      ((quarticDifferential δ b ^ 2 - octicDifference b * (b 0 ^ 8 - b 2 ^ 8)) * derivativeBracket D b 0 3 *
        (derivativeBracket D b 1 3 * b 1 ^ 7 - derivativeBracket D b 2 3 * b 2 ^ 7) / (b 1 ^ 14 * b 2 ^ 14) -
      2 * quarticDifferential δ b * (m768693 D δ b 2 * derivativeBracket D b 1 3 / b 2 ^ 14 -
        m768693 D δ b 1 * derivativeBracket D b 2 3 / b 1 ^ 14)) =
      (quarticDifferential δ b ^ 2 - octicDifference b * (b 0 ^ 8 - b 2 ^ 8)) *
        (derivativeBracket D b 1 3 * b 1 ^ 7 - derivativeBracket D b 2 3 * b 2 ^ 7) *
        (b 1 ^ 7 * derivativeBracket D b 1 3 + b 2 ^ 7 * derivativeBracket D b 2 3 - b 0 ^ 7 * derivativeBracket D b 0 3) /
        (b 0 ^ 7 * b 1 ^ 14 * b 2 ^ 14) := by
    unfold octicDifference
    field_simp
    ring
  rw [e, hPowLe3, sub_self, mul_zero, zero_div]

theorem valuation_difference_of_powers_le {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {n c : Γ} {j k : ℕ}
    (hn : n ≠ 0) (hy : w y = n ^ (j + k)) (hx : w x ≤ c * n ^ j) : w (x / y) * n ^ k ≤ c := by
  rw [map_div₀, hy, pow_add, div_mul_eq_mul_div, mul_div_mul_right _ _ (pow_ne_zero _ hn),
    div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hn))]
  exact hx

theorem valuation_pow_difference_scaled {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {n c : Γ}
    (hx : w x * n ≤ c) (hy : w y * n ≤ c) : w (x - y) * n ≤ c := by
  rcases le_max_iff.mp (Valuation.map_sub w x y) with h | h
  · exact le_trans (mul_le_mul' h le_rfl) hx
  · exact le_trans (mul_le_mul' h le_rfl) hy

theorem quartic_bound_after_middle_swap (hR : DyadicOcticApproximationBounds) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (hw : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ) (b : Fin 4 → F)
    (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (hn : n746359 w b ≠ 0) (h0 : b 0 ≠ 0)
    (h1 : w (b 1) = n746359 w b) (h2 : w (b 2) = n746359 w b) :
    w (secondChartExpression D δ (swapMiddle b) - secondChartExpression D δ b) * n746359 w b ≤
      w 2 * max (f670928 D w b) (normalizedCubicMinorSup D w δ b) ^ 2 := by
  set n := n746359 w b with hnEq2
  set T := max (f670928 D w b) (normalizedCubicMinorSup D w δ b)
  have hb1 : b 1 ≠ 0 := fun h => hn (by rw [← h1, h, map_zero])
  have hb2 : b 2 ≠ 0 := fun h => hn (by rw [← h2, h, map_zero])
  have hMulLe33 : (8 : F) ≠ 0 := by exact_mod_cast octic_quartic_derivative_identity (K := K) (F := F) 8 (by norm_num)
  have hLabelBound : ∀ i j, w (derivativeBracket D b i j) ≤ T * n ^ 2 := fun i j =>
    le_trans (quartic_sum_derivative_bound D w b hn i j) (mul_le_mul' (le_max_left _ _) le_rfl)
  have hmi : ∀ k, w (m768693 D δ b k) ≤ T * n ^ 3 := fun k =>
    le_trans (quartic_difference_derivative_bound D w δ b hn k) (mul_le_mul' (le_max_right _ _) le_rfl)
  have hH := quartic_product_bound_of_translation hR K w δ hw hap b hE
  have het := quartic_form_bound_of_translation hR K w δ hw hap b hE
  rw [swap_middle_quartic_bound D δ b hE h0 hb1 hb2 hMulLe33]
  refine valuation_pow_difference_scaled w ?_ ?_
  · have e1 : w (b 1 ^ 14 * b 2 ^ 14) = n ^ (27 + 1) := by
      rw [map_mul, map_pow, map_pow, h1, h2, ← pow_add]
    have hx : w ((quarticDifferential δ b ^ 2 - octicDifference b * (b 0 ^ 8 - b 2 ^ 8)) * derivativeBracket D b 0 3 *
        (derivativeBracket D b 1 3 * b 1 ^ 7 - derivativeBracket D b 2 3 * b 2 ^ 7)) ≤ w 2 * T ^ 2 * n ^ 27 := by
      have hd : w (derivativeBracket D b 1 3 * b 1 ^ 7 - derivativeBracket D b 2 3 * b 2 ^ 7) ≤ T * n ^ 9 := by
        refine Valuation.map_sub_le _ ?_ ?_
        · rw [map_mul, map_pow, h1, show n ^ 9 = n ^ 2 * n ^ 7 by rw [← pow_add], ← mul_assoc]
          exact mul_le_mul' (hLabelBound 1 3) le_rfl
        · rw [map_mul, map_pow, h2, show n ^ 9 = n ^ 2 * n ^ 7 by rw [← pow_add], ← mul_assoc]
          exact mul_le_mul' (hLabelBound 2 3) le_rfl
      rw [map_mul, map_mul]
      calc _ ≤ w 2 * n ^ 16 * (T * n ^ 2) * (T * n ^ 9) :=
            mul_le_mul' (mul_le_mul' het (hLabelBound 0 3)) hd
        _ = w 2 * T ^ 2 * n ^ 27 := by
          rw [show n ^ 27 = n ^ 16 * n ^ 2 * n ^ 9 by simp only [← pow_add]]
          simp only [sq, mul_comm, mul_left_comm, mul_assoc]
    simpa using valuation_difference_of_powers_le w (k := 1) hn e1 hx
  · have hFirstProduct : w (m768693 D δ b 2 * derivativeBracket D b 1 3 / b 2 ^ 14) * n ^ 9 ≤ T ^ 2 := by
      refine valuation_difference_of_powers_le w (j := 5) hn (by rw [map_pow, h2]) ?_
      rw [map_mul, show n ^ 5 = n ^ 3 * n ^ 2 by rw [← pow_add]]
      calc _ ≤ T * n ^ 3 * (T * n ^ 2) := mul_le_mul' (hmi 2) (hLabelBound 1 3)
        _ = T ^ 2 * (n ^ 3 * n ^ 2) := by simp only [sq, mul_comm, mul_left_comm, mul_assoc]
    have hSecondProduct : w (m768693 D δ b 1 * derivativeBracket D b 2 3 / b 1 ^ 14) * n ^ 9 ≤ T ^ 2 := by
      refine valuation_difference_of_powers_le w (j := 5) hn (by rw [map_pow, h1]) ?_
      rw [map_mul, show n ^ 5 = n ^ 3 * n ^ 2 by rw [← pow_add]]
      calc _ ≤ T * n ^ 3 * (T * n ^ 2) := mul_le_mul' (hmi 1) (hLabelBound 2 3)
        _ = T ^ 2 * (n ^ 3 * n ^ 2) := by simp only [sq, mul_comm, mul_left_comm, mul_assoc]
    have q : w (m768693 D δ b 2 * derivativeBracket D b 1 3 / b 2 ^ 14 - m768693 D δ b 1 * derivativeBracket D b 2 3 / b 1 ^ 14) * n ^ 9
        ≤ T ^ 2 := valuation_pow_difference_scaled w hFirstProduct hSecondProduct
    rw [map_mul, map_mul]
    calc w 2 * w (quarticDifferential δ b) *
          w (m768693 D δ b 2 * derivativeBracket D b 1 3 / b 2 ^ 14 - m768693 D δ b 1 * derivativeBracket D b 2 3 / b 1 ^ 14) * n
        ≤ w 2 * n ^ 8 *
          w (m768693 D δ b 2 * derivativeBracket D b 1 3 / b 2 ^ 14 - m768693 D δ b 1 * derivativeBracket D b 2 3 / b 1 ^ 14) * n :=
          mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hH) le_rfl) le_rfl
      _ = w 2 * (w (m768693 D δ b 2 * derivativeBracket D b 1 3 / b 2 ^ 14 - m768693 D δ b 1 * derivativeBracket D b 2 3 / b 1 ^ 14) *
          n ^ 9) := by
          rw [show n ^ 9 = n ^ 8 * n by rw [← pow_succ]]
          simp only [mul_comm, mul_left_comm, mul_assoc]
      _ ≤ w 2 * T ^ 2 := mul_le_mul' le_rfl q

theorem quartic_dim_le_of_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (b : Fin 4 → F) (d : S.Dir) (i : Fin 4)
    (h : S.w d (b i) = n746359 (S.w d) b) : S.projectedUnitValuation (b i) = n746359 S.projectedUnitValuation b := by
  refine le_antisymm (valuation_quartic_sum_bound _ b i) (Finset.sup_le fun j _ => ?_)
  by_contra hlt
  have h' := dim_le_of_asymptotic_bound S (not_le.mp hlt) d
  rw [h] at h'
  exact absurd (valuation_quartic_sum_bound (S.w d) b j) (not_le.mpr h')

theorem quartic_dim_eq_of_comparison {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (ζ : F) (X : Γ) (hB : IsGlobalPrimaryBound S a ζ X)
    (hno : ¬ ∃ q, IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (selectedColumn a ζ q)) (hSel2 : ¬ ∃ q, e721402 S.projectedUnitValuation (selectedColumn a ζ q) < 1) :
    max (f670928 D S.projectedUnitValuation a) (normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a) ^ 2 ≤ X := by
  have h := hB.2.2.1
  rw [selectedPrimaryBoundSquared, dif_neg hno, dif_neg hSel2] at h
  rw [show max (f670928 D S.projectedUnitValuation a) (normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a) ^ 4 =
    (max (f670928 D S.projectedUnitValuation a) (normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a) ^ 2) ^ 2 by rw [← pow_mul]] at h
  exact (pow_le_pow_iff_left₀ zero_le' zero_le' (by norm_num)).mp h

def selectionDifferentialSize {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (u g : F) (n B : Γ) : Prop :=
  (w (c 0) = n746359 w c → w (firstChartExpression D δ c - u * g) * n ≤ B) ∧
  (w (c 2) = n746359 w c → w (secondChartExpression D δ c - u * g) * n ≤ B) ∧
  (w (c 1) = n746359 w c → w (secondChartExpression D δ (swapMiddle c) - u * g) * n ≤ B)

theorem dim_product2 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    size2 (x * y) = size2 x + size2 y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  simp only [size2, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul]
  rfl

theorem dim_nat_pow {x : Γ} (hx : x ≠ 0) (n : ℕ) : size2 (x ^ n) = n * size2 x := by
  induction n with
  | zero =>
    have h := dim_product2 (one_ne_zero (α := Γ)) (one_ne_zero (α := Γ))
    rw [one_mul] at h
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    linarith
  | succ n ih =>
    rw [pow_succ, dim_product2 (pow_ne_zero _ hx) hx, ih]
    push_cast; ring

theorem dim_div9 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    size2 (x / y) = size2 x - size2 y := by
  have h := dim_product2 (div_ne_zero hx hy) hy
  rw [div_mul_cancel₀ x hy] at h
  linarith

theorem dim_le_of_nonzero_le2 {x y : Γ} (hx : x ≠ 0) (h : x ≤ y) : size2 x ≤ size2 y := by
  by_contra hlt
  have hy : y ≠ 0 := fun h0 => hx (le_antisymm (h0 ▸ h) zero_le')
  exact absurd h (not_le.mpr (lt_of_dim_lt2 hx (not_le.mp hlt) hy))

theorem dim_sup_of_asymptotic_bounds {K F ι : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} [Fintype ι] (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (g : ι → F) (i0 : ι)
    (h0 : g i0 ≠ 0) :
    size2 (Finset.univ.sup fun i => S.w d (g i)) = size2 (Finset.univ.sup fun i => S.projectedUnitValuation (g i)) := by
  have key : ∀ v v' : Valuation F Γ, (∀ x, size2 (v x) = size2 (v' x)) →
      size2 (Finset.univ.sup fun i => v (g i)) ≤ size2 (Finset.univ.sup fun i => v' (g i)) := by
    intro v v' hWitness
    have : Nonempty ι := ⟨i0⟩
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => v (g i))
    have hi' : (Finset.univ.sup fun i => v (g i)) = v (g i) := hi
    rw [hi', hWitness]
    by_cases hgi : g i = 0
    · exfalso
      have h1 : v (g i0) ≤ Finset.univ.sup fun i => v (g i) :=
        Finset.le_sup (f := fun i => v (g i)) (Finset.mem_univ i0)
      rw [hi', hgi, map_zero] at h1
      exact (Valuation.ne_zero_iff v).mpr h0 (le_antisymm h1 zero_le')
    · exact dim_le_of_nonzero_le2 ((Valuation.ne_zero_iff v').mpr hgi)
        (Finset.le_sup (f := fun i => v' (g i)) (Finset.mem_univ i))
  exact le_antisymm (key _ _ (S.size d)) (key _ _ fun x => (S.size d x).symm)

theorem selected_frame_coordinate_formula {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool) :
    ∃ (σ : Fin 4 → Fin 4) (u : Fin 4 → F), (∀ i, u i = 1 ∨ u i = ζ) ∧
      selectedColumn a ζ q = fun i => u i * a (σ i) := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s
  · exact ⟨![0, 1, 2, 3], fun _ => 1, fun _ => Or.inl rfl,
      by funext j; fin_cases j <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]⟩
  · exact ⟨![2, 3, 0, 1], fun _ => 1, fun _ => Or.inl rfl,
      by funext j; fin_cases j <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]⟩
  · exact ⟨![0, 2, 1, 3], fun _ => 1, fun _ => Or.inl rfl,
      by funext j; fin_cases j <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]⟩
  · exact ⟨![1, 3, 0, 2], fun _ => 1, fun _ => Or.inl rfl,
      by funext j; fin_cases j <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]⟩
  · exact ⟨![0, 3, 2, 1], ![1, ζ, 1, ζ], fun j => by fin_cases j <;> simp,
      by funext j; fin_cases j <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]⟩
  · exact ⟨![2, 1, 0, 3], ![1, ζ, 1, ζ], fun j => by fin_cases j <;> simp,
      by funext j; fin_cases j <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]⟩

theorem selected_frame_size_comparison {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a : Fin 4 → F) (σ : Fin 4 → Fin 4) (u : Fin 4 → F) (hu : ∀ i, D (u i) = 0)
    (i j : Fin 4) :
    derivativeBracket D (fun k => u k * a (σ k)) i j = u i * u j * derivativeBracket D a (σ i) (σ j) := by
  simp only [derivativeBracket, Derivation.leibniz, hu, smul_eq_mul]
  ring

theorem selected_frame_dim_comparison {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1) (q : Fin 3 × Bool) :
    f670928 D v (selectedColumn a (algebraMap K F z) q) ≤ f670928 D v a := by
  have hWitness : v (algebraMap K F z) = 1 := valuation_root_of_unity v (by rw [← map_pow, hz, map_neg, map_one])
  obtain ⟨σ, u, hu, hc⟩ := selected_frame_coordinate_formula a (algebraMap K F z) q
  have hD : ∀ i, D (u i) = 0 := fun i => by
    rcases hu i with h | h <;> rw [h] <;> simp
  have hvu : ∀ i, v (u i) = 1 := fun i => by
    rcases hu i with h | h <;> rw [h] <;> simp [hWitness]
  unfold f670928
  rw [selected_coordinate_valuation_bound v a hWitness q, div_eq_mul_inv, div_eq_mul_inv]
  refine mul_le_mul' (Finset.sup_le fun p _ => ?_) le_rfl
  rw [hc, selected_frame_size_comparison D a σ u hD p.1 p.2, map_mul, map_mul, hvu, hvu, one_mul, one_mul]
  exact Finset.le_sup (f := fun p : Fin 4 × Fin 4 => v (derivativeBracket D a p.1 p.2))
    (Finset.mem_univ (σ p.1, σ p.2))

theorem selection_dim_of_nondegeneracy (hT : SelectionNondegeneracy) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K)
    (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a)
    (hno : ¬ ∃ q, IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q))
    (hSel2 : ¬ ∃ q, e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) (d : S.Dir) (q : Fin 3 × Bool)
    (hx : selectedPrimaryBoundSquared D (S.w d) (S.δ d) a (algebraMap K F z) =
      primaryBoundSquared D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) q))
    (hEvent : primaryBoundSquared D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) q) ≤
      (S.w d 2 * (e721402 (S.w d) (selectedColumn a (algebraMap K F z) q) *
        f670928 D (S.w d) (selectedColumn a (algebraMap K F z) q)) ^ 2) ^ 2) : False := by
  obtain ⟨hNeZeroAux, hdir⟩ := hT K F D S a z 1 hz hs
  obtain ⟨hDetNe5, hlg, -⟩ := hdir d
  have hx0 : selectedPrimaryBoundSquared D S.projectedUnitValuation S.δ0 a (algebraMap K F z) =
      max (f670928 D S.projectedUnitValuation a) (normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a) ^ 4 := by
    unfold selectedPrimaryBoundSquared; rw [dif_neg hno, dif_neg hSel2]
  have hTNeZero : max (f670928 D S.projectedUnitValuation a) (normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a) ≠ 0 := by
    intro h0; apply hNeZeroAux; rw [hx0, h0]; simp
  have hDataZ : primaryBoundSquared D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) q) ≠ 0 := hx ▸ hDetNe5
  have hem : e721402 (S.w d) (selectedColumn a (algebraMap K F z) q) ≤ 1 := by
    unfold e721402
    by_cases hN : n746359 (S.w d) (selectedColumn a (algebraMap K F z) q) = 0
    · rw [hN, div_zero]; exact zero_le'
    · rw [div_le_iff₀ (zero_lt_iff.mpr hN), one_mul]
      exact max_le (valuation_quartic_sum_bound _ _ 0) (valuation_quartic_sum_bound _ _ 1)
  have hep := selected_frame_dim_comparison D (S.w d) a z hz q
  have hR : primaryBoundSquared D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) q) ≤
      (S.w d 2 * f670928 D (S.w d) a ^ 2) ^ 2 := by
    refine le_trans hEvent ?_
    have h1 : e721402 (S.w d) (selectedColumn a (algebraMap K F z) q) * f670928 D (S.w d) (selectedColumn a (algebraMap K F z) q)
        ≤ f670928 D (S.w d) a := by
      calc _ ≤ 1 * f670928 D (S.w d) a := mul_le_mul' hem hep
        _ = _ := one_mul _
    exact pow_le_pow_left' (mul_le_mul' le_rfl (pow_le_pow_left' h1 2)) 2
  have hRNeZero : (S.w d 2 * f670928 D (S.w d) a ^ 2) ^ 2 ≠ 0 :=
    fun h0 => hDataZ (le_antisymm (h0 ▸ hR) zero_le')
  have hTwoVal2 : S.w d 2 ≠ 0 := by intro h0; apply hRNeZero; simp [h0]
  have hFrameMul : f670928 D (S.w d) a ≠ 0 := by intro h0; apply hRNeZero; simp [h0]
  have l1 := dim_le_of_nonzero_le2 hDataZ hR
  rw [← hx, hlg, hx0, dim_nat_pow hTNeZero,
    dim_nat_pow (mul_ne_zero hTwoVal2 (pow_ne_zero _ hFrameMul)),
    dim_product2 hTwoVal2 (pow_ne_zero _ hFrameMul), dim_nat_pow hFrameMul] at l1
  have h2 : (2 : F) ≠ 0 := by exact_mod_cast octic_quartic_derivative_identity (K := K) (F := F) 2 (by norm_num)
  have hw0 : S.projectedUnitValuation 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr h2
  have hOrderOne2 : secondaryOrder (1 : Γ) = 0 := by simpa using S.real2 1
  have hOff2 : S.projectedUnitValuation 2 < 1 := by simpa using S.small
  have hLogAux : size2 (S.projectedUnitValuation 2) < size2 1 :=
    dim_lt_of_lt_of_valuation_order_eq2 hw0 one_ne_zero (by rw [S.real2, hOrderOne2]) hOff2
  have hLamBound2 : size2 (1 : Γ) = 0 := by
    have h := dim_product2 (one_ne_zero (α := Γ)) (one_ne_zero (α := Γ))
    rw [one_mul] at h; linarith
  have hN : ∀ v : Valuation F Γ, n746359 v a ≠ 0 := fun v h0 => by
    have h1 := valuation_quartic_sum_bound v a 0
    rw [h0] at h1
    exact (Valuation.ne_zero_iff v).mpr (hs.ne 0) (le_antisymm h1 zero_le')
  have hP : ∀ v : Valuation F Γ,
      (Finset.univ.sup fun p : Fin 4 × Fin 4 => v (derivativeBracket D a p.1 p.2)) ≠ 0 := fun v =>
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr
      (hs.exists_nondegenerate_index 0 1 (by decide))))
      (Finset.le_sup (f := fun p : Fin 4 × Fin 4 => v (derivativeBracket D a p.1 p.2)) (Finset.mem_univ (0, 1))))
  have hDimEq16 : size2 (f670928 D (S.w d) a) = size2 (f670928 D S.projectedUnitValuation a) := by
    unfold f670928
    rw [dim_div9 (hP _) (pow_ne_zero _ (hN _)),
      dim_div9 (hP _) (pow_ne_zero _ (hN _)),
      dim_nat_pow (hN _), dim_nat_pow (hN _),
      dim_sup_of_asymptotic_bounds S d (fun p : Fin 4 × Fin 4 => derivativeBracket D a p.1 p.2) (0, 1)
        (hs.exists_nondegenerate_index 0 1 (by decide))]
    unfold n746359
    rw [dim_sup_of_asymptotic_bounds S d a 0 (hs.ne 0)]
  have hPos10 : size2 (f670928 D S.projectedUnitValuation a) ≤ size2 (max (f670928 D S.projectedUnitValuation a) (normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a)) :=
    dim_le_of_nonzero_le2 (div_ne_zero (hP _) (pow_ne_zero _ (hN _))) (le_max_left _ _)
  rw [S.size d 2] at l1
  push_cast at l1
  linarith

theorem exists_selection_with_frame_bound (hC : Choice) (hT : SelectionNondegeneracy) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K)
    (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a)
    (hno : ¬ ∃ q, IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q))
    (hSel2 : ¬ ∃ q, e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1) (d : S.Dir) :
    ∃ q, selectedSecondaryBound D (S.w d) (S.δ d) a (algebraMap K F z) = chartBoundSup D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) q) := by
  have hz8 : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  unfold selectedSecondaryBound
  by_cases h : ∃ q, IsAdmissibleBlock D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) q)
  · rw [dif_pos h]
    have hx : selectedPrimaryBoundSquared D (S.w d) (S.δ d) a (algebraMap K F z) =
        primaryBoundSquared D (S.w d) (S.δ d) (selectedColumn a (algebraMap K F z) h.choose) := by
      unfold selectedPrimaryBoundSquared; rw [dif_pos h]
    unfold secondaryBound
    split_ifs with hEvent
    · exact (selection_dim_of_nondegeneracy hT K F D S a z hz hs hno hSel2 d h.choose hx hEvent).elim
    · exact ⟨h.choose, rfl⟩
  · rw [dif_neg h]
    split_ifs with h2
    · exact ⟨h2.choose, rfl⟩
    · exact ⟨(0, false), by simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates]⟩

theorem valuation_octic_frame_bound {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (h : ¬ e721402 w c < 1) : max (w (c 0)) (w (c 1)) = n746359 w c := by
  have hle : max (w (c 0)) (w (c 1)) ≤ n746359 w c :=
    max_le (Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 0))
      (Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 1))
  refine le_antisymm hle (not_lt.mp fun hlt => h ?_)
  have hN : 0 < n746359 w c := lt_of_le_of_lt zero_le' hlt
  unfold e721402
  exact (div_lt_iff₀ hN).mpr (by simpa using hlt)

theorem valuation_derivation_frame_bound {K F : Type} [Field K] [Field F] [Algebra K F] (w : Valuation F Γ)
    (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) (z : K) (hz : z ^ 8 = -1)
    (hSel2 : ¬ ∃ q, e721402 w (selectedColumn a (algebraMap K F z) q) < 1) (i j : Fin 4) (hij : i ≠ j) :
    max (w (a i)) (w (a j)) = n746359 w a := by
  have hζ : w (algebraMap K F z) = 1 := valuation_root_of_unity w (by rw [← map_pow, hz, map_neg, map_one])
  have P : ∀ q, max (w (selectedColumn a (algebraMap K F z) q 0)) (w (selectedColumn a (algebraMap K F z) q 1)) =
      n746359 w a := fun q => by
    rw [← selected_coordinate_valuation_bound w a hζ q]
    exact valuation_octic_frame_bound w _ fun h => hSel2 ⟨q, h⟩
  have hP0f := P (0, false)
  have hP0t := P (0, true)
  have hP1f := P (1, false)
  have hP1t := P (1, true)
  have hP2f := P (2, false)
  have hP2t := P (2, true)
  simp only [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, map_mul, hζ, one_mul, Bool.false_eq_true, ite_true, ite_false,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.cons_val_three] at hP0f hP0t hP1f hP1t hP2f hP2t
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;>
    first | assumption | rwa [max_comm]

theorem valuation_nat_le_one {F : Type} [Field F] (w : Valuation F Γ) (n : ℕ) :
    w (n : F) ≤ 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ]
    exact Valuation.map_add_le _ ih (by rw [map_one])

theorem valuation_scaled_sum_bound {F : Type} [Field F] (w : Valuation F Γ) {a x c : F} (ha : w a ≤ 1)
    (hx : w x ≤ 1) (hc : w c ≤ 1) : w (a * x + c) ≤ 1 :=
  Valuation.map_add_le _ (by rw [map_mul]; exact mul_le_one' ha hx) hc

theorem valuation_odd_cast_of_two_lt_one {F : Type} [Field F] (w : Valuation F Γ) (hw : w 2 < 1) {ζ : F}
    (hζ : ζ ^ 8 = -1) : w (ζ - 1) < 1 := by
  have h1 : w ζ = 1 := valuation_root_of_unity w hζ
  have hx : w (ζ - 1) ≤ 1 := Valuation.map_sub_le _ h1.le (by rw [map_one])
  have hn : ∀ n : ℕ, w ((OfNat.ofNat n : ℕ) : F) ≤ 1 := fun n => valuation_nat_le_one w _
  have slotLabels : w (4 : F) ≤ 1 := by simpa using hn 4
  have hFourteen : w (14 : F) ≤ 1 := by simpa using hn 14
  have hTwentyEight : w (28 : F) ≤ 1 := by simpa using hn 28
  have hThirtyFive : w (35 : F) ≤ 1 := by simpa using hn 35
  have c1 : w (1 : F) ≤ 1 := by rw [map_one]
  set x := ζ - 1 with hxd
  have hP : w (((((((4 * x + 14) * x + 28) * x + 35) * x + 28) * x + 14) * x + 4) * x + 1) ≤ 1 :=
    valuation_scaled_sum_bound w (valuation_scaled_sum_bound w (valuation_scaled_sum_bound w (valuation_scaled_sum_bound w
      (valuation_scaled_sum_bound w (valuation_scaled_sum_bound w (valuation_scaled_sum_bound w slotLabels hx hFourteen) hx hTwentyEight) hx hThirtyFive)
      hx hTwentyEight) hx hFourteen) hx slotLabels) hx c1
  have e : x ^ 8 =
      -2 * (((((((4 * x + 14) * x + 28) * x + 35) * x + 28) * x + 14) * x + 4) * x + 1) := by
    rw [hxd]; linear_combination hζ
  have hMulLe33 : w x ^ 8 < 1 := by
    rw [← map_pow, e, map_mul, Valuation.map_neg]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hP) hw
  by_contra hc
  exact absurd hMulLe33 (not_lt.mpr (one_le_pow₀ (not_lt.mp hc)))

theorem valuation_delta_scaled_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsApproximateDerivation2 2 w δ) : w (δ (-2) + 2) ≤ w 2 * w 2 := by
  have hAdd2 := hap.add
  have hmul := hap.mul
  have hpr := hap.prime
  simp only [Nat.cast_ofNat] at hAdd2 hmul hpr
  have h0 : δ 0 = 0 := by
    have h := hmul 0 0
    simp only [mul_zero, zero_mul, map_zero, sub_zero] at h
    exact (Valuation.zero_iff w).mp (le_antisymm h zero_le')
  have hBasicBound : w (δ 1) ≤ w 2 := by
    have h := hmul 1 1
    rw [one_mul, show δ 1 - 1 * δ 1 - 1 * δ 1 = -δ 1 by ring, Valuation.map_neg, map_one,
      mul_one, mul_one] at h
    exact h
  have hdm : w (δ (-1)) ≤ w 2 := by
    have h := hAdd2 1 (-1)
    rw [show (1 : F) + -1 = 0 by ring, h0, Valuation.map_neg, map_one, max_self, mul_one] at h
    rw [show δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 by ring]
    exact Valuation.map_sub_le _ (by rw [Valuation.map_neg]; exact h) hBasicBound
  have h3 := hmul (-1) 2
  rw [show (-1 : F) * 2 = -2 by ring, Valuation.map_neg, map_one, one_mul] at h3
  rw [show δ (-2) + 2 = (δ (-2) - -1 * δ 2 - 2 * δ (-1)) - (δ 2 - 2) + 2 * δ (-1) by ring]
  refine Valuation.map_add_le _ (Valuation.map_sub_le _ h3 hpr) ?_
  rw [map_mul]
  exact mul_le_mul_of_nonneg_left hdm zero_le'

theorem scaled_delta_bound_of_translation (hR : DyadicOcticApproximationBounds) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ) (z : K)
    (hz : z ^ 8 = -1) : w (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5) ≤ w 2 := by
  set ζ := algebraMap K F z with hZetaAux10
  have hζ : ζ ^ 8 = -1 := by rw [hZetaAux10, ← map_pow, hz, map_neg, map_one]
  have h1 : w ζ = 1 := valuation_root_of_unity w hζ
  have h2 : (2 : F) ≠ 0 := by exact_mod_cast octic_quartic_derivative_identity (K := K) (F := F) 2 (by norm_num)
  have hwTwoNe : w 2 ≠ 0 := (Valuation.ne_zero_iff w).mpr h2
  have hSqBound := (hR K F w δ hw hap).2 ζ (valuation_odd_cast_of_two_lt_one w hw hζ)
  rw [show ζ ^ 8 - 1 = -2 by rw [hζ]; ring] at hSqBound
  have hsq : w (ζ ^ 2 - 1) ≤ 1 :=
    Valuation.map_sub_le _ (by rw [map_pow, h1, one_pow]) (by rw [map_one])
  have hrhs : max (w (2 * (ζ ^ 2 - 1))) (max (w 4) (w (-2 : F))) ≤ w 2 := by
    refine max_le ?_ (max_le ?_ ?_)
    · rw [map_mul]; exact mul_le_of_le_one_right' hsq
    · rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_of_le_one_left' hw.le
    · rw [Valuation.map_neg]
  have hE := hSqBound.trans hrhs
  have hHalf2 : w (δ (-2) / 2 + 1) ≤ w 2 := by
    have e : w (δ (-2) / 2 + 1) = w (δ (-2) + 2) / w 2 := by
      rw [← map_div₀]; congr 1; field_simp
    rw [e, div_le_iff₀ (zero_lt_iff.mpr hwTwoNe)]
    exact valuation_delta_scaled_bound w δ hap
  have hmid : w (4 * ζ ^ 7 * δ ζ + ζ ^ 4) ≤ w 2 := by
    rw [show 4 * ζ ^ 7 * δ ζ + ζ ^ 4 =
      (δ (-2) / 2 + 1) - (δ (-2) / 2 - 4 * ζ ^ 7 * δ ζ - (ζ ^ 4 - 1)) by ring]
    exact Valuation.map_sub_le _ hHalf2 hE
  rw [show 4 * δ ζ - ζ ^ 5 = -ζ * (4 * ζ ^ 7 * δ ζ + ζ ^ 4) by
      linear_combination (4 * δ ζ) * hζ,
    map_mul, Valuation.map_neg, h1, one_mul]
  exact hmid

theorem derivative_scaled_coordinate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (z : K) (x : F) : D (algebraMap K F z * x) = algebraMap K F z * D x := by
  rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul]

def scalarDifferentialError {F : Type} [Field F] (δ : F → F) (ζ x : F) : F :=
  δ (ζ * x) - ζ * δ x - x * δ ζ

theorem valuation_scalar_differential_error {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsApproximateDerivation2 2 w δ) (ζ : F) (hWitness : w ζ = 1) (x : F) :
    w (scalarDifferentialError δ ζ x) ≤ w 2 * w x := by
  have h := hap.mul ζ x
  simp only [Nat.cast_ofNat, hWitness, one_mul] at h
  exact h

def frameDifferentialError {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (ζ : F) (b : Fin 4 → F) : F :=
  -(4 * ζ * (scalarDifferentialError δ ζ (b 3) * derivativeBracket D b 1 2 + scalarDifferentialError δ ζ (b 1) * derivativeBracket D b 2 3))

def selectionDifferentialError {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (ζ : F) (b : Fin 4 → F) : F :=
  4 * ζ * (scalarDifferentialError δ ζ (b 1) * derivativeBracket D b 0 3 - scalarDifferentialError δ ζ (b 3) * derivativeBracket D b 0 1)

theorem frame_differential_error_eq {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (ζ : F) (hD : ∀ x, D (ζ * x) = ζ * D x) (b : Fin 4 → F) :
    m768693 D δ (reorderCoordinates ζ 2 b) 0 = -(ζ ^ 2 * m768693 D δ b 0) - ζ * (4 * δ ζ) * (b 2 * derivativeBracket D b 1 3) +
      frameDifferentialError D δ ζ b := by
  simp only [m768693, deletedRowDerivativeMinor, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply, derivativeBracket,
    frameDifferentialError, scalarDifferentialError, reorderCoordinates]
  simp [Fin.succAbove, hD]
  ring

theorem selection_differential_error_eq {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (ζ : F) (hD : ∀ x, D (ζ * x) = ζ * D x) (b : Fin 4 → F) :
    m768693 D δ (reorderCoordinates ζ 2 b) 2 = -(ζ ^ 2 * m768693 D δ b 2) + ζ * (4 * δ ζ) * (b 0 * derivativeBracket D b 1 3) +
      selectionDifferentialError D δ ζ b := by
  simp only [m768693, deletedRowDerivativeMinor, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply, derivativeBracket,
    selectionDifferentialError, scalarDifferentialError, reorderCoordinates]
  simp [Fin.succAbove, Fin.lt_def, hD]
  ring

theorem frame_differential_error_le {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : ∀ x, D (ζ * x) = ζ * D x) (b : Fin 4 → F)
    (h0 : b 0 ≠ 0) :
    firstChartExpression D δ (reorderCoordinates ζ 2 b) - ζ ^ 4 * firstChartExpression D δ b =
      (b 2 * derivativeBracket D b 1 3 * (2 * ζ ^ 3 * (4 * δ ζ - ζ ^ 5) * m768693 D δ b 0 - 2 * m768693 D δ b 0 +
          ζ ^ 2 * (4 * δ ζ - ζ ^ 5) ^ 2 * (b 2 * derivativeBracket D b 1 3) +
          2 * ζ ^ 7 * (4 * δ ζ - ζ ^ 5) * (b 2 * derivativeBracket D b 1 3) - 2 * ζ ^ 4 * (b 1 * derivativeBracket D b 2 3)) +
        2 * (-(ζ ^ 2 * m768693 D δ b 0) - ζ * (4 * δ ζ) * (b 2 * derivativeBracket D b 1 3)) *
          frameDifferentialError D δ ζ b + frameDifferentialError D δ ζ b ^ 2) / b 0 ^ 7 := by
  have hM := frame_differential_error_eq D δ ζ hD b
  have hc : firstChartExpression D δ (reorderCoordinates ζ 2 b) * b 0 ^ 7 = m768693 D δ (reorderCoordinates ζ 2 b) 0 ^ 2 +
      ζ ^ 4 * b 2 * b 3 * derivativeBracket D b 1 3 * derivativeBracket D b 1 2 := by
    have e : firstChartExpression D δ (reorderCoordinates ζ 2 b) = (m768693 D δ (reorderCoordinates ζ 2 b) 0 ^ 2 +
        ζ ^ 4 * b 2 * b 3 * derivativeBracket D b 1 3 * derivativeBracket D b 1 2) / b 0 ^ 7 := by
      unfold firstChartExpression
      congr 1
      simp [reorderCoordinates, derivativeBracket, hD]
      ring
    rw [e]
    exact div_mul_cancel₀ _ (pow_ne_zero _ h0)
  have hb : firstChartExpression D δ b * b 0 ^ 7 = m768693 D δ b 0 ^ 2 + b 1 * b 2 * derivativeBracket D b 1 3 * derivativeBracket D b 2 3 :=
    div_mul_cancel₀ _ (pow_ne_zero _ h0)
  rw [hM] at hc
  rw [eq_div_iff (pow_ne_zero _ h0)]
  unfold frameDifferentialError derivativeBracket at *
  linear_combination hc - ζ ^ 4 * hb + (b 2 * (b 1 * D (b 3) - b 3 * D (b 1)) *
    (ζ ^ 4 * b 2 * (b 1 * D (b 3) - b 3 * D (b 1)) + 2 * m768693 D δ b 0)) * hζ

theorem selection_differential_error_le {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : ∀ x, D (ζ * x) = ζ * D x) (b : Fin 4 → F)
    (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (h2 : b 2 ≠ 0) :
    secondChartExpression D δ (reorderCoordinates ζ 2 b) - ζ ^ 4 * secondChartExpression D δ b =
      (derivativeBracket D b 1 3 * (2 * m768693 D δ b 2 * b 0 ^ 8 -
               2 * ζ ^ 3 * (4 * δ ζ - ζ ^ 5) * m768693 D δ b 2 * b 0 ^ 8 +
               (ζ ^ 2 * (4 * δ ζ - ζ ^ 5) ^ 2 + 2 * ζ ^ 7 * (4 * δ ζ - ζ ^ 5)) * (b 0 ^ 9 * derivativeBracket D b 1 3) +
               2 * ζ ^ 4 * (derivativeBracket D b 1 3 * b 0 * (b 3 ^ 8 - b 2 ^ 8)) -
               2 * ζ ^ 4 * (b 2 ^ 8 * b 3 * derivativeBracket D b 0 1)) +
        b 0 ^ 7 * (2 * (-(ζ ^ 2 * m768693 D δ b 2) + ζ * (4 * δ ζ) * (b 0 * derivativeBracket D b 1 3)) *
          selectionDifferentialError D δ ζ b + selectionDifferentialError D δ ζ b ^ 2)) / b 2 ^ 14 := by
  have hM := selection_differential_error_eq D δ ζ hD b
  have hc : secondChartExpression D δ (reorderCoordinates ζ 2 b) * b 2 ^ 14 = b 0 ^ 7 * m768693 D δ (reorderCoordinates ζ 2 b) 2 ^ 2 +
      ζ ^ 2 * derivativeBracket D b 3 1 * (b 2 ^ 8 * (ζ * b 1) * (ζ * derivativeBracket D b 0 3) +
        (b 0 ^ 8 - (ζ * b 3) ^ 8) * b 0 * (ζ ^ 2 * derivativeBracket D b 3 1)) := by
    have e : secondChartExpression D δ (reorderCoordinates ζ 2 b) = (b 0 ^ 7 * m768693 D δ (reorderCoordinates ζ 2 b) 2 ^ 2 +
        ζ ^ 2 * derivativeBracket D b 3 1 * (b 2 ^ 8 * (ζ * b 1) * (ζ * derivativeBracket D b 0 3) +
          (b 0 ^ 8 - (ζ * b 3) ^ 8) * b 0 * (ζ ^ 2 * derivativeBracket D b 3 1))) / b 2 ^ 14 := by
      unfold secondChartExpression
      congr 1
      simp [reorderCoordinates, derivativeBracket, hD, octicDifference]
      ring
    rw [e]
    exact div_mul_cancel₀ _ (pow_ne_zero _ h2)
  have hb : secondChartExpression D δ b * b 2 ^ 14 = b 0 ^ 7 * m768693 D δ b 2 ^ 2 +
      derivativeBracket D b 1 3 * (b 2 ^ 8 * b 3 * derivativeBracket D b 0 1 + octicDifference b * b 0 * derivativeBracket D b 1 3) :=
    div_mul_cancel₀ _ (pow_ne_zero _ h2)
  rw [hM] at hc
  rw [eq_div_iff (pow_ne_zero _ h2)]
  unfold selectionDifferentialError derivativeBracket octicDifference at *
  linear_combination hc - ζ ^ 4 * hb + (b 0 * (b 1 * D (b 3) - b 3 * D (b 1)) *
    (ζ ^ 4 * b 0 ^ 8 * (b 1 * D (b 3) - b 3 * D (b 1)) - 2 * b 0 ^ 7 * m768693 D δ b 2 -
      ζ ^ 4 * b 3 ^ 8 * (b 1 * D (b 3) - b 3 * D (b 1)))) * hζ -
    (b 0 * ζ ^ 4 * (b 1 * D (b 3) - b 3 * D (b 1)) ^ 2) * hE

theorem valuation_pair_product_le {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {p q : Γ}
    (hx : w x ≤ p) (hy : w y ≤ q) : w (x * y) ≤ p * q := by
  rw [map_mul]; exact mul_le_mul' hx hy

theorem valuation_quotient_scale_bound {F : Type} [Field F] (w : Valuation F Γ) {N d : F} {n c : Γ} {k : ℕ}
    (hn : n ≠ 0) (hd : w d = n ^ (k + 1)) (hN : w N ≤ c * n ^ k) : w (N / d) * n ≤ c := by
  rw [map_div₀, hd, pow_succ, div_mul_eq_mul_div, mul_div_mul_right _ _ hn,
    div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hn))]
  exact hN

theorem frame_derivative_product_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ) (ζ : F)
    (hζ : ζ ^ 8 = -1) (hk : w (4 * δ ζ - ζ ^ 5) ≤ w 2) (b : Fin 4 → F) (hn : n746359 w b ≠ 0) :
    (∀ k : ℕ, w (ζ ^ k) = 1) ∧ w ζ = 1 ∧ w (4 * δ ζ - ζ ^ 5) ≤ 1 ∧
      w ((4 * δ ζ - ζ ^ 5) ^ 2) ≤ w 2 ∧ w (4 * δ ζ) ≤ 1 ∧ w (4 : F) ≤ 1 ∧
      (∀ i j, w (derivativeBracket D b i j) ≤ max (f670928 D w b) (normalizedCubicMinorSup D w δ b) * n746359 w b ^ 2) ∧
      (∀ k, w (m768693 D δ b k) ≤ max (f670928 D w b) (normalizedCubicMinorSup D w δ b) * n746359 w b ^ 3) ∧
      (∀ i j k, w (b i * derivativeBracket D b j k) ≤ max (f670928 D w b) (normalizedCubicMinorSup D w δ b) * n746359 w b ^ 3) ∧
      ∀ i j k, w (scalarDifferentialError δ ζ (b i) * derivativeBracket D b j k) ≤
        w 2 * (max (f670928 D w b) (normalizedCubicMinorSup D w δ b) * n746359 w b ^ 3) := by
  have hWitness : w ζ = 1 := valuation_root_of_unity w hζ
  have hz : ∀ k : ℕ, w (ζ ^ k) = 1 := fun k => by rw [map_pow, hWitness, one_pow]
  have h1 : w 2 ≤ 1 := hw.le
  have hs1 : w (4 * δ ζ - ζ ^ 5) ≤ 1 := hk.trans h1
  have hLabelBound : ∀ i j, w (derivativeBracket D b i j) ≤ max (f670928 D w b) (normalizedCubicMinorSup D w δ b) * n746359 w b ^ 2 := fun i j =>
    (quartic_sum_derivative_bound D w b hn i j).trans (mul_le_mul' (le_max_left _ _) le_rfl)
  refine ⟨hz, hWitness, hs1, ?_, ?_, ?_, hLabelBound, fun k =>
    (quartic_difference_derivative_bound D w δ b hn k).trans (mul_le_mul' (le_max_right _ _) le_rfl), ?_, ?_⟩
  · rw [map_pow, sq]
    exact (mul_le_mul' hk hs1).trans (le_of_eq (mul_one _))
  · have e : 4 * δ ζ = (4 * δ ζ - ζ ^ 5) + ζ ^ 5 := by ring
    rw [e]; exact Valuation.map_add_le _ hs1 (hz 5).le
  · rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' h1 h1
  · intro i j k
    refine (valuation_pair_product_le w (valuation_quartic_sum_bound w b i) (hLabelBound j k)).trans (le_of_eq ?_)
    simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm]
  · intro i j k
    refine (valuation_pair_product_le w ((valuation_scalar_differential_error w δ hap ζ hWitness (b i)).trans
      (mul_le_mul' le_rfl (valuation_quartic_sum_bound w b i))) (hLabelBound j k)).trans (le_of_eq ?_)
    simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]

theorem frame_derivative_quotient_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ) (ζ : F)
    (hζ : ζ ^ 8 = -1) (hD : ∀ x, D (ζ * x) = ζ * D x) (hk : w (4 * δ ζ - ζ ^ 5) ≤ w 2)
    (b : Fin 4 → F) (hn : n746359 w b ≠ 0) (h0 : w (b 0) = n746359 w b) :
    w (firstChartExpression D δ (reorderCoordinates ζ 2 b) - ζ ^ 4 * firstChartExpression D δ b) * n746359 w b ≤
      w 2 * max (f670928 D w b) (normalizedCubicMinorSup D w δ b) ^ 2 := by
  have hNonneg6 : b 0 ≠ 0 := fun h => hn (by rw [← h0, h, map_zero])
  obtain ⟨hz, hWitness, hs1, hSqrtLe4, h4, hFourthAux, -, hmi, hDistSwap, hE⟩ :=
    frame_derivative_product_estimate D w δ hw hap ζ hζ hk b hn
  rw [frame_differential_error_le D δ ζ hζ hD b hNonneg6]
  set n := n746359 w b
  set T := max (f670928 D w b) (normalizedCubicMinorSup D w δ b)
  have h1 : w 2 ≤ 1 := hw.le
  have hR : w (frameDifferentialError D δ ζ b) ≤ w 2 * (T * n ^ 3) := by
    unfold frameDifferentialError
    rw [Valuation.map_neg]
    exact (valuation_pair_product_le w (valuation_pair_product_le w hFourthAux hWitness.le)
      (Valuation.map_add_le _ (hE 3 1 2) (hE 1 2 3))).trans (le_of_eq (by rw [mul_one, one_mul]))
  have hG : w (-(ζ ^ 2 * m768693 D δ b 0) - ζ * (4 * δ ζ) * (b 2 * derivativeBracket D b 1 3)) ≤ T * n ^ 3 := by
    refine Valuation.map_sub_le _ ?_ ?_
    · rw [Valuation.map_neg]
      exact (valuation_pair_product_le w (hz 2).le (hmi 0)).trans (le_of_eq (one_mul _))
    · exact (valuation_pair_product_le w (valuation_pair_product_le w hWitness.le h4) (hDistSwap 2 1 3)).trans
        (le_of_eq (by rw [mul_one, one_mul]))
  have hQ : w (2 * ζ ^ 3 * (4 * δ ζ - ζ ^ 5) * m768693 D δ b 0 - 2 * m768693 D δ b 0 +
      ζ ^ 2 * (4 * δ ζ - ζ ^ 5) ^ 2 * (b 2 * derivativeBracket D b 1 3) +
      2 * ζ ^ 7 * (4 * δ ζ - ζ ^ 5) * (b 2 * derivativeBracket D b 1 3) - 2 * ζ ^ 4 * (b 1 * derivativeBracket D b 2 3)) ≤
      w 2 * (T * n ^ 3) := by
    refine Valuation.map_sub_le _ (Valuation.map_add_le _ (Valuation.map_add_le _
      (Valuation.map_sub_le _ ?_ ?_) ?_) ?_) ?_
    · exact (valuation_pair_product_le w (valuation_pair_product_le w (valuation_pair_product_le w le_rfl (hz 3).le) hs1)
        (hmi 0)).trans (le_of_eq (by rw [mul_one, mul_one]))
    · exact valuation_pair_product_le w le_rfl (hmi 0)
    · exact (valuation_pair_product_le w (valuation_pair_product_le w (hz 2).le hSqrtLe4) (hDistSwap 2 1 3)).trans
        (le_of_eq (by rw [one_mul]))
    · exact (valuation_pair_product_le w (valuation_pair_product_le w (valuation_pair_product_le w le_rfl (hz 7).le) hs1)
        (hDistSwap 2 1 3)).trans (le_of_eq (by rw [mul_one, mul_one]))
    · exact (valuation_pair_product_le w (valuation_pair_product_le w le_rfl (hz 4).le) (hDistSwap 1 2 3)).trans
        (le_of_eq (by rw [mul_one]))
  refine valuation_quotient_scale_bound w (k := 6) hn (by rw [map_pow, h0]) ?_
  refine Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_
  · exact (valuation_pair_product_le w (hDistSwap 2 1 3) hQ).trans (le_of_eq (by
      simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]))
  · calc _ ≤ w 2 * (T * n ^ 3) * (w 2 * (T * n ^ 3)) :=
          valuation_pair_product_le w (valuation_pair_product_le w le_rfl hG) hR
      _ ≤ 1 * (T * n ^ 3) * (w 2 * (T * n ^ 3)) := mul_le_mul' (mul_le_mul' h1 le_rfl) le_rfl
      _ = w 2 * T ^ 2 * n ^ 6 := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]
  · rw [map_pow]
    calc _ ≤ (w 2 * (T * n ^ 3)) ^ 2 := pow_le_pow_left' hR 2
      _ ≤ (1 * (T * n ^ 3)) * (w 2 * (T * n ^ 3)) := by
          rw [sq]; exact mul_le_mul' (mul_le_mul' h1 le_rfl) le_rfl
      _ = w 2 * T ^ 2 * n ^ 6 := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]

theorem selection_derivative_product_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ) (ζ : F)
    (hζ : ζ ^ 8 = -1) (hD : ∀ x, D (ζ * x) = ζ * D x) (hk : w (4 * δ ζ - ζ ^ 5) ≤ w 2)
    (b : Fin 4 → F) (hEBounds2 : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (hn : n746359 w b ≠ 0)
    (h2 : w (b 2) = n746359 w b) :
    w (secondChartExpression D δ (reorderCoordinates ζ 2 b) - ζ ^ 4 * secondChartExpression D δ b) * n746359 w b ≤
      w 2 * max (f670928 D w b) (normalizedCubicMinorSup D w δ b) ^ 2 := by
  have hb2 : b 2 ≠ 0 := fun h => hn (by rw [← h2, h, map_zero])
  obtain ⟨hz, hWitness, hs1, hSqrtLe4, h4, hFourthAux, hLabelBound, hmi, hDistSwap, hE⟩ :=
    frame_derivative_product_estimate D w δ hw hap ζ hζ hk b hn
  rw [selection_differential_error_le D δ ζ hζ hD b hEBounds2 hb2]
  have hAux3 := valuation_quartic_difference_bound w b
  have hle := valuation_quartic_sum_bound w b
  set n := n746359 w b
  set T := max (f670928 D w b) (normalizedCubicMinorSup D w δ b)
  have h1 : w 2 ≤ 1 := hw.le
  have hR : w (selectionDifferentialError D δ ζ b) ≤ w 2 * (T * n ^ 3) := by
    unfold selectionDifferentialError
    exact (valuation_pair_product_le w (valuation_pair_product_le w hFourthAux hWitness.le)
      (Valuation.map_sub_le _ (hE 1 0 3) (hE 3 0 1))).trans (le_of_eq (by rw [mul_one, one_mul]))
  have hG : w (-(ζ ^ 2 * m768693 D δ b 2) + ζ * (4 * δ ζ) * (b 0 * derivativeBracket D b 1 3)) ≤ T * n ^ 3 := by
    refine Valuation.map_add_le _ ?_ ?_
    · rw [Valuation.map_neg]
      exact (valuation_pair_product_le w (hz 2).le (hmi 2)).trans (le_of_eq (one_mul _))
    · exact (valuation_pair_product_le w (valuation_pair_product_le w hWitness.le h4) (hDistSwap 0 1 3)).trans
        (le_of_eq (by rw [mul_one, one_mul]))
  have hGBound4 : w (2 * (-(ζ ^ 2 * m768693 D δ b 2) + ζ * (4 * δ ζ) * (b 0 * derivativeBracket D b 1 3)) *
      selectionDifferentialError D δ ζ b + selectionDifferentialError D δ ζ b ^ 2) ≤ w 2 * T ^ 2 * n ^ 6 := by
    refine Valuation.map_add_le _ ?_ ?_
    · calc _ ≤ w 2 * (T * n ^ 3) * (w 2 * (T * n ^ 3)) :=
            valuation_pair_product_le w (valuation_pair_product_le w le_rfl hG) hR
        _ ≤ 1 * (T * n ^ 3) * (w 2 * (T * n ^ 3)) := mul_le_mul' (mul_le_mul' h1 le_rfl) le_rfl
        _ = w 2 * T ^ 2 * n ^ 6 := by
            simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]
    · rw [map_pow]
      calc _ ≤ (w 2 * (T * n ^ 3)) ^ 2 := pow_le_pow_left' hR 2
        _ ≤ (1 * (T * n ^ 3)) * (w 2 * (T * n ^ 3)) := by
            rw [sq]; exact mul_le_mul' (mul_le_mul' h1 le_rfl) le_rfl
        _ = w 2 * T ^ 2 * n ^ 6 := by
            simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]
  have hThreeEight : w (b 3 ^ 8 - b 2 ^ 8) ≤ n ^ 8 := Valuation.map_sub_le _ (hAux3 3 8) (hAux3 2 8)
  have hQ : w (2 * m768693 D δ b 2 * b 0 ^ 8 -
      2 * ζ ^ 3 * (4 * δ ζ - ζ ^ 5) * m768693 D δ b 2 * b 0 ^ 8 +
      (ζ ^ 2 * (4 * δ ζ - ζ ^ 5) ^ 2 + 2 * ζ ^ 7 * (4 * δ ζ - ζ ^ 5)) * (b 0 ^ 9 * derivativeBracket D b 1 3) +
      2 * ζ ^ 4 * (derivativeBracket D b 1 3 * b 0 * (b 3 ^ 8 - b 2 ^ 8)) -
      2 * ζ ^ 4 * (b 2 ^ 8 * b 3 * derivativeBracket D b 0 1)) ≤ w 2 * (T * n ^ 11) := by
    refine Valuation.map_sub_le _ (Valuation.map_add_le _ (Valuation.map_add_le _
      (Valuation.map_sub_le _ ?_ ?_) ?_) ?_) ?_
    · exact (valuation_pair_product_le w (valuation_pair_product_le w le_rfl (hmi 2)) (hAux3 0 8)).trans
        (le_of_eq (by simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]))
    · exact (valuation_pair_product_le w (valuation_pair_product_le w (valuation_pair_product_le w
        (valuation_pair_product_le w le_rfl (hz 3).le) hs1) (hmi 2)) (hAux3 0 8)).trans
        (le_of_eq (by simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc,
          mul_left_comm]))
    · have hf : w (ζ ^ 2 * (4 * δ ζ - ζ ^ 5) ^ 2 + 2 * ζ ^ 7 * (4 * δ ζ - ζ ^ 5)) ≤ w 2 :=
        Valuation.map_add_le _ ((valuation_pair_product_le w (hz 2).le hSqrtLe4).trans (le_of_eq (one_mul _)))
          ((valuation_pair_product_le w (valuation_pair_product_le w le_rfl (hz 7).le) hs1).trans
            (le_of_eq (by rw [mul_one, mul_one])))
      exact (valuation_pair_product_le w hf (valuation_pair_product_le w (hAux3 0 9) (hLabelBound 1 3))).trans
        (le_of_eq (by simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]))
    · exact (valuation_pair_product_le w (valuation_pair_product_le w le_rfl (hz 4).le) (valuation_pair_product_le w
        (valuation_pair_product_le w (hLabelBound 1 3) (hle 0)) hThreeEight)).trans
        (le_of_eq (by simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc,
          mul_left_comm]))
    · exact (valuation_pair_product_le w (valuation_pair_product_le w le_rfl (hz 4).le) (valuation_pair_product_le w
        (valuation_pair_product_le w (hAux3 2 8) (hle 3)) (hLabelBound 0 1))).trans
        (le_of_eq (by simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc,
          mul_left_comm]))
  refine valuation_quotient_scale_bound w (k := 13) hn (by rw [map_pow, h2]) ?_
  refine Valuation.map_add_le _ ?_ ?_
  · exact (valuation_pair_product_le w (hLabelBound 1 3) hQ).trans (le_of_eq (by
      simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]))
  · exact (valuation_pair_product_le w (hAux3 0 7) hGBound4).trans (le_of_eq (by
      rw [mul_comm (n ^ 7), mul_assoc (w 2 * T ^ 2), ← pow_add]))

theorem selection_derivative_quotient_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ) (z : K) (hz : z ^ 8 = -1)
    (hk : w (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5) ≤ w 2) (b : Fin 4 → F) (hn : n746359 w b ≠ 0) :
    (w (b 0) = n746359 w b → w (firstChartExpression D δ (reorderCoordinates (algebraMap K F z) 2 b) - algebraMap K F z ^ 4 * firstChartExpression D δ b) * n746359 w b ≤
      w 2 * max (f670928 D w b) (normalizedCubicMinorSup D w δ b) ^ 2) ∧
    (b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8 → w (b 2) = n746359 w b →
      w (secondChartExpression D δ (reorderCoordinates (algebraMap K F z) 2 b) - algebraMap K F z ^ 4 * secondChartExpression D δ b) * n746359 w b ≤
        w 2 * max (f670928 D w b) (normalizedCubicMinorSup D w δ b) ^ 2) := by
  have hζ : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  exact ⟨fun h0 => frame_derivative_quotient_estimate D w δ hw hap _ hζ (derivative_scaled_coordinate D z) hk b hn h0,
    fun hE h2 => selection_derivative_product_bound D w δ hw hap _ hζ (derivative_scaled_coordinate D z) hk b hE hn h2⟩

theorem selection_derivative_error_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (z : K) (x : F) : D (algebraMap K F z * x) = algebraMap K F z * D x := by
  rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul]

theorem frame_derivative_error_comparison {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (z : K) (b : Fin 4 → F) :
    m768693 D δ ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] 0 =
      -algebraMap K F z * m768693 D δ b 0 +
        algebraMap K F z ^ 5 * b 2 * (b 1 * D (b 3) - b 3 * D (b 1)) +
        (b 2 * (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5) +
          4 * (δ (algebraMap K F z * b 2) - algebraMap K F z * δ (b 2) -
            b 2 * δ (algebraMap K F z))) * (b 1 * D (b 3) - b 3 * D (b 1)) := by
  simp only [m768693, deletedRowDerivativeMinor, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply]
  simp [Fin.succAbove]
  ring

theorem selection_error_comparison {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (z : K) (b : Fin 4 → F) :
    m768693 D δ ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] 2 =
      -algebraMap K F z *
          (m768693 D δ b 2 + algebraMap K F z ^ 4 * b 0 * (b 1 * D (b 3) - b 3 * D (b 1))) +
        -((b 0 * (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5) +
          4 * (δ (algebraMap K F z * b 0) - algebraMap K F z * δ (b 0) -
            b 0 * δ (algebraMap K F z))) * (b 1 * D (b 3) - b 3 * D (b 1))) := by
  simp only [m768693, deletedRowDerivativeMinor, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply]
  simp [Fin.succAbove]
  ring

theorem three_term_differential_identity {F : Type} [Field F] (z b1 b2 first_index_card_le_two_pow_T d1 d2 d3 m0 eps e : F)
    (hz : z ^ 8 = -1) :
    (-z * m0 + z ^ 5 * b2 * (b1 * d3 - first_index_card_le_two_pow_T * d1) + (b2 * eps + 4 * e) * (b1 * d3 - first_index_card_le_two_pow_T * d1)) ^ 2
    + first_index_card_le_two_pow_T * (z * b2) * (first_index_card_le_two_pow_T * d1 - b1 * d3) * (z * b2 * d1 - b1 * (z * d2)) =
      z ^ 7 * (z ^ 11 * (
        m0 ^ 2 + b1 * b2 * (b1 * d3 - first_index_card_le_two_pow_T * d1) * (b2 * d3 - first_index_card_le_two_pow_T * d2)) +
        2 * (z ^ 11 * (-(z ^ 4 * b2 * (b1 * d3 - first_index_card_le_two_pow_T * d1) * m0) - b1 * b2 * (b1 * d3 -
        first_index_card_le_two_pow_T * d1) * (b2 * d3 - first_index_card_le_two_pow_T * d2))) - z * (((b2 * eps + 4 * e) * (b1 * d3 -
        first_index_card_le_two_pow_T * d1)) * (2 * (-z * m0 + z ^ 5 * b2 * (b1 * d3 - first_index_card_le_two_pow_T * d1)) + (b2 * eps +
        4 * e) * (b1 * d3 - first_index_card_le_two_pow_T * d1)))) := by
  linear_combination (
    b1 ^ 2*b2 ^ 2*d3 ^ 2*eps ^ 2 + 2*b1 ^ 2*b2 ^ 2*d3 ^ 2*eps*z ^ 5 +
    b1 ^ 2*b2 ^ 2*d3 ^ 2*z ^ 10 - b1 ^ 2*b2*first_index_card_le_two_pow_T*d2*d3*z ^ 10 + b1 ^ 2*b2*first_index_card_le_two_pow_T*d2*d3*z ^ 2 +
    8*b1 ^ 2*b2*d3 ^ 2*e*eps + 8*b1 ^ 2*b2*d3 ^ 2*e*z ^ 5 + 16*b1 ^ 2*d3 ^ 2*e ^ 2 -
    2*b1*b2 ^ 2*first_index_card_le_two_pow_T*d1*d3*eps ^ 2 - 4*b1*b2 ^ 2*first_index_card_le_two_pow_T*d1*d3*eps*z ^ 5 - b1*b2 ^ 2*first_index_card_le_two_pow_T*d1*d3*z ^ 10 -
    b1*b2 ^ 2*first_index_card_le_two_pow_T*d1*d3*z ^ 2 + b1*b2*first_index_card_le_two_pow_T ^ 2*d1*d2*z ^ 10 - b1*b2*first_index_card_le_two_pow_T ^ 2*d1*d2*z ^ 2 -
    16*b1*b2*first_index_card_le_two_pow_T*d1*d3*e*eps - 16*b1*b2*first_index_card_le_two_pow_T*d1*d3*e*z ^ 5 - 2*b1*b2*d3*eps*m0*z +
    2*b1*b2*d3*m0*z ^ 14 - 2*b1*b2*d3*m0*z ^ 6 - 32*b1*first_index_card_le_two_pow_T*d1*d3*e ^ 2 - 8*b1*d3*e*m0*z +
    b2 ^ 2*first_index_card_le_two_pow_T ^ 2*d1 ^ 2*eps ^ 2 + 2*b2 ^ 2*first_index_card_le_two_pow_T ^ 2*d1 ^ 2*eps*z ^ 5 + b2 ^ 2*first_index_card_le_two_pow_T ^ 2*d1 ^ 2*z ^ 2
    + 8*b2*first_index_card_le_two_pow_T ^ 2*d1 ^ 2*e*eps + 8*b2*first_index_card_le_two_pow_T ^ 2*d1 ^ 2*e*z ^ 5 + 2*b2*first_index_card_le_two_pow_T*d1*eps*m0*z -
    2*b2*first_index_card_le_two_pow_T*d1*m0*z ^ 14 + 2*b2*first_index_card_le_two_pow_T*d1*m0*z ^ 6 + 16*first_index_card_le_two_pow_T ^ 2*d1 ^ 2*e ^ 2 + 8*first_index_card_le_two_pow_T*d1*e*m0*z -
    m0 ^ 2*z ^ 10 + m0 ^ 2*z ^ 2) * hz

theorem scaled_three_term_identity {F : Type} [Field F] (z prodB b1 b2 first_index_card_le_two_pow_T d0 d1 d3 rho_inv_mul_rho eps e : F)
    (hz : z ^ 8 = -1) (hE : prodB ^ 8 + first_index_card_le_two_pow_T ^ 8 = b1 ^ 8 + b2 ^ 8) :
    (z * prodB) ^ 7 * (-z * (rho_inv_mul_rho + z ^ 4 * prodB * (b1 * d3 - first_index_card_le_two_pow_T * d1)) + -((prodB * eps +
    4 * e) * (b1 * d3 - first_index_card_le_two_pow_T * d1))) ^ 2 + (first_index_card_le_two_pow_T * d1 - b1 * d3) * ((z * b2) ^ 8 * b1 * (z * prodB * d3
    - first_index_card_le_two_pow_T * (z * d0)) + ((z * prodB) ^ 8 - first_index_card_le_two_pow_T ^ 8) * (z * prodB) * (first_index_card_le_two_pow_T * d1 - b1 * d3)) =
      z ^ 14 * (z ^ 11 * (
        prodB ^ 7 * rho_inv_mul_rho ^ 2 + (b1 * d3 - first_index_card_le_two_pow_T * d1) * (b2 ^ 8 * first_index_card_le_two_pow_T * (prodB * d1 - b1 * d0) + (prodB ^ 8 -
        b1 ^ 8) * prodB * (b1 * d3 - first_index_card_le_two_pow_T * d1))) +
        2 * (z ^ 11 * (z ^ 4 * prodB ^ 8 * (b1 * d3 - first_index_card_le_two_pow_T * d1) * rho_inv_mul_rho - (prodB ^ 8 -
        b1 ^ 8) * prodB * (b1 * d3 - first_index_card_le_two_pow_T * d1) ^ 2 - b2 ^ 8 * first_index_card_le_two_pow_T * (prodB * d1 - b1 * d0) * (b1 * d3 -
        first_index_card_le_two_pow_T * d1))) - z * prodB ^ 7 * (-((prodB * eps + 4 * e) * (b1 * d3 - first_index_card_le_two_pow_T * d1)) * (2 * (-z * (rho_inv_mul_rho
        + z ^ 4 * prodB * (b1 * d3 - first_index_card_le_two_pow_T * d1))) + -((prodB * eps + 4 * e) * (b1 * d3 - first_index_card_le_two_pow_T * d1))))) := by
  linear_combination (
    -z*(-prodB ^ 9*b1 ^ 2*d3 ^ 2*eps ^ 2*z ^ 6 - 2*prodB ^ 9*b1 ^ 2*d3 ^ 2*eps*z ^ 11 -
    prodB ^ 9*b1 ^ 2*d3 ^ 2*z ^ 16 - prodB ^ 9*b1 ^ 2*d3 ^ 2 + 2*prodB ^ 9*b1*first_index_card_le_two_pow_T*d1*d3*eps ^ 2*z ^ 6 +
    4*prodB ^ 9*b1*first_index_card_le_two_pow_T*d1*d3*eps*z ^ 11 + 2*prodB ^ 9*b1*first_index_card_le_two_pow_T*d1*d3*z ^ 16 + 2*prodB ^ 9*b1*first_index_card_le_two_pow_T*d1*d3 -
    prodB ^ 9*first_index_card_le_two_pow_T ^ 2*d1 ^ 2*eps ^ 2*z ^ 6 - 2*prodB ^ 9*first_index_card_le_two_pow_T ^ 2*d1 ^ 2*eps*z ^ 11 -
    prodB ^ 9*first_index_card_le_two_pow_T ^ 2*d1 ^ 2*z ^ 16 - prodB ^ 9*first_index_card_le_two_pow_T ^ 2*d1 ^ 2 - 8*prodB ^ 8*b1 ^ 2*d3 ^ 2*e*eps*z ^ 6 -
    8*prodB ^ 8*b1 ^ 2*d3 ^ 2*e*z ^ 11 + 16*prodB ^ 8*b1*first_index_card_le_two_pow_T*d1*d3*e*eps*z ^ 6 +
    16*prodB ^ 8*b1*first_index_card_le_two_pow_T*d1*d3*e*z ^ 11 - 2*prodB ^ 8*b1*d3*eps*rho_inv_mul_rho*z ^ 7 + 2*prodB ^ 8*b1*d3*rho_inv_mul_rho*z ^ 20 -
    2*prodB ^ 8*b1*d3*rho_inv_mul_rho*z ^ 12 - 8*prodB ^ 8*first_index_card_le_two_pow_T ^ 2*d1 ^ 2*e*eps*z ^ 6 -
    8*prodB ^ 8*first_index_card_le_two_pow_T ^ 2*d1 ^ 2*e*z ^ 11 + 2*prodB ^ 8*first_index_card_le_two_pow_T*d1*eps*rho_inv_mul_rho*z ^ 7 - 2*prodB ^ 8*first_index_card_le_two_pow_T*d1*rho_inv_mul_rho*z ^ 20 +
    2*prodB ^ 8*first_index_card_le_two_pow_T*d1*rho_inv_mul_rho*z ^ 12 - 16*prodB ^ 7*b1 ^ 2*d3 ^ 2*e ^ 2*z ^ 6 +
    32*prodB ^ 7*b1*first_index_card_le_two_pow_T*d1*d3*e ^ 2*z ^ 6 - 8*prodB ^ 7*b1*d3*e*rho_inv_mul_rho*z ^ 7 -
    16*prodB ^ 7*first_index_card_le_two_pow_T ^ 2*d1 ^ 2*e ^ 2*z ^ 6 + 8*prodB ^ 7*first_index_card_le_two_pow_T*d1*e*rho_inv_mul_rho*z ^ 7 + prodB ^ 7*rho_inv_mul_rho ^ 2*z ^ 16 -
    prodB ^ 7*rho_inv_mul_rho ^ 2*z ^ 8 + prodB*b1 ^ 10*d3 ^ 2*z ^ 16 - prodB*b1 ^ 10*d3 ^ 2*z ^ 8 + prodB*b1 ^ 10*d3 ^ 2
    - 2*prodB*b1 ^ 9*first_index_card_le_two_pow_T*d1*d3*z ^ 16 + 2*prodB*b1 ^ 9*first_index_card_le_two_pow_T*d1*d3*z ^ 8 - 2*prodB*b1 ^ 9*first_index_card_le_two_pow_T*d1*d3 +
    prodB*b1 ^ 8*first_index_card_le_two_pow_T ^ 2*d1 ^ 2*z ^ 16 - prodB*b1 ^ 8*first_index_card_le_two_pow_T ^ 2*d1 ^ 2*z ^ 8 + prodB*b1 ^ 8*first_index_card_le_two_pow_T ^ 2*d1 ^ 2 +
    prodB*b1 ^ 2*b2 ^ 8*d3 ^ 2 - prodB*b1*b2 ^ 8*first_index_card_le_two_pow_T*d1*d3*z ^ 16 + prodB*b1*b2 ^ 8*first_index_card_le_two_pow_T*d1*d3*z ^ 8 -
    2*prodB*b1*b2 ^ 8*first_index_card_le_two_pow_T*d1*d3 + prodB*b2 ^ 8*first_index_card_le_two_pow_T ^ 2*d1 ^ 2*z ^ 16 - prodB*b2 ^ 8*first_index_card_le_two_pow_T ^ 2*d1 ^ 2*z ^ 8 +
    prodB*b2 ^ 8*first_index_card_le_two_pow_T ^ 2*d1 ^ 2 + b1 ^ 2*b2 ^ 8*first_index_card_le_two_pow_T*d0*d3*z ^ 16 - b1 ^ 2*b2 ^ 8*first_index_card_le_two_pow_T*d0*d3*z ^ 8 -
    b1*b2 ^ 8*first_index_card_le_two_pow_T ^ 2*d0*d1*z ^ 16 + b1*b2 ^ 8*first_index_card_le_two_pow_T ^ 2*d0*d1*z ^ 8)) * hz +
    (-prodB*z*(b1*d3 - first_index_card_le_two_pow_T*d1) ^ 2) * hE

theorem valuation_two_term_sum_le {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {A B : Γ}
    (hx : w x ≤ A) (hy : w y ≤ B) : w (x * y) ≤ A * B := by
  rw [map_mul]; exact mul_le_mul' hx hy

theorem valuation_three_term_error_le {F : Type} [Field F] (w : Valuation F Γ) {z b1 b2 p q m0 eps e : F}
    {n T : Γ} (hz : w z = 1) (h1 : w b1 ≤ n) (hb2 : w b2 ≤ n) (hp : w p ≤ T * n ^ 2)
    (hq : w q ≤ T * n ^ 2) (hm : w m0 ≤ T * n ^ 3) (hε : w eps ≤ w 2) (he : w e ≤ w 2 * n)
    (h2 : w 2 ≤ 1) :
    w (
      2 * (z ^ 11 * (-(z ^ 4 * b2 * p * m0) - b1 * b2 * p * q)) - z * (((b2 * eps +
      4 * e) * p) * (2 * (-z * m0 + z ^ 5 * b2 * p) + (b2 * eps + 4 * e) * p))) ≤
      w 2 * T ^ 2 * n ^ 6 := by
  have hSizeBound18 : ∀ k : ℕ, w (z ^ k) = 1 := fun k => by rw [map_pow, hz, one_pow]
  have h4 : w (4 : F) ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' h2 h2
  have hr : w (b2 * eps + 4 * e) ≤ w 2 * n := by
    refine Valuation.map_add_le _ ?_ ?_
    · rw [map_mul, mul_comm (w 2)]; exact mul_le_mul' hb2 hε
    · rw [map_mul]; exact le_trans (mul_le_of_le_one_left' h4) he
  have hE : w ((b2 * eps + 4 * e) * p) ≤ w 2 * T * n ^ 3 := by
    calc _ ≤ w 2 * n * (T * n ^ 2) := valuation_two_term_sum_le w hr hp
      _ = w 2 * T * n ^ 3 := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
  have hM : w (-z * m0 + z ^ 5 * b2 * p) ≤ T * n ^ 3 := by
    refine Valuation.map_add_le _ ?_ ?_
    · rw [map_mul, Valuation.map_neg, hz, one_mul]; exact hm
    · rw [map_mul, map_mul, hSizeBound18, one_mul]
      calc _ ≤ n * (T * n ^ 2) := mul_le_mul' hb2 hp
        _ = T * n ^ 3 := by
            simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
  have hS : w (2 * (-z * m0 + z ^ 5 * b2 * p) + (b2 * eps + 4 * e) * p) ≤ T * n ^ 3 := by
    refine Valuation.map_add_le _ ?_ ?_
    · rw [map_mul]; exact le_trans (mul_le_of_le_one_left' h2) hM
    · calc _ ≤ w 2 * T * n ^ 3 := hE
        _ ≤ T * n ^ 3 := by rw [mul_assoc]; exact mul_le_of_le_one_left' h2
  refine Valuation.map_sub_le _ ?_ ?_
  · rw [map_mul, mul_assoc (w 2)]
    refine mul_le_mul' le_rfl ?_
    rw [map_mul, hSizeBound18, one_mul]
    refine Valuation.map_sub_le _ ?_ ?_
    · rw [Valuation.map_neg, map_mul, map_mul, map_mul, hSizeBound18, one_mul]
      calc _ ≤ n * (T * n ^ 2) * (T * n ^ 3) := mul_le_mul' (mul_le_mul' hb2 hp) hm
        _ = T ^ 2 * n ^ 6 := by
            simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
    · rw [map_mul, map_mul, map_mul]
      calc _ ≤ n * n * (T * n ^ 2) * (T * n ^ 2) :=
            mul_le_mul' (mul_le_mul' (mul_le_mul' h1 hb2) hp) hq
        _ = T ^ 2 * n ^ 6 := by
            simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
  · rw [map_mul, hz, one_mul]
    calc _ ≤ w 2 * T * n ^ 3 * (T * n ^ 3) := valuation_two_term_sum_le w hE hS
      _ = w 2 * T ^ 2 * n ^ 6 := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]

theorem valuation_scaled_three_term_le {F : Type} [Field F] (w : Valuation F Γ)
    {z prodB b1 b2 first_index_card_le_two_pow_T p r rho_inv_mul_rho eps e : F} {n T : Γ} (hz : w z = 1) (h0 : w prodB ≤ n) (h1 : w b1 ≤ n)
    (hb2 : w b2 ≤ n) (h3 : w first_index_card_le_two_pow_T ≤ n) (hp : w p ≤ T * n ^ 2) (hr : w r ≤ T * n ^ 2)
    (hm : w rho_inv_mul_rho ≤ T * n ^ 3) (hε : w eps ≤ w 2) (he : w e ≤ w 2 * n) (h2 : w 2 ≤ 1) :
    w (
      2 * (z ^ 11 * (z ^ 4 * prodB ^ 8 * p * rho_inv_mul_rho - (prodB ^ 8 - b1 ^ 8) * prodB * p ^ 2 -
      b2 ^ 8 * first_index_card_le_two_pow_T * r * p)) - z * prodB ^ 7 * (-((prodB * eps + 4 * e) * p) * (2 * (-z * (rho_inv_mul_rho +
      z ^ 4 * prodB * p)) + -((prodB * eps + 4 * e) * p)))) ≤
      w 2 * T ^ 2 * n ^ 13 := by
  have hSizeBound18 : ∀ k : ℕ, w (z ^ k) = 1 := fun k => by rw [map_pow, hz, one_pow]
  have hAux3 : ∀ {x : F} (k : ℕ), w x ≤ n → w (x ^ k) ≤ n ^ k := fun k hx => by
    rw [map_pow]; exact pow_le_pow_left' hx k
  have h4 : w (4 : F) ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' h2 h2
  have hrSq : w (prodB * eps + 4 * e) ≤ w 2 * n := by
    refine Valuation.map_add_le _ ?_ ?_
    · rw [map_mul, mul_comm (w 2)]; exact mul_le_mul' h0 hε
    · rw [map_mul]; exact le_trans (mul_le_of_le_one_left' h4) he
  have hE : w (-((prodB * eps + 4 * e) * p)) ≤ w 2 * T * n ^ 3 := by
    rw [Valuation.map_neg]
    calc _ ≤ w 2 * n * (T * n ^ 2) := valuation_two_term_sum_le w hrSq hp
      _ = w 2 * T * n ^ 3 := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
  have hM : w (2 * (-z * (rho_inv_mul_rho + z ^ 4 * prodB * p))) ≤ T * n ^ 3 := by
    rw [map_mul]
    refine le_trans (mul_le_of_le_one_left' h2) ?_
    rw [map_mul, Valuation.map_neg, hz, one_mul]
    refine Valuation.map_add_le _ hm ?_
    rw [map_mul, map_mul, hSizeBound18, one_mul]
    calc _ ≤ n * (T * n ^ 2) := mul_le_mul' h0 hp
      _ = T * n ^ 3 := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
  have hS : w (2 * (-z * (rho_inv_mul_rho + z ^ 4 * prodB * p)) + -((prodB * eps + 4 * e) * p)) ≤ T * n ^ 3 := by
    refine Valuation.map_add_le _ hM ?_
    calc _ ≤ w 2 * T * n ^ 3 := hE
      _ ≤ T * n ^ 3 := by rw [mul_assoc]; exact mul_le_of_le_one_left' h2
  refine Valuation.map_sub_le _ ?_ ?_
  · rw [map_mul, mul_assoc (w 2)]
    refine mul_le_mul' le_rfl ?_
    rw [map_mul, hSizeBound18, one_mul]
    refine Valuation.map_sub_le _ (Valuation.map_sub_le _ ?_ ?_) ?_
    · rw [map_mul, map_mul, map_mul, hSizeBound18, one_mul]
      calc _ ≤ n ^ 8 * (T * n ^ 2) * (T * n ^ 3) := mul_le_mul' (mul_le_mul' (hAux3 8 h0) hp) hm
        _ = T ^ 2 * n ^ 13 := by
            simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
    · have hbe : w (prodB ^ 8 - b1 ^ 8) ≤ n ^ 8 := Valuation.map_sub_le _ (hAux3 8 h0) (hAux3 8 h1)
      rw [map_mul, map_mul, map_pow w p]
      calc _ ≤ n ^ 8 * n * (T * n ^ 2) ^ 2 :=
            mul_le_mul' (mul_le_mul' hbe h0) (pow_le_pow_left' hp 2)
        _ = T ^ 2 * n ^ 13 := by
            simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
    · rw [map_mul, map_mul, map_mul]
      calc _ ≤ n ^ 8 * n * (T * n ^ 2) * (T * n ^ 2) :=
            mul_le_mul' (mul_le_mul' (mul_le_mul' (hAux3 8 hb2) h3) hr) hp
        _ = T ^ 2 * n ^ 13 := by
            simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
  · rw [map_mul, map_mul, hz, one_mul]
    calc _ ≤ n ^ 7 * (w 2 * T * n ^ 3 * (T * n ^ 3)) :=
          mul_le_mul' (hAux3 7 h0) (valuation_two_term_sum_le w hE hS)
      _ = w 2 * T ^ 2 * n ^ 13 := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]

theorem derivative_three_term_error_le {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ) (z : K) (hz : z ^ 8 = -1)
    (hk : w (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5) ≤ w 2) (b : Fin 4 → F) (hn : n746359 w b ≠ 0) :
    (w (b 0) = n746359 w b → w (firstChartExpression D δ ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] - algebraMap K F z ^ 11 * firstChartExpression D δ b) * n746359 w b ≤
      w 2 * max (f670928 D w b) (normalizedCubicMinorSup D w δ b) ^ 2) ∧
    (b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8 → w (b 2) = n746359 w b →
      w (secondChartExpression D δ ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] - algebraMap K F z ^ 11 * secondChartExpression D δ b) * n746359 w b ≤
        w 2 * max (f670928 D w b) (normalizedCubicMinorSup D w δ b) ^ 2) := by
  have hZetaPowEight : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hValNe : w (algebraMap K F z) = 1 := valuation_root_of_unity w hZetaPowEight
  have hZero : algebraMap K F z ≠ 0 := by
    intro h; rw [h, map_zero] at hValNe; exact zero_ne_one hValNe
  have h2 : w 2 ≤ 1 := hw.le
  have hb : ∀ i, w (b i) ≤ n746359 w b := valuation_quartic_sum_bound w b
  have hP : ∀ i j, w (derivativeBracket D b i j) ≤ max (f670928 D w b) (normalizedCubicMinorSup D w δ b) * n746359 w b ^ 2 := fun i j =>
    le_trans (quartic_sum_derivative_bound D w b hn i j) (mul_le_mul' (le_max_left _ _) le_rfl)
  have hM : ∀ k, w (m768693 D δ b k) ≤ max (f670928 D w b) (normalizedCubicMinorSup D w δ b) * n746359 w b ^ 3 := fun k =>
    le_trans (quartic_difference_derivative_bound D w δ b hn k) (mul_le_mul' (le_max_right _ _) le_rfl)
  have he : ∀ i, w (δ (algebraMap K F z * b i) - algebraMap K F z * δ (b i) -
      b i * δ (algebraMap K F z)) ≤ w 2 * n746359 w b := by
    intro i
    have h := hap.mul (algebraMap K F z) (b i)
    simp only [Nat.cast_ofNat] at h
    rw [hValNe, one_mul] at h
    exact le_trans h (mul_le_mul' le_rfl (hb i))
  constructor
  · intro h0
    have hNonneg6 : b 0 ≠ 0 := by
      intro h; rw [h, map_zero] at h0; exact hn h0.symm
    have hA : firstChartExpression D δ ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] *
        (algebraMap K F z * b 0) ^ 7 =
        (-(algebraMap K F z) * m768693 D δ b 0 + (algebraMap K F z) ^ 5 * b 2 * (b 1 * D (b 3) -
        b 3 * D (b 1)) + (b 2 * (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5) +
        4 * (δ (algebraMap K F z * b 2) - algebraMap K F z * δ (b 2) -
        b 2 * δ (algebraMap K F z))) * (b 1 * D (b 3) - b 3 * D (b 1))) ^ 2 +
        b 3 * ((algebraMap K F z) * b 2) * (b 3 * D (b 1) -
        b 1 * D (b 3)) * ((algebraMap K F z) * b 2 * D (b 1) -
        b 1 * ((algebraMap K F z) * D (b 2))) := by
      simp only [firstChartExpression, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      rw [div_mul_cancel₀ _ (pow_ne_zero 7 (mul_ne_zero hZero hNonneg6)), frame_derivative_error_comparison]
      simp only [derivativeBracket, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, selection_derivative_error_bound]
    have hB : firstChartExpression D δ b * b 0 ^ 7 =
        m768693 D δ b 0 ^ 2 + b 1 * b 2 * (b 1 * D (b 3) - b 3 * D (b 1)) *
          (b 2 * D (b 3) - b 3 * D (b 2)) := by
      unfold firstChartExpression derivativeBracket; exact div_mul_cancel₀ _ (pow_ne_zero 7 hNonneg6)
    have auxiliaryBlockCompatibility := three_term_differential_identity (algebraMap K F z) (b 1) (b 2) (b 3) (D (b 1)) (D (b 2))
      (D (b 3)) (m768693 D δ b 0) (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5)
      (δ (algebraMap K F z * b 2) - algebraMap K F z * δ (b 2) - b 2 * δ (algebraMap K F z)) hZetaPowEight
    have hY : firstChartExpression D δ ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] -
        algebraMap K F z ^ 11 * firstChartExpression D δ b = (
        2 * ((algebraMap K F z) ^ 11 * (-((algebraMap K F z) ^ 4 * b 2 * derivativeBracket D b 1 3 * m768693 D δ b 0)
        - b 1 * b 2 * derivativeBracket D b 1 3 * derivativeBracket D b 2 3)) -
        (algebraMap K F z) * (((b 2 * (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5) +
        4 * (δ (algebraMap K F z * b 2) - algebraMap K F z * δ (b 2) -
        b 2 * δ (algebraMap K F z))) * derivativeBracket D b 1 3) * (2 * (-(algebraMap K F z) * m768693 D δ b 0 +
        (algebraMap K F z) ^ 5 * b 2 * derivativeBracket D b 1 3) + (b 2 * (4 * δ (algebraMap K F z) -
        algebraMap K F z ^ 5) + 4 * (δ (algebraMap K F z * b 2) - algebraMap K F z * δ (b 2) -
        b 2 * δ (algebraMap K F z))) * derivativeBracket D b 1 3))) / b 0 ^ 7 := by
      rw [eq_div_iff (pow_ne_zero 7 hNonneg6)]
      refine mul_left_cancel₀ (pow_ne_zero 7 hZero) ?_
      simp only [derivativeBracket]
      linear_combination hA + auxiliaryBlockCompatibility - algebraMap K F z ^ 18 * hB
    rw [hY]
    have hBounded3 := valuation_three_term_error_le w hValNe (hb 1) (hb 2) (hP 1 3) (hP 2 3) (hM 0) hk (he 2) h2
    have e1 : w (b 0 ^ 7) = n746359 w b ^ (6 + 1) := by rw [map_pow, h0]
    simpa using valuation_difference_of_powers_le w (k := 1) hn e1 hBounded3
  · intro hE h2b
    have hb2 : b 2 ≠ 0 := by
      intro h; rw [h, map_zero] at h2b; exact hn h2b.symm
    have hA : secondChartExpression D δ ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] *
        (algebraMap K F z * b 2) ^ 14 =
        ((algebraMap K F z) * b 0) ^ 7 * (-(algebraMap K F z) * (m768693 D δ b 2 +
        (algebraMap K F z) ^ 4 * b 0 * (b 1 * D (b 3) - b 3 * D (b 1))) +
        -((b 0 * (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5) +
        4 * (δ (algebraMap K F z * b 0) - algebraMap K F z * δ (b 0) -
        b 0 * δ (algebraMap K F z))) * (b 1 * D (b 3) - b 3 * D (b 1)))) ^ 2 + (b 3 * D (b 1) -
        b 1 * D (b 3)) * (((algebraMap K F z) * b 2) ^ 8 * b 1 * ((algebraMap K F z) * b 0 * D (b 3)
        - b 3 * ((algebraMap K F z) * D (b 0))) + (((algebraMap K F z) * b 0) ^ 8 -
        b 3 ^ 8) * ((algebraMap K F z) * b 0) * (b 3 * D (b 1) - b 1 * D (b 3))) := by
      simp only [secondChartExpression, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      rw [div_mul_cancel₀ _ (pow_ne_zero 14 (mul_ne_zero hZero hb2)), selection_error_comparison]
      simp only [derivativeBracket, octicDifference, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, selection_derivative_error_bound]
    have hB : secondChartExpression D δ b * b 2 ^ 14 =
        b 0 ^ 7 * m768693 D δ b 2 ^ 2 + (b 1 * D (b 3) - b 3 * D (b 1)) *
          (b 2 ^ 8 * b 3 * (b 0 * D (b 1) - b 1 * D (b 0)) +
            (b 0 ^ 8 - b 1 ^ 8) * b 0 * (b 1 * D (b 3) - b 3 * D (b 1))) := by
      unfold secondChartExpression derivativeBracket octicDifference; exact div_mul_cancel₀ _ (pow_ne_zero 14 hb2)
    have auxiliaryBlockCompatibility := scaled_three_term_identity (algebraMap K F z) (b 0) (b 1) (b 2) (b 3) (D (b 0)) (D (b 1))
      (D (b 3)) (m768693 D δ b 2) (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5)
      (δ (algebraMap K F z * b 0) - algebraMap K F z * δ (b 0) - b 0 * δ (algebraMap K F z)) hZetaPowEight hE
    have hY : secondChartExpression D δ ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] -
        algebraMap K F z ^ 11 * secondChartExpression D δ b = (
        2 * ((algebraMap K F z) ^ 11 * ((algebraMap K F z) ^ 4 * b 0 ^ 8 * derivativeBracket D b 1 3 * m768693 D δ b 2
        - (b 0 ^ 8 - b 1 ^ 8) * b 0 * derivativeBracket D b 1 3 ^ 2 - b 2 ^ 8 * b 3 * derivativeBracket D b 0 1 * derivativeBracket D b 1 3))
        - (algebraMap K F z) * b 0 ^ 7 * (-((b 0 * (4 * δ (algebraMap K F z) -
        algebraMap K F z ^ 5) + 4 * (δ (algebraMap K F z * b 0) - algebraMap K F z * δ (b 0) -
        b 0 * δ (algebraMap K F z))) * derivativeBracket D b 1 3) * (2 * (-(algebraMap K F z) * (m768693 D δ b 2 +
        (algebraMap K F z) ^ 4 * b 0 * derivativeBracket D b 1 3)) + -((b 0 * (4 * δ (algebraMap K F z) -
        algebraMap K F z ^ 5) + 4 * (δ (algebraMap K F z * b 0) - algebraMap K F z * δ (b 0) -
        b 0 * δ (algebraMap K F z))) * derivativeBracket D b 1 3)))) / b 2 ^ 14 := by
      rw [eq_div_iff (pow_ne_zero 14 hb2)]
      refine mul_left_cancel₀ (pow_ne_zero 14 hZero) ?_
      simp only [derivativeBracket]
      linear_combination hA + auxiliaryBlockCompatibility - algebraMap K F z ^ 25 * hB
    rw [hY]
    have hBounded3 := valuation_scaled_three_term_le w hValNe (hb 0) (hb 1) (hb 2) (hb 3) (hP 1 3) (hP 0 1) (hM 2) hk
      (he 0) h2
    have e1 : w (b 2 ^ 14) = n746359 w b ^ (13 + 1) := by rw [map_pow, h2b]
    simpa using valuation_difference_of_powers_le w (k := 1) hn e1 hBounded3

theorem derivative_scaled_three_term_le {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a y : Fin 4 → F) (k : Fin 4) :
    deletedRowDerivativeMinor D a y k = y (k.succAbove 0) * derivativeBracket D a (k.succAbove 1) (k.succAbove 2)
      - y (k.succAbove 1) * derivativeBracket D a (k.succAbove 0) (k.succAbove 2)
      + y (k.succAbove 2) * derivativeBracket D a (k.succAbove 0) (k.succAbove 1) := by
  simp only [deletedRowDerivativeMinor, derivativeBracket, Matrix.det_fin_three, Matrix.of_apply]
  simp
  ring

theorem valuation_pos_of_ne_zero2 {F : Type} [Field F] (w : Valuation F Γ) (x : F) (h : x ^ 8 = -1) :
    w x = 1 := by
  have : w x ^ 8 = 1 := by rw [← map_pow, h, Valuation.map_neg, map_one]
  exact ((pow_eq_one_iff).mp this).resolve_right (by norm_num)

theorem sup_le_of_perm_comparison {ι : Type} [Fintype ι] (f g : ι → Γ) (σ : Equiv.Perm ι)
    (h : ∀ i, f i = g (σ i)) : Finset.univ.sup f = Finset.univ.sup g := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => by rw [h i]; exact Finset.le_sup (f := g) (Finset.mem_univ _)
  · refine Finset.sup_le fun i _ => ?_
    have := h (σ.symm i)
    rw [Equiv.apply_symm_apply] at this
    rw [← this]
    exact Finset.le_sup (f := f) (Finset.mem_univ _)

theorem valuation_delta_frame_error_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1)
    (hap : IsApproximateDerivation2 2 w δ) (ζ : F) (hζ : w ζ = 1) (h4 : w (4 * δ ζ) ≤ 1) (x : F) :
    w (4 * (δ (ζ * x) - ζ * δ x)) ≤ w x := by
  have e := hap.mul ζ x
  rw [show 4 * (δ (ζ * x) - ζ * δ x) = 4 * (δ (ζ * x) - ζ * δ x - x * δ ζ) + x * (4 * δ ζ) by
    ring]
  have hFourth4 : w 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mul_le_one' hw.le hw.le
  apply Valuation.map_add_le
  · rw [map_mul, hζ, one_mul] at *
    calc w 4 * w (δ (ζ * x) - ζ * δ x - x * δ ζ) ≤ 1 * (1 * w x) :=
          mul_le_mul' hFourth4 (e.trans (mul_le_mul_left hw.le _))
      _ = w x := by rw [one_mul, one_mul]
  · rw [map_mul]
    exact (mul_le_mul_right h4 _).trans (by rw [mul_one])

theorem frame_derivative_perm_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b c u : Fin 4 → F) (σ : Equiv.Perm (Fin 4))
    (hu : ∀ i, w (u i) = 1) (hD : ∀ i x, D (u i * x) = u i * D x)
    (hc : ∀ i, c i = u i * b (σ i)) :
    n746359 w c = n746359 w b ∧ f670928 D w c = f670928 D w b ∧ ∀ i j, w (derivativeBracket D c i j) = w (derivativeBracket D b (σ i) (σ j)) := by
  have hLabelBound : ∀ i j, w (derivativeBracket D c i j) = w (derivativeBracket D b (σ i) (σ j)) := by
    intro i j
    have : derivativeBracket D c i j = u i * u j * derivativeBracket D b (σ i) (σ j) := by simp only [derivativeBracket, hc, hD]; ring
    rw [this, map_mul, map_mul, hu, hu, one_mul, one_mul]
  have hnA : n746359 w c = n746359 w b := by
    unfold n746359
    exact sup_le_of_perm_comparison _ _ σ fun i => by rw [hc, map_mul, hu, one_mul]
  refine ⟨hnA, ?_, hLabelBound⟩
  unfold f670928
  rw [hnA]
  congr 1
  exact sup_le_of_perm_comparison _ _ (Equiv.prodCongr σ σ) fun q => hLabelBound q.1 q.2

theorem selection_derivative_perm_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b c u : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) (hn : n746359 w b ≠ 0) (hu : ∀ i, w (u i) = 1)
    (hD : ∀ i x, D (u i * x) = u i * D x) (hc : ∀ i, c i = u i * b (σ i))
    (ht : ∀ i, w (4 * (δ (c i) - u i * δ (b (σ i)))) ≤ w (b (σ i)))
    (hAux : ∀ k, ∃ (k' : Fin 4) (v : F), w v = 1 ∧
      deletedRowDerivativeMinor D c (fun i => u i * δ (b (σ i))) k = v * deletedRowDerivativeMinor D b (δ ∘ b) k') :
    normalizedCubicMinorSup D w δ c ≤ max (f670928 D w b) (normalizedCubicMinorSup D w δ b) := by
  obtain ⟨hnA, -, hLabelBound⟩ := frame_derivative_perm_bound D w b c u σ hu hD hc
  have hN2 : n746359 w b ^ 2 ≠ 0 := pow_ne_zero _ hn
  have hNCubeLe : n746359 w b ^ 3 ≠ 0 := pow_ne_zero _ hn
  have hComboLe : ∀ i j, w (derivativeBracket D c i j) ≤ f670928 D w b * n746359 w b ^ 2 := by
    intro i j
    rw [hLabelBound, f670928, div_mul_cancel₀ _ hN2]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D b q.1 q.2))
      (Finset.mem_univ (σ i, σ j))
  have hbIntegrable : ∀ i, w (b i) ≤ n746359 w b := fun i =>
    Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
  have hMLe8 : ∀ k', w (m768693 D δ b k') ≤ normalizedCubicMinorSup D w δ b * n746359 w b ^ 3 := by
    intro k'
    have : normalizedCubicMinor D w δ b k' ≤ normalizedCubicMinorSup D w δ b := Finset.le_sup (f := normalizedCubicMinor D w δ b) (Finset.mem_univ k')
    calc w (m768693 D δ b k') = normalizedCubicMinor D w δ b k' * n746359 w b ^ 3 := by rw [normalizedCubicMinor, div_mul_cancel₀ _ hNCubeLe]
      _ ≤ _ := mul_le_mul_left this _
  unfold normalizedCubicMinorSup
  refine Finset.sup_le fun k _ => ?_
  rw [normalizedCubicMinor, hnA]
  refine div_le_of_le_mul₀ zero_le zero_le ?_
  have hsplit : m768693 D δ c k = 4 * deletedRowDerivativeMinor D c (fun i => u i * δ (b (σ i))) k +
      (4 * (δ (c (k.succAbove 0)) - u (k.succAbove 0) * δ (b (σ (k.succAbove 0))))
          * derivativeBracket D c (k.succAbove 1) (k.succAbove 2)
        - 4 * (δ (c (k.succAbove 1)) - u (k.succAbove 1) * δ (b (σ (k.succAbove 1))))
          * derivativeBracket D c (k.succAbove 0) (k.succAbove 2)
        + 4 * (δ (c (k.succAbove 2)) - u (k.succAbove 2) * δ (b (σ (k.succAbove 2))))
          * derivativeBracket D c (k.succAbove 0) (k.succAbove 1)) := by
    simp only [m768693, derivative_scaled_three_term_le, Function.comp_apply]
    ring
  obtain ⟨k', v, hWitness, hk'⟩ := hAux k
  rw [hsplit]
  apply Valuation.map_add_le
  · rw [hk', show (4 : F) * (v * deletedRowDerivativeMinor D b (δ ∘ b) k') = v * m768693 D δ b k' by rw [m768693]; ring,
      map_mul, hWitness, one_mul]
    exact (hMLe8 k').trans (mul_le_mul_left (le_max_right _ _) _)
  · have hPointwise : ∀ i j l, w (4 * (δ (c i) - u i * δ (b (σ i))) * derivativeBracket D c j l) ≤
        max (f670928 D w b) (normalizedCubicMinorSup D w δ b) * n746359 w b ^ 3 := by
      intro i j l
      rw [map_mul]
      calc w (4 * (δ (c i) - u i * δ (b (σ i)))) * w (derivativeBracket D c j l)
            ≤ n746359 w b * (f670928 D w b * n746359 w b ^ 2) := mul_le_mul' ((ht i).trans (hbIntegrable _)) (hComboLe j l)
        _ = f670928 D w b * n746359 w b ^ 3 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ _ := mul_le_mul_left (le_max_left _ _) _
    exact Valuation.map_add_le _ (Valuation.map_sub_le _ (hPointwise _ _ _) (hPointwise _ _ _)) (hPointwise _ _ _)

theorem frame_error_perm_comparison {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ) (z : K) (hz : z ^ 8 = -1)
    (hk : w (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5) ≤ w 2) (b : Fin 4 → F) (hn : n746359 w b ≠ 0) :
    f670928 D w (reorderCoordinates (algebraMap K F z) 2 b) = f670928 D w b ∧ normalizedCubicMinorSup D w δ (reorderCoordinates (algebraMap K F z) 2 b) ≤ max (f670928 D w b) (normalizedCubicMinorSup D w δ b) ∧
    f670928 D w ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] = f670928 D w b ∧ normalizedCubicMinorSup D w δ ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] ≤ max (f670928 D w b) (normalizedCubicMinorSup D w δ b) := by
  have hz8 : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hζ1 : w (algebraMap K F z) = 1 := valuation_pos_of_ne_zero2 w _ hz8
  have hDerivAlg : ∀ x, D (algebraMap K F z * x) = algebraMap K F z * D x := by
    intro x
    rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul]
  have h4 : w (4 * δ (algebraMap K F z)) ≤ 1 := by
    rw [show 4 * δ (algebraMap K F z) = (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5)
      + algebraMap K F z ^ 5 by ring]
    apply Valuation.map_add_le
    · exact hk.trans hw.le
    · rw [map_pow, hζ1, one_pow]
  have hDegreeLe := valuation_delta_frame_error_bound w δ hw hap _ hζ1 h4
  have hu1 : ∀ i, w (![1, algebraMap K F z, 1, algebraMap K F z] i) = 1 := by
    intro i; fin_cases i <;> simp [hζ1]
  have hu2 : ∀ i, w (![algebraMap K F z, 1, algebraMap K F z, 1] i) = 1 := by
    intro i; fin_cases i <;> simp [hζ1]
  have hD1 : ∀ i x, D (![1, algebraMap K F z, 1, algebraMap K F z] i * x) =
      ![1, algebraMap K F z, 1, algebraMap K F z] i * D x := by
    intro i x; fin_cases i <;> simp [hDerivAlg]
  have hBoundD : ∀ i x, D (![algebraMap K F z, 1, algebraMap K F z, 1] i * x) =
      ![algebraMap K F z, 1, algebraMap K F z, 1] i * D x := by
    intro i x; fin_cases i <;> simp [hDerivAlg]
  have hc1 : ∀ i, reorderCoordinates (algebraMap K F z) 2 b i =
      ![1, algebraMap K F z, 1, algebraMap K F z] i * b (Equiv.swap 1 3 i) := by
    intro i; fin_cases i <;> simp [reorderCoordinates, Equiv.swap_apply_of_ne_of_ne]
  have hcBound3 : ∀ i, ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] i =
      ![algebraMap K F z, 1, algebraMap K F z, 1] i * b (Equiv.swap 1 3 i) := by
    intro i; fin_cases i <;> simp [Equiv.swap_apply_of_ne_of_ne]
  have hsa : Fin.succAbove (1 : Fin 4) 0 = 0 ∧ Fin.succAbove (1 : Fin 4) 1 = 2 ∧
      Fin.succAbove (1 : Fin 4) 2 = 3 ∧ Fin.succAbove (2 : Fin 4) 0 = 0 ∧
      Fin.succAbove (2 : Fin 4) 1 = 1 ∧ Fin.succAbove (2 : Fin 4) 2 = 3 ∧
      Fin.succAbove (3 : Fin 4) 0 = 0 ∧ Fin.succAbove (3 : Fin 4) 1 = 1 ∧
      Fin.succAbove (3 : Fin 4) 2 = 2 := by decide
  obtain ⟨-, hMaxLeDeg, -⟩ := frame_derivative_perm_bound D w b _ _ _ hu1 hD1 hc1
  obtain ⟨-, hEVal, -⟩ := frame_derivative_perm_bound D w b _ _ _ hu2 hBoundD hcBound3
  refine ⟨hMaxLeDeg, ?_, hEVal, ?_⟩
  · refine selection_derivative_perm_bound D w δ b _ _ _ hn hu1 hD1 hc1 ?_ ?_
    · intro i; rw [hc1]; fin_cases i <;> simp <;> simpa using hDegreeLe _
    · intro k
      refine ⟨Equiv.swap 1 3 k, ?_⟩
      fin_cases k
      · refine ⟨-algebraMap K F z ^ 2, by simp [hζ1], ?_⟩
        simp [derivative_scaled_three_term_le, derivativeBracket, reorderCoordinates, hDerivAlg, Equiv.swap_apply_of_ne_of_ne, hsa]
        ring
      · refine ⟨-algebraMap K F z, by simp [hζ1], ?_⟩
        simp [derivative_scaled_three_term_le, derivativeBracket, reorderCoordinates, hDerivAlg, Equiv.swap_apply_of_ne_of_ne, hsa]
        ring
      · refine ⟨-algebraMap K F z ^ 2, by simp [hζ1], ?_⟩
        simp [derivative_scaled_three_term_le, derivativeBracket, reorderCoordinates, hDerivAlg, Equiv.swap_apply_of_ne_of_ne, hsa]
        ring
      · refine ⟨-algebraMap K F z, by simp [hζ1], ?_⟩
        simp [derivative_scaled_three_term_le, derivativeBracket, reorderCoordinates, hDerivAlg, Equiv.swap_apply_of_ne_of_ne, hsa]
        ring
  · refine selection_derivative_perm_bound D w δ b _ _ _ hn hu2 hBoundD hcBound3 ?_ ?_
    · intro i; rw [hcBound3]; fin_cases i <;> simp <;> simpa using hDegreeLe _
    · intro k
      refine ⟨Equiv.swap 1 3 k, ?_⟩
      fin_cases k
      · refine ⟨-algebraMap K F z, by simp [hζ1], ?_⟩
        simp [derivative_scaled_three_term_le, derivativeBracket,  hDerivAlg, Equiv.swap_apply_of_ne_of_ne, hsa]
        ring
      · refine ⟨-algebraMap K F z ^ 2, by simp [hζ1], ?_⟩
        simp [derivative_scaled_three_term_le, derivativeBracket,  hDerivAlg, Equiv.swap_apply_of_ne_of_ne, hsa]
        ring
      · refine ⟨-algebraMap K F z, by simp [hζ1], ?_⟩
        simp [derivative_scaled_three_term_le, derivativeBracket,  hDerivAlg, Equiv.swap_apply_of_ne_of_ne, hsa]
        ring
      · refine ⟨-algebraMap K F z ^ 2, by simp [hζ1], ?_⟩
        simp [derivative_scaled_three_term_le, derivativeBracket,  hDerivAlg, Equiv.swap_apply_of_ne_of_ne, hsa]
        ring

theorem sup_comp_equiv2 {α : Type} [Fintype α] (e : α ≃ α) (f : α → Γ) :
    Finset.univ.sup (fun x => f (e x)) = Finset.univ.sup f := by
  apply le_antisymm
  · exact Finset.sup_le fun x _ => Finset.le_sup (f := f) (Finset.mem_univ (e x))
  · refine Finset.sup_le fun x _ => ?_
    have h := Finset.le_sup (f := fun x => f (e x)) (Finset.mem_univ (e.symm x))
    simpa using h

theorem frame_size_equiv_invariant {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b c : Fin 4 → F) (σ : Equiv.Perm (Fin 4))
    (hb : ∀ i, b i = c (σ i)) (hm : ∀ k, w (m768693 D δ b k) = w (m768693 D δ c (σ k))) :
    n746359 w b = n746359 w c ∧ f670928 D w b = f670928 D w c ∧ normalizedCubicMinorSup D w δ b = normalizedCubicMinorSup D w δ c := by
  have hn : n746359 w b = n746359 w c := by
    unfold n746359
    simp only [hb]
    exact sup_comp_equiv2 σ (fun i => w (c i))
  refine ⟨hn, ?_, ?_⟩
  · unfold f670928
    rw [hn]
    congr 1
    simp only [derivativeBracket, hb]
    exact sup_comp_equiv2 (σ.prodCongr σ) (fun q => w (derivativeBracket D c q.1 q.2))
  · unfold normalizedCubicMinorSup normalizedCubicMinor
    simp only [hm, hn]
    exact sup_comp_equiv2 σ (fun k => w (m768693 D δ c k) / n746359 w c ^ 3)

theorem differential_size_equiv_invariant {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b c : Fin 4 → F) (k l : Fin 4)
    (h : deletedRowDerivativeMinor D b (δ ∘ b) k = deletedRowDerivativeMinor D c (δ ∘ c) l ∨ deletedRowDerivativeMinor D b (δ ∘ b) k = -deletedRowDerivativeMinor D c (δ ∘ c) l) :
    w (m768693 D δ b k) = w (m768693 D δ c l) := by
  rcases h with h | h <;> simp [m768693, h]

theorem swap_middle_frame_size {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b c : Fin 4 → F) (σ : Equiv.Perm (Fin 4))
    (hb : ∀ i, b i = c (σ i))
    (hm : ∀ k, deletedRowDerivativeMinor D b (δ ∘ b) k = deletedRowDerivativeMinor D c (δ ∘ c) (σ k) ∨
      deletedRowDerivativeMinor D b (δ ∘ b) k = -deletedRowDerivativeMinor D c (δ ∘ c) (σ k)) :
    n746359 w b = n746359 w c ∧ f670928 D w b = f670928 D w c ∧ normalizedCubicMinorSup D w δ b = normalizedCubicMinorSup D w δ c :=
  frame_size_equiv_invariant D w δ b c σ hb fun k => differential_size_equiv_invariant D w δ b c k (σ k) (hm k)

theorem swap_middle_frame_error {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) :
    (∀ k, n746359 w (kleinFourPermute k c) = n746359 w c ∧ f670928 D w (kleinFourPermute k c) = f670928 D w c ∧
      normalizedCubicMinorSup D w δ (kleinFourPermute k c) = normalizedCubicMinorSup D w δ c) ∧
    n746359 w (swapMiddle c) = n746359 w c ∧ f670928 D w (swapMiddle c) = f670928 D w c ∧
      normalizedCubicMinorSup D w δ (swapMiddle c) = normalizedCubicMinorSup D w δ c := by
  refine ⟨fun k => ?_, ?_⟩
  · fin_cases k
    · simp [kleinFourPermute]
    · refine swap_middle_frame_size D w δ _ c ⟨![1, 0, 3, 2], ![1, 0, 3, 2], by decide, by decide⟩
        (fun i => by fin_cases i <;> rfl) fun k => ?_
      fin_cases k <;>
        first
        | (left; simp [deletedRowDerivativeMinor, Matrix.det_fin_three, kleinFourPermute, swapPairs3, Fin.succAbove] <;> ring1)
        | (right; simp [deletedRowDerivativeMinor, Matrix.det_fin_three, kleinFourPermute, swapPairs3, Fin.succAbove] <;> ring1)
    · refine swap_middle_frame_size D w δ _ c ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩
        (fun i => by fin_cases i <;> rfl) fun k => ?_
      fin_cases k <;>
        first
        | (left; simp [deletedRowDerivativeMinor, Matrix.det_fin_three, kleinFourPermute, swapPairs3, Fin.succAbove] <;> ring1)
        | (right; simp [minor, Matrix.det_fin_three, kleinFourPermute, swapPairs3, Fin.succAbove] <;> ring1)
    · refine swap_middle_frame_size D w δ _ c ⟨![3, 2, 1, 0], ![3, 2, 1, 0], by decide, by decide⟩
        (fun i => by fin_cases i <;> rfl) fun k => ?_
      fin_cases k <;>
        first
        | (left; simp [deletedRowDerivativeMinor, Matrix.det_fin_three, kleinFourPermute, swapPairs3, Fin.succAbove] <;> ring1)
        | (right; simp [deletedRowDerivativeMinor, Matrix.det_fin_three, kleinFourPermute, swapPairs3, Fin.succAbove] <;> ring1)
  · refine swap_middle_frame_size D w δ _ c ⟨![0, 2, 1, 3], ![0, 2, 1, 3], by decide, by decide⟩
      (fun i => by fin_cases i <;> rfl) fun k => ?_
    fin_cases k <;>
      first
      | (left; simp [deletedRowDerivativeMinor, Matrix.det_fin_three, swapMiddle, Fin.succAbove] <;> ring1)
      | (right; simp [deletedRowDerivativeMinor, Matrix.det_fin_three, swapMiddle, Fin.succAbove] <;> ring1)

theorem swap_middle_involutive {F : Type} (b : Fin 4 → F) : swapMiddle (swapMiddle b) = b := by
  funext i; fin_cases i <;> rfl

theorem swap_middle_octic_eq {F : Type} [Field F] (b : Fin 4 → F)
    (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    swapMiddle b 0 ^ 8 + swapMiddle b 3 ^ 8 =
      swapMiddle b 1 ^ 8 + swapMiddle b 2 ^ 8 := by
  simp only [swapMiddle]; simp; linear_combination hE


theorem swap_middle_bound_of_translation (hR : DyadicOcticApproximationBounds) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1)
    (hap : IsApproximateDerivation2 2 w δ) (b : Fin 4 → F) (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (hb : ∀ i, b i ≠ 0) (h3 : ∀ i j, i ≠ j → max (w (b i)) (w (b j)) = n746359 w b) :
    selectionDifferentialSize D w δ b 1 (differentialSize D w δ b) (n746359 w b) (w 2 * max (f670928 D w b) (normalizedCubicMinorSup D w δ b) ^ 2) ∧
    selectionDifferentialSize D w δ (swapMiddle b) 1 (differentialSize D w δ b) (n746359 w b) (w 2 * max (f670928 D w b) (normalizedCubicMinorSup D w δ b) ^ 2) := by
  obtain ⟨hnA, hep, hjm⟩ := (swap_middle_frame_error D w δ b).2
  have hn : n746359 w b ≠ 0 := by
    intro h
    have k := valuation_quartic_sum_bound w b 0
    rw [h] at k
    exact hb 0 ((Valuation.zero_iff w).mp (le_antisymm k zero_le'))
  have hEPrime := swap_middle_octic_eq b hE
  have hImp02 : w (b 0) = n746359 w b → w (b 2) = n746359 w b →
      w (secondChartExpression D δ b - firstChartExpression D δ b) * n746359 w b ≤ w 2 * max (f670928 D w b) (normalizedCubicMinorSup D w δ b) ^ 2 := by
    intro h0 h2
    rw [Valuation.map_sub_swap]
    exact quartic_error_bound_of_translation hR D w δ hw hap b hE hn h0 h2
  have hImp01 : w (b 0) = n746359 w b → w (b 1) = n746359 w b →
      w (secondChartExpression D δ (swapMiddle b) - firstChartExpression D δ b) * n746359 w b ≤
        w 2 * max (f670928 D w b) (normalizedCubicMinorSup D w δ b) ^ 2 := by
    intro h0 h1
    have k := quartic_error_bound_of_translation hR D w δ hw hap (swapMiddle b) hEPrime (by rwa [hnA])
      (by rw [hnA]; exact h0) (by rw [hnA]; exact h1)
    rw [hnA, hep, hjm, swap_middle_derivative_identity, Valuation.map_sub_swap] at k
    exact k
  have hImp12 : w (b 1) = n746359 w b → w (b 2) = n746359 w b →
      w (secondChartExpression D δ (swapMiddle b) - secondChartExpression D δ b) * n746359 w b ≤
        w 2 * max (f670928 D w b) (normalizedCubicMinorSup D w δ b) ^ 2 :=
    fun h1 h2 => quartic_bound_after_middle_swap hR D w δ hw hap b hE hn (hb 0) h1 h2
  have hF : ∀ x : F, w (x - x) * n746359 w b ≤ w 2 * max (f670928 D w b) (normalizedCubicMinorSup D w δ b) ^ 2 := by
    intro x; rw [sub_self, map_zero, zero_mul]; exact zero_le'
  unfold selectionDifferentialSize differentialSize
  rw [show (![b 0, b 2, b 1, b 3] : Fin 4 → F) = swapMiddle b from rfl, hnA,
    swap_middle_derivative_identity, swap_middle_involutive]
  simp only [one_mul]
  by_cases h0 : w (b 0) = n746359 w b
  · rw [if_pos h0]
    exact ⟨⟨fun _ => hF _, fun h2 => hImp02 h0 h2, fun h1 => hImp01 h0 h1⟩,
      ⟨fun _ => hF _, fun h1 => hImp01 h0 h1, fun h2 => hImp02 h0 h2⟩⟩
  · rw [if_neg h0]
    by_cases h2 : w (b 2) = n746359 w b
    · rw [if_pos h2]
      exact ⟨⟨fun h => absurd h h0, fun _ => hF _, fun h1 => hImp12 h1 h2⟩,
        ⟨fun h => absurd h h0, fun h1 => hImp12 h1 h2, fun _ => hF _⟩⟩
    · rw [if_neg h2]
      exact ⟨⟨fun h => absurd h h0, fun h => absurd h h2, fun _ => hF _⟩,
        ⟨fun h => absurd h h0, fun _ => hF _, fun h => absurd h h2⟩⟩

theorem valuation_four_term_bound {F : Type} [Field F] (w : Valuation F Γ) {x y z u : F} {n c : Γ}
    (hu : w u = 1) (h1 : w (x - u * y) * n ≤ c) (h2 : w (y - z) * n ≤ c) :
    w (x - u * z) * n ≤ c := by
  have e : x - u * z = (x - u * y) - u * (z - y) := by ring
  rw [e]
  refine valuation_pow_difference_scaled w h1 ?_
  rw [map_mul, hu, one_mul, Valuation.map_sub_swap]
  exact h2

theorem valuation_four_term_error_bound {F : Type} [Field F] (w : Valuation F Γ) {x y z u : F} {n c : Γ}
    (h1 : w (x - y) * n ≤ c) (h2 : w (y - u * z) * n ≤ c) : w (x - u * z) * n ≤ c := by
  have e : x - u * z = (x - y) - (u * z - y) := by ring
  rw [e]
  refine valuation_pow_difference_scaled w h1 ?_
  rw [Valuation.map_sub_swap]
  exact h2

theorem four_term_bound_of_translation (hR : DyadicOcticApproximationBounds) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (hw : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ) (b c : Fin 4 → F) (u : F) (hu : w u = 1)
    (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (hb : ∀ i, b i ≠ 0)
    (h3 : ∀ i j, i ≠ j → max (w (b i)) (w (b j)) = n746359 w b)
    (hComponent : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hc0 : c 0 ≠ 0) (hnc : n746359 w c = n746359 w b)
    (e0 : w (c 0) = w (b 0)) (e1 : w (c 1) = w (b 3)) (e2 : w (c 2) = w (b 2))
    (hT : max (f670928 D w c) (normalizedCubicMinorSup D w δ c) ≤ max (f670928 D w b) (normalizedCubicMinorSup D w δ b))
    (hA : w (b 0) = n746359 w b →
      w (firstChartExpression D δ c - u * firstChartExpression D δ b) * n746359 w b ≤ w 2 * max (f670928 D w b) (normalizedCubicMinorSup D w δ b) ^ 2)
    (hB : w (b 2) = n746359 w b →
      w (secondChartExpression D δ c - u * secondChartExpression D δ b) * n746359 w b ≤ w 2 * max (f670928 D w b) (normalizedCubicMinorSup D w δ b) ^ 2) :
    selectionDifferentialSize D w δ c u (differentialSize D w δ b) (n746359 w b) (w 2 * max (f670928 D w b) (normalizedCubicMinorSup D w δ b) ^ 2) := by
  have hn : n746359 w b ≠ 0 := fun h =>
    hb 0 ((Valuation.zero_iff w).mp (le_antisymm (h ▸ valuation_quartic_sum_bound w b 0) zero_le'))
  have hCountBound : w 2 * max (f670928 D w c) (normalizedCubicMinorSup D w δ c) ^ 2 ≤ w 2 * max (f670928 D w b) (normalizedCubicMinorSup D w δ b) ^ 2 :=
    mul_le_mul' le_rfl (pow_le_pow_left' hT 2)
  obtain ⟨-, hsn, hse, hsj⟩ := swap_middle_frame_error D w δ c
  have s0 : swapMiddle c 0 = c 0 := by simp [swapMiddle]
  have s2 : swapMiddle c 2 = c 1 := by simp [swapMiddle]
  have hSpecialized : swapMiddle c 0 ^ 8 + swapMiddle c 3 ^ 8 =
      swapMiddle c 1 ^ 8 + swapMiddle c 2 ^ 8 := by
    simp only [swapMiddle, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    linear_combination hComponent
  refine ⟨fun h0 => ?_, fun h2 => ?_, fun h1 => ?_⟩
  · rw [hnc, e0] at h0
    have hF : differentialSize D w δ b = firstChartExpression D δ b := by unfold differentialSize; rw [if_pos h0]
    rw [hF]
    exact hA h0
  · rw [hnc, e2] at h2
    by_cases h0 : w (b 0) = n746359 w b
    · have hF : differentialSize D w δ b = firstChartExpression D δ b := by unfold differentialSize; rw [if_pos h0]
      rw [hF]
      refine valuation_four_term_bound w hu (hB h2) ?_
      rw [Valuation.map_sub_swap]
      exact quartic_error_bound_of_translation hR D w δ hw hap b                  hE hn h0 h2
    · have hF : differentialSize D w δ b = secondChartExpression D δ b := by unfold differentialSize; rw [if_neg h0, if_pos h2]
      rw [hF]
      exact hB h2
  · rw [hnc, e1] at h1
    by_cases h0 : w (b 0) = n746359 w b
    · have hF : differentialSize D w δ b = firstChartExpression D δ b := by unfold differentialSize; rw [if_pos h0]
      rw [hF]
      have k := quartic_error_bound_of_translation hR D w δ hw hap                (swapMiddle c) hSpecialized
        (by rw [hsn, hnc]; exact hn) (by rw [s0,       hsn, hnc, e0]; exact h0)
        (by rw [s2, hsn, hnc, e1]; exact h1)
      rw [swap_middle_derivative_identity, hsn, hse, hsj, hnc]             at k
      refine valuation_four_term_error_bound w ?_ (hA h0)
      rw [Valuation.map_sub_swap]
      exact le_trans k hCountBound
    · have hx : ∀ i : Fin 4, i ≠ 0 → w (b i) = n746359 w b := fun i hi => by
        have h := h3 0 i (Ne.symm hi)
        rcases max_choice (w (b 0)) (w (b i)) with hm | hm
        · rw [hm] at h; exact absurd h h0
        · rw [hm] at h; exact h
      have h2 := hx 2 (by decide)
      have hF : differentialSize D w δ b = secondChartExpression D δ b := by unfold differentialSize; rw [if_neg h0, if_pos h2]
      rw [hF]
      have k := quartic_bound_after_middle_swap hR D w δ hw hap c hComponent (by rw [hnc]; exact hn) hc0
        (by rw [e1, hnc]; exact h1) (by rw [e2, hnc]; exact h2)
      rw [hnc] at k
      exact valuation_four_term_error_bound w (le_trans k hCountBound) (hB h2)

theorem four_term_error_of_translation (hR : DyadicOcticApproximationBounds) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1)
    (hap : IsApproximateDerivation2 2 w δ) (z : K) (hz : z ^ 8 = -1) (hk : w (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5) ≤ w 2)
    (b : Fin 4 → F) (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (hb : ∀ i, b i ≠ 0)
    (h3 : ∀ i j, i ≠ j → max (w (b i)) (w (b j)) = n746359 w b) :
    selectionDifferentialSize D w δ (reorderCoordinates (algebraMap K F z) 2 b) (algebraMap K F z ^ 4) (differentialSize D w δ b) (n746359 w b)
      (w 2 * max (f670928 D w b) (normalizedCubicMinorSup D w δ b) ^ 2) ∧
    selectionDifferentialSize D w δ ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] (algebraMap K F z ^ 11) (differentialSize D w δ b) (n746359 w b)
      (w 2 * max (f670928 D w b) (normalizedCubicMinorSup D w δ b) ^ 2) := by
  have hζ : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hw1 := valuation_root_of_unity w hζ
  have hZeta : algebraMap K F z ≠ 0 := fun h => by rw [h, map_zero] at hw1; exact zero_ne_one hw1
  have hn : n746359 w b ≠ 0 := fun h =>
    hb 0 ((Valuation.zero_iff w).mp (le_antisymm (h ▸ valuation_quartic_sum_bound w b 0) zero_le'))
  have huFourth : w (algebraMap K F z ^ 4) = 1 := by rw [map_pow, hw1, one_pow]
  have hz11 : w (algebraMap K F z ^ 11) = 1 := by rw [map_pow, hw1, one_pow]
  obtain ⟨hD1, hBoundD⟩ := selection_derivative_quotient_bound D w δ hw hap z hz hk b hn
  obtain ⟨hEBound, hTwoLeE⟩ := derivative_three_term_error_le D w δ hw hap z hz hk b hn
  obtain ⟨hOneLeF, hNormSq, hB9, hPartition3⟩ := frame_error_perm_comparison D w δ hw hap z hz hk b hn
  refine ⟨four_term_bound_of_translation hR D w δ hw hap b _ _ huFourth hE hb h3 ?_ ?_ ?_ ?_ ?_ ?_
      (by rw [hOneLeF]; exact max_le (le_max_left _ _) hNormSq) hD1 (hBoundD hE),
    four_term_bound_of_translation hR D w δ hw hap b _ _ hz11 hE hb h3 ?_ ?_ ?_ ?_ ?_ ?_
      (by rw [hB9]; exact max_le (le_max_left _ _) hPartition3) hEBound (hTwoLeE hE)⟩
  · simp only [reorderCoordinates, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    linear_combination hE + (b 1 ^ 8 - b 3 ^ 8) * hζ
  · simpa [reorderCoordinates] using hb 0
  · simp [n746359, sup_fin_four_eq_max, reorderCoordinates, hw1, max_comm, max_left_comm]
  · simp [reorderCoordinates]
  · simp [reorderCoordinates, hw1]
  · simp [reorderCoordinates]
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    linear_combination -hE + (b 0 ^ 8 - b 2 ^ 8) * hζ
  · simpa using mul_ne_zero hZeta (hb 0)
  · simp [n746359, sup_fin_four_eq_max, hw1, max_comm, max_left_comm]
  · simp [hw1]
  · simp
  · simp [hw1]

theorem valuation_octic_coordinate_estimate {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (hE : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (h0 : w (c 0) ≠ n746359 w c)
    (h2 : w (c 2) ≠ n746359 w c) : w (c 1) = n746359 w c := by
  by_contra h1
  have relativeMass := lt_of_le_of_ne (valuation_quartic_sum_bound w c 0) h0
  have l1 := lt_of_le_of_ne (valuation_quartic_sum_bound w c 1) h1
  have routing_lower_bound := lt_of_le_of_ne (valuation_quartic_sum_bound w c 2) h2
  have routing_index_count_le_two_pow_T : ¬ w (c 3) < n746359 w c := fun routing_index_count_le_two_pow_T => by
    have e : n746359 w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) :=
      sup_fin_four_eq_max (b := fun i => w (c i))
    have h : n746359 w c < n746359 w c := by
      calc n746359 w c = _ := e
        _ < n746359 w c := max_lt (max_lt relativeMass l1) (max_lt routing_lower_bound routing_index_count_le_two_pow_T)
    exact lt_irrefl _ h
  have h3 := le_antisymm (valuation_quartic_sum_bound w c 3) (not_lt.mp routing_index_count_le_two_pow_T)
  have hlt : w (c 3 ^ 8) < n746359 w c ^ 8 := by
    have e3 : c 3 ^ 8 = (c 1 ^ 8 + c 2 ^ 8) - c 0 ^ 8 := by rw [← hE]; ring
    rw [e3]
    refine Valuation.map_sub_lt _ (Valuation.map_add_lt _ ?_ ?_) ?_
    · rw [map_pow]; exact pow_lt_pow_left₀ l1 zero_le' (by norm_num)
    · rw [map_pow]; exact pow_lt_pow_left₀ routing_lower_bound zero_le' (by norm_num)
    · rw [map_pow]; exact pow_lt_pow_left₀ relativeMass zero_le' (by norm_num)
  rw [map_pow, h3] at hlt
  exact lt_irrefl _ hlt

theorem valuation_scaled_cross_term_bound {F : Type} [Field F] (w : Valuation F Γ) {u g X Y : F} {n B : Γ}
    (hu : w u = 1) (hY : w (Y - u * g) * n ≤ B) (hX : w (X - Y) * n ≤ B) :
    w (g - u⁻¹ * X) * n ≤ B := by
  have hu0 : u ≠ 0 := fun h => by rw [h, map_zero] at hu; exact zero_ne_one hu
  have e : g - u⁻¹ * X = u⁻¹ * ((u * g - Y) - (X - Y)) := by
    rw [show u * g - Y - (X - Y) = u * g - X by ring, mul_sub, ← mul_assoc,
      inv_mul_cancel₀ hu0, one_mul]
  rw [e, map_mul, map_inv₀, hu, inv_one, one_mul]
  exact valuation_pow_difference_scaled w (by rwa [Valuation.map_sub_swap]) hX

theorem valuation_double_product_bound {F : Type} [Field F] (w : Valuation F Γ) (hw : w 2 ≤ 1) {s t : Γ}
    (h : s ≤ t) : w 8 * s ^ 2 ≤ w 2 * t ^ 2 :=
  mul_le_mul' (valuation_double_le_of_two_le_one w hw) (pow_le_pow_left' h 2)

theorem selection_error_dim_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (a b c : Fin 4 → F) (u : F) (hu0 : S.projectedUnitValuation u = 1) (hud : ∀ d, S.w d u = 1)
    (hE : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hc : ∀ i, c i ≠ 0)
    (hnNonneg : n746359 S.projectedUnitValuation c = n746359 S.projectedUnitValuation a) (hnd : ∀ d, n746359 (S.w d) c = n746359 (S.w d) a)
    (hT : max (f670928 D S.projectedUnitValuation c) (normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 c) ≤ max (f670928 D S.projectedUnitValuation a) (normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a))
    (hW : selectionDifferentialSize D S.projectedUnitValuation S.δ0 c u (differentialSize D S.projectedUnitValuation S.δ0 b) (n746359 S.projectedUnitValuation a)
      (S.projectedUnitValuation 2 * max (f670928 D S.projectedUnitValuation a) (normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a) ^ 2)) (d : S.Dir) :
    ∃ H : F, S.w d H * n746359 (S.w d) a = chartBound5 D (S.w d) (S.δ d) c ∧
      S.projectedUnitValuation (differentialSize D S.projectedUnitValuation S.δ0 b - H) * n746359 S.projectedUnitValuation a ≤ S.projectedUnitValuation 2 * max (f670928 D S.projectedUnitValuation a) (normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a) ^ 2 := by
  have hw : S.projectedUnitValuation 2 ≤ 1 := le_of_lt (by simpa using S.small)
  have hnc : n746359 S.projectedUnitValuation c ≠ 0 := by
    intro h
    have h' := valuation_quartic_sum_bound S.projectedUnitValuation c 0
    rw [h] at h'
    exact hc 0 ((Valuation.zero_iff _).mp (le_antisymm h' zero_le'))
  obtain ⟨φ, hφ⟩ := S.compat d
  have hφ' : ∀ x : Fin 4 → F, ∀ i,
      S.projectedUnitValuation (S.δ d (x i) - S.δ0 (x i) - φ * D (x i)) ≤ S.projectedUnitValuation 2 * S.projectedUnitValuation (x i) := fun x i => by
    have h := hφ (x i)
    rwa [Nat.cast_ofNat] at h
  have hTLeSq := valuation_double_product_bound S.projectedUnitValuation hw hT
  refine ⟨u⁻¹ * differentialSize D (S.w d) (S.δ d) c, ?_, ?_⟩
  · rw [differential_size_nonneg, hnd d, map_mul, map_inv₀, hud d, inv_one, one_mul, mul_comm]
  obtain ⟨hA, hB, hC⟩ := hW
  by_cases h0 : S.w d (c 0) = n746359 (S.w d) c
  · have e : differentialSize D (S.w d) (S.δ d) c = firstChartExpression D (S.δ d) c := by unfold differentialSize; rw [if_pos h0]
    have m0 := quartic_dim_le_of_bound S c d 0 h0
    rw [e]
    refine valuation_scaled_cross_term_bound S.projectedUnitValuation hu0 (hA m0) ?_
    have h := quartic_differential_product_bound D S.projectedUnitValuation S.δ0 (S.δ d) φ c hw hnc (hφ'        c) m0
    rw [hnNonneg] at h
    exact le_trans h hTLeSq
  by_cases h2 : S.w d (c 2) = n746359 (S.w d) c
  · have e : differentialSize D (S.w d) (S.δ d) c = secondChartExpression D (S.δ d) c := by
      unfold differentialSize; rw [if_neg h0, if_pos h2]
    have rho_inv_mul_rho := quartic_dim_le_of_bound S c d 2 h2
    rw [e]
    refine valuation_scaled_cross_term_bound S.projectedUnitValuation hu0 (hB rho_inv_mul_rho) ?_
    have h := quartic_differential_form_bound D S.projectedUnitValuation S.δ0 (S.δ d) φ c hw hnc (hφ' c) rho_inv_mul_rho
    rw [hnNonneg] at h
    exact le_trans h hTLeSq
  have h1 := valuation_octic_coordinate_estimate (S.w d) c hE h0 h2
  have e : differentialSize D (S.w d) (S.δ d) c = secondChartExpression D (S.δ d) (swapMiddle c) := by
    unfold differentialSize; rw [if_neg h0, if_neg h2]; rfl
  have m1 := quartic_dim_le_of_bound S c d 1 h1
  rw [e]
  refine valuation_scaled_cross_term_bound S.projectedUnitValuation hu0 (hC m1) ?_
  obtain ⟨-, hSwapSurj, hSwap2_2, hSwap3_2⟩ := swap_middle_frame_error D S.projectedUnitValuation S.δ0 c
  have hSwapNormNe : n746359 S.projectedUnitValuation (swapMiddle c) ≠ 0 := by rw [hSwapSurj]; exact hnc
  have hSwapCoord : S.projectedUnitValuation (swapMiddle c 2) = n746359 S.projectedUnitValuation (swapMiddle c) := by rw [hSwapSurj]; exact m1
  have h := quartic_differential_form_bound D S.projectedUnitValuation S.δ0 (S.δ d) φ (swapMiddle c) hw hSwapNormNe
    (hφ' (swapMiddle c)) hSwapCoord
  rw [hSwapSurj, hSwap2_2, hSwap3_2, hnNonneg] at h
  exact le_trans h hTLeSq

theorem selection_orientation_identity {F : Type} [Field F] (ζ : F) (a : Fin 4 → F) (s : Bool) (hK6 : Fin 4) :
    (∃ k, kleinFourPermute k (selectedColumn a ζ (0, s)) = kleinFourPermute hK6 a) ∧
    (∃ k, kleinFourPermute k (selectedColumn a ζ (1, s)) = swapMiddle (kleinFourPermute hK6 a)) ∧
    ∃ k, kleinFourPermute k (selectedColumn a ζ (2, s)) = reorderCoordinates ζ 2 (kleinFourPermute hK6 a) ∨
      kleinFourPermute k (selectedColumn a ζ (2, s)) = ![ζ * kleinFourPermute hK6 a 0, kleinFourPermute hK6 a 3, ζ * kleinFourPermute hK6 a 2, kleinFourPermute hK6 a 1] := by
  cases s <;> fin_cases hK6
  · refine ⟨⟨0, ?_⟩, ⟨0, ?_⟩, 0, Or.inl ?_⟩ <;> funext i <;> fin_cases i <;>
      simp [kleinFourPermute, selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, swapMiddle]
  · refine ⟨⟨1, ?_⟩, ⟨2, ?_⟩, 3, Or.inr ?_⟩ <;> funext i <;> fin_cases i <;>
      simp [kleinFourPermute, selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, swapMiddle]
  · refine ⟨⟨2, ?_⟩, ⟨1, ?_⟩, 2, Or.inl ?_⟩ <;> funext i <;> fin_cases i <;>
      simp [kleinFourPermute, selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, swapMiddle]
  · refine ⟨⟨3, ?_⟩, ⟨3, ?_⟩, 1, Or.inr ?_⟩ <;> funext i <;> fin_cases i <;>
      simp [kleinFourPermute, selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, swapMiddle]
  · refine ⟨⟨2, ?_⟩, ⟨2, ?_⟩, 2, Or.inl ?_⟩ <;> funext i <;> fin_cases i <;>
      simp [kleinFourPermute, selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, swapMiddle]
  · refine ⟨⟨3, ?_⟩, ⟨0, ?_⟩, 1, Or.inr ?_⟩ <;> funext i <;> fin_cases i <;>
      simp [kleinFourPermute, selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, swapMiddle]
  · refine ⟨⟨0, ?_⟩, ⟨3, ?_⟩, 0, Or.inl ?_⟩ <;> funext i <;> fin_cases i <;>
      simp [kleinFourPermute, selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, swapMiddle]
  · refine ⟨⟨1, ?_⟩, ⟨1, ?_⟩, 3, Or.inr ?_⟩ <;> funext i <;> fin_cases i <;>
      simp [kleinFourPermute, selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, swapMiddle]

theorem exists_reindex_permutation {F : Type} (a : Fin 4 → F) (hK6 : Fin 4) :
    ∃ π : Fin 4 → Fin 4, Function.Injective π ∧ ∀ i, kleinFourPermute hK6 a i = a (π i) := by
  fin_cases hK6
  · exact ⟨![0, 1, 2, 3], by decide, fun i => by fin_cases i <;> rfl⟩
  · exact ⟨![1, 0, 3, 2], by decide, fun i => by fin_cases i <;> rfl⟩
  · exact ⟨![2, 3, 0, 1], by decide, fun i => by fin_cases i <;> rfl⟩
  · exact ⟨![3, 2, 1, 0], by decide, fun i => by fin_cases i <;> rfl⟩

theorem frame_estimate_of_translation (hR : DyadicOcticApproximationBounds) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K)
    (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a)
    (h3 : ∀ i j, i ≠ j → max (S.projectedUnitValuation (a i)) (S.projectedUnitValuation (a j)) = n746359 S.projectedUnitValuation a)
    (q : Fin 3 × Bool) (hK6 : Fin 4) :
    ∃ (c : Fin 4 → F) (m : ℕ), (∃ k, c = kleinFourPermute k (selectedColumn a (algebraMap K F z) q)) ∧
      c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8 ∧ (∀ i, c i ≠ 0) ∧
      (∀ v : Valuation F Γ, n746359 v c = n746359 v a) ∧
      max (f670928 D S.projectedUnitValuation c) (normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 c) ≤ max (f670928 D S.projectedUnitValuation a) (normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a) ∧
      selectionDifferentialSize D S.projectedUnitValuation S.δ0 c (algebraMap K F z ^ m) (differentialSize D S.projectedUnitValuation S.δ0 (kleinFourPermute hK6 a)) (n746359 S.projectedUnitValuation a)
        (S.projectedUnitValuation 2 * max (f670928 D S.projectedUnitValuation a) (normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a) ^ 2) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hZeta : algebraMap K F z ≠ 0 := by
    intro h0; rw [h0] at hζ; norm_num at hζ
  have hw : S.projectedUnitValuation 2 < 1 := by simpa using S.small
  have hap : IsApproximateDerivation2 2 S.projectedUnitValuation S.δ0 := S.alpha_grade_zero_projection
  obtain ⟨π, hπi, hπ⟩ := exists_reindex_permutation a hK6
  set b := kleinFourPermute hK6 a with hbDef
  have hMul3 : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8 := by
    have := hs.eq
    fin_cases hK6 <;> simp [hbDef, kleinFourPermute, swapPairs3] <;>
      first | linear_combination this | linear_combination -this
  have hNonneg6 : ∀ i, b i ≠ 0 := fun i => by rw [hπ i]; exact hs.ne _
  have hG := swap_middle_frame_error D S.projectedUnitValuation S.δ0 a
  obtain ⟨hnb, heAux2, hJ6⟩ := hG.1 hK6
  have hNormEq20 : ∀ v : Valuation F Γ, n746359 v b = n746359 v a := fun v => coordinate_valuation_le_sup v a hK6
  have hBBound : ∀ i j, i ≠ j → max (S.projectedUnitValuation (b i)) (S.projectedUnitValuation (b j)) = n746359 S.projectedUnitValuation b := by
    intro i j hij
    rw [hπ i, hπ j, hnb]
    exact h3 _ _ (hπi.ne hij)
  have hn : n746359 S.projectedUnitValuation b ≠ 0 := by
    intro h0
    have h1 : S.projectedUnitValuation (b 0) ≤ n746359 S.projectedUnitValuation b :=
      Finset.le_sup (f := fun i => S.projectedUnitValuation (b i)) (Finset.mem_univ 0)
    rw [h0, le_zero_iff, Valuation.zero_iff] at h1
    exact hNonneg6 0 h1
  have hBoundAux4 : max (f670928 D S.projectedUnitValuation b) (normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 b) = max (f670928 D S.projectedUnitValuation a) (normalizedCubicMinorSup D S.projectedUnitValuation S.δ0 a) := by
    rw [heAux2, hJ6]
  obtain ⟨i, s⟩ := q
  obtain ⟨⟨k1_2, hkBound5⟩, ⟨k2, hkBound6⟩, ⟨hLower8, hKCube⟩⟩ := selection_orientation_identity (algebraMap K F z) a s hK6
  fin_cases i
  ·
    have hH := (swap_middle_bound_of_translation hR D S.projectedUnitValuation S.δ0 hw hap b hMul3 hNonneg6 hBBound).1
    refine ⟨b, 0, ⟨k1_2, hkBound5.symm⟩, hMul3, hNonneg6, hNormEq20, le_of_eq hBoundAux4, ?_⟩
    rw [pow_zero, ← hnb, ← hBoundAux4]
    exact hH
  ·
    have hH := (swap_middle_bound_of_translation hR D S.projectedUnitValuation S.δ0 hw hap b hMul3 hNonneg6 hBBound).2
    have hG' := swap_middle_frame_error D S.projectedUnitValuation S.δ0 b
    refine ⟨swapMiddle b, 0, ⟨k2, hkBound6.symm⟩, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [swapMiddle, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
      linear_combination hMul3
    · intro i; fin_cases i <;> simp [swapMiddle, hNonneg6]
    · intro v; rw [(swap_middle_frame_error D v S.δ0 b).2.1, hNormEq20]
    · rw [hG'.2.2.1, hG'.2.2.2, hBoundAux4]
    · rw [pow_zero, ← hnb, ← hBoundAux4]
      exact hH
  ·
    have hk := scaled_delta_bound_of_translation hR S.projectedUnitValuation S.δ0 hw hap z hz
    have hI := four_term_error_of_translation hR D S.projectedUnitValuation S.δ0 hw hap z hz hk b hMul3 hNonneg6 hBBound
    have hF := frame_error_perm_comparison D S.projectedUnitValuation S.δ0 hw hap z hz hk b hn
    rcases hKCube with hKCube | hKCube
    · refine ⟨reorderCoordinates (algebraMap K F z) 2 b, 4, ⟨hLower8, hKCube.symm⟩, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [reorderCoordinates, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
        linear_combination (b 1 ^ 8 - b 3 ^ 8) * hζ + hMul3
      · intro i; fin_cases i <;> simp [reorderCoordinates, hNonneg6, hZeta]
      · intro v
        rw [← hNormEq20 v]
        simp [reorderCoordinates, n746359, sup_fin_four_eq_max, valuation_root_of_unity v hζ, max_comm, max_left_comm]
      · rw [hF.1, ← hBoundAux4]; exact max_le (le_max_left _ _) hF.2.1
      · rw [← hnb, ← hBoundAux4]; exact hI.1
    · refine ⟨![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1], 11, ⟨hLower8, hKCube.symm⟩,
        ?_, ?_, ?_, ?_, ?_⟩
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
        linear_combination (b 0 ^ 8 - b 2 ^ 8) * hζ - hMul3
      · intro i; fin_cases i <;> simp [hNonneg6, hZeta]
      · intro v
        rw [← hNormEq20 v]
        simp [n746359, sup_fin_four_eq_max, valuation_root_of_unity v hζ, max_comm, max_left_comm]
      · rw [hF.2.2.1, ← hBoundAux4]; exact max_le (le_max_left _ _) hF.2.2.2
      · rw [← hnb, ← hBoundAux4]; exact hI.2

theorem top_dominance_of_selection_bounds (hR : DyadicOcticApproximationBounds) (hC : Choice) (hT : SelectionNondegeneracy) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : NondegenerateSolution D a) (hB : IsGlobalPrimaryBound S a (algebraMap K F z) X)
    (hPowLe : S.projectedUnitValuation 2 * X < selectedSecondaryBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z))
    (hmax : ∀ d, selectedSecondaryBound D (S.w d) (S.δ d) a (algebraMap K F z) ≤ selectedSecondaryBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z))
    (hno : ¬ ∃ q, IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q))
    (hSel2 : ¬ ∃ q, e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1)
    (hElim2 : selectedSecondaryBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) = chartBoundSup D S.projectedUnitValuation S.δ0 a) :
    ∃ (g : F) (k : ℕ), 0 < k ∧ S.projectedUnitValuation g * n746359 S.projectedUnitValuation a ^ k = selectedSecondaryBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) ∧
      ∀ d, S.w d g * n746359 (S.w d) a ^ k ≤ max (selectedSecondaryBound D (S.w d) (S.δ d) a (algebraMap K F z)) (S.projectedUnitValuation 2 * X) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h3 := valuation_derivation_frame_bound S.projectedUnitValuation a hs.ne z hz hSel2
  obtain ⟨hK6, hkReal⟩ := differential_size_le_of_bounds D S.projectedUnitValuation S.δ0 a
  have hg0 : S.projectedUnitValuation (differentialSize D S.projectedUnitValuation S.δ0 (kleinFourPermute hK6 a)) * n746359 S.projectedUnitValuation a = selectedSecondaryBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) := by
    rw [hElim2, hkReal, differential_size_nonneg, coordinate_valuation_le_sup, mul_comm]
  refine ⟨differentialSize D S.projectedUnitValuation S.δ0 (kleinFourPermute hK6 a), 1, one_pos, by rw [pow_one]; exact hg0, ?_⟩
  have hTLeX := quartic_dim_eq_of_comparison S a _ X hB hno hSel2
  refine weighted_bound_of_directional_approx S a (fun d => max (selectedSecondaryBound D (S.w d) (S.δ d) a (algebraMap K F z)) (S.projectedUnitValuation 2 * X)) _ 1 ?_
  intro d
  obtain ⟨q, hq⟩ := exists_selection_with_frame_bound hC hT K F D S a z hz hs hno hSel2 d
  obtain ⟨c, m, ⟨k, rfl⟩, hE, hc, hNormV, hT', hW⟩ := frame_estimate_of_translation hR K F D S a z hz hs h3 q hK6
  have hu : ∀ v : Valuation F Γ, v (algebraMap K F z ^ m) = 1 := fun v => by
    rw [map_pow, valuation_root_of_unity v hζ, one_pow]
  obtain ⟨H, hOneLeH, hEntropyLe⟩ := selection_error_dim_bound S a (kleinFourPermute hK6 a) _ _ (hu _) (fun _ => hu _) hE hc (hNormV _)
    (fun _ => hNormV _) hT' hW d
  refine ⟨H, ?_, ?_⟩
  · rw [pow_one, hOneLeH, hq]
    refine le_trans ?_ (le_max_left _ _)
    unfold chartBoundSup
    exact Finset.le_sup (f := fun k => chartBound5 D (S.w d) (S.δ d) (kleinFourPermute k (selectedColumn a (algebraMap K F z) q)))
      (Finset.mem_univ k)
  · have h1 : S.projectedUnitValuation (differentialSize D S.projectedUnitValuation S.δ0 (kleinFourPermute hK6 a) - H) * n746359 S.projectedUnitValuation a <
        S.projectedUnitValuation (differentialSize D S.projectedUnitValuation S.δ0 (kleinFourPermute hK6 a)) * n746359 S.projectedUnitValuation a :=
      calc _ ≤ _ := hEntropyLe
        _ ≤ S.projectedUnitValuation 2 * X := mul_le_mul' le_rfl hTLeX
        _ < _ := by rw [hg0]; exact hPowLe
    exact lt_of_mul_lt_mul_right' h1

theorem exists_weighted_witness_of_top_dominance : DyadicOcticApproximationBounds → Choice → SelectionNondegeneracy → ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ),
    z ^ 8 = -1 → NondegenerateSolution D a → IsGlobalPrimaryBound S a (algebraMap K F z) X →
    S.projectedUnitValuation 2 * X < selectedSecondaryBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) →
    (∀ d, selectedSecondaryBound D (S.w d) (S.δ d) a (algebraMap K F z) ≤ selectedSecondaryBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z)) →
    ∃ (g : F) (k : ℕ), 0 < k ∧ S.projectedUnitValuation g * n746359 S.projectedUnitValuation a ^ k = selectedSecondaryBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) ∧
      ∀ d, S.w d g * n746359 (S.w d) a ^ k ≤ max (selectedSecondaryBound D (S.w d) (S.δ d) a (algebraMap K F z)) (S.projectedUnitValuation 2 * X) := by
  intro hR hC hT K F _ _ _ _ _ D S a z X hz hs hB hPowLe hmax
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  by_cases hRBound : ∃ q, IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q)
  · obtain ⟨q, hq⟩ := hRBound
    have hElim2 := ((hC K F D S.projectedUnitValuation S.δ0 a _ S.small S.alpha_grade_zero_projection hζ hs q).2 hq).2.1
    by_cases hEvent : primaryBoundSquared D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) q) ≤
      (S.projectedUnitValuation 2 * (e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) * f670928 D S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q)) ^ 2) ^ 2
    · rw [secondaryBound, if_pos hEvent] at hElim2
      exact oriented_selection_bound2 hR hC hT K F D S a z X hz hs hB hPowLe hmax q hq hEvent hElim2
    · rw [secondaryBound, if_neg hEvent] at hElim2
      exact selected_weighted_frame_bound hR hC hT K F D S a z X hz hs hB hPowLe hmax q hq hEvent hElim2
  · by_cases h2 : ∃ q, e721402 S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) < 1
    · have hElim2 : selectedSecondaryBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) = chartBoundSup D S.projectedUnitValuation S.δ0 (selectedColumn a (algebraMap K F z) h2.choose) := by
        rw [selectedSecondaryBound, dif_neg hRBound, dif_pos h2]
      exact selected_reindex_error_bound hR hC hT K F D S a z X hz hs hB hPowLe hmax hRBound h2.choose h2.choose_spec hElim2
    · have hElim2 : selectedSecondaryBound D S.projectedUnitValuation S.δ0 a (algebraMap K F z) = chartBoundSup D S.projectedUnitValuation S.δ0 a := by
        rw [selectedSecondaryBound, dif_neg hRBound, dif_neg h2]
      exact top_dominance_of_selection_bounds hR hC hT K F D S a z X hz hs hB hPowLe hmax hRBound h2 hElim2

end TopDominanceFrameReduction

theorem TopDominanceFrameReduction : Hypotheses2 TopDominanceRigidity := by
  intro hR hC hT K F _ _ _ _ _ D S a z X hz hs hB hPowLe hmax
  obtain ⟨g, k, hk, hg, hd⟩ := TopDominanceFrameReduction.exists_weighted_witness_of_top_dominance hR hC hT K F D S a z X hz hs hB hPowLe hmax
  have reduction_main2 : secondaryOrder (S.projectedUnitValuation 2 * X) = 0 := by
    have h2 : secondaryOrder (S.projectedUnitValuation 2) = 0 := S.real2 2
    have hX : secondaryOrder X = 0 := hB.2.1
    by_cases h : S.projectedUnitValuation 2 = 0
    · simp [h, secondaryOrder]
    · have hm : S.projectedUnitValuation 2 * X ≠ 0 := mul_ne_zero h hB.1
      unfold secondaryOrder at h2 hX ⊢
      rw [dif_neg h] at h2
      rw [dif_neg hB.1] at hX
      rw [dif_neg hm]
      have : WithZero.unzero hm = WithZero.unzero h * WithZero.unzero hB.1 := by
        apply WithZero.coe_injective; simp
      rw [this, toAdd_mul]
      simp only [ofLex_add, Prod.snd_add, neg_add] at *
      omega
  rw [← hg] at hPowLe hmax ⊢
  exact TopDominanceFrameReduction.dim_eq_of_asymptotic_bounds S a hs.ne _ _ g k hk reduction_main2 hPowLe hmax hd

end ArithmeticCore.ExistsOcticWithUniqueSingularRoot
