/- Reading edition
Combines lexicographic valuation comparisons, differential identities, path approximation
bounds and coordinate symmetries to establish the frame reduction for transferring full
estimates to flat estimates.
-/

import P.Arithmetic.O.OcticFourTermFinitenessAssembly

noncomputable section

namespace ArithmeticCore.OcticBounds

open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth IntermediateField


namespace frame_reduction_full_to_flat

def sumRatioWronskian {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (c : Fin 4 → F) : F :=
  (c 3 * D (c 0 + c 1) - (c 0 + c 1) * D (c 3)) ^ 2 * (c 0 + c 1) ^ 2 / c 3 ^ 6

theorem order_antitone_of_dim_eq3 {γ γ' : Γ} (h0 : γ ≠ 0) (h1 : γ' ≠ 0) (hl : size2 γ = size2 γ')
    (hle : γ ≤ γ') : secondaryOrder γ' ≤ secondaryOrder γ := by
  unfold size2 at hl
  unfold secondaryOrder
  rw [dif_neg h0] at hl ⊢
  rw [dif_neg h1] at hl ⊢
  have h := (WithZero.unzero_le_unzero h0 h1).2 hle
  have h' : Multiplicative.toAdd (WithZero.unzero h0) ≤
      Multiplicative.toAdd (WithZero.unzero h1) := Multiplicative.toAdd_le.2 h
  rcases Prod.Lex.le_iff.1 h' with h2 | ⟨_, h2⟩
  · exact absurd hl (ne_of_lt h2)
  · linarith

theorem eq_of_dim_and_order_eq4 {γ γ' : Γ} (h0 : γ ≠ 0) (h1 : γ' ≠ 0) (hl : size2 γ = size2 γ')
    (ho : secondaryOrder γ = secondaryOrder γ') : γ = γ' := by
  unfold size2 at hl
  unfold secondaryOrder at ho
  rw [dif_neg h0, dif_neg h1] at hl ho
  rw [← WithZero.coe_unzero h0, ← WithZero.coe_unzero h1]
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext hl (by linarith)

theorem square_step_all_direction_values {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (g : F) (h : ∀ d, S.w d g ≤ S.projectedUnitValuation g) : ∀ d, S.w d g = S.projectedUnitValuation g := by
  intro d
  by_cases hg : g = 0
  · subst hg
    simp
  have hn : ∀ e, S.w e g ≠ 0 := fun e => (Valuation.ne_zero_iff _).2 hg
  have hBaseNe : S.projectedUnitValuation g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  have hpos : ∀ e, 0 ≤ secondaryOrder (S.w e g) := by
    intro e
    have := order_antitone_of_dim_eq3 (hn e) hBaseNe (S.size e g) (h e)
    rw [S.real2 g] at this
    exact this
  have hfin : Function.HasFiniteSupport fun e => secondaryOrder (S.w e g) := S.fin g
  have hOrderGZero : secondaryOrder (S.w d g) = 0 := by
    have h1 := single_le_finsum d hfin hpos
    rw [S.sum g] at h1
    exact le_antisymm h1 (hpos d)
  exact eq_of_dim_and_order_eq4 (hn d) hBaseNe (S.size d g) (by rw [hOrderGZero, S.real2 g])

theorem lt_one_of_dim_neg7 {γ : Γ} (h : size2 γ < 0) : γ < 1 := by
  have h0 : γ ≠ 0 := by
    rintro rfl
    simp [size2] at h
  obtain ⟨m, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  have hl : size2 (m : Γ) = (ofLex (Multiplicative.toAdd m)).1 := by
    simp [size2, h0]
  rw [hl] at h
  rw [WithZero.coe_lt_one, ← Multiplicative.toAdd_lt, toAdd_one, Prod.Lex.lt_iff]
  left
  simpa using h

theorem dim_neg_of_order_zero_lt_one3 {γ : Γ} (h0 : γ ≠ 0) (hOrderZero16 : secondaryOrder γ = 0) (h : γ < 1) : size2 γ < 0 := by
  obtain ⟨m, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  have hl : size2 (m : Γ) = (ofLex (Multiplicative.toAdd m)).1 := by
    simp [size2, h0]
  have ho : (ofLex (Multiplicative.toAdd m)).2 = 0 := by
    have e : secondaryOrder (m : Γ) = -(ofLex (Multiplicative.toAdd m)).2 := by
      simp [secondaryOrder, h0]
    rw [e] at hOrderZero16
    exact neg_eq_zero.mp hOrderZero16
  rw [hl]
  rw [WithZero.coe_lt_one, ← Multiplicative.toAdd_lt, toAdd_one, Prod.Lex.lt_iff] at h
  rcases h with h | ⟨-, h⟩
  · simpa using h
  · simp [ho] at h

theorem directional_valuation_comparison {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) {x y : F} (h : S.projectedUnitValuation x < S.projectedUnitValuation y) : S.w d x < S.w d y := by
  have hy : y ≠ 0 := by
    rintro rfl
    simp at h
  have hy0 : 0 < S.projectedUnitValuation y := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hy)
  have hDirYPos : 0 < S.w d y := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hy)
  by_cases hx : x = 0
  · simpa [hx] using hDirYPos
  have hg : S.projectedUnitValuation (x / y) < 1 := by
    rw [Valuation.map_div]
    exact (div_lt_one₀ hy0).mpr h
  have hg0 : S.projectedUnitValuation (x / y) ≠ 0 := (Valuation.ne_zero_iff _).mpr (div_ne_zero hx hy)
  have hlg := dim_neg_of_order_zero_lt_one3 hg0 (S.real2 _) hg
  rw [← S.size d] at hlg
  have hd := lt_one_of_dim_neg7 hlg
  rw [Valuation.map_div] at hd
  exact (div_lt_one₀ hDirYPos).mp hd

theorem coordinate_sup_eq_pair_max2 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    maxCoordValuation w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  unfold maxCoordValuation
  refine le_antisymm (Finset.sup_le fun k _ => ?_) ?_
  · fin_cases k <;> simp
  · refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
      exact Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ _)

theorem directional_coordinate_sup {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0) (hem : firstPairMaxRatio S.projectedUnitValuation c < 1) :
    firstPairMaxRatio (S.w d) c < 1 ∧ firstPairMaxRatio (S.w d) (swapPairs3 c) = 1 := by
  have hMaxPos6 : 0 < maxCoordValuation S.projectedUnitValuation c := by
    rw [coordinate_sup_eq_pair_max2]
    exact lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hc 0)))
      (le_trans (le_max_left _ _) (le_max_left _ _))
  have hFirstValEq : max (S.projectedUnitValuation (c 0)) (S.projectedUnitValuation (c 1)) < max (S.projectedUnitValuation (c 2)) (S.projectedUnitValuation (c 3)) := by
    have h : max (S.projectedUnitValuation (c 0)) (S.projectedUnitValuation (c 1)) < maxCoordValuation S.projectedUnitValuation c := (div_lt_one₀ hMaxPos6).mp hem
    rw [coordinate_sup_eq_pair_max2] at h
    by_contra h'
    rw [max_eq_left (not_lt.mp h')] at h
    exact lt_irrefl _ h
  obtain ⟨j, hj, hIndexAux⟩ : ∃ j, S.projectedUnitValuation (c j) = max (S.projectedUnitValuation (c 2)) (S.projectedUnitValuation (c 3)) ∧
      ∀ v : Valuation F Γ, v (c j) ≤ max (v (c 2)) (v (c 3)) := by
    rcases le_total (S.projectedUnitValuation (c 2)) (S.projectedUnitValuation (c 3)) with h | h
    · exact ⟨3, (max_eq_right h).symm, fun v => le_max_right _ _⟩
    · exact ⟨2, (max_eq_left h).symm, fun v => le_max_left _ _⟩
  have hDirComp := directional_valuation_comparison S d (x := c 0) (y := c j)
    (by rw [hj]; exact lt_of_le_of_lt (le_max_left _ _) hFirstValEq)
  have hMaxLt5 := directional_valuation_comparison S d (x := c 1) (y := c j)
    (by rw [hj]; exact lt_of_le_of_lt (le_max_right _ _) hFirstValEq)
  have hlt : max (S.w d (c 0)) (S.w d (c 1)) < max (S.w d (c 2)) (S.w d (c 3)) :=
    lt_of_lt_of_le (max_lt hDirComp hMaxLt5) (hIndexAux _)
  have hMaxEqLastPairMax : maxCoordValuation (S.w d) c = max (S.w d (c 2)) (S.w d (c 3)) := by
    rw [coordinate_sup_eq_pair_max2, max_eq_right hlt.le]
  have hpos : 0 < max (S.w d (c 2)) (S.w d (c 3)) := lt_of_le_of_lt zero_le hlt
  constructor
  · unfold firstPairMaxRatio
    rw [hMaxEqLastPairMax]
    exact (div_lt_one₀ hpos).mpr hlt
  · have hPermMaxEq : maxCoordValuation (S.w d) (swapPairs3 c) = maxCoordValuation (S.w d) c := by
      rw [coordinate_sup_eq_pair_max2, coordinate_sup_eq_pair_max2 (S.w d) c, max_comm]
      simp [swapPairs3]
    unfold firstPairMaxRatio
    rw [hPermMaxEq, hMaxEqLastPairMax]
    simp only [swapPairs3]
    exact div_self hpos.ne'


theorem selection_direction_comparison (hC : Choice) (hT : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K)
    (hz : z ^ 8 = -1) (ha : NondegenerateSolution D a) (i : Fin 3) (s : Bool)
    (hs : IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (homogeneous_vanish_of_generic s (reorderCoordinates (algebraMap K F z) i a))) (d : S.Dir) :
    S.w d 2 < 1 ∧ ∃ s', IsAdmissibleBlock D (S.w d) (S.δ d) (homogeneous_vanish_of_generic s' (reorderCoordinates (algebraMap K F z) i a)) ∧
      selectedPrimaryBoundSquared D (S.w d) (S.δ d) a (algebraMap K F z) =
        primaryBoundSquared D (S.w d) (S.δ d) (homogeneous_vanish_of_generic s' (reorderCoordinates (algebraMap K F z) i a)) ∧
      selectedSecondaryBound D (S.w d) (S.δ d) a (algebraMap K F z) =
        secondaryBound D (S.w d) (S.δ d) (homogeneous_vanish_of_generic s' (reorderCoordinates (algebraMap K F z) i a)) ∧
      (firstPairMaxRatio S.projectedUnitValuation (homogeneous_vanish_of_generic s (reorderCoordinates (algebraMap K F z) i a)) < 1 → s' = s) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hw0 : S.projectedUnitValuation 2 < 1 := by simpa using S.small
  have hw : S.w d 2 < 1 := by
    have h := directional_valuation_comparison S d (x := 2) (y := 1) (by simpa using S.small)
    simpa using h
  obtain ⟨s', hs'⟩ := ((hT K F D S a z 1 hz ha).2 d).2.2 i ⟨s, hs⟩
  obtain ⟨hxi, hProp23, -⟩ :=
    (hC K F D (S.w d) (S.δ d) a (algebraMap K F z) hw (S.ap d) hζ ha (i, s')).2 hs'
  refine ⟨hw, s', hs', hxi, hProp23, fun hem => ?_⟩
  by_contra hNonzero
  have hacc : ∀ b : Fin 4 → F, swapPairs3 (swapPairs3 b) = b := by
    intro b
    funext j
    fin_cases j <;> rfl
  have hTransformPermEq : homogeneous_vanish_of_generic s' (reorderCoordinates (algebraMap K F z) i a) =
      swapPairs3 (homogeneous_vanish_of_generic s (reorderCoordinates (algebraMap K F z) i a)) := by
    cases s <;> cases s' <;> simp [homogeneous_vanish_of_generic, hacc] at hNonzero ⊢
  have hProperty5 := (hC K F D S.projectedUnitValuation S.δ0 a (algebraMap K F z) hw0 S.generatorPencil2 hζ ha (i, s)).1
  obtain ⟨hlt, heq⟩ := directional_coordinate_sup S d (homogeneous_vanish_of_generic s (reorderCoordinates (algebraMap K F z) i a)) hProperty5.ne hem
  have hR : IsAdmissibleBlock D (S.w d) (S.δ d) (swapPairs3 (homogeneous_vanish_of_generic s (reorderCoordinates (algebraMap K F z) i a))) := by
    rw [← hTransformPermEq]; exact hs'
  unfold IsAdmissibleBlock at hR
  split_ifs at hR with h
  · rw [heq] at h
    exact lt_irrefl _ h
  · rw [hacc] at hR
    rw [hR.1] at hlt
    exact lt_irrefl _ hlt

theorem dim_coe7 (u : Multiplicative (ℝ ×ₗ ℤ)) :
    size2 (u : Γ) = (ofLex (Multiplicative.toAdd u)).1 := by
  unfold size2; simp only [WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]

theorem valuation_order_coe8 (u : Multiplicative (ℝ ×ₗ ℤ)) :
    secondaryOrder (u : Γ) = -(ofLex (Multiplicative.toAdd u)).2 := by
  unfold secondaryOrder; simp only [WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]

theorem lt_of_dim_lt7 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : size2 x < size2 y) : x < y := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨v, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [dim_coe7, dim_coe7] at h
  rw [WithZero.coe_lt_coe]
  show Multiplicative.toAdd u < Multiplicative.toAdd v
  exact Prod.Lex.lt_iff.2 (Or.inl h)

theorem dim_le_of_le11 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : x ≤ y) : size2 x ≤ size2 y := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨v, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [dim_coe7, dim_coe7]
  rw [WithZero.coe_le_coe] at h
  change Multiplicative.toAdd u ≤ Multiplicative.toAdd v at h
  rcases Prod.Lex.le_iff.1 h with h' | h'
  · exact h'.le
  · exact h'.1.le

theorem dim_lt_of_lt_of_order_eq6 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (ho : secondaryOrder x = secondaryOrder y) (h : x < y) :
    size2 x < size2 y := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨v, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [dim_coe7, dim_coe7]
  rw [valuation_order_coe8, valuation_order_coe8, neg_inj] at ho
  rw [WithZero.coe_lt_coe] at h
  change Multiplicative.toAdd u < Multiplicative.toAdd v at h
  rcases Prod.Lex.lt_iff.1 h with h' | h'
  · exact h'
  · exact absurd h'.2 (by rw [ho]; exact lt_irrefl _)

theorem dim_mul12 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : size2 (x * y) = size2 x + size2 y := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨v, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [← WithZero.coe_mul, dim_coe7, dim_coe7, dim_coe7,
    toAdd_mul, ofLex_add, Prod.fst_add]

theorem dim_pow13 {x : Γ} (hx : x ≠ 0) (n : ℕ) : size2 (x ^ n) = n * size2 x := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul, ← WithZero.coe_one, dim_coe7]
    rfl
  | succ n ih =>
    rw [pow_succ, dim_mul12 (pow_ne_zero n hx) hx, ih]
    push_cast; ring

theorem dim_max4 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    size2 (max x y) = max (size2 x) (size2 y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (dim_le_of_le11 hx hy h)]
  · rw [max_eq_left h, max_eq_left (dim_le_of_le11 hy hx h)]

theorem dim_min2 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    size2 (min x y) = min (size2 x) (size2 y) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, min_eq_left (dim_le_of_le11 hx hy h)]
  · rw [min_eq_right h, min_eq_right (dim_le_of_le11 hy hx h)]

theorem min_pair_max_pos {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : ∀ j, b j ≠ 0) :
    0 < min (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) :=
  lt_min (lt_of_lt_of_le (zero_lt_iff.2 ((map_ne_zero w).2 (hb 0))) (le_max_left _ _))
    (lt_of_lt_of_le (zero_lt_iff.2 ((map_ne_zero w).2 (hb 2))) (le_max_left _ _))

theorem octic_ratio_lt_pow_iff {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : ∀ j, b j ≠ 0) :
    normalizedOcticDifference w b < pairMaxRatio w b ^ 8 ↔
      w (octicDifference b) < min (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) ^ 8 := by
  have hA : 0 < maxCoordValuation w b :=
    lt_of_lt_of_le (zero_lt_iff.2 ((map_ne_zero w).2 (hb 0)))
      (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0))
  unfold normalizedOcticDifference pairMaxRatio
  rw [div_pow]
  exact div_lt_div_iff_of_pos_right (pow_pos hA 8)

theorem dim_min_pair_max {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : ∀ j, b j ≠ 0) :
    size2 (min (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3)))) =
      min (max (size2 (w (b 0))) (size2 (w (b 1)))) (max (size2 (w (b 2))) (size2 (w (b 3)))) := by
  have h : ∀ j, w (b j) ≠ 0 := fun j => (map_ne_zero w).2 (hb j)
  rw [dim_min2, dim_max4 (h 0) (h 1), dim_max4 (h 2) (h 3)]
  · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (h 0)) (le_max_left _ _))
  · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (h 2)) (le_max_left _ _))

theorem directional_pair_dim_comparison {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (b : Fin 4 → F) (hb : ∀ j, b j ≠ 0) (h : normalizedOcticDifference S.projectedUnitValuation b < pairMaxRatio S.projectedUnitValuation b ^ 8)
    (d : S.Dir) : normalizedOcticDifference (S.w d) b < pairMaxRatio (S.w d) b ^ 8 := by
  have hM : ∀ w : Valuation F Γ,
      min (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) ^ 8 ≠ 0 :=
    fun w => pow_ne_zero 8 (ne_of_gt (min_pair_max_pos w b hb))
  rw [octic_ratio_lt_pow_iff _ b hb] at h ⊢
  by_cases hbe : octicDifference b = 0
  · rw [hbe, map_zero]
    exact zero_lt_iff.2 (hM _)
  have h0 : S.projectedUnitValuation (octicDifference b) ≠ 0 := (map_ne_zero _).2 hbe
  have hd : S.w d (octicDifference b) ≠ 0 := (map_ne_zero _).2 hbe
  obtain ⟨i, hi⟩ : ∃ i, min (max (S.projectedUnitValuation (b 0)) (S.projectedUnitValuation (b 1))) (max (S.projectedUnitValuation (b 2)) (S.projectedUnitValuation (b 3))) =
      S.projectedUnitValuation (b i) := by
    rcases max_choice (S.projectedUnitValuation (b 0)) (S.projectedUnitValuation (b 1)) with h1 | h1 <;>
    rcases max_choice (S.projectedUnitValuation (b 2)) (S.projectedUnitValuation (b 3)) with h2 | h2 <;>
    rcases min_choice (max (S.projectedUnitValuation (b 0)) (S.projectedUnitValuation (b 1))) (max (S.projectedUnitValuation (b 2)) (S.projectedUnitValuation (b 3))) with
      h3 | h3 <;> rw [h3] <;>
    first | exact ⟨0, h1⟩ | exact ⟨1, h1⟩ | exact ⟨2, h2⟩ | exact ⟨3, h2⟩
  have ho : secondaryOrder (S.projectedUnitValuation (octicDifference b)) =
      secondaryOrder (min (max (S.projectedUnitValuation (b 0)) (S.projectedUnitValuation (b 1))) (max (S.projectedUnitValuation (b 2)) (S.projectedUnitValuation (b 3))) ^ 8) := by
    rw [hi, ← map_pow, S.real2, S.real2]
  have hMaxNe8 : ∀ w : Valuation F Γ,
      min (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) ≠ 0 :=
    fun w => ne_of_gt (min_pair_max_pos w b hb)
  have hl := dim_lt_of_lt_of_order_eq6 h0 (hM _) ho h
  apply lt_of_dim_lt7 hd (hM _)
  rw [dim_pow13 (hMaxNe8 _), dim_min_pair_max _ b hb] at hl ⊢
  simp only [S.size]
  exact hl

theorem lt_of_strict_dim_bound2 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : size2 γ < size2 γ') :
    γ < γ' := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  rw [size2, size2, dif_neg h, dif_neg h', WithZero.unzero_coe, WithZero.unzero_coe] at hl
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, Prod.Lex.lt_iff]
  exact Or.inl hl

theorem strict_dim_of_equal_order {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (ho : secondaryOrder γ = secondaryOrder γ')
    (hlt : γ < γ') : size2 γ < size2 γ' := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  rw [secondaryOrder, secondaryOrder, dif_neg h, dif_neg h', WithZero.unzero_coe, WithZero.unzero_coe] at ho
  rw [size2, size2, dif_neg h, dif_neg h', WithZero.unzero_coe, WithZero.unzero_coe]
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, Prod.Lex.lt_iff] at hlt
  rcases hlt with hlt | ⟨-, hlt⟩
  · exact hlt
  · exact absurd (neg_injective ho) hlt.ne

theorem square_step_value_comparison {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : S.projectedUnitValuation x < S.projectedUnitValuation y) (d : S.Dir) : S.w d x < S.w d y := by
  apply lt_of_strict_dim_bound2 ((S.w d).ne_zero_iff.mpr hx) ((S.w d).ne_zero_iff.mpr hy)
  rw [S.size, S.size]
  exact strict_dim_of_equal_order (S.projectedUnitValuation.ne_zero_iff.mpr hx) (S.projectedUnitValuation.ne_zero_iff.mpr hy)
    ((S.real2 x).trans (S.real2 y).symm) h

theorem octic_balance_of_small_coordinate {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (h0 : v (c 0) < max (v (c 2)) (v (c 3)))
    (h1 : v (c 1) < max (v (c 2)) (v (c 3))) : v (c 2) = v (c 3) := by
  have key : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination (-1 : F) * heq
  have hb : v (c 2 ^ 8 - c 3 ^ 8) < max (v (c 2)) (v (c 3)) ^ 8 := by
    rw [key]
    calc v (c 0 ^ 8 - c 1 ^ 8) ≤ max (v (c 0 ^ 8)) (v (c 1 ^ 8)) := v.map_sub _ _
      _ < _ := by
        rw [v.map_pow, v.map_pow]
        exact max_lt (pow_lt_pow_left₀ h0 zero_le' (by norm_num))
          (pow_lt_pow_left₀ h1 zero_le' (by norm_num))
  rcases lt_trichotomy (v (c 2)) (v (c 3)) with h | h | h
  · exfalso
    have hMulLe33 : v (c 2 ^ 8) < v (c 3 ^ 8) := by
      rw [v.map_pow, v.map_pow]; exact pow_lt_pow_left₀ h zero_le' (by norm_num)
    rw [v.map_sub_eq_of_lt_right hMulLe33, v.map_pow, max_eq_right h.le] at hb
    exact lt_irrefl _ hb
  · exact h
  · exfalso
    have hMulLe33 : v (c 3 ^ 8) < v (c 2 ^ 8) := by
      rw [v.map_pow, v.map_pow]; exact pow_lt_pow_left₀ h zero_le' (by norm_num)
    rw [v.map_sub_eq_of_lt_left hMulLe33, v.map_pow, max_eq_left h.le] at hb
    exact lt_irrefl _ hb

theorem directional_octic_balance {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hem : firstPairMaxRatio S.projectedUnitValuation c < 1) (d : S.Dir) :
    S.w d (c 3) = maxCoordValuation (S.w d) c ∧ S.w d (c 2) = S.w d (c 3) := by
  have hx : ∀ j, S.projectedUnitValuation (c j) ≠ 0 := fun j => S.projectedUnitValuation.ne_zero_iff.mpr (hc j)
  have hnA : 0 < maxCoordValuation S.projectedUnitValuation c := lt_of_lt_of_le (zero_lt_iff.mpr (hx 3))
    (Finset.le_sup (f := fun i => S.projectedUnitValuation (c i)) (Finset.mem_univ 3))
  have hm : max (S.projectedUnitValuation (c 0)) (S.projectedUnitValuation (c 1)) < maxCoordValuation S.projectedUnitValuation c := by
    have h := hem
    rw [firstPairMaxRatio] at h
    exact lt_of_not_ge fun h' => (not_le.mpr h) ((one_le_div₀ hnA).mpr h')
  have hsup : maxCoordValuation S.projectedUnitValuation c ≤
      max (max (S.projectedUnitValuation (c 0)) (S.projectedUnitValuation (c 1))) (max (S.projectedUnitValuation (c 2)) (S.projectedUnitValuation (c 3))) := by
    unfold maxCoordValuation
    apply Finset.sup_le
    intro j _
    fin_cases j <;> simp
  have h23 : max (S.projectedUnitValuation (c 0)) (S.projectedUnitValuation (c 1)) < max (S.projectedUnitValuation (c 2)) (S.projectedUnitValuation (c 3)) := by
    have h := lt_of_lt_of_le hm hsup
    rcases le_total (max (S.projectedUnitValuation (c 0)) (S.projectedUnitValuation (c 1))) (max (S.projectedUnitValuation (c 2)) (S.projectedUnitValuation (c 3))) with h' | h'
    · rwa [max_eq_right h'] at h
    · rw [max_eq_left h'] at h
      exact absurd h (lt_irrefl _)
  have e0 := octic_balance_of_small_coordinate S.projectedUnitValuation c heq (lt_of_le_of_lt (le_max_left _ _) h23)
    (lt_of_le_of_lt (le_max_right _ _) h23)
  rw [e0, max_self] at h23
  have hDirZeroLtThree : S.w d (c 0) < S.w d (c 3) :=
    square_step_value_comparison S (hc 0) (hc 3) (lt_of_le_of_lt (le_max_left _ _) h23) d
  have l1 : S.w d (c 1) < S.w d (c 3) :=
    square_step_value_comparison S (hc 1) (hc 3) (lt_of_le_of_lt (le_max_right _ _) h23) d
  have e := octic_balance_of_small_coordinate (S.w d) c heq (lt_of_lt_of_le hDirZeroLtThree (le_max_right _ _))
    (lt_of_lt_of_le l1 (le_max_right _ _))
  refine ⟨le_antisymm (Finset.le_sup (f := fun i => S.w d (c i)) (Finset.mem_univ 3)) ?_, e⟩
  apply Finset.sup_le
  intro j _
  fin_cases j
  · exact hDirZeroLtThree.le
  · exact l1.le
  · exact e.le
  · exact le_rfl

theorem exists_coe_of_ne_zero2 {γ : Γ} (h : γ ≠ 0) : ∃ u : Multiplicative (ℝ ×ₗ ℤ), γ = u := by
  obtain ⟨u, hu⟩ := WithZero.ne_zero_iff_exists.mp h
  exact ⟨u, hu.symm⟩

theorem dim_coe_lex (u : Multiplicative (ℝ ×ₗ ℤ)) :
    size2 (u : Γ) = (ofLex (Multiplicative.toAdd u)).1 := by
  unfold size2
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]

theorem order_coe_lex (u : Multiplicative (ℝ ×ₗ ℤ)) :
    secondaryOrder (u : Γ) = -(ofLex (Multiplicative.toAdd u)).2 := by
  unfold secondaryOrder
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]

theorem dim_mul_of_ne_zero2 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    size2 (γ * γ') = size2 γ + size2 γ' := by
  obtain ⟨u, rfl⟩ := exists_coe_of_ne_zero2 h
  obtain ⟨v, rfl⟩ := exists_coe_of_ne_zero2 h'
  rw [← WithZero.coe_mul, dim_coe_lex, dim_coe_lex, dim_coe_lex,
    toAdd_mul, ofLex_add, Prod.fst_add]

theorem dim_inv8 {γ : Γ} (h : γ ≠ 0) : size2 γ⁻¹ = -size2 γ := by
  obtain ⟨u, rfl⟩ := exists_coe_of_ne_zero2 h
  rw [← WithZero.coe_inv, dim_coe_lex, dim_coe_lex, toAdd_inv, ofLex_neg,
    Prod.fst_neg]

theorem dim_div2 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    size2 (γ / γ') = size2 γ - size2 γ' := by
  rw [div_eq_mul_inv, dim_mul_of_ne_zero2 h (inv_ne_zero h'), dim_inv8 h',
    sub_eq_add_neg]

theorem dim_pow_of_ne_zero3 {γ : Γ} (h : γ ≠ 0) (n : ℕ) : size2 (γ ^ n) = n * size2 γ := by
  induction n with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    rw [← WithZero.coe_one, dim_coe_lex]
    rfl
  | succ n ih =>
    rw [pow_succ, dim_mul_of_ne_zero2 (pow_ne_zero n h) h, ih]
    push_cast
    ring

theorem dim_mono_of_ne_zero {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : γ ≤ γ') :
    size2 γ ≤ size2 γ' := by
  obtain ⟨u, rfl⟩ := exists_coe_of_ne_zero2 h
  obtain ⟨v, rfl⟩ := exists_coe_of_ne_zero2 h'
  rw [dim_coe_lex, dim_coe_lex]
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff] at hl
  rcases hl with hl | hl
  · exact hl.le
  · exact hl.1.le

theorem lt_of_dim_lt_of_ne_zero {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : size2 γ < size2 γ') :
    γ < γ' := by
  obtain ⟨u, rfl⟩ := exists_coe_of_ne_zero2 h
  obtain ⟨v, rfl⟩ := exists_coe_of_ne_zero2 h'
  rw [dim_coe_lex, dim_coe_lex] at hl
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, Prod.Lex.lt_iff]
  exact Or.inl hl

theorem dim_strict_mono_of_order_eq {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (ho : secondaryOrder γ = secondaryOrder γ')
    (hl : γ < γ') : size2 γ < size2 γ' := by
  obtain ⟨u, rfl⟩ := exists_coe_of_ne_zero2 h
  obtain ⟨v, rfl⟩ := exists_coe_of_ne_zero2 h'
  rw [dim_coe_lex, dim_coe_lex]
  rw [order_coe_lex, order_coe_lex, neg_inj] at ho
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, Prod.Lex.lt_iff] at hl
  rcases hl with hl | hl
  · exact hl
  · exact absurd ho (ne_of_lt hl.2)

theorem dim_max_of_ne_zero2 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    size2 (max γ γ') = max (size2 γ) (size2 γ') := by
  rcases le_total γ γ' with hl | hl
  · rw [max_eq_right hl, max_eq_right (dim_mono_of_ne_zero h h' hl)]
  · rw [max_eq_left hl, max_eq_left (dim_mono_of_ne_zero h' h hl)]

theorem dim_min_of_ne_zero2 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    size2 (min γ γ') = min (size2 γ) (size2 γ') := by
  rcases le_total γ γ' with hl | hl
  · rw [min_eq_left hl, min_eq_left (dim_mono_of_ne_zero h h' hl)]
  · rw [min_eq_right hl, min_eq_right (dim_mono_of_ne_zero h' h hl)]

theorem dim_one3 : size2 (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, dim_coe_lex]
  rfl

theorem valuation_order_one6 : secondaryOrder (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, order_coe_lex]
  rfl

theorem valuation_order_mul14 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    secondaryOrder (γ * γ') = secondaryOrder γ + secondaryOrder γ' := by
  obtain ⟨u, rfl⟩ := exists_coe_of_ne_zero2 h
  obtain ⟨v, rfl⟩ := exists_coe_of_ne_zero2 h'
  rw [← WithZero.coe_mul, order_coe_lex, order_coe_lex, order_coe_lex,
    toAdd_mul, ofLex_add, Prod.snd_add, neg_add]

theorem valuation_order_inv_of_ne_zero {γ : Γ} (h : γ ≠ 0) : secondaryOrder γ⁻¹ = -secondaryOrder γ := by
  obtain ⟨u, rfl⟩ := exists_coe_of_ne_zero2 h
  rw [← WithZero.coe_inv, order_coe_lex, order_coe_lex, toAdd_inv, ofLex_neg,
    Prod.snd_neg]

theorem order_div_eq_zero4 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (ho : secondaryOrder γ = 0)
    (ho' : secondaryOrder γ' = 0) : secondaryOrder (γ / γ') = 0 := by
  rw [div_eq_mul_inv, valuation_order_mul14 h (inv_ne_zero h'), valuation_order_inv_of_ne_zero h', ho, ho']
  rfl

theorem order_pow_eq_zero5 {γ : Γ} (h : γ ≠ 0) (ho : secondaryOrder γ = 0) (n : ℕ) : secondaryOrder (γ ^ n) = 0 := by
  induction n with
  | zero => rw [pow_zero, valuation_order_one6]
  | succ n ih => rw [pow_succ, valuation_order_mul14 (pow_ne_zero n h) h, ih, ho]; rfl

theorem order_max_eq_zero3 {γ γ' : Γ} (ho : secondaryOrder γ = 0) (ho' : secondaryOrder γ' = 0) :
    secondaryOrder (max γ γ') = 0 := by
  rcases max_choice γ γ' with h | h <;> rw [h] <;> assumption

theorem order_min_eq_zero {γ γ' : Γ} (ho : secondaryOrder γ = 0) (ho' : secondaryOrder γ' = 0) :
    secondaryOrder (min γ γ') = 0 := by
  rcases min_choice γ γ' with h | h <;> rw [h] <;> assumption

theorem max_ne_zero_of_left {γ γ' : Γ} (h : γ ≠ 0) : max γ γ' ≠ 0 := by
  intro h'
  have := le_max_left γ γ'
  rw [h'] at this
  exact h (le_antisymm this zero_le)

theorem min_ne_zero {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) : min γ γ' ≠ 0 := by
  rcases min_choice γ γ' with e | e <;> rw [e] <;> assumption

theorem dim_valuation_mul {F : Type} [Field F] (w : Valuation F Γ) {x y : F} (hx : x ≠ 0)
    (hy : y ≠ 0) : size2 (w (x * y)) = size2 (w x) + size2 (w y) := by
  rw [map_mul, dim_mul_of_ne_zero2 ((Valuation.ne_zero_iff w).2 hx)
    ((Valuation.ne_zero_iff w).2 hy)]

theorem dim_valuation_div {F : Type} [Field F] (w : Valuation F Γ) {x y : F} (hx : x ≠ 0)
    (hy : y ≠ 0) : size2 (w (x / y)) = size2 (w x) - size2 (w y) := by
  rw [map_div₀, dim_div2 ((Valuation.ne_zero_iff w).2 hx)
    ((Valuation.ne_zero_iff w).2 hy)]

theorem dim_valuation_pow {F : Type} [Field F] (w : Valuation F Γ) {x : F} (hx : x ≠ 0)
    (n : ℕ) : size2 (w (x ^ n)) = n * size2 (w x) := by
  rw [map_pow, dim_pow_of_ne_zero3 ((Valuation.ne_zero_iff w).2 hx)]

theorem coordinate_sup_pair_expansion {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    maxCoordValuation w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  unfold maxCoordValuation
  rw [show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide]
  simp only [Finset.sup_insert, Finset.sup_singleton]
  rw [max_assoc]
  try rfl

theorem coordinate_sup_swap_pairs2 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    maxCoordValuation w (swapPairs3 c) = maxCoordValuation w c := by
  rw [coordinate_sup_pair_expansion, coordinate_sup_pair_expansion]
  exact max_comm _ _

theorem derivation_pow_eight {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : F) : D (x ^ 8) = 8 * x ^ 7 * D x := by
  rw [Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
  simp only [Nat.cast_ofNat, show 8 - 1 = 7 from rfl]
  try ring

theorem octic_ratio_derivative_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (h1 : c 1 ≠ 0) (h3 : c 3 ≠ 0) :
    D (c 1 / c 3) / (c 1 / c 3) = lam D c := by
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  unfold lam derivativeBracket
  field_simp
  try ring

theorem octic_ratio_derivative_of_balance {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (h1 : c 1 ≠ 0) (h3 : c 3 ≠ 0)
    (hbe : c 0 ^ 8 - c 1 ^ 8 ≠ 0) :
    D (octicDifference c / c 3 ^ 8) / (octicDifference c / c 3 ^ 8) =
      2 ^ 3 * (c 0 ^ 7 * derivativeBracket D c 1 0 / (c 1 * octicDifference c)) + 2 ^ 3 * (derivativeBracket D c 3 1 / (c 1 * c 3)) := by
  unfold octicDifference
  rw [Derivation.leibniz_div, map_sub, derivation_pow_eight, derivation_pow_eight,
    derivation_pow_eight]
  simp only [smul_eq_mul]
  unfold derivativeBracket
  field_simp
  try ring

theorem octic_balance_derivative_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (h3 : c 3 ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hbe : octicDifference c ≠ 0) :
    D (octicDifference c / c 3 ^ 8) / (octicDifference c / c 3 ^ 8) = 2 ^ 3 * c 2 ^ 7 * derivativeBracket D c 3 2 / (c 3 * octicDifference c) := by
  have e : octicDifference c = c 2 ^ 8 - c 3 ^ 8 := by unfold octicDifference; linear_combination heq
  rw [e] at hbe ⊢
  rw [Derivation.leibniz_div, map_sub, derivation_pow_eight, derivation_pow_eight]
  simp only [smul_eq_mul]
  unfold derivativeBracket
  field_simp
  try ring

theorem symbol_path_change_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ δ' : F → F) (φ g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    symbol D δ' g h - symbol D δ g h =
      (δ' g - δ g - φ * D g) / g * (D h / h) - (δ' h - δ h - φ * D h) / h * (D g / g) := by
  unfold symbol
  field_simp
  try ring

theorem valuation_mul_error_ratio_le {F : Type} [Field F] (w : Valuation F Γ) (P ex x Z : F) (hx : x ≠ 0)
    (he : w ex ≤ w 2 * w x) : w (P * (ex / x * Z)) ≤ w (P * 2 * Z) := by
  have hx' : w x ≠ 0 := (Valuation.ne_zero_iff w).2 hx
  have h1 : w ex / w x ≤ w 2 := by
    calc w ex / w x ≤ w 2 * w x / w x := by
          rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul' he le_rfl
      _ = w 2 := by rw [mul_div_assoc, div_self hx', mul_one]
  rw [map_mul, map_mul, map_div₀, map_mul, map_mul]
  calc w P * (w ex / w x * w Z) ≤ w P * (w 2 * w Z) :=
        mul_le_mul' le_rfl (mul_le_mul' h1 le_rfl)
    _ = w P * w 2 * w Z := by rw [mul_assoc]

theorem weighted_symbol_valuation_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ)
    (hOrderZero16 : ∀ g, secondaryOrder (w g) = 0) (h2 : (2 : F) ≠ 0) (hTwoLt8 : w 2 < 1) (hc : ∀ j, c j ≠ 0)
    (hbe : octicDifference c ≠ 0) (hp : derivativeBracket D c 0 1 ≠ 0) (hp' : derivativeBracket D c 2 3 ≠ 0) (hX : X ≠ 0)
    (hR : IsAdmissibleBlock D w δ c) (hz : primaryBoundSquared D w δ c = X ^ 2) (hI : normalizedOcticDifference w c < pairMaxRatio w c ^ 8) :
    ∃ E : Γ, E ≠ 0 ∧ (∀ i j, w (derivativeBracket D c i j) ≤ E) ∧
      max (size2 (w (derivativeBracket D c 0 1))) (size2 (w (derivativeBracket D c 2 3))) + size2 E - 4 * size2 (maxCoordValuation w c) ≤ size2 X ∧
      2 * size2 E + size2 (w (octicDifference c)) - 6 * size2 (maxCoordValuation w c) -
        6 * min (max (size2 (w (c 0))) (size2 (w (c 1)))) (max (size2 (w (c 2))) (size2 (w (c 3)))) <
        size2 X ∧
      size2 (w (octicDifference c)) <
        8 * min (max (size2 (w (c 0))) (size2 (w (c 1)))) (max (size2 (w (c 2))) (size2 (w (c 3)))) := by
  have hWitness : ∀ {x : F}, x ≠ 0 → w x ≠ 0 := fun hx => (Valuation.ne_zero_iff w).2 hx
  obtain ⟨E, hE⟩ : ∃ E, E = Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D c q.1 q.2) :=
    ⟨_, rfl⟩
  have hMinorLeE : ∀ i j, w (derivativeBracket D c i j) ≤ E := fun i j => by
    rw [hE]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D c q.1 q.2))
      (Finset.mem_univ (i, j))
  have hPos70 : E ≠ 0 := by
    intro h
    have := hMinorLeE 0 1
    rw [h] at this
    exact hWitness hp (le_antisymm this zero_le)
  have hMaxNe8 : max (w (c 0)) (w (c 1)) ≠ 0 := max_ne_zero_of_left (hWitness (hc 0))
  have hMaxPos6 : max (w (c 2)) (w (c 3)) ≠ 0 := max_ne_zero_of_left (hWitness (hc 2))
  have hDimMax01 : size2 (max (w (c 0)) (w (c 1))) = max (size2 (w (c 0))) (size2 (w (c 1))) :=
    dim_max_of_ne_zero2 (hWitness (hc 0)) (hWitness (hc 1))
  have hDimMax23 : size2 (max (w (c 2)) (w (c 3))) = max (size2 (w (c 2))) (size2 (w (c 3))) :=
    dim_max_of_ne_zero2 (hWitness (hc 2)) (hWitness (hc 3))
  have hFirstPairMaxOrderZero : secondaryOrder (max (w (c 0)) (w (c 1))) = 0 := order_max_eq_zero3 (hOrderZero16 _) (hOrderZero16 _)
  have hLastPairMaxOrderZero : secondaryOrder (max (w (c 2)) (w (c 3))) = 0 := order_max_eq_zero3 (hOrderZero16 _) (hOrderZero16 _)
  have hT : maxCoordValuation w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) :=
    coordinate_sup_pair_expansion w c
  have hMaxNeZero : maxCoordValuation w c ≠ 0 := by rw [hT]; exact max_ne_zero_of_left hMaxNe8
  have hMaxOrderZero : secondaryOrder (maxCoordValuation w c) = 0 := by rw [hT]; exact order_max_eq_zero3 hFirstPairMaxOrderZero hLastPairMaxOrderZero
  have hDimMaxAll : size2 (maxCoordValuation w c) = max (max (size2 (w (c 0))) (size2 (w (c 1))))
      (max (size2 (w (c 2))) (size2 (w (c 3)))) := by
    rw [hT, dim_max_of_ne_zero2 hMaxNe8 hMaxPos6, hDimMax01, hDimMax23]
  have hFNe5 : normalizedBracketSup D w c ≠ 0 := by
    unfold normalizedBracketSup; rw [← hE]; exact div_ne_zero hPos70 (pow_ne_zero _ hMaxNeZero)
  have hep : size2 (normalizedBracketSup D w c) = size2 E - 2 * size2 (maxCoordValuation w c) := by
    unfold normalizedBracketSup
    rw [← hE, dim_div2 hPos70 (pow_ne_zero _ hMaxNeZero), dim_pow_of_ne_zero3 hMaxNeZero]
    push_cast; ring
  have hMinNe : normalizedBracketPairMax D w c ≠ 0 := by
    unfold normalizedBracketPairMax; exact div_ne_zero (max_ne_zero_of_left (hWitness hp)) (pow_ne_zero _ hMaxNeZero)
  have hnn : size2 (normalizedBracketPairMax D w c) =
      max (size2 (w (derivativeBracket D c 0 1))) (size2 (w (derivativeBracket D c 2 3))) - 2 * size2 (maxCoordValuation w c) := by
    unfold normalizedBracketPairMax
    rw [dim_div2 (max_ne_zero_of_left (hWitness hp)) (pow_ne_zero _ hMaxNeZero),
      dim_max_of_ne_zero2 (hWitness hp) (hWitness hp'), dim_pow_of_ne_zero3 hMaxNeZero]
    push_cast; ring
  have hRatioNe9 : normalizedOcticDifference w c ≠ 0 := by unfold normalizedOcticDifference; exact div_ne_zero (hWitness hbe) (pow_ne_zero _ hMaxNeZero)
  have hnb : size2 (normalizedOcticDifference w c) = size2 (w (octicDifference c)) - 8 * size2 (maxCoordValuation w c) := by
    unfold normalizedOcticDifference
    rw [dim_div2 (hWitness hbe) (pow_ne_zero _ hMaxNeZero), dim_pow_of_ne_zero3 hMaxNeZero]
    push_cast; ring
  have hFirstOrderZero : secondaryOrder (normalizedOcticDifference w c) = 0 := by
    unfold normalizedOcticDifference
    exact order_div_eq_zero4 (hWitness hbe) (pow_ne_zero _ hMaxNeZero) (hOrderZero16 _)
      (order_pow_eq_zero5 hMaxNeZero hMaxOrderZero _)
  have hQuotientNeZero : pairMaxRatio w c ≠ 0 := by
    unfold pairMaxRatio; exact div_ne_zero (min_ne_zero hMaxNe8 hMaxPos6) hMaxNeZero
  have hSecondOrderZero : secondaryOrder (pairMaxRatio w c) = 0 := by
    unfold pairMaxRatio
    exact order_div_eq_zero4 (min_ne_zero hMaxNe8 hMaxPos6) hMaxNeZero
      (order_min_eq_zero hFirstPairMaxOrderZero hLastPairMaxOrderZero) hMaxOrderZero
  have hDegEq37 : size2 (pairMaxRatio w c) = min (max (size2 (w (c 0))) (size2 (w (c 1))))
      (max (size2 (w (c 2))) (size2 (w (c 3)))) - size2 (maxCoordValuation w c) := by
    unfold pairMaxRatio
    rw [dim_div2 (min_ne_zero hMaxNe8 hMaxPos6) hMaxNeZero,
      dim_min_of_ne_zero2 hMaxNe8 hMaxPos6, hDimMax01, hDimMax23]
  have hRatioNe7 : firstPairMaxRatio w c ≠ 0 := by unfold firstPairMaxRatio; exact div_ne_zero hMaxNe8 hMaxNeZero
  have hFirstPairRatioOrderZero : secondaryOrder (firstPairMaxRatio w c) = 0 := by unfold firstPairMaxRatio; exact order_div_eq_zero4 hMaxNe8 hMaxNeZero hFirstPairMaxOrderZero hMaxOrderZero
  have hDimFirstRatio : size2 (firstPairMaxRatio w c) = max (size2 (w (c 0))) (size2 (w (c 1))) - size2 (maxCoordValuation w c) := by
    unfold firstPairMaxRatio; rw [dim_div2 hMaxNe8 hMaxNeZero, hDimMax01]
  have hem : size2 (firstPairMaxRatio w c) = size2 (pairMaxRatio w c) := by
    unfold IsAdmissibleBlock at hR
    split_ifs at hR with h
    · have h1 := dim_strict_mono_of_order_eq hRatioNe7 one_ne_zero (by rw [hFirstPairRatioOrderZero, valuation_order_one6]) h
      rw [dim_one3, hDimFirstRatio, hDimMaxAll] at h1
      rw [hDimFirstRatio, hDegEq37, hDimMaxAll]
      rcases le_total (max (size2 (w (c 0))) (size2 (w (c 1))))
        (max (size2 (w (c 2))) (size2 (w (c 3)))) with hh | hh
      · rw [min_eq_left hh]
      · rw [max_eq_left hh] at h1; linarith
    · have h1 : 1 ≤ firstPairMaxRatio w c := not_lt.1 h
      have hDimOneLePow := dim_mono_of_ne_zero one_ne_zero hRatioNe7 h1
      rw [dim_one3, hDimFirstRatio, hDimMaxAll] at hDimOneLePow
      have hPermRatioEqLastMaxDiv : firstPairMaxRatio w (swapPairs3 c) = max (w (c 2)) (w (c 3)) / maxCoordValuation w c := by
        unfold firstPairMaxRatio; rw [coordinate_sup_swap_pairs2]; rfl
      have h3 := congrArg size2 (hR.1)
      rw [hPermRatioEqLastMaxDiv, dim_one3, dim_div2 hMaxPos6 hMaxNeZero, hDimMax23, hDimMaxAll] at h3
      rw [hDimFirstRatio, hDegEq37, hDimMaxAll]
      have hAB : max (size2 (w (c 0))) (size2 (w (c 1))) ≤ max (size2 (w (c 2))) (size2 (w (c 3))) := by
        have := le_max_left (max (size2 (w (c 0))) (size2 (w (c 1))))
          (max (size2 (w (c 2))) (size2 (w (c 3))))
        linarith
      rw [min_eq_left hAB]
  have hXNe8 : X ^ 2 ≠ 0 := pow_ne_zero _ hX
  have hProductSqLeXSq2 : (normalizedBracketPairMax D w c * normalizedBracketSup D w c) ^ 2 ≤ X ^ 2 := by
    rw [← hz]; unfold primaryBoundSquared; exact le_max_of_le_left (le_max_left _ _)
  have hPrimaryTermLeXSq : octicPairingBoundTerm D w c ≤ X ^ 2 := by
    rw [← hz]; unfold primaryBoundSquared; exact le_max_of_le_left (le_max_right _ _)
  have hProductSqDimLe := dim_mono_of_ne_zero (pow_ne_zero 2 (mul_ne_zero hMinNe hFNe5)) hXNe8 hProductSqLeXSq2
  rw [dim_pow_of_ne_zero3 (mul_ne_zero hMinNe hFNe5), dim_pow_of_ne_zero3 hX,
    dim_mul_of_ne_zero2 hMinNe hFNe5, hnn, hep] at hProductSqDimLe
  have hFour8 : w 4 ≠ 0 := by
    rw [show (4 : F) = 2 ^ 2 by norm_num]; exact hWitness (pow_ne_zero _ h2)
  have hDimTwoNeg2 : size2 (w 2) < 0 := by
    have := dim_strict_mono_of_order_eq (hWitness h2) one_ne_zero (by rw [hOrderZero16, valuation_order_one6]) hTwoLt8
    rwa [dim_one3] at this
  have hDimFour : size2 (w 4) = 2 * size2 (w 2) := by
    rw [show (4 : F) = 2 ^ 2 by norm_num, dim_valuation_pow w h2]; push_cast; ring
  have hFourMulRatioPowNeZero : w 4 * firstPairMaxRatio w c ^ 8 ≠ 0 := mul_ne_zero hFour8 (pow_ne_zero _ hRatioNe7)
  have hI' := dim_strict_mono_of_order_eq hRatioNe9 (pow_ne_zero 8 hQuotientNeZero)
    (by rw [hFirstOrderZero, order_pow_eq_zero5 hQuotientNeZero hSecondOrderZero]) hI
  rw [dim_pow_of_ne_zero3 hQuotientNeZero] at hI'
  push_cast at hI'
  have hDimLt5 : size2 (max (normalizedOcticDifference w c) (w 4 * firstPairMaxRatio w c ^ 8)) < 8 * size2 (pairMaxRatio w c) := by
    rw [dim_max_of_ne_zero2 hRatioNe9 hFourMulRatioPowNeZero, dim_mul_of_ne_zero2 hFour8 (pow_ne_zero _ hRatioNe7),
      dim_pow_of_ne_zero3 hRatioNe7, hem, hDimFour]
    push_cast
    exact max_lt hI' (by linarith)
  have hp0 : octicPairingBoundTerm D w c ≠ 0 := by
    unfold octicPairingBoundTerm
    exact div_ne_zero (mul_ne_zero (pow_ne_zero _ hFNe5) (pow_ne_zero _ hRatioNe9))
      (mul_ne_zero (pow_ne_zero _ hRatioNe7) (max_ne_zero_of_left hRatioNe9))
  have hPrimaryTermDimLe := dim_mono_of_ne_zero hp0 hXNe8 hPrimaryTermLeXSq
  unfold octicPairingBoundTerm at hPrimaryTermDimLe
  rw [dim_div2 (mul_ne_zero (pow_ne_zero _ hFNe5) (pow_ne_zero _ hRatioNe9))
      (mul_ne_zero (pow_ne_zero _ hRatioNe7) (max_ne_zero_of_left hRatioNe9)),
    dim_mul_of_ne_zero2 (pow_ne_zero _ hFNe5) (pow_ne_zero _ hRatioNe9),
    dim_mul_of_ne_zero2 (pow_ne_zero _ hRatioNe7) (max_ne_zero_of_left hRatioNe9),
    dim_pow_of_ne_zero3 hFNe5, dim_pow_of_ne_zero3 hRatioNe9, dim_pow_of_ne_zero3 hRatioNe7,
    dim_pow_of_ne_zero3 hX, hem, hep, hnb] at hPrimaryTermDimLe
  rw [hDegEq37] at hDimLt5 hI'
  rw [hDegEq37] at hPrimaryTermDimLe
  rw [hnb] at hI'
  push_cast at hProductSqDimLe hPrimaryTermDimLe
  refine ⟨E, hPos70, hMinorLeE, by linarith, by linarith, by linarith⟩

theorem translated_symbol_selection_bound (hR : DyadicOcticApproximationBounds) (hC : Choice) (hT : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (ha : NondegenerateSolution D a) (htop : Top S a (algebraMap K F z) X) (i : Fin 3) (b : Fin 4 → F)
    (hb : b = reorderCoordinates (algebraMap K F z) i a) (hConfig3 : ValuationAdmissibility D S.projectedUnitValuation S.δ0 b X)
    (hI : normalizedOcticDifference S.projectedUnitValuation b < pairMaxRatio S.projectedUnitValuation b ^ 8) (d : S.Dir) :
    S.w d (weightedSymbol D (S.δ d) b - weightedSymbol D S.δ0 b) < X := by
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hTwoLt8 : S.projectedUnitValuation 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have hBSpec : NondegenerateSolution D b := by
    rw [hb]; exact (hC K F D S.projectedUnitValuation S.δ0 a (algebraMap K F z) hTwoLt8 S.generatorPencil2 hz' ha (i, false)).1
  obtain ⟨heq, hNonzero, hoff, hBAux⟩ := hBSpec
  have hbe : octicDifference b ≠ 0 := sub_ne_zero.mpr hoff.1
  have h2 : (2 : F) ≠ 0 := by
    have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
    exact two_ne_zero
  have hX : X ≠ 0 := htop.1.1
  have hOrderX2 : secondaryOrder X = 0 := htop.1.2.1
  have hWitness : ∀ {x : F}, x ≠ 0 → S.projectedUnitValuation x ≠ 0 := fun hx => (Valuation.ne_zero_iff _).2 hx
  have hOrderZero16 := S.real2
  have hDimTwoNeg2 : size2 (S.projectedUnitValuation 2) < 0 := by
    have := dim_strict_mono_of_order_eq (hWitness h2) one_ne_zero (by rw [hOrderZero16, valuation_order_one6]) hTwoLt8
    rwa [dim_one3] at this
  have hExistsComboBound : ∃ E : Γ, E ≠ 0 ∧ S.projectedUnitValuation (derivativeBracket D b 3 1) ≤ E ∧
      max (size2 (S.projectedUnitValuation (derivativeBracket D b 0 1))) (size2 (S.projectedUnitValuation (derivativeBracket D b 2 3))) + size2 E - 4 * size2 (maxCoordValuation S.projectedUnitValuation b) ≤
        size2 X ∧
      2 * size2 E + size2 (S.projectedUnitValuation (octicDifference b)) - 6 * size2 (maxCoordValuation S.projectedUnitValuation b) -
        6 * min (max (size2 (S.projectedUnitValuation (b 0))) (size2 (S.projectedUnitValuation (b 1))))
          (max (size2 (S.projectedUnitValuation (b 2))) (size2 (S.projectedUnitValuation (b 3)))) < size2 X ∧
      size2 (S.projectedUnitValuation (octicDifference b)) < 8 * min (max (size2 (S.projectedUnitValuation (b 0))) (size2 (S.projectedUnitValuation (b 1))))
               (max (size2 (S.projectedUnitValuation (b 2))) (size2 (S.projectedUnitValuation (b 3)))) := by
    obtain ⟨s, hRs, hChoiceSpec, -⟩ := hConfig3.1
    cases s
    · obtain ⟨E, hPos70, hMinorLeE, c1, c2, hSymbolBound3⟩ := weighted_symbol_valuation_bound D S.projectedUnitValuation S.δ0 b X hOrderZero16 h2 hTwoLt8 hNonzero hbe
        (hBAux 0 1 (by decide)) (hBAux 2 3 (by decide)) hX hRs hChoiceSpec hI
      exact ⟨E, hPos70, hMinorLeE 3 1, c1, c2, hSymbolBound3⟩
    · have hUnitBSwap : octicDifference (swapPairs3 b) = octicDifference b := by
        show b 2 ^ 8 - b 3 ^ 8 = b 0 ^ 8 - b 1 ^ 8
        linear_combination (-1 : F) * heq
      have hFirstSwap : normalizedOcticDifference S.projectedUnitValuation (swapPairs3 b) = normalizedOcticDifference S.projectedUnitValuation b := by
        unfold normalizedOcticDifference; rw [hUnitBSwap, coordinate_sup_swap_pairs2]
      have hSecondSwap : pairMaxRatio S.projectedUnitValuation (swapPairs3 b) = pairMaxRatio S.projectedUnitValuation b := by
        unfold pairMaxRatio; rw [coordinate_sup_swap_pairs2, min_comm]; rfl
      obtain ⟨E, hPos70, hMinorLeE, c1, c2, hSymbolBound3⟩ := weighted_symbol_valuation_bound D S.projectedUnitValuation S.δ0 (swapPairs3 b) X hOrderZero16 h2
        hTwoLt8 (fun j => by fin_cases j <;> exact hNonzero _) (hUnitBSwap ▸ hbe)
        (hBAux 2 3 (by decide)) (hBAux 0 1 (by decide)) hX hRs hChoiceSpec
        (by rw [hFirstSwap, hSecondSwap]; exact hI)
      have e1 : max (size2 (S.projectedUnitValuation (derivativeBracket D (swapPairs3 b) 0 1))) (size2 (S.projectedUnitValuation (derivativeBracket D (swapPairs3 b) 2 3))) =
          max (size2 (S.projectedUnitValuation (derivativeBracket D b 0 1))) (size2 (S.projectedUnitValuation (derivativeBracket D b 2 3))) := max_comm _ _
      have e2 : min (max (size2 (S.projectedUnitValuation (swapPairs3 b 0))) (size2 (S.projectedUnitValuation (swapPairs3 b 1))))
          (max (size2 (S.projectedUnitValuation (swapPairs3 b 2))) (size2 (S.projectedUnitValuation (swapPairs3 b 3)))) =
          min (max (size2 (S.projectedUnitValuation (b 0))) (size2 (S.projectedUnitValuation (b 1))))
            (max (size2 (S.projectedUnitValuation (b 2))) (size2 (S.projectedUnitValuation (b 3)))) := min_comm _ _
      rw [e1, coordinate_sup_swap_pairs2] at c1
      rw [e2, coordinate_sup_swap_pairs2, hUnitBSwap] at c2
      rw [e2, hUnitBSwap] at hSymbolBound3
      exact ⟨E, hPos70, hMinorLeE 1 3, c1, c2, hSymbolBound3⟩
  obtain ⟨E, hPos70, hEUpper4, c1, c2, hSymbolBound3⟩ := hExistsComboBound
  have hDimEq01 : size2 (S.projectedUnitValuation (b 0)) = size2 (S.projectedUnitValuation (b 1)) := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hlt | hlt
    · have hw : S.projectedUnitValuation (b 0 ^ 8) < S.projectedUnitValuation (b 1 ^ 8) :=
        lt_of_dim_lt_of_ne_zero (hWitness (pow_ne_zero _ (hNonzero 0))) (hWitness (pow_ne_zero _ (hNonzero 1)))
          (by rw [dim_valuation_pow _ (hNonzero 0), dim_valuation_pow _ (hNonzero 1)]; push_cast
              linarith)
      have e := congrArg size2 (Valuation.map_sub_eq_of_lt_right S.projectedUnitValuation hw)
      rw [dim_valuation_pow _ (hNonzero 1)] at e
      push_cast at e
      have hm := min_le_left (max (size2 (S.projectedUnitValuation (b 0))) (size2 (S.projectedUnitValuation (b 1))))
        (max (size2 (S.projectedUnitValuation (b 2))) (size2 (S.projectedUnitValuation (b 3))))
      have hDimLt5 := max_eq_right hlt.le
      have : size2 (S.projectedUnitValuation (octicDifference b)) = 8 * size2 (S.projectedUnitValuation (b 1)) := e
      linarith
    · have hw : S.projectedUnitValuation (b 1 ^ 8) < S.projectedUnitValuation (b 0 ^ 8) :=
        lt_of_dim_lt_of_ne_zero (hWitness (pow_ne_zero _ (hNonzero 1))) (hWitness (pow_ne_zero _ (hNonzero 0)))
          (by rw [dim_valuation_pow _ (hNonzero 0), dim_valuation_pow _ (hNonzero 1)]; push_cast
              linarith)
      have e := congrArg size2 (Valuation.map_sub_eq_of_lt_left S.projectedUnitValuation hw)
      rw [dim_valuation_pow _ (hNonzero 0)] at e
      push_cast at e
      have hm := min_le_left (max (size2 (S.projectedUnitValuation (b 0))) (size2 (S.projectedUnitValuation (b 1))))
        (max (size2 (S.projectedUnitValuation (b 2))) (size2 (S.projectedUnitValuation (b 3))))
      have hDimLt5 := max_eq_left hlt.le
      have : size2 (S.projectedUnitValuation (octicDifference b)) = 8 * size2 (S.projectedUnitValuation (b 0)) := e
      linarith
  have hUnitEq6 : octicDifference b = b 2 ^ 8 - b 3 ^ 8 := by unfold octicDifference; linear_combination heq
  have hDimCombo32Eq : size2 (S.projectedUnitValuation (b 2)) = size2 (S.projectedUnitValuation (b 3)) := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hlt | hlt
    · have hw : S.projectedUnitValuation (b 2 ^ 8) < S.projectedUnitValuation (b 3 ^ 8) :=
        lt_of_dim_lt_of_ne_zero (hWitness (pow_ne_zero _ (hNonzero 2))) (hWitness (pow_ne_zero _ (hNonzero 3)))
          (by rw [dim_valuation_pow _ (hNonzero 2), dim_valuation_pow _ (hNonzero 3)]; push_cast
              linarith)
      have e := congrArg size2 (Valuation.map_sub_eq_of_lt_right S.projectedUnitValuation hw)
      rw [dim_valuation_pow _ (hNonzero 3), ← hUnitEq6] at e
      push_cast at e
      have hm := min_le_right (max (size2 (S.projectedUnitValuation (b 0))) (size2 (S.projectedUnitValuation (b 1))))
        (max (size2 (S.projectedUnitValuation (b 2))) (size2 (S.projectedUnitValuation (b 3))))
      have hDimLt5 := max_eq_right hlt.le
      linarith
    · have hw : S.projectedUnitValuation (b 3 ^ 8) < S.projectedUnitValuation (b 2 ^ 8) :=
        lt_of_dim_lt_of_ne_zero (hWitness (pow_ne_zero _ (hNonzero 3))) (hWitness (pow_ne_zero _ (hNonzero 2)))
          (by rw [dim_valuation_pow _ (hNonzero 2), dim_valuation_pow _ (hNonzero 3)]; push_cast
              linarith)
      have e := congrArg size2 (Valuation.map_sub_eq_of_lt_left S.projectedUnitValuation hw)
      rw [dim_valuation_pow _ (hNonzero 2), ← hUnitEq6] at e
      push_cast at e
      have hm := min_le_right (max (size2 (S.projectedUnitValuation (b 0))) (size2 (S.projectedUnitValuation (b 1))))
        (max (size2 (S.projectedUnitValuation (b 2))) (size2 (S.projectedUnitValuation (b 3))))
      have hDimLt5 := max_eq_left hlt.le
      linarith
  have hτ : size2 (maxCoordValuation S.projectedUnitValuation b) = max (size2 (S.projectedUnitValuation (b 1))) (size2 (S.projectedUnitValuation (b 3))) := by
    rw [coordinate_sup_pair_expansion, dim_max_of_ne_zero2 (max_ne_zero_of_left (hWitness (hNonzero 0)))
      (max_ne_zero_of_left (hWitness (hNonzero 2))), dim_max_of_ne_zero2 (hWitness (hNonzero 0)) (hWitness (hNonzero 1)),
      dim_max_of_ne_zero2 (hWitness (hNonzero 2)) (hWitness (hNonzero 3)), hDimEq01, hDimCombo32Eq, max_self, max_self]
  rw [hDimEq01, hDimCombo32Eq, max_self, max_self] at c2
  rw [hτ] at c1 c2
  have hmm := min_add_max (size2 (S.projectedUnitValuation (b 1))) (size2 (S.projectedUnitValuation (b 3)))
  have hε : size2 (S.projectedUnitValuation (derivativeBracket D b 3 1)) ≤ size2 E :=
    dim_mono_of_ne_zero (hWitness (hBAux 3 1 (by decide))) hPos70 hEUpper4
  have hComboDimTwoThreeSwap : size2 (S.projectedUnitValuation (derivativeBracket D b 2 3)) = size2 (S.projectedUnitValuation (derivativeBracket D b 3 2)) := by
    rw [show derivativeBracket D b 2 3 = -derivativeBracket D b 3 2 by unfold derivativeBracket; ring, Valuation.map_neg]
  have hComboDimOneZeroSwap : size2 (S.projectedUnitValuation (derivativeBracket D b 1 0)) = size2 (S.projectedUnitValuation (derivativeBracket D b 0 1)) := by
    rw [show derivativeBracket D b 1 0 = -derivativeBracket D b 0 1 by unfold derivativeBracket; ring, Valuation.map_neg]
  have hLamNeZero : lam D b ≠ 0 := by
    unfold lam; exact div_ne_zero (hBAux 3 1 (by decide)) (mul_ne_zero (hNonzero 1) (hNonzero 3))
  have hDimLamExpansion : size2 (S.projectedUnitValuation (lam D b)) =
      size2 (S.projectedUnitValuation (derivativeBracket D b 3 1)) - size2 (S.projectedUnitValuation (b 1)) - size2 (S.projectedUnitValuation (b 3)) := by
    unfold lam
    rw [dim_valuation_div _ (hBAux 3 1 (by decide)) (mul_ne_zero (hNonzero 1) (hNonzero 3)),
      dim_valuation_mul _ (hNonzero 1) (hNonzero 3)]
    ring
  have hm1 := le_max_left (size2 (S.projectedUnitValuation (derivativeBracket D b 0 1))) (size2 (S.projectedUnitValuation (derivativeBracket D b 2 3)))
  have hComboTwoThreeDimLeMax := le_max_right (size2 (S.projectedUnitValuation (derivativeBracket D b 0 1))) (size2 (S.projectedUnitValuation (derivativeBracket D b 2 3)))
  have hBZeroNeZero := hNonzero 0
  have hb1 := hNonzero 1
  have hb2 := hNonzero 2
  have hBThreeNeZero := hNonzero 3
  have hComboThreeOneNeZero := hBAux 3 1 (by decide)
  have hTest32 := hBAux 3 2 (by decide)
  have hTest10 := hBAux 1 0 (by decide)
  obtain ⟨φ, hφ⟩ := S.compat d
  have he : ∀ x, S.projectedUnitValuation (S.δ d x - S.δ0 x - φ * D x) ≤ S.projectedUnitValuation 2 * S.projectedUnitValuation x := fun x => by
    have := hφ x; rwa [Nat.cast_ofNat] at this
  have hg : octicDifference b / b 3 ^ 8 ≠ 0 := div_ne_zero hbe (pow_ne_zero _ hBThreeNeZero)
  have hh : b 1 / b 3 ≠ 0 := div_ne_zero hb1 hBThreeNeZero
  have hdiff : weightedSymbol D (S.δ d) b - weightedSymbol D S.δ0 b =
      octicDifference b * lam D b / (2 * b 1 ^ 4 * b 3 ^ 4) *
        ((S.δ d (octicDifference b / b 3 ^ 8) - S.δ0 (octicDifference b / b 3 ^ 8) - φ * D (octicDifference b / b 3 ^ 8)) /
          (octicDifference b / b 3 ^ 8) * (D (b 1 / b 3) / (b 1 / b 3))) -
      octicDifference b * lam D b / (2 * b 1 ^ 4 * b 3 ^ 4) *
        ((S.δ d (b 1 / b 3) - S.δ0 (b 1 / b 3) - φ * D (b 1 / b 3)) / (b 1 / b 3) *
          (D (octicDifference b / b 3 ^ 8) / (octicDifference b / b 3 ^ 8))) := by
    have e : weightedSymbol D (S.δ d) b - weightedSymbol D S.δ0 b = octicDifference b * lam D b / (2 * b 1 ^ 4 * b 3 ^ 4) *
        (symbol D (S.δ d) (octicDifference b / b 3 ^ 8) (b 1 / b 3) -
          symbol D S.δ0 (octicDifference b / b 3 ^ 8) (b 1 / b 3)) := by
      unfold weightedSymbol; ring
    rw [e, symbol_path_change_identity D S.δ0 (S.δ d) φ _ _ hg hh, mul_sub]
  have hSymbolDiffLtX : S.projectedUnitValuation (weightedSymbol D (S.δ d) b - weightedSymbol D S.δ0 b) < X := by
    rw [hdiff]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
    · refine lt_of_le_of_lt (valuation_mul_error_ratio_le _ _ _ _ _ hg (he _)) ?_
      rw [octic_ratio_derivative_identity D b hb1 hBThreeNeZero]
      apply lt_of_dim_lt_of_ne_zero (hWitness (by simp [hbe, hLamNeZero, h2, hb1, hBThreeNeZero])) hX
      simp (disch := simp [hbe, hLamNeZero, h2, hb1, hBThreeNeZero]) only [dim_valuation_mul,
        dim_valuation_div, dim_valuation_pow]
      push_cast
      linarith
    · rcases le_total (size2 (S.projectedUnitValuation (b 3))) (size2 (S.projectedUnitValuation (b 1))) with hle | hle
      · have hMaxRight := max_eq_left hle
        rw [max_eq_left hle] at c1 c2
        rw [octic_balance_derivative_identity D b hBThreeNeZero heq hbe]
        refine lt_of_le_of_lt (valuation_mul_error_ratio_le _ _ _ _ _ hh (he _)) ?_
        apply lt_of_dim_lt_of_ne_zero (hWitness (by simp [hbe, hLamNeZero, h2, hb1, hBThreeNeZero, hb2, hTest32])) hX
        simp (disch := simp [hbe, hLamNeZero, h2, hb1, hBThreeNeZero, hb2, hTest32]) only [dim_valuation_mul,
          dim_valuation_div, dim_valuation_pow]
        push_cast
        linarith
      · have hMaxRight := max_eq_right hle
        rw [max_eq_right hle] at c1 c2
        rw [octic_ratio_derivative_of_balance D b hb1 hBThreeNeZero hbe, mul_add, mul_add]
        refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
        · refine lt_of_le_of_lt (valuation_mul_error_ratio_le _ _ _ _ _ hh (he _)) ?_
          apply lt_of_dim_lt_of_ne_zero (hWitness (by simp [hbe, hLamNeZero, h2, hb1, hBThreeNeZero, hBZeroNeZero, hTest10])) hX
          simp (disch := simp [hbe, hLamNeZero, h2, hb1, hBThreeNeZero, hBZeroNeZero, hTest10]) only
            [dim_valuation_mul, dim_valuation_div, dim_valuation_pow]
          push_cast
          linarith
        · refine lt_of_le_of_lt (valuation_mul_error_ratio_le _ _ _ _ _ hh (he _)) ?_
          apply lt_of_dim_lt_of_ne_zero (hWitness (by simp [hbe, hLamNeZero, h2, hb1, hBThreeNeZero, hComboThreeOneNeZero])) hX
          simp (disch := simp [hbe, hLamNeZero, h2, hb1, hBThreeNeZero, hComboThreeOneNeZero]) only
            [dim_valuation_mul, dim_valuation_div, dim_valuation_pow]
          push_cast
          linarith
  by_cases hDirComp : weightedSymbol D (S.δ d) b - weightedSymbol D S.δ0 b = 0
  · rw [hDirComp, map_zero]; exact zero_lt_iff.2 hX
  · apply lt_of_dim_lt_of_ne_zero ((Valuation.ne_zero_iff _).2 hDirComp) hX
    rw [S.size]
    exact dim_strict_mono_of_order_eq (hWitness hDirComp) hX (by rw [hOrderZero16, hOrderX2]) hSymbolDiffLtX

theorem dim_of_lex_coe (a : Multiplicative (ℝ ×ₗ ℤ)) :
    size2 (a : Γ) = (ofLex (Multiplicative.toAdd a)).1 := by
  unfold size2
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]

theorem order_of_lex_coe (a : Multiplicative (ℝ ×ₗ ℤ)) :
    secondaryOrder (a : Γ) = -(ofLex (Multiplicative.toAdd a)).2 := by
  unfold secondaryOrder
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]

theorem dim_mul_nonzero2 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : size2 (x * y) = size2 x + size2 y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [← WithZero.coe_mul, dim_of_lex_coe, dim_of_lex_coe, dim_of_lex_coe, toAdd_mul,
    ofLex_add, Prod.fst_add]

theorem dim_inv_nonzero2 {x : Γ} (hx : x ≠ 0) : size2 x⁻¹ = -size2 x := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  rw [← WithZero.coe_inv, dim_of_lex_coe, dim_of_lex_coe, toAdd_inv, ofLex_neg,
    Prod.fst_neg]

theorem dim_div_nonzero {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : size2 (x / y) = size2 x - size2 y := by
  rw [div_eq_mul_inv, dim_mul_nonzero2 hx (inv_ne_zero hy), dim_inv_nonzero2 hy]; ring

theorem dim_pow_nonzero {x : Γ} (hx : x ≠ 0) (n : ℕ) : size2 (x ^ n) = n * size2 x := by
  induction n with
  | zero =>
    have : (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
    rw [pow_zero, this, dim_of_lex_coe]; simp
  | succ n ih =>
    rw [pow_succ, dim_mul_nonzero2 (pow_ne_zero _ hx) hx, ih]; push_cast; ring

theorem dim_le_of_nonzero_le {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : x ≤ y) : size2 x ≤ size2 y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [dim_of_lex_coe, dim_of_lex_coe]
  have h' := Multiplicative.toAdd_le.2 (WithZero.coe_le_coe.1 h)
  rcases Prod.Lex.le_iff.1 h' with h2 | ⟨h2, _⟩
  · exact h2.le
  · exact h2.le

theorem lt_of_dim_lt_right_ne_zero {x y : Γ} (hy : y ≠ 0) (h : size2 x < size2 y) : x < y := by
  by_cases hx : x = 0
  · rw [hx]; exact zero_lt_iff.2 hy
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [dim_of_lex_coe, dim_of_lex_coe] at h
  exact WithZero.coe_lt_coe.2 (Multiplicative.toAdd_lt.1 (Prod.Lex.lt_iff.2 (Or.inl h)))

theorem dim_lt_of_order_eq_and_lt {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (ho : secondaryOrder x = secondaryOrder y) (h : x < y) :
    size2 x < size2 y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [dim_of_lex_coe, dim_of_lex_coe]
  rw [order_of_lex_coe, order_of_lex_coe] at ho
  have h' := Multiplicative.toAdd_lt.2 (WithZero.coe_lt_coe.1 h)
  rcases Prod.Lex.lt_iff.1 h' with h2 | ⟨_, h2⟩
  · exact h2
  · omega

theorem path_product_error_bound {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (ap : IsApproximateDerivation2 2 w δ) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    w (δ (g * h) / (g * h) - δ g / g - δ h / h) ≤ w 2 := by
  have e : δ (g * h) / (g * h) - δ g / g - δ h / h = (δ (g * h) - g * δ h - h * δ g) / (g * h) := by
    field_simp; ring
  have hw : 0 < w (g * h) := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 (mul_ne_zero hg hh)
  rw [e, map_div₀, div_le_iff₀ hw, map_mul]
  exact ap.mul g h

theorem path_one_le_two {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (ap : IsApproximateDerivation2 2 w δ) : w (δ 1) ≤ w 2 := by
  have h := ap.mul 1 1
  have e : δ (1 * 1) - 1 * δ 1 - 1 * δ 1 = -(δ 1) := by rw [mul_one]; ring
  rw [e, Valuation.map_neg, map_one, mul_one, mul_one] at h
  exact h

theorem path_power_error_bound {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (ap : IsApproximateDerivation2 2 w δ) {h : F} (hh : h ≠ 0) (n : ℕ) :
    w (δ (h ^ n) / h ^ n - n * (δ h / h)) ≤ w 2 := by
  induction n with
  | zero => simpa using path_one_le_two ap
  | succ n ih =>
    have e : δ (h ^ (n + 1)) / h ^ (n + 1) - ((n + 1 : ℕ) : F) * (δ h / h) =
        (δ (h ^ n * h) / (h ^ n * h) - δ (h ^ n) / h ^ n - δ h / h) +
          (δ (h ^ n) / h ^ n - n * (δ h / h)) := by
      rw [pow_succ]; push_cast; ring
    rw [e]
    exact Valuation.map_add_le _ (path_product_error_bound ap (pow_ne_zero _ hh) hh) ih

theorem symbol_quotient_identity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) {g1 h1 h2 : F} (hg : g1 ≠ 0) (hRatioNe8 : h1 ≠ 0) (h2n : h2 ≠ 0) (hm : h2 * h1 = 1) :
    symbol D δ (g1 * h2 ^ 8) h2 + symbol D δ g1 h1 =
      D h1 / h1 * (δ g1 / g1 - δ (g1 * h2 ^ 8) / (g1 * h2 ^ 8) + 8 * (δ h2 / h2)) -
        D g1 / g1 * (δ h1 / h1 + δ h2 / h2) := by
  have e1 : D h2 = -h2 ^ 2 * D h1 := by
    rw [Derivation.leibniz_of_mul_eq_one D hm, smul_eq_mul]
  have e2 : D (g1 * h2 ^ 8) = g1 * (8 * h2 ^ 7 * D h2) + h2 ^ 8 * D g1 := by
    rw [Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul]; push_cast; ring
  have hOneEqReciprocalTwo : h1 = 1 / h2 := by field_simp; linear_combination hm
  unfold symbol
  rw [e2, e1]
  subst hOneEqReciprocalTwo
  field_simp
  ring

theorem path_symbol_quotient_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (ap : IsApproximateDerivation2 2 w δ) (b : Fin 4 → F) (hb : ∀ j, b j ≠ 0)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (hbe : octicDifference b ≠ 0) (htwo : (2 : F) ≠ 0) :
    w (weightedSymbol D δ (swapPairs3 b) - weightedSymbol D δ b) ≤
      max (w (octicDifference b * lam D b * (D (b 1 / b 3) / (b 1 / b 3)) / (b 1 ^ 4 * b 3 ^ 4)))
        (w (octicDifference b * lam D b * (D (octicDifference b / b 3 ^ 8) / (octicDifference b / b 3 ^ 8)) / (b 1 ^ 4 * b 3 ^ 4))) := by
  have hEntryOne3 := hb 1
  have hEntryThree2 := hb 3
  have hUnitSwap : octicDifference (swapPairs3 b) = octicDifference b := by
    show b 2 ^ 8 - b 3 ^ 8 = b 0 ^ 8 - b 1 ^ 8
    linear_combination (-1 : F) * heq
  have hLamSwap3 : lam D (swapPairs3 b) = -lam D b := by
    show (b 1 * D (b 3) - b 3 * D (b 1)) / (b 3 * b 1) =
      -((b 3 * D (b 1) - b 1 * D (b 3)) / (b 1 * b 3))
    field_simp; ring
  have hg1 : octicDifference b / b 3 ^ 8 ≠ 0 := div_ne_zero hbe (pow_ne_zero _ hEntryThree2)
  have hRatioNe8 : b 1 / b 3 ≠ 0 := div_ne_zero hEntryOne3 hEntryThree2
  have h2n : b 3 / b 1 ≠ 0 := div_ne_zero hEntryThree2 hEntryOne3
  have hm : b 3 / b 1 * (b 1 / b 3) = 1 := by field_simp
  have hg2 : octicDifference b / b 1 ^ 8 = octicDifference b / b 3 ^ 8 * (b 3 / b 1) ^ 8 := by field_simp
  have eA : weightedSymbol D δ (swapPairs3 b) = octicDifference b * (-lam D b) *
      symbol D δ (octicDifference b / b 3 ^ 8 * (b 3 / b 1) ^ 8) (b 3 / b 1) / (2 * b 3 ^ 4 * b 1 ^ 4) := by
    show octicDifference (swapPairs3 b) * lam D (swapPairs3 b) * symbol D δ (octicDifference (swapPairs3 b) / b 1 ^ 8) (b 3 / b 1) /
      (2 * b 3 ^ 4 * b 1 ^ 4) = _
    rw [hUnitSwap, hLamSwap3, hg2]
  have eB : weightedSymbol D δ b = octicDifference b * lam D b * symbol D δ (octicDifference b / b 3 ^ 8) (b 1 / b 3) /
      (2 * b 1 ^ 4 * b 3 ^ 4) := rfl
  have key : weightedSymbol D δ (swapPairs3 b) - weightedSymbol D δ b = -(octicDifference b * lam D b / (2 * b 1 ^ 4 * b 3 ^ 4)) *
      (symbol D δ (octicDifference b / b 3 ^ 8 * (b 3 / b 1) ^ 8) (b 3 / b 1) +
        symbol D δ (octicDifference b / b 3 ^ 8) (b 1 / b 3)) := by
    rw [eA, eB]; ring
  rw [key, symbol_quotient_identity D δ hg1 hRatioNe8 h2n hm]
  set g1 := octicDifference b / b 3 ^ 8
  set h1 := b 1 / b 3
  set h2 := b 3 / b 1
  set e1 := δ h1 / h1 + δ h2 / h2
  set e2 := δ g1 / g1 - δ (g1 * h2 ^ 8) / (g1 * h2 ^ 8) + 8 * (δ h2 / h2)
  set T1 := octicDifference b * lam D b * (D h1 / h1) / (b 1 ^ 4 * b 3 ^ 4)
  set scaledLogDerivative := octicDifference b * lam D b * (D g1 / g1) / (b 1 ^ 4 * b 3 ^ 4)
  have he1 : w e1 ≤ w 2 := by
    have e : e1 = -(δ (h2 * h1) / (h2 * h1) - δ h2 / h2 - δ h1 / h1) + δ 1 := by
      rw [hm]; simp only [div_one, e1]; ring
    rw [e]
    exact Valuation.map_add_le _ (by rw [Valuation.map_neg]; exact path_product_error_bound ap h2n hRatioNe8)
      (path_one_le_two ap)
  have hErrLe22 : w e2 ≤ w 2 := by
    have e : e2 = -(δ (g1 * h2 ^ 8) / (g1 * h2 ^ 8) - δ g1 / g1 - δ (h2 ^ 8) / h2 ^ 8) +
        -(δ (h2 ^ 8) / h2 ^ 8 - ((8 : ℕ) : F) * (δ h2 / h2)) := by
      simp only [e2]; push_cast; ring
    rw [e]
    exact Valuation.map_add_le _
      (by rw [Valuation.map_neg]; exact path_product_error_bound ap hg1 (pow_ne_zero _ h2n))
      (by rw [Valuation.map_neg]; exact path_power_error_bound ap h2n 8)
  have hTwoLt8 : w 2 ≠ 0 := (Valuation.ne_zero_iff _).2 htwo
  have e : -(octicDifference b * lam D b / (2 * b 1 ^ 4 * b 3 ^ 4)) * (D h1 / h1 * e2 - D g1 / g1 * e1) =
      -(T1 * (e2 / 2) - scaledLogDerivative * (e1 / 2)) := by
    simp only [T1, scaledLogDerivative]; field_simp
  have hq : ∀ e : F, w e ≤ w 2 → w (e / 2) ≤ 1 := by
    intro e he
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 hTwoLt8), one_mul]; exact he
  rw [e, Valuation.map_neg]
  refine (Valuation.map_sub _ _ _).trans (max_le_max ?_ ?_)
  · rw [map_mul]; exact mul_le_of_le_one_right' (hq _ hErrLe22)
  · rw [map_mul]; exact mul_le_of_le_one_right' (hq _ he1)

theorem octic_difference_swap_pairs {F : Type} [Field F] (b : Fin 4 → F)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) : octicDifference (swapPairs3 b) = octicDifference b := by
  show b 2 ^ 8 - b 3 ^ 8 = b 0 ^ 8 - b 1 ^ 8
  linear_combination (-1 : F) * heq

theorem dim_one_of_lex : size2 (1 : Γ) = 0 := by
  have : (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
  rw [this, dim_of_lex_coe]; simp

theorem valuation_dim_mul {F : Type} [Field F] (w : Valuation F Γ) {g h : F} (hg : g ≠ 0)
    (hh : h ≠ 0) : size2 (w (g * h)) = size2 (w g) + size2 (w h) := by
  rw [map_mul]
  exact dim_mul_nonzero2 ((Valuation.ne_zero_iff _).2 hg) ((Valuation.ne_zero_iff _).2 hh)

theorem valuation_dim_div {F : Type} [Field F] (w : Valuation F Γ) {g h : F} (hg : g ≠ 0)
    (hh : h ≠ 0) : size2 (w (g / h)) = size2 (w g) - size2 (w h) := by
  rw [map_div₀]
  exact dim_div_nonzero ((Valuation.ne_zero_iff _).2 hg) ((Valuation.ne_zero_iff _).2 hh)

theorem valuation_dim_pow {F : Type} [Field F] (w : Valuation F Γ) {g : F} (hg : g ≠ 0)
    (n : ℕ) : size2 (w (g ^ n)) = n * size2 (w g) := by
  rw [map_pow]
  exact dim_pow_nonzero ((Valuation.ne_zero_iff _).2 hg) n

theorem coordinate_sup_eq_max_of_pairs {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    maxCoordValuation w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  unfold maxCoordValuation
  rw [show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} from by decide]
  simp [Finset.sup_insert, max_assoc]

theorem directional_ratio_comparison {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0)
    (hlt : S.projectedUnitValuation g < S.projectedUnitValuation h) : S.w d g < S.w d h :=
  lt_of_dim_lt_right_ne_zero ((Valuation.ne_zero_iff _).2 hh) (by
    rw [S.size, S.size]
    exact dim_lt_of_order_eq_and_lt ((Valuation.ne_zero_iff _).2 hg) ((Valuation.ne_zero_iff _).2 hh)
      (by rw [S.real2, S.real2]) hlt)

theorem pair_max_lt_iff_ratio_lt_one {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (hc : c 0 ≠ 0) :
    (max (w (c 0)) (w (c 1)) < max (w (c 2)) (w (c 3)) → firstPairMaxRatio w c < 1) ∧
    (max (w (c 2)) (w (c 3)) ≤ max (w (c 0)) (w (c 1)) → firstPairMaxRatio w c = 1) := by
  have h0 : max (w (c 0)) (w (c 1)) ≠ 0 := ne_of_gt (lt_of_lt_of_le
    (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hc)) (le_max_left _ _))
  unfold firstPairMaxRatio
  rw [coordinate_sup_eq_max_of_pairs]
  constructor
  · intro h
    rw [max_eq_right h.le, div_lt_one₀ (lt_of_le_of_lt zero_le h)]
    exact h
  · intro h
    rw [max_eq_left h, div_self h0]

theorem translated_pair_selection_bound (hR : DyadicOcticApproximationBounds) (hC : Choice) (hT : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (ha : NondegenerateSolution D a) (htop : Top S a (algebraMap K F z) X) (i : Fin 3) (b : Fin 4 → F)
    (hb : b = reorderCoordinates (algebraMap K F z) i a) (hConfig3 : ValuationAdmissibility D S.projectedUnitValuation S.δ0 b X)
    (hI : normalizedOcticDifference S.projectedUnitValuation b < pairMaxRatio S.projectedUnitValuation b ^ 8) (d : S.Dir) (hd : IsAdmissibleBlock D (S.w d) (S.δ d) (swapPairs3 b)) :
    S.w d (weightedSymbol D (S.δ d) (swapPairs3 b) - weightedSymbol D (S.δ d) b) < X := by
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hProperty5 : NondegenerateSolution D b := by
    have h := (hC K F D S.projectedUnitValuation S.δ0 a (algebraMap K F z) S.small S.generatorPencil2 hz' ha (i, false)).1
    rw [hb]; simpa [selectedColumn, homogeneous_vanish_of_generic] using h
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have htwo : (2 : F) ≠ 0 := two_ne_zero
  have hSolutionNe := hProperty5.ne
  have heq := hProperty5.eq
  have hbe : octicDifference b ≠ 0 := sub_ne_zero.2 hProperty5.off.1
  have hXNe8 : X ≠ 0 := htop.1.1
  have hNonzero : ∀ {v : Valuation F Γ} {g : F}, g ≠ 0 → v g ≠ 0 :=
    fun h => (Valuation.ne_zero_iff _).2 h
  have hPermInvolutive : swapPairs3 (swapPairs3 b) = b := by funext j; fin_cases j <;> rfl
  by_cases hem : firstPairMaxRatio S.projectedUnitValuation b < 1
  · exfalso
    have h1 : max (S.projectedUnitValuation (b 0)) (S.projectedUnitValuation (b 1)) < max (S.projectedUnitValuation (b 2)) (S.projectedUnitValuation (b 3)) := by
      by_contra hc
      rw [(pair_max_lt_iff_ratio_lt_one S.projectedUnitValuation b (hSolutionNe 0)).2 (not_lt.1 hc)] at hem
      exact lt_irrefl _ hem
    have hMaxLt5 : max (S.w d (b 0)) (S.w d (b 1)) < max (S.w d (b 2)) (S.w d (b 3)) := by
      rcases le_total (S.projectedUnitValuation (b 2)) (S.projectedUnitValuation (b 3)) with h23 | h23
      · rw [max_eq_right h23] at h1
        exact lt_of_lt_of_le (max_lt
          (directional_ratio_comparison S d (hSolutionNe 0) (hSolutionNe 3) (lt_of_le_of_lt (le_max_left _ _) h1))
          (directional_ratio_comparison S d (hSolutionNe 1) (hSolutionNe 3) (lt_of_le_of_lt (le_max_right _ _) h1)))
          (le_max_right _ _)
      · rw [max_eq_left h23] at h1
        exact lt_of_lt_of_le (max_lt
          (directional_ratio_comparison S d (hSolutionNe 0) (hSolutionNe 2) (lt_of_le_of_lt (le_max_left _ _) h1))
          (directional_ratio_comparison S d (hSolutionNe 1) (hSolutionNe 2) (lt_of_le_of_lt (le_max_right _ _) h1)))
          (le_max_left _ _)
    have hA : firstPairMaxRatio (S.w d) (swapPairs3 b) = 1 := (pair_max_lt_iff_ratio_lt_one (S.w d) (swapPairs3 b) (hSolutionNe 2)).2 hMaxLt5.le
    have hB : firstPairMaxRatio (S.w d) b < 1 := (pair_max_lt_iff_ratio_lt_one (S.w d) b (hSolutionNe 0)).1 hMaxLt5
    unfold IsAdmissibleBlock at hd
    rw [if_neg (by rw [hA]; exact lt_irrefl 1), hPermInvolutive] at hd
    rw [hd.1] at hB
    exact lt_irrefl _ hB

  have hDimLeOfSqLe : ∀ {γ : Γ}, γ ≠ 0 → γ ^ 2 ≤ X ^ 2 → size2 γ ≤ size2 X := by
    intro γ hγ h
    have h' := dim_le_of_nonzero_le (pow_ne_zero 2 hγ) (pow_ne_zero 2 hXNe8) h
    rw [dim_pow_nonzero hγ, dim_pow_nonzero hXNe8] at h'
    push_cast at h'; linarith
  have hLastMaxLeFirstMax : max (S.projectedUnitValuation (b 2)) (S.projectedUnitValuation (b 3)) ≤ max (S.projectedUnitValuation (b 0)) (S.projectedUnitValuation (b 1)) := by
    by_contra hc; exact hem ((pair_max_lt_iff_ratio_lt_one S.projectedUnitValuation b (hSolutionNe 0)).1 (not_le.1 hc))
  have hnA : maxCoordValuation S.projectedUnitValuation b = max (S.projectedUnitValuation (b 0)) (S.projectedUnitValuation (b 1)) := by
    rw [coordinate_sup_eq_max_of_pairs, max_eq_left hLastMaxLeFirstMax]
  have hFirstPairMaxPos : 0 < max (S.projectedUnitValuation (b 0)) (S.projectedUnitValuation (b 1)) :=
    lt_of_lt_of_le (zero_lt_iff.2 (hNonzero (hSolutionNe 0))) (le_max_left _ _)
  have hUnitBLtLastMaxPow : S.projectedUnitValuation (octicDifference b) < max (S.projectedUnitValuation (b 2)) (S.projectedUnitValuation (b 3)) ^ 8 := by
    have h := hI
    unfold normalizedOcticDifference pairMaxRatio at h
    rw [hnA, min_eq_right hLastMaxLeFirstMax, div_pow, div_lt_div_iff_of_pos_right (pow_pos hFirstPairMaxPos 8)] at h
    exact h
  have hUnitEq6 : octicDifference b = b 2 ^ 8 - b 3 ^ 8 := by unfold octicDifference; linear_combination heq
  have h23 : S.projectedUnitValuation (b 2) = S.projectedUnitValuation (b 3) := by
    rcases lt_trichotomy (S.projectedUnitValuation (b 2)) (S.projectedUnitValuation (b 3)) with h | h | h
    · exfalso
      have e : S.projectedUnitValuation (octicDifference b) = S.projectedUnitValuation (b 3) ^ 8 := by
        rw [hUnitEq6, Valuation.map_sub_eq_of_lt_right, map_pow]
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [e, max_eq_right h.le] at hUnitBLtLastMaxPow; exact lt_irrefl _ hUnitBLtLastMaxPow
    · exact h
    · exfalso
      have e : S.projectedUnitValuation (octicDifference b) = S.projectedUnitValuation (b 2) ^ 8 := by
        rw [hUnitEq6, Valuation.map_sub_eq_of_lt_left, map_pow]
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [e, max_eq_left h.le] at hUnitBLtLastMaxPow; exact lt_irrefl _ hUnitBLtLastMaxPow
  have hFirstValEq : S.projectedUnitValuation (b 0) = S.projectedUnitValuation (b 1) := by
    have hMaxPowLe : max (S.projectedUnitValuation (b 2)) (S.projectedUnitValuation (b 3)) ^ 8 ≤ max (S.projectedUnitValuation (b 0)) (S.projectedUnitValuation (b 1)) ^ 8 :=
      pow_le_pow_left₀ zero_le hLastMaxLeFirstMax 8
    rcases lt_trichotomy (S.projectedUnitValuation (b 0)) (S.projectedUnitValuation (b 1)) with h | h | h
    · exfalso
      have e : S.projectedUnitValuation (octicDifference b) = S.projectedUnitValuation (b 1) ^ 8 := by
        unfold octicDifference
        rw [Valuation.map_sub_eq_of_lt_right, map_pow]
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [max_eq_right h.le, ← e] at hMaxPowLe; exact lt_irrefl _ (lt_of_lt_of_le hUnitBLtLastMaxPow hMaxPowLe)
    · exact h
    · exfalso
      have e : S.projectedUnitValuation (octicDifference b) = S.projectedUnitValuation (b 0) ^ 8 := by
        unfold octicDifference
        rw [Valuation.map_sub_eq_of_lt_left, map_pow]
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [max_eq_left h.le, ← e] at hMaxPowLe; exact lt_irrefl _ (lt_of_lt_of_le hUnitBLtLastMaxPow hMaxPowLe)
  rw [hFirstValEq, max_self] at hnA hLastMaxLeFirstMax
  rw [h23, max_self] at hLastMaxLeFirstMax hUnitBLtLastMaxPow
  have hCombo31 : derivativeBracket D b 3 1 ≠ 0 := hProperty5.exists_nondegenerate_index 3 1 (by decide)
  have hDigitBound3 : derivativeBracket D b 2 3 ≠ 0 := hProperty5.exists_nondegenerate_index 2 3 (by decide)
  have hCombo32Ne : derivativeBracket D b 3 2 ≠ 0 := hProperty5.exists_nondegenerate_index 3 2 (by decide)
  have hm : size2 (S.projectedUnitValuation (b 3)) ≤ size2 (S.projectedUnitValuation (b 1)) :=
    dim_le_of_nonzero_le (hNonzero (hSolutionNe 3)) (hNonzero (hSolutionNe 1)) hLastMaxLeFirstMax
  have hβ : size2 (S.projectedUnitValuation (octicDifference b)) < 8 * size2 (S.projectedUnitValuation (b 3)) := by
    rw [← map_pow] at hUnitBLtLastMaxPow
    have h := dim_lt_of_order_eq_and_lt (hNonzero hbe) (hNonzero (pow_ne_zero 8 (hSolutionNe 3)))
      (by rw [S.real2, S.real2]) hUnitBLtLastMaxPow
    rw [valuation_dim_pow _ (hSolutionNe 3)] at h
    push_cast at h; exact h
  have hDimPowNeg : ∀ n : ℕ, n ≠ 0 → size2 (S.projectedUnitValuation (2 ^ n)) < 0 := by
    intro n hn
    have h : S.projectedUnitValuation (2 ^ n) < S.projectedUnitValuation 1 := by
      rw [map_pow, map_one]; exact pow_lt_one₀ zero_le S.small hn
    have h' := dim_lt_of_order_eq_and_lt (hNonzero (pow_ne_zero n htwo)) (hNonzero one_ne_zero)
      (by rw [S.real2, S.real2]) h
    rwa [map_one, dim_one_of_lex] at h'
  have hDimFourNeg : size2 (S.projectedUnitValuation 4) < 0 := by have := hDimPowNeg 2 (by norm_num); norm_num at this; exact this
  have hDimEightNeg : size2 (S.projectedUnitValuation 8) < 0 := by have := hDimPowNeg 3 (by norm_num); norm_num at this; exact this

  obtain ⟨s, hs, hz2, -⟩ := hConfig3.1
  have hN : S.projectedUnitValuation (b 1) ≠ 0 := hNonzero (hSolutionNe 1)
  have hM : S.projectedUnitValuation (b 3) ≠ 0 := hNonzero (hSolutionNe 3)
  have hSortedVals : maxCoordValuation S.projectedUnitValuation (homogeneous_vanish_of_generic s b) = S.projectedUnitValuation (b 1) ∧
      firstPairMaxRatio S.projectedUnitValuation (homogeneous_vanish_of_generic s b) = S.projectedUnitValuation (b 3) / S.projectedUnitValuation (b 1) ∧
      normalizedOcticDifference S.projectedUnitValuation (homogeneous_vanish_of_generic s b) = S.projectedUnitValuation (octicDifference b) / S.projectedUnitValuation (b 1) ^ 8 ∧
      S.projectedUnitValuation (derivativeBracket D b 3 1) ≤
        Finset.univ.sup (fun q : Fin 4 × Fin 4 => S.projectedUnitValuation (derivativeBracket D (homogeneous_vanish_of_generic s b) q.1 q.2)) ∧
      S.projectedUnitValuation (derivativeBracket D b 2 3) ≤ max (S.projectedUnitValuation (derivativeBracket D (homogeneous_vanish_of_generic s b) 0 1)) (S.projectedUnitValuation (derivativeBracket D (homogeneous_vanish_of_generic s b) 2 3)) := by
    cases s
    · rw [show homogeneous_vanish_of_generic false b = b from rfl] at hs ⊢
      have hMN : S.projectedUnitValuation (b 3) = S.projectedUnitValuation (b 1) := by
        unfold IsAdmissibleBlock at hs
        rw [if_neg hem] at hs
        have h := hs.1
        unfold firstPairMaxRatio at h
        rw [coordinate_sup_eq_max_of_pairs] at h
        change max (S.projectedUnitValuation (b 2)) (S.projectedUnitValuation (b 3)) / max (max (S.projectedUnitValuation (b 2)) (S.projectedUnitValuation (b 3)))
          (max (S.projectedUnitValuation (b 0)) (S.projectedUnitValuation (b 1))) = 1 at h
        rw [h23, hFirstValEq, max_self, max_self, max_eq_right hLastMaxLeFirstMax] at h
        exact (div_eq_one_iff_eq hN).1 h
      refine ⟨hnA, ?_, ?_, Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.projectedUnitValuation (derivativeBracket D b q.1 q.2))
        (Finset.mem_univ (3, 1)), le_max_right _ _⟩
      · unfold firstPairMaxRatio; rw [hnA, hFirstValEq, max_self, hMN]
      · unfold normalizedOcticDifference; rw [hnA]
    · rw [show homogeneous_vanish_of_generic true b = swapPairs3 b from rfl] at hs ⊢
      have hA : maxCoordValuation S.projectedUnitValuation (swapPairs3 b) = S.projectedUnitValuation (b 1) := by
        rw [coordinate_sup_eq_max_of_pairs]
        change max (max (S.projectedUnitValuation (b 2)) (S.projectedUnitValuation (b 3))) (max (S.projectedUnitValuation (b 0)) (S.projectedUnitValuation (b 1))) = _
        rw [h23, hFirstValEq, max_self, max_self, max_eq_right hLastMaxLeFirstMax]
      refine ⟨hA, ?_, ?_,
        Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.projectedUnitValuation (derivativeBracket D (swapPairs3 b) q.1 q.2))
        (Finset.mem_univ (1, 3)), le_max_left _ _⟩
      · unfold firstPairMaxRatio; rw [hA]
        change max (S.projectedUnitValuation (b 2)) (S.projectedUnitValuation (b 3)) / _ = _
        rw [h23, max_self]
      · unfold normalizedOcticDifference; rw [hA, octic_difference_swap_pairs b heq]
  obtain ⟨hFirstComponent, hMemB3, hValidAux4, hCombo31Le, hLastComponent⟩ := hSortedVals
  set c := homogeneous_vanish_of_generic s b
  set comboSup := Finset.univ.sup (fun q : Fin 4 × Fin 4 => S.projectedUnitValuation (derivativeBracket D c q.1 q.2))
  set comboMax := max (S.projectedUnitValuation (derivativeBracket D c 0 1)) (S.projectedUnitValuation (derivativeBracket D c 2 3))
  have hComboSupNe : comboSup ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (hNonzero hCombo31)) hCombo31Le)
  have hNN : comboMax ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (hNonzero hDigitBound3)) hLastComponent)
  have hep : normalizedBracketSup D S.projectedUnitValuation c = comboSup / S.projectedUnitValuation (b 1) ^ 2 := by unfold normalizedBracketSup; rw [hFirstComponent]
  have hnn : normalizedBracketPairMax D S.projectedUnitValuation c = comboMax / S.projectedUnitValuation (b 1) ^ 2 := by unfold normalizedBracketPairMax; rw [hFirstComponent]
  have hDimCombo31Le : size2 (S.projectedUnitValuation (derivativeBracket D b 3 1)) ≤ size2 comboSup := dim_le_of_nonzero_le (hNonzero hCombo31) hComboSupNe hCombo31Le
  have hDimCombo23Le : size2 (S.projectedUnitValuation (derivativeBracket D b 2 3)) ≤ size2 comboMax := dim_le_of_nonzero_le (hNonzero hDigitBound3) hNN hLastComponent
  have hFNe5 : normalizedBracketSup D S.projectedUnitValuation c ≠ 0 := by rw [hep]; exact div_ne_zero hComboSupNe (pow_ne_zero _ hN)
  have hMinNe : normalizedBracketPairMax D S.projectedUnitValuation c ≠ 0 := by rw [hnn]; exact div_ne_zero hNN (pow_ne_zero _ hN)
  have hRatioNe9 : normalizedOcticDifference S.projectedUnitValuation c ≠ 0 := by rw [hValidAux4]; exact div_ne_zero (hNonzero hbe) (pow_ne_zero _ hN)
  have hRatioNe7 : firstPairMaxRatio S.projectedUnitValuation c ≠ 0 := by rw [hMemB3]; exact div_ne_zero hM hN
  have hDimFirstFactorExpansion : size2 (normalizedBracketSup D S.projectedUnitValuation c) = size2 comboSup - 2 * size2 (S.projectedUnitValuation (b 1)) := by
    rw [hep, dim_div_nonzero hComboSupNe (pow_ne_zero _ hN), dim_pow_nonzero hN]; push_cast; ring
  have hDimSecondFactorExpansion : size2 (normalizedBracketPairMax D S.projectedUnitValuation c) = size2 comboMax - 2 * size2 (S.projectedUnitValuation (b 1)) := by
    rw [hnn, dim_div_nonzero hNN (pow_ne_zero _ hN), dim_pow_nonzero hN]; push_cast; ring
  have hDimNormalizedUnitB : size2 (normalizedOcticDifference S.projectedUnitValuation c) = size2 (S.projectedUnitValuation (octicDifference b)) - 8 * size2 (S.projectedUnitValuation (b 1)) := by
    rw [hValidAux4, dim_div_nonzero (hNonzero hbe) (pow_ne_zero _ hN), dim_pow_nonzero hN]
    push_cast; ring
  have lem : size2 (firstPairMaxRatio S.projectedUnitValuation c) = size2 (S.projectedUnitValuation (b 3)) - size2 (S.projectedUnitValuation (b 1)) := by
    rw [hMemB3, dim_div_nonzero hM hN]
  have hNormalizedMaxNeZero : max (normalizedOcticDifference S.projectedUnitValuation c) (S.projectedUnitValuation 4 * firstPairMaxRatio S.projectedUnitValuation c ^ 8) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hRatioNe9) (le_max_left _ _))
  have hDimMaxLt : size2 (max (normalizedOcticDifference S.projectedUnitValuation c) (S.projectedUnitValuation 4 * firstPairMaxRatio S.projectedUnitValuation c ^ 8)) <
      8 * (size2 (S.projectedUnitValuation (b 3)) - size2 (S.projectedUnitValuation (b 1))) := by
    rcases max_choice (normalizedOcticDifference S.projectedUnitValuation c) (S.projectedUnitValuation 4 * firstPairMaxRatio S.projectedUnitValuation c ^ 8) with h | h <;> rw [h]
    · rw [hDimNormalizedUnitB]; linarith
    · have h4 : S.projectedUnitValuation 4 ≠ 0 := hNonzero (by norm_num)
      rw [dim_mul_nonzero2 h4 (pow_ne_zero _ hRatioNe7), dim_pow_nonzero hRatioNe7, lem]
      push_cast; linarith
  have hpos : octicPairingBoundTerm D S.projectedUnitValuation c ≤ X ^ 2 := by
    rw [← hz2]; unfold primaryBoundSquared; exact le_max_of_le_left (le_max_right _ _)
  have hProductSqLeXSq : (normalizedBracketPairMax D S.projectedUnitValuation c * normalizedBracketSup D S.projectedUnitValuation c) ^ 2 ≤ X ^ 2 := by
    rw [← hz2]; unfold primaryBoundSquared; exact le_max_of_le_left (le_max_left _ _)
  have hp1 : normalizedBracketSup D S.projectedUnitValuation c ^ 4 * normalizedOcticDifference S.projectedUnitValuation c ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hFNe5) (pow_ne_zero _ hRatioNe9)
  have hp2 : firstPairMaxRatio S.projectedUnitValuation c ^ 4 * max (normalizedOcticDifference S.projectedUnitValuation c) (S.projectedUnitValuation 4 * firstPairMaxRatio S.projectedUnitValuation c ^ 8) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hRatioNe7) hNormalizedMaxNeZero
  have hPrimaryTermDimLeTwiceX : size2 (octicPairingBoundTerm D S.projectedUnitValuation c) ≤ 2 * size2 X := by
    have hp0 : octicPairingBoundTerm D S.projectedUnitValuation c ≠ 0 := by unfold octicPairingBoundTerm; exact div_ne_zero hp1 hp2
    have h := dim_le_of_nonzero_le hp0 (pow_ne_zero 2 hXNe8) hpos
    rw [dim_pow_nonzero hXNe8] at h; push_cast at h; exact h
  have hDimProduct : size2 (octicPairingBoundTerm D S.projectedUnitValuation c) = 4 * size2 (normalizedBracketSup D S.projectedUnitValuation c) + 2 * size2 (normalizedOcticDifference S.projectedUnitValuation c) -
      (4 * size2 (firstPairMaxRatio S.projectedUnitValuation c) + size2 (max (normalizedOcticDifference S.projectedUnitValuation c) (S.projectedUnitValuation 4 * firstPairMaxRatio S.projectedUnitValuation c ^ 8))) := by
    unfold octicPairingBoundTerm
    rw [dim_div_nonzero hp1 hp2,
      dim_mul_nonzero2 (pow_ne_zero _ hFNe5) (pow_ne_zero _ hRatioNe9),
      dim_mul_nonzero2 (pow_ne_zero _ hRatioNe7) hNormalizedMaxNeZero, dim_pow_nonzero hFNe5,
      dim_pow_nonzero hRatioNe9, dim_pow_nonzero hRatioNe7]
    push_cast; ring
  have hDimSumLeX : size2 (normalizedBracketPairMax D S.projectedUnitValuation c) + size2 (normalizedBracketSup D S.projectedUnitValuation c) ≤ size2 X := by
    have h := hDimLeOfSqLe (mul_ne_zero hMinNe hFNe5) hProductSqLeXSq
    rwa [dim_mul_nonzero2 hMinNe hFNe5] at h
  have hScaledRatioDerivative : octicDifference b * lam D b * (D (b 1 / b 3) / (b 1 / b 3)) / (b 1 ^ 4 * b 3 ^ 4) =
      octicDifference b * derivativeBracket D b 3 1 ^ 2 / (b 1 ^ 6 * b 3 ^ 6) := by
    have hEntryOne3 := hSolutionNe 1
    have hEntryThree2 := hSolutionNe 3
    rw [Derivation.leibniz_div]
    unfold lam derivativeBracket
    simp only [smul_eq_mul]
    field_simp
  have hScaledUnitBDerivative : octicDifference b * lam D b * (D (octicDifference b / b 3 ^ 8) / (octicDifference b / b 3 ^ 8)) / (b 1 ^ 4 * b 3 ^ 4) =
      8 * derivativeBracket D b 3 1 * b 2 ^ 7 * derivativeBracket D b 3 2 / (b 1 ^ 5 * b 3 ^ 6) := by
    have hEntryOne3 := hSolutionNe 1
    have hIndexTwo := hSolutionNe 2
    have hEntryThree2 := hSolutionNe 3
    have hEighthPowDiffNeZero : b 2 ^ 8 - b 3 ^ 8 ≠ 0 := hUnitEq6 ▸ hbe
    rw [hUnitEq6, Derivation.leibniz_div, map_sub, Derivation.leibniz_pow, Derivation.leibniz_pow]
    unfold lam derivativeBracket
    simp only [smul_eq_mul, nsmul_eq_mul]
    push_cast
    field_simp
    ring
  have hDimUnitQuotient : size2 (S.projectedUnitValuation (octicDifference b * derivativeBracket D b 3 1 ^ 2 / (b 1 ^ 6 * b 3 ^ 6))) = size2 (S.projectedUnitValuation (octicDifference b)) +
      2 * size2 (S.projectedUnitValuation (derivativeBracket D b 3 1)) - (6 * size2 (S.projectedUnitValuation (b 1)) + 6 * size2 (S.projectedUnitValuation (b 3))) := by
    rw [valuation_dim_div _ (mul_ne_zero hbe (pow_ne_zero _ hCombo31))
        (mul_ne_zero (pow_ne_zero _ (hSolutionNe 1)) (pow_ne_zero _ (hSolutionNe 3))),
      valuation_dim_mul _ hbe (pow_ne_zero _ hCombo31),
      valuation_dim_mul _ (pow_ne_zero _ (hSolutionNe 1)) (pow_ne_zero _ (hSolutionNe 3)),
      valuation_dim_pow _ hCombo31, valuation_dim_pow _ (hSolutionNe 1), valuation_dim_pow _ (hSolutionNe 3)]
    push_cast; ring
  have hMulLe33 : (8 : F) ≠ 0 := by norm_num
  have hDimComboQuotient : size2 (S.projectedUnitValuation (8 * derivativeBracket D b 3 1 * b 2 ^ 7 * derivativeBracket D b 3 2 / (b 1 ^ 5 * b 3 ^ 6))) =
      size2 (S.projectedUnitValuation 8) + size2 (S.projectedUnitValuation (derivativeBracket D b 3 1)) + 7 * size2 (S.projectedUnitValuation (b 2)) + size2 (S.projectedUnitValuation (derivativeBracket D b 3 2)) -
        (5 * size2 (S.projectedUnitValuation (b 1)) + 6 * size2 (S.projectedUnitValuation (b 3))) := by
    rw [valuation_dim_div _
        (mul_ne_zero (mul_ne_zero (mul_ne_zero hMulLe33 hCombo31) (pow_ne_zero _ (hSolutionNe 2))) hCombo32Ne)
        (mul_ne_zero (pow_ne_zero _ (hSolutionNe 1)) (pow_ne_zero _ (hSolutionNe 3))),
      valuation_dim_mul _ (mul_ne_zero (mul_ne_zero hMulLe33 hCombo31) (pow_ne_zero _ (hSolutionNe 2))) hCombo32Ne,
      valuation_dim_mul _ (mul_ne_zero hMulLe33 hCombo31) (pow_ne_zero _ (hSolutionNe 2)),
      valuation_dim_mul _ hMulLe33 hCombo31,
      valuation_dim_mul _ (pow_ne_zero _ (hSolutionNe 1)) (pow_ne_zero _ (hSolutionNe 3)),
      valuation_dim_pow _ (hSolutionNe 2), valuation_dim_pow _ (hSolutionNe 1), valuation_dim_pow _ (hSolutionNe 3)]
    push_cast; ring
  have hDimCombo32Eq : size2 (S.projectedUnitValuation (derivativeBracket D b 3 2)) = size2 (S.projectedUnitValuation (derivativeBracket D b 2 3)) := by
    rw [show derivativeBracket D b 3 2 = -(derivativeBracket D b 2 3) by unfold derivativeBracket; ring, Valuation.map_neg]
  refine lt_of_le_of_lt (path_symbol_quotient_bound D (S.ap d) b hSolutionNe heq hbe htwo) (max_lt ?_ ?_)
  · refine lt_of_dim_lt_right_ne_zero hXNe8 ?_
    rw [S.size, hScaledRatioDerivative, hDimUnitQuotient]
    rw [hDimProduct, hDimFirstFactorExpansion, hDimNormalizedUnitB, lem] at hPrimaryTermDimLeTwiceX
    linarith
  · refine lt_of_dim_lt_right_ne_zero hXNe8 ?_
    rw [S.size, hScaledUnitBDerivative, hDimComboQuotient, h23, hDimCombo32Eq]
    rw [hDimSecondFactorExpansion, hDimFirstFactorExpansion] at hDimSumLeX
    linarith

theorem coordinate_sup_pair_formula {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    maxCoordValuation w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  have : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  simp only [maxCoordValuation, this, Finset.sup_insert, Finset.sup_singleton]
  exact (max_assoc _ _ _).symm

theorem octic_ratio_swap_pairs {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    normalizedOcticDifference w (swapPairs3 c) = normalizedOcticDifference w c ∧ pairMaxRatio w (swapPairs3 c) = pairMaxRatio w c := by
  have hA : maxCoordValuation w (swapPairs3 c) = maxCoordValuation w c := by
    rw [coordinate_sup_pair_formula, coordinate_sup_pair_formula]
    simp only [swapPairs3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    exact max_comm _ _
  have hbe : octicDifference (swapPairs3 c) = octicDifference c := by
    simp only [octicDifference, swapPairs3, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination -heq
  refine ⟨by rw [normalizedOcticDifference, normalizedOcticDifference, hA, hbe], ?_⟩
  rw [pairMaxRatio, pairMaxRatio, hA]
  simp only [swapPairs3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  rw [min_comm]

theorem swapped_chart_bound_comparison {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0) (h : IsAdmissibleBlock D w δ c) :
    pairMaxRatio w c = firstPairMaxRatio w c := by
  have hA := coordinate_sup_pair_formula w c
  have h0 : maxCoordValuation w c ≠ 0 := by
    intro h0
    have h1 : w (c 0) ≤ maxCoordValuation w c := by rw [hA]; exact le_max_of_le_left (le_max_left _ _)
    rw [h0] at h1
    exact hc 0 ((Valuation.zero_iff w).1 (le_antisymm h1 zero_le))
  suffices hle : max (w (c 0)) (w (c 1)) ≤ max (w (c 2)) (w (c 3)) by
    rw [pairMaxRatio, firstPairMaxRatio, min_eq_left hle]
  unfold IsAdmissibleBlock at h
  split_ifs at h with hem
  · by_contra hlt
    push_neg at hlt
    have e1 : maxCoordValuation w c = max (w (c 0)) (w (c 1)) := by rw [hA, max_eq_left hlt.le]
    have : firstPairMaxRatio w c = 1 := by rw [firstPairMaxRatio, ← e1, div_self h0]
    exact absurd hem (by rw [this]; exact lt_irrefl _)
  · have h1 := h.1
    have hA' : maxCoordValuation w (swapPairs3 c) = maxCoordValuation w c := by
      rw [coordinate_sup_pair_formula, hA]
      simp only [swapPairs3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      exact max_comm _ _
    rw [firstPairMaxRatio, hA'] at h1
    simp only [swapPairs3, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    rw [div_eq_one_iff_eq h0] at h1
    rw [h1, hA]
    exact le_max_left _ _

theorem oriented_coordinates_ne_zero {F : Type} [Field F] (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0) (s : Bool) :
    ∀ j, homogeneous_vanish_of_generic s c j ≠ 0 := by
  intro j
  cases s
  · simpa [homogeneous_vanish_of_generic] using hc j
  · fin_cases j <;> simp [homogeneous_vanish_of_generic, swapPairs3, hc]

theorem oriented_selection_bound (hR : DyadicOcticApproximationBounds) (hC : Choice) (hT : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (ha : NondegenerateSolution D a) (htop : Top S a (algebraMap K F z) X) (i : Fin 3) (b : Fin 4 → F)
    (hb : b = reorderCoordinates (algebraMap K F z) i a) (hConfig3 : ValuationAdmissibility D S.projectedUnitValuation S.δ0 b X)
    (hI : normalizedOcticDifference S.projectedUnitValuation b < pairMaxRatio S.projectedUnitValuation b ^ 8) :
    ∀ d, selectedPrimaryBoundSquared D (S.w d) (S.δ d) a (algebraMap K F z) = X ^ 2 ∧ S.w d (weightedSymbol D (S.δ d) b) = X := by
  subst hb
  set b := reorderCoordinates (algebraMap K F z) i a with hbDef
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hProperty5 : NondegenerateSolution D b := by
    have := (hC K F D S.projectedUnitValuation S.δ0 a (algebraMap K F z) (by simpa using S.small) S.generatorPencil2 hz' ha
      (i, false)).1
    simpa [selectedColumn, homogeneous_vanish_of_generic] using this
  have hDistBoundCopy := hConfig3
  obtain ⟨⟨s, hs, -, -⟩, hMaxEqualityCases⟩ := hConfig3
  have h0 : S.projectedUnitValuation (weightedSymbol D S.δ0 b) = X := hMaxEqualityCases.resolve_left (ne_of_lt hI)
  have step : ∀ d, ∃ s', IsAdmissibleBlock D (S.w d) (S.δ d) (homogeneous_vanish_of_generic s' b) ∧
      selectedPrimaryBoundSquared D (S.w d) (S.δ d) a (algebraMap K F z) = primaryBoundSquared D (S.w d) (S.δ d) (homogeneous_vanish_of_generic s' b) ∧
      S.w d (weightedSymbol D (S.δ d) (homogeneous_vanish_of_generic s' b)) ^ 2 ≤ primaryBoundSquared D (S.w d) (S.δ d) (homogeneous_vanish_of_generic s' b) ∧
      (s' = true → S.w d (weightedSymbol D (S.δ d) (swapPairs3 b) - weightedSymbol D (S.δ d) b) < X) := by
    intro d
    obtain ⟨-, s', hs', hxi, -, -⟩ := selection_direction_comparison hC hT S a z hz ha i s hs d
    refine ⟨s', hs', hxi, ?_, ?_⟩
    · have hDegEq37 := swapped_chart_bound_comparison D (S.w d) (S.δ d) _ (oriented_coordinates_ne_zero b hProperty5.ne s') hs'
      have hC' := directional_pair_dim_comparison S b hProperty5.ne hI d
      have hns : normalizedOcticDifference (S.w d) (homogeneous_vanish_of_generic s' b) = normalizedOcticDifference (S.w d) b ∧
          pairMaxRatio (S.w d) (homogeneous_vanish_of_generic s' b) = pairMaxRatio (S.w d) b := by
        cases s'
        · simp [homogeneous_vanish_of_generic]
        · simpa [homogeneous_vanish_of_generic] using octic_ratio_swap_pairs (S.w d) b hProperty5.eq
      have hlt : normalizedOcticDifference (S.w d) (homogeneous_vanish_of_generic s' b) < firstPairMaxRatio (S.w d) (homogeneous_vanish_of_generic s' b) ^ 8 := by
        rw [← hDegEq37, hns.1, hns.2]; exact hC'
      unfold primaryBoundSquared
      rw [if_pos hlt]
      exact le_max_right _ _
    · intro ht
      subst ht
      exact translated_pair_selection_bound hR hC hT S a z X hz ha htop i b rfl hDistBoundCopy hI d
        (by simpa [homogeneous_vanish_of_generic] using hs')
  have hle : ∀ d, S.w d (weightedSymbol D S.δ0 b) ≤ S.projectedUnitValuation (weightedSymbol D S.δ0 b) := by
    intro d
    rw [h0]
    obtain ⟨s', -, hxi, hsq, hF⟩ := step d
    have hDirPrimaryBoundLeXSq : primaryBoundSquared D (S.w d) (S.δ d) (homogeneous_vanish_of_generic s' b) ≤ X ^ 2 := by
      rw [← hxi]; exact htop.1.2.2.2 d
    have hX : S.w d (weightedSymbol D (S.δ d) (homogeneous_vanish_of_generic s' b)) ≤ X :=
      (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).1 (hsq.trans hDirPrimaryBoundLeXSq)
    have hDirSymbolLeX : S.w d (weightedSymbol D (S.δ d) b) ≤ X := by
      cases s'
      · simpa [homogeneous_vanish_of_generic] using hX
      · have e := hF rfl
        have hX' : S.w d (weightedSymbol D (S.δ d) (swapPairs3 b)) ≤ X := by simpa [homogeneous_vanish_of_generic] using hX
        have : weightedSymbol D (S.δ d) b =
            weightedSymbol D (S.δ d) (swapPairs3 b) - (weightedSymbol D (S.δ d) (swapPairs3 b) - weightedSymbol D (S.δ d) b) := by ring
        rw [this]
        exact Valuation.map_sub_le _ hX' e.le
    have hE := translated_symbol_selection_bound hR hC hT S a z X hz ha htop i b rfl hDistBoundCopy hI d
    have : weightedSymbol D S.δ0 b = weightedSymbol D (S.δ d) b - (weightedSymbol D (S.δ d) b - weightedSymbol D S.δ0 b) := by ring
    rw [this]
    exact Valuation.map_sub_le _ hDirSymbolLeX hE.le
  have hAllLt4 := square_step_all_direction_values S (weightedSymbol D S.δ0 b) hle
  intro d
  have hDirComp : S.w d (weightedSymbol D S.δ0 b) = X := (hAllLt4 d).trans h0
  have hE := translated_symbol_selection_bound hR hC hT S a z X hz ha htop i b rfl hDistBoundCopy hI d
  have hb' : S.w d (weightedSymbol D (S.δ d) b) = X := by
    have : weightedSymbol D (S.δ d) b = (weightedSymbol D (S.δ d) b - weightedSymbol D S.δ0 b) + weightedSymbol D S.δ0 b := by ring
    rw [this, Valuation.map_add_eq_of_lt_right _ (by rw [hDirComp]; exact hE)]
    exact hDirComp
  refine ⟨?_, hb'⟩
  obtain ⟨s', -, hxi, hsq, hF⟩ := step d
  have hc' : S.w d (weightedSymbol D (S.δ d) (homogeneous_vanish_of_generic s' b)) = X := by
    cases s'
    · simpa [homogeneous_vanish_of_generic] using hb'
    · have e := hF rfl
      have : weightedSymbol D (S.δ d) (swapPairs3 b) =
          (weightedSymbol D (S.δ d) (swapPairs3 b) - weightedSymbol D (S.δ d) b) + weightedSymbol D (S.δ d) b := by ring
      simp only [homogeneous_vanish_of_generic, if_true]
      rw [this, Valuation.map_add_eq_of_lt_right _ (by rw [hb']; exact e)]
      exact hb'
  apply le_antisymm (htop.1.2.2.2 d)
  rw [hxi, ← hc']
  exact hsq

theorem coordinate_sup_four_max {F : Type} [Field F] (w : Valuation F Γ) (x : Fin 4 → F) :
    maxCoordValuation w x = max (max (w (x 0)) (w (x 1))) (max (w (x 2)) (w (x 3))) := by
  simp [maxCoordValuation, Fin.univ_succ, Finset.sup_insert, max_assoc]

theorem swap_pairs_preserves_sup {F : Type} [Field F] (w : Valuation F Γ) (x : Fin 4 → F) :
    maxCoordValuation w (swapPairs3 x) = maxCoordValuation w x := by
  rw [coordinate_sup_four_max, coordinate_sup_four_max]
  simp [swapPairs3]
  exact max_comm _ _

theorem swap_pairs_involutive5 {F : Type} (x : Fin 4 → F) : swapPairs3 (swapPairs3 x) = x := by
  funext i; fin_cases i <;> rfl

theorem wronskian_sup_reindex {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (y : Fin 4 → F) :
    (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D (swapPairs3 y) q.1 q.2)) ≤
      Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D y q.1 q.2) := by
  have hy : ∀ i : Fin 4, swapPairs3 y i = y (i + 2) := by
    intro i; fin_cases i <;> rfl
  refine Finset.sup_le fun q _ => ?_
  refine Finset.le_sup_of_le (Finset.mem_univ (q.1 + 2, q.2 + 2)) (le_of_eq ?_)
  simp only [derivativeBracket, hy]

theorem wronskian_sup_swap_pairs {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (x : Fin 4 → F) :
    normalizedBracketSup D w (swapPairs3 x) = normalizedBracketSup D w x := by
  unfold normalizedBracketSup
  rw [swap_pairs_preserves_sup]
  congr 1
  refine le_antisymm (wronskian_sup_reindex D w x) ?_
  have h := wronskian_sup_reindex D w (swapPairs3 x)
  rwa [swap_pairs_involutive5] at h

theorem paired_wronskian_swap_pairs {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (x : Fin 4 → F) :
    normalizedBracketPairMax D w (swapPairs3 x) = normalizedBracketPairMax D w x := by
  unfold normalizedBracketPairMax
  rw [swap_pairs_preserves_sup]
  simp [derivativeBracket, swapPairs3, max_comm]

theorem min_pair_ratio_swap_pairs {F : Type} [Field F] (w : Valuation F Γ) (x : Fin 4 → F) :
    pairMaxRatio w (swapPairs3 x) = pairMaxRatio w x := by
  unfold pairMaxRatio
  rw [swap_pairs_preserves_sup]
  simp [swapPairs3, min_comm]

theorem swap_pairs_preserves_octic_ratio {F : Type} [Field F] (w : Valuation F Γ) (x : Fin 4 → F)
    (heq : x 0 ^ 8 + x 3 ^ 8 = x 1 ^ 8 + x 2 ^ 8) : normalizedOcticDifference w (swapPairs3 x) = normalizedOcticDifference w x := by
  unfold normalizedOcticDifference
  rw [swap_pairs_preserves_sup]
  congr 2
  simp only [octicDifference, swapPairs3]
  simp
  linear_combination -heq

theorem primary_bound_swap_comparison {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (N M Q B : Γ)
    (h2 : w (a 2) = N) (h3 : w (a 3) = N) (hN : N ≠ 0) (h0 : w (a 0) ≤ M)
    (hbe : w (octicDifference a) ≤ M ^ 8) (h13 : w (derivativeBracket D a 1 3) ≤ Q) (hB : N * w (secondChartExpression D δ a) ≤ B) :
    w (derivativeBracket D a 1 3) * N ^ 9 * w (derivativeBracket D a 0 1) ≤
      max (B * N ^ 13) (max (M ^ 7 * w (scaledDeletedRowMinor D δ a 2) ^ 2) (M ^ 9 * Q ^ 2)) := by
  have hATwoNeZero : a 2 ≠ 0 := by
    intro h; rw [h, map_zero] at h2; exact hN h2.symm
  have key : derivativeBracket D a 1 3 * (a 2 ^ 8 * a 3 * derivativeBracket D a 0 1) =
      secondChartExpression D δ a * a 2 ^ 14 - (a 0 ^ 7 * scaledDeletedRowMinor D δ a 2 ^ 2 + octicDifference a * a 0 * derivativeBracket D a 1 3 ^ 2) := by
    unfold secondChartExpression; field_simp; ring
  have e1 : w (derivativeBracket D a 1 3 * (a 2 ^ 8 * a 3 * derivativeBracket D a 0 1)) =
      w (derivativeBracket D a 1 3) * N ^ 9 * w (derivativeBracket D a 0 1) := by
    simp only [map_mul, map_pow, h2, h3]
    simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
  rw [← e1, key]
  refine (Valuation.map_sub _ _ _).trans (max_le_max ?_ ?_)
  · rw [map_mul, map_pow, h2]
    calc w (secondChartExpression D δ a) * N ^ 14 = N * w (secondChartExpression D δ a) * N ^ 13 := by
           simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
      _ ≤ B * N ^ 13 := mul_le_mul_of_nonneg_right hB zero_le
  · refine (Valuation.map_add _ _ _).trans (max_le_max ?_ ?_)
    · rw [map_mul, map_pow, map_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le h0 7) zero_le
    · rw [map_mul, map_mul, map_pow]
      calc w (octicDifference a) * w (a 0) * w (derivativeBracket D a 1 3) ^ 2 ≤ M ^ 8 * M * Q ^ 2 :=
            mul_le_mul' (mul_le_mul' hbe h0) (pow_le_pow_left₀ zero_le h13 2)
        _ = M ^ 9 * Q ^ 2 := by simp only [pow_succ, pow_zero, one_mul]

theorem secondary_bound_swap_comparison {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (N B : Γ)
    (h0 : w (a 0) = N) (hN : N ≠ 0) (hB : N * w (firstChartExpression D δ a) ≤ B) :
    w (scaledDeletedRowMinor D δ a 0) ^ 2 ≤ max (B * N ^ 6)
      (w (a 1) * w (a 2) * w (derivativeBracket D a 1 3) * w (derivativeBracket D a 2 3)) := by
  have ha0 : a 0 ≠ 0 := by
    intro h; rw [h, map_zero] at h0; exact hN h0.symm
  have key : scaledDeletedRowMinor D δ a 0 ^ 2 = firstChartExpression D δ a * a 0 ^ 7 - a 1 * a 2 * derivativeBracket D a 1 3 * derivativeBracket D a 2 3 := by
    unfold firstChartExpression; field_simp; ring
  rw [← map_pow, key]
  refine (Valuation.map_sub _ _ _).trans (max_le_max ?_ (le_of_eq (by simp only [map_mul])))
  rw [map_mul, map_pow, h0]
  calc w (firstChartExpression D δ a) * N ^ 7 = N * w (firstChartExpression D δ a) * N ^ 6 := by
         simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
    _ ≤ B * N ^ 6 := mul_le_mul_of_nonneg_right hB zero_le

theorem wronskian_zero_three_relation {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) :
    c 2 * derivativeBracket D c 0 3 = c 0 * derivativeBracket D c 2 3 + c 3 * derivativeBracket D c 0 2 := by
  simp only [derivativeBracket]; ring

theorem wronskian_one_two_relation {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) :
    c 3 * derivativeBracket D c 1 2 = c 2 * derivativeBracket D c 1 3 - c 1 * derivativeBracket D c 2 3 := by
  simp only [derivativeBracket]; ring

theorem octic_differential_relation {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (hMulLe33 : (8 : F) ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) = c 1 ^ 7 * D (c 1) + c 2 ^ 7 * D (c 2) := by
  have hD := congrArg D heq
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at hD
  apply mul_left_cancel₀ hMulLe33
  push_cast at hD
  linear_combination hD

theorem octic_wronskian_relation {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (hMulLe33 : (8 : F) ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    c 2 ^ 7 * c 1 * derivativeBracket D c 2 3 = c 0 ^ 7 * c 3 * derivativeBracket D c 0 1 + octicDifference c * derivativeBracket D c 1 3 := by
  have hD := octic_differential_relation D c hMulLe33 heq
  simp only [derivativeBracket, octicDifference]
  linear_combination (-(c 1 * D (c 3))) * heq + (c 1 * c 3) * hD

theorem octic_wronskian_elimination {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (hMulLe33 : (8 : F) ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    c 3 ^ 7 * c 0 * derivativeBracket D c 3 2 = c 1 ^ 7 * c 2 * derivativeBracket D c 1 0 + (c 1 ^ 8 - c 0 ^ 8) * derivativeBracket D c 0 2 := by
  have hD := octic_differential_relation D c hMulLe33 heq
  simp only [derivativeBracket]
  linear_combination (c 0 * D (c 2)) * heq - (c 0 * c 2) * hD

theorem coordinate_sup_klein_four_one {F : Type} [Field F] (w : Valuation F Γ) (x : Fin 4 → F) :
    maxCoordValuation w (kleinFourPermute 1 x) = maxCoordValuation w x := by
  rw [coordinate_sup_four_max, coordinate_sup_four_max]
  simp only [kleinFourPermute]
  simp
  rw [max_comm (w (x 1)), max_comm (w (x 3))]

theorem coordinate_sup_klein_four_three {F : Type} [Field F] (w : Valuation F Γ) (x : Fin 4 → F) :
    maxCoordValuation w (kleinFourPermute 3 x) = maxCoordValuation w x := by
  rw [coordinate_sup_four_max, coordinate_sup_four_max]
  simp only [kleinFourPermute]
  simp
  rw [max_comm (max (w (x 3)) _), max_comm (w (x 1)), max_comm (w (x 3))]

theorem minor_klein_four_permutation {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (x : Fin 4 → F) :
    scaledDeletedRowMinor D δ (kleinFourPermute 1 x) 2 ^ 2 = scaledDeletedRowMinor D δ (kleinFourPermute 3 x) 0 ^ 2 := by
  simp only [scaledDeletedRowMinor, deletedRowDerivativeMinor, kleinFourPermute, Matrix.det_fin_three]
  simp [Fin.succAbove]
  ring

theorem klein_four_generator_comparison {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F)
    (h0 : w (a 0) ≠ maxCoordValuation w a) (h2 : w (a 2) = maxCoordValuation w a) :
    chartBound5 D w δ a = maxCoordValuation w a * w (secondChartExpression D δ a) := by
  simp [chartBound5, h0, h2]

theorem klein_four_chart_comparison {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F)
    (h0 : w (a 0) = maxCoordValuation w a) :
    chartBound5 D w δ a = maxCoordValuation w a * w (firstChartExpression D δ a) := by
  simp [chartBound5, h0]

theorem small_pair_seventh_power_bound (N M Q q X : Γ) (hMLtN : M < N) (hMPos : 0 < M) (hXPos15 : 0 < X)
    (hNPos : 0 < N) (hqb : N ^ 7 * M * q ≤ M ^ 8 * Q) (hY : (M * Q) ^ 2 ≤ X * N ^ 6) :
    q * Q < X * N ^ 4 := by
  rw [← not_le]
  intro hcon
  have h1 : N ^ 5 * (M * X * N ^ 6) ≤ M ^ 5 * (M * X * N ^ 6) := calc
    N ^ 5 * (M * X * N ^ 6) = N ^ 7 * M * (X * N ^ 4) := by
        simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
    _ ≤ N ^ 7 * M * (q * Q) := mul_le_mul_of_nonneg_left hcon zero_le
    _ = (N ^ 7 * M * q) * Q := by simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
    _ ≤ (M ^ 8 * Q) * Q := mul_le_mul_of_nonneg_right hqb zero_le
    _ = M ^ 6 * (M * Q) ^ 2 := by
      simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
    _ ≤ M ^ 6 * (X * N ^ 6) := mul_le_mul_of_nonneg_left hY zero_le
    _ = M ^ 5 * (M * X * N ^ 6) := by simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
  have h2 := le_of_mul_le_mul_right h1 (mul_pos (mul_pos hMPos hXPos15) (pow_pos hNPos 6))
  exact absurd h2 (not_le.2 (pow_lt_pow_left₀ hMLtN zero_le (by norm_num)))

theorem small_pair_square_bound (N M Q p X m : Γ) (hMLtN : M < N) (hXPos15 : 0 < X) (hNPos : 0 < N)
    (hm : m ≤ (M * Q) ^ 2) (hY : (M * Q) ^ 2 ≤ X * N ^ 6) :
    X * N ^ 13 ≤ Q * N ^ 9 * p → M ^ 7 * m < Q * N ^ 9 * p := by
  intro hL
  calc M ^ 7 * m ≤ M ^ 7 * (X * N ^ 6) := mul_le_mul_of_nonneg_left (hm.trans hY) zero_le
    _ < N ^ 7 * (X * N ^ 6) :=
      mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hMLtN zero_le (by norm_num))
        (mul_pos hXPos15 (pow_pos hNPos 6))
    _ = X * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
    _ ≤ Q * N ^ 9 * p := hL

theorem small_pair_product_bound (N M Q p X t m : Γ) (hMLtN : M < N) (hXPos15 : 0 < X) (hNPos : 0 < N)
    (hQPos : 0 < Q) (hpPos : 0 < p) (ht : t < 1) (hm : m ≤ max (t * X * N ^ 6) (N * M * Q * p)) :
    X * N ^ 13 ≤ Q * N ^ 9 * p → M ^ 7 * m < Q * N ^ 9 * p := by
  intro hL
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hm zero_le) ?_
  rcases max_choice (t * X * N ^ 6) (N * M * Q * p) with e | e <;> rw [e]
  · calc M ^ 7 * (t * X * N ^ 6) ≤ N ^ 7 * (t * X * N ^ 6) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le hMLtN.le 7) zero_le
      _ = t * (X * N ^ 13) := by simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
      _ < X * N ^ 13 := mul_lt_of_lt_one_left (mul_pos hXPos15 (pow_pos hNPos 13)) ht
      _ ≤ Q * N ^ 9 * p := hL
  · calc M ^ 7 * (N * M * Q * p) = M ^ 8 * (N * Q * p) := by
           simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
      _ < N ^ 8 * (N * Q * p) :=
        mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hMLtN zero_le (by norm_num))
          (mul_pos (mul_pos hNPos hQPos) hpPos)
      _ = Q * N ^ 9 * p := by simp only [pow_succ, pow_zero, one_mul] ; ac_rfl

theorem small_pair_combined_bound (N M Q p X t a m : Γ) (hMLtN : M < N) (hNPos : 0 < N)
    (hXPos15 : 0 < X) (ht : t < 1) (hY : (M * Q) ^ 2 ≤ X * N ^ 6) (hQa : Q ≤ a)
    (hC : a * N ^ 9 * p ≤ max (t * X * N ^ 13) (max (M ^ 7 * m) (M ^ 9 * Q ^ 2)))
    (hm : X * N ^ 13 ≤ Q * N ^ 9 * p → M ^ 7 * m < Q * N ^ 9 * p) :
    p * Q < X * N ^ 4 := by
  rw [← not_le]
  intro hcon
  have hL : X * N ^ 13 ≤ Q * N ^ 9 * p := calc
    X * N ^ 13 = (X * N ^ 4) * N ^ 9 := by simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
    _ ≤ (p * Q) * N ^ 9 := mul_le_mul_of_nonneg_right hcon zero_le
    _ = Q * N ^ 9 * p := by simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
  have hScaledXNPowLt : t * X * N ^ 13 < X * N ^ 13 := by
    rw [mul_assoc]; exact mul_lt_of_lt_one_left (mul_pos hXPos15 (pow_pos hNPos 13)) ht
  have hMPowQSqLtXNPow : M ^ 9 * Q ^ 2 < X * N ^ 13 := calc
    M ^ 9 * Q ^ 2 = M ^ 7 * (M * Q) ^ 2 := by
      simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
    _ ≤ M ^ 7 * (X * N ^ 6) := mul_le_mul_of_nonneg_left hY zero_le
    _ < N ^ 7 * (X * N ^ 6) :=
      mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hMLtN zero_le (by norm_num))
        (mul_pos hXPos15 (pow_pos hNPos 6))
    _ = X * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
  have hL' : Q * N ^ 9 * p ≤ a * N ^ 9 * p :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hQa zero_le) zero_le
  exact lt_irrefl _ (lt_of_le_of_lt (hL'.trans hC)
    (max_lt (hScaledXNPowLt.trans_le hL) (max_lt (hm hL) (hMPowQSqLtXNPow.trans_le hL))))

theorem wronskian_coordinate_scale_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (N : Γ) (hNPos : 0 < N)
    (hc0 : w (c 0) ≤ N) (hc1 : w (c 1) ≤ N) (hc2Eq : w (c 2) = N) (hc3 : w (c 3) = N)
    (hFirstValEq : w (derivativeBracket D c 0 1) < Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D c q.1 q.2))
    (h23 : w (derivativeBracket D c 2 3) < Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D c q.1 q.2)) :
    (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D c q.1 q.2)) ≤ w (derivativeBracket D c 0 2) ∨
      (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D c q.1 q.2)) ≤ w (derivativeBracket D c 1 3) := by
  generalize hQ : (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D c q.1 q.2)) = Q at hFirstValEq h23 ⊢
  have hQPos : 0 < Q := lt_of_le_of_lt zero_le hFirstValEq
  rcases le_or_gt Q (w (derivativeBracket D c 0 2)) with hMinorLtBound | hMinorLtBound
  · exact Or.inl hMinorLtBound
  rcases le_or_gt Q (w (derivativeBracket D c 1 3)) with h13 | h13
  · exact Or.inr h13
  exfalso
  have hsym : ∀ i j, w (derivativeBracket D c j i) = w (derivativeBracket D c i j) := fun i j => by
    rw [show derivativeBracket D c j i = -derivativeBracket D c i j by simp only [derivativeBracket]; ring, Valuation.map_neg]
  have hdiag : ∀ i, w (derivativeBracket D c i i) < Q := fun i => by
    rw [show derivativeBracket D c i i = 0 by simp only [derivativeBracket]; ring, map_zero]; exact hQPos
  have hMinorLt : w (derivativeBracket D c 0 3) < Q := by
    have e := congrArg w (wronskian_zero_three_relation D c)
    rw [map_mul, hc2Eq] at e
    have h : N * w (derivativeBracket D c 0 3) < N * Q := by
      rw [e]
      refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
      · rw [map_mul]
        calc w (c 0) * w (derivativeBracket D c 2 3) ≤ N * w (derivativeBracket D c 2 3) :=
              mul_le_mul_of_nonneg_right hc0 zero_le
          _ < N * Q := mul_lt_mul_of_pos_left h23 hNPos
      · rw [map_mul, hc3]; exact mul_lt_mul_of_pos_left hMinorLtBound hNPos
    exact lt_of_mul_lt_mul_left h zero_le
  have h12 : w (derivativeBracket D c 1 2) < Q := by
    have e := congrArg w (wronskian_one_two_relation D c)
    rw [map_mul, hc3] at e
    have h : N * w (derivativeBracket D c 1 2) < N * Q := by
      rw [e]
      refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
      · rw [map_mul, hc2Eq]; exact mul_lt_mul_of_pos_left h13 hNPos
      · rw [map_mul]
        calc w (c 1) * w (derivativeBracket D c 2 3) ≤ N * w (derivativeBracket D c 2 3) :=
              mul_le_mul_of_nonneg_right hc1 zero_le
          _ < N * Q := mul_lt_mul_of_pos_left h23 hNPos
    exact lt_of_mul_lt_mul_left h zero_le
  have hAllLt4 : ∀ r ∈ (Finset.univ : Finset (Fin 4 × Fin 4)), w (derivativeBracket D c r.1 r.2) < Q := by
    rintro ⟨i, j⟩ -
    fin_cases i <;> fin_cases j
    all_goals first
      | exact hdiag _
      | assumption
      | (rw [hsym]; assumption)
  have hlt := (Finset.sup_lt_iff (lt_of_le_of_lt bot_le hQPos)).2 hAllLt4
  rw [hQ] at hlt
  exact lt_irrefl Q hlt

theorem small_pair_chart_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ)
    (hMulLe33 : (8 : F) ≠ 0) (hc : ∀ j, c j ≠ 0) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (hMinorNe : derivativeBracket D c 0 1 ≠ 0) (hw : w 2 < 1) (hX : X ≠ 0) (hBadPrimes3 : IsAdmissibleBlock D w δ c)
    (hz2 : primaryBoundSquared D w δ c = X ^ 2) (hErrLe23 : secondaryBound D w δ c ≤ w 2 * X)
    (hDegEq37 : pairMaxRatio w c ^ 8 ≤ normalizedOcticDifference w c) :
    normalizedBracketPairMax D w c * normalizedBracketSup D w c < X := by
  have hWitness : ∀ j, 0 < w (c j) := fun j => zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (hc j))
  have hNe := coordinate_sup_four_max w c
  have hFirstAux8 := swap_pairs_preserves_sup w c
  have hFirstCoordSpec := coordinate_sup_klein_four_one w c
  have hThirdAux4 := coordinate_sup_klein_four_three w c
  set N := maxCoordValuation w c with hN
  set M := max (w (c 0)) (w (c 1)) with hM
  set M' := max (w (c 2)) (w (c 3)) with hM'
  set Q := Finset.univ.sup fun q : Fin 4 × Fin 4 => w (derivativeBracket D c q.1 q.2) with hQ
  set p := w (derivativeBracket D c 0 1) with hp
  set q := w (derivativeBracket D c 2 3) with hq
  have hXPos15 : 0 < X := zero_lt_iff.2 hX
  have hMN : M ≤ N := hNe ▸ le_max_left _ _
  have hMPrimeLeN2 : M' ≤ N := hNe ▸ le_max_right _ _
  have hMPos : 0 < M := lt_of_lt_of_le (hWitness 0) (le_max_left _ _)
  have hNPos : 0 < N := lt_of_lt_of_le hMPos hMN
  have hpPos : 0 < p := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hMinorNe)
  have hle : ∀ i j, w (derivativeBracket D c i j) ≤ Q := fun i j =>
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D c q.1 q.2)) (Finset.mem_univ (i, j))
  have hpQ : p ≤ Q := hle 0 1
  have hQPos : 0 < Q := lt_of_lt_of_le hpPos hpQ
  have hRatioDef : firstPairMaxRatio w c = M / N := rfl
  have hQRatioDef : normalizedBracketSup D w c = Q / N ^ 2 := rfl
  have hRatioMul : firstPairMaxRatio w c * normalizedBracketSup D w c = M * Q / N ^ 3 := by
    rw [hRatioDef, hQRatioDef, div_mul_div_comm, ← pow_succ']
  by_cases hem : firstPairMaxRatio w c < 1
  swap
  · exfalso
    unfold IsAdmissibleBlock at hBadPrimes3
    simp only [hem, ↓reduceIte] at hBadPrimes3
    obtain ⟨hA, hnb, -, -⟩ := hBadPrimes3
    have h1 : M = N := by
      refine le_antisymm hMN (not_lt.1 fun h => hem ?_)
      rw [hRatioDef]; exact (div_lt_one₀ hNPos).2 h
    have h2 : M' = N := by
      have e : firstPairMaxRatio w (swapPairs3 c) = M' / N := by
        unfold firstPairMaxRatio; rw [hFirstAux8]; simp [swapPairs3, hM']
      rw [e, div_eq_one_iff_eq hNPos.ne'] at hA
      exact hA
    have hDegOne4 : pairMaxRatio w c = 1 := by
      have e : pairMaxRatio w c = min M M' / N := rfl
      rw [e, h1, h2, min_self]; exact div_self hNPos.ne'
    rw [hDegOne4, one_pow] at hDegEq37
    exact absurd hnb (not_lt.2 hDegEq37)
  have hMLtN : M < N := (div_lt_one₀ hNPos).1 (hRatioDef ▸ hem)
  have hExpandedCondition := hBadPrimes3
  unfold IsAdmissibleBlock at hExpandedCondition
  simp only [hem, ↓reduceIte] at hExpandedCondition
  obtain ⟨hpn, hmn⟩ := hExpandedCondition
  have hR1 : p * N < M * Q := by
    have h : p / N ^ 2 < M * Q / N ^ 3 := hRatioMul ▸ hpn
    rw [div_lt_div_iff₀ (pow_pos hNPos 2) (pow_pos hNPos 3)] at h
    have e2 : p * N ^ 3 = p * N * N ^ 2 := by simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
    rw [e2] at h
    exact lt_of_mul_lt_mul_right h zero_le
  have hValTwoLtMQ : w (scaledDeletedRowMinor D δ c 2) < M * Q := by
    have h : w (scaledDeletedRowMinor D δ c 2) / N ^ 3 < M * Q / N ^ 3 := hRatioMul ▸ hmn
    rw [div_lt_div_iff₀ (pow_pos hNPos 3) (pow_pos hNPos 3)] at h
    exact lt_of_mul_lt_mul_right h zero_le
  have hMPrimeEqN : M' = N := by
    refine le_antisymm hMPrimeLeN2 (not_lt.1 fun h => ?_)
    have h3 := max_lt hMLtN h
    rw [← hNe] at h3
    exact lt_irrefl _ h3
  have hUnitBLe : w (octicDifference c) ≤ M ^ 8 := by
    refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_) <;> rw [map_pow]
    · exact pow_le_pow_left₀ zero_le (le_max_left _ _) 8
    · exact pow_le_pow_left₀ zero_le (le_max_right _ _) 8
  have hUnitBGe : M ^ 8 ≤ w (octicDifference c) := by
    have e : pairMaxRatio w c = M / N := by
      have e' : pairMaxRatio w c = min M M' / N := rfl
      rw [e', hMPrimeEqN, min_eq_left hMN]
    rw [e, div_pow] at hDegEq37
    have h := (div_le_div_iff₀ (pow_pos hNPos 8) (pow_pos hNPos 8)).1 hDegEq37
    exact le_of_mul_le_mul_right h (pow_pos hNPos 8)
  have hUnitVal7 : w (octicDifference c) = M ^ 8 := le_antisymm hUnitBLe hUnitBGe
  have hUnitBEqEighthPowDiff : octicDifference c = c 2 ^ 8 - c 3 ^ 8 := by
    unfold octicDifference; linear_combination heq
  have h23 : w (c 2) = w (c 3) := by
    by_contra hNonzero
    have hlt : w (octicDifference c) < N ^ 8 := hUnitVal7 ▸ pow_lt_pow_left₀ hMLtN zero_le (by norm_num)
    rcases lt_or_gt_of_ne hNonzero with h | h
    · have hm : M' = w (c 3) := max_eq_right h.le
      have e : w (octicDifference c) = w (c 3 ^ 8) := by
        rw [hUnitBEqEighthPowDiff]
        exact Valuation.map_sub_eq_of_lt_right _ (by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num))
      rw [e, map_pow, ← hm, hMPrimeEqN] at hlt
      exact lt_irrefl _ hlt
    · have hm : M' = w (c 2) := max_eq_left h.le
      have e : w (octicDifference c) = w (c 2 ^ 8) := by
        rw [hUnitBEqEighthPowDiff]
        exact Valuation.map_sub_eq_of_lt_left _ (by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num))
      rw [e, map_pow, ← hm, hMPrimeEqN] at hlt
      exact lt_irrefl _ hlt
  have hc2Eq : w (c 2) = N := by
    rw [← hMPrimeEqN, hM', h23, max_self]
  have hc3 : w (c 3) = N := h23 ▸ hc2Eq
  have hc0 : w (c 0) ≤ M := le_max_left _ _
  have hc1 : w (c 1) ≤ M := le_max_right _ _
  have hFour8 : w 4 ≤ 1 := by
    have e : (4 : F) = 2 * 2 := by norm_num
    rw [e, map_mul]; exact mul_le_one' hw.le hw.le
  have hRatioNe2 : firstPairMaxRatio w c ≠ 0 := by
    rw [hRatioDef]; exact div_ne_zero hMPos.ne' hNPos.ne'
  have hnb : normalizedOcticDifference w c = firstPairMaxRatio w c ^ 8 := by
    have e : normalizedOcticDifference w c = w (octicDifference c) / N ^ 8 := rfl
    rw [e, hUnitVal7, hRatioDef, div_pow]
  have hPowEq43 : octicPairingBoundTerm D w c = (firstPairMaxRatio w c * normalizedBracketSup D w c) ^ 4 := by
    unfold octicPairingBoundTerm
    rw [hnb, max_eq_left (mul_le_of_le_one_left zero_le hFour8)]
    field_simp
  have hY : (M * Q) ^ 2 ≤ X * N ^ 6 := by
    have h1 : octicPairingBoundTerm D w c ≤ X ^ 2 := hz2 ▸ le_max_of_le_left (le_max_right _ _)
    rw [hPowEq43, hRatioMul] at h1
    have h2 : ((M * Q / N ^ 3) ^ 2) ^ 2 ≤ X ^ 2 := by rw [← pow_mul]; exact h1
    have h3 := (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num : (2 : ℕ) ≠ 0)).1 h2
    rw [div_pow, div_le_iff₀ (pow_pos (pow_pos hNPos 3) 2), ← pow_mul] at h3
    exact h3
  have hgoal : normalizedBracketPairMax D w c * normalizedBracketSup D w c = max p q * Q / N ^ 4 := by
    have e : normalizedBracketPairMax D w c = max p q / N ^ 2 := rfl
    rw [e, hQRatioDef, div_mul_div_comm, ← pow_add]
  have hqb : N ^ 7 * M * q ≤ M ^ 8 * Q := by
    have hDimPowNeg : M ^ 7 * N * p < M ^ 8 * Q := by
      calc M ^ 7 * N * p = M ^ 7 * (p * N) := by simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
        _ < M ^ 7 * (M * Q) := mul_lt_mul_of_pos_left hR1 (pow_pos hMPos 7)
        _ = M ^ 8 * Q := by simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
    rcases le_total (w (c 0)) (w (c 1)) with hFirstValEq | hFirstValEq
    · have hm : M = w (c 1) := max_eq_right hFirstValEq
      have e := congrArg w (octic_wronskian_relation D c hMulLe33 heq)
      rw [map_mul, map_mul, map_pow, hc2Eq, ← hm] at e
      rw [e]
      refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
      · rw [map_mul, map_mul, map_pow, hc3]
        calc w (c 0) ^ 7 * N * p ≤ M ^ 7 * N * p :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ zero_le hc0 7) zero_le) zero_le
          _ ≤ M ^ 8 * Q := hDimPowNeg.le
      · rw [map_mul]; exact mul_le_mul' hUnitBLe (hle 1 3)
    · have hm : M = w (c 0) := max_eq_left hFirstValEq
      have e := congrArg w (octic_wronskian_elimination D c hMulLe33 heq)
      have hVal32EqQ : w (derivativeBracket D c 3 2) = q := by
        rw [hq, show derivativeBracket D c 3 2 = -derivativeBracket D c 2 3 by simp only [derivativeBracket]; ring, Valuation.map_neg]
      rw [map_mul, map_mul, map_pow, hc3, ← hm, hVal32EqQ] at e
      rw [e]
      refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
      · have hVal10EqP : w (derivativeBracket D c 1 0) = p := by
          rw [hp, show derivativeBracket D c 1 0 = -derivativeBracket D c 0 1 by simp only [derivativeBracket]; ring, Valuation.map_neg]
        rw [map_mul, map_mul, map_pow, hc2Eq, hVal10EqP]
        calc w (c 1) ^ 7 * N * p ≤ M ^ 7 * N * p :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ zero_le hc1 7) zero_le) zero_le
          _ ≤ M ^ 8 * Q := hDimPowNeg.le
      · rw [map_mul]
        refine mul_le_mul' ?_ (hle 0 2)
        rw [Valuation.map_sub_swap]; exact hUnitBLe

  rw [hgoal, div_lt_iff₀ (pow_pos hNPos 4)]
  unfold secondaryBound at hErrLe23
  split_ifs at hErrLe23 with hDimPowNeg
  · have h := lt_of_le_of_lt hErrLe23 (mul_lt_of_lt_one_left hXPos15 hw)
    rw [hgoal, div_lt_iff₀ (pow_pos hNPos 4)] at h
    exact h
  have hPermBoundLeTwoX : ∀ k, chartBound5 D w δ (kleinFourPermute k c) ≤ w 2 * X := fun k =>
    le_trans (Finset.le_sup (f := fun k => chartBound5 D w δ (kleinFourPermute k c)) (Finset.mem_univ k)) hErrLe23
  have hcZeroNeN : w (c 0) ≠ N := (lt_of_le_of_lt hc0 hMLtN).ne
  have hcOneBound2 : w (c 1) ≠ N := (lt_of_le_of_lt hc1 hMLtN).ne
  have hB0 : N * w (secondChartExpression D δ c) ≤ w 2 * X := by
    have h := hPermBoundLeTwoX 0
    rw [show kleinFourPermute 0 c = c from rfl, klein_four_generator_comparison D w δ c hcZeroNeN hc2Eq] at h
    exact h
  have hB1 : N * w (secondChartExpression D δ (kleinFourPermute 1 c)) ≤ w 2 * X := by
    have h := hPermBoundLeTwoX 1
    rw [klein_four_generator_comparison D w δ (kleinFourPermute 1 c) (hFirstCoordSpec ▸ hcOneBound2) (hFirstCoordSpec ▸ hc3), hFirstCoordSpec] at h
    exact h
  have hScaledPermThreeLeTwoX : N * w (firstChartExpression D δ (kleinFourPermute 3 c)) ≤ w 2 * X := by
    have h := hPermBoundLeTwoX 3
    rw [klein_four_chart_comparison D w δ (kleinFourPermute 3 c) (hThirdAux4 ▸ hc3), hThirdAux4] at h
    exact h
  have hOriginalEstimate := primary_bound_swap_comparison D w δ c N M Q (w 2 * X) hc2Eq hc3 hNPos.ne' hc0 hUnitBLe
    (hle 1 3) hB0
  have hPermOneEstimate := primary_bound_swap_comparison D w δ (kleinFourPermute 1 c) N M Q (w 2 * X) hc3 hc2Eq hNPos.ne' hc1
    (by show w (c 1 ^ 8 - c 0 ^ 8) ≤ M ^ 8; rw [Valuation.map_sub_swap]; exact hUnitBLe)
    (hle 0 2) hB1
  have hPermThreeEstimate := secondary_bound_swap_comparison D w δ (kleinFourPermute 3 c) N (w 2 * X) hc3 hNPos.ne' hScaledPermThreeLeTwoX
  have hp1 : w (derivativeBracket D (kleinFourPermute 1 c) 0 1) = p := by
    rw [hp, show derivativeBracket D (kleinFourPermute 1 c) 0 1 = -derivativeBracket D c 0 1 by simp only [derivativeBracket, kleinFourPermute]; simp,
      Valuation.map_neg]
  have h13 : w (derivativeBracket D (kleinFourPermute 1 c) 1 3) = w (derivativeBracket D c 0 2) := rfl
  rw [hp1, h13, ← map_pow, minor_klein_four_permutation, map_pow] at hPermOneEstimate
  have hPermThreeZeroSqLeMax : w (scaledDeletedRowMinor D δ (kleinFourPermute 3 c) 0) ^ 2 ≤ max (w 2 * X * N ^ 6) (N * M * Q * p) := by
    refine hPermThreeEstimate.trans (max_le_max le_rfl ?_)
    have e1 : w (kleinFourPermute 3 c 1) = N := hc2Eq
    have hValFactor : w (derivativeBracket D (kleinFourPermute 3 c) 2 3) = p := by
      rw [hp, show derivativeBracket D (kleinFourPermute 3 c) 2 3 = -derivativeBracket D c 0 1 by simp only [derivativeBracket, kleinFourPermute]; simp,
        Valuation.map_neg]
    have hMinorLe : w (derivativeBracket D (kleinFourPermute 3 c) 1 3) ≤ Q := by
      rw [show derivativeBracket D (kleinFourPermute 3 c) 1 3 = -derivativeBracket D c 0 2 by simp only [derivativeBracket, kleinFourPermute]; simp,
        Valuation.map_neg]
      exact hle 0 2
    rw [e1, hValFactor]
    exact mul_le_mul_of_nonneg_right (mul_le_mul' (mul_le_mul_of_nonneg_left hc1 zero_le) hMinorLe)
      zero_le

  have hpLtQ : p < Q := by
    have h : N * p < N * Q := by
      calc N * p = p * N := mul_comm _ _
        _ < M * Q := hR1
        _ ≤ N * Q := mul_le_mul_of_nonneg_right hMN zero_le
    exact lt_of_mul_lt_mul_left h zero_le
  have hSmallQLtQ : q < Q := by
    have h : N ^ 7 * M * q < N ^ 7 * M * Q := by
      calc N ^ 7 * M * q ≤ M ^ 8 * Q := hqb
        _ = M ^ 7 * (M * Q) := by rw [pow_succ, mul_assoc]
        _ < N ^ 7 * (M * Q) :=
          mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hMLtN zero_le (by norm_num))
            (mul_pos hMPos hQPos)
        _ = N ^ 7 * M * Q := (mul_assoc _ _ _).symm
    exact lt_of_mul_lt_mul_left h zero_le
  have hCoordBoundEstimate := wronskian_coordinate_scale_bound D w c N hNPos (hc0.trans hMN) (hc1.trans hMN) hc2Eq hc3
    hpLtQ hSmallQLtQ
  have hMQBound := small_pair_seventh_power_bound N M Q q X hMLtN hMPos hXPos15 hNPos hqb hY
  have hpQUpper : p * Q < X * N ^ 4 := by
    rcases hCoordBoundEstimate with hMinorLtBound | h13
    · exact small_pair_combined_bound N M Q p X (w 2) _ _ hMLtN hNPos hXPos15 hw hY hMinorLtBound hPermOneEstimate
        (small_pair_product_bound N M Q p X (w 2) _ hMLtN hXPos15 hNPos hQPos hpPos hw hPermThreeZeroSqLeMax)
    · exact small_pair_combined_bound N M Q p X (w 2) _ _ hMLtN hNPos hXPos15 hw hY h13 hOriginalEstimate
        (small_pair_square_bound N M Q p X _ hMLtN hXPos15 hNPos
          (pow_le_pow_left₀ zero_le hValTwoLtMQ.le 2) hY)
  rcases max_choice p q with e | e <;> rw [e]
  · exact hpQUpper
  · exact hMQBound

theorem small_pair_selection_transfer (hR : DyadicOcticApproximationBounds) (hC : Choice) (hT : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (ha : NondegenerateSolution D a) (htop : Top S a (algebraMap K F z) X) (i : Fin 3) (b : Fin 4 → F)
    (hb : b = reorderCoordinates (algebraMap K F z) i a) (hConfig3 : ValuationAdmissibility D S.projectedUnitValuation S.δ0 b X)
    (hDegLe124 : pairMaxRatio S.projectedUnitValuation b ^ 8 ≤ normalizedOcticDifference S.projectedUnitValuation b) :
    normalizedBracketPairMax D S.projectedUnitValuation b * normalizedBracketSup D S.projectedUnitValuation b < X := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hMulLe33 : (8 : F) ≠ 0 := by
    have e : (8 : F) = algebraMap K F 8 := (map_ofNat (algebraMap K F) 8).symm
    rw [e]; exact (map_ne_zero _).2 (by norm_num)
  have hDimPowNeg : S.projectedUnitValuation 2 < 1 := by simpa using S.small
  have hX : X ≠ 0 := htop.1.1
  obtain ⟨⟨s, hs, hz2, hErrLe23⟩, -⟩ := hConfig3
  have hBasic3 : NondegenerateSolution D b := by
    have h := (hC K F D S.projectedUnitValuation S.δ0 a (algebraMap K F z) hDimPowNeg S.generatorPencil2 hζ ha (i, false)).1
    rw [hb]; exact h
  cases s
  · exact small_pair_chart_bound D S.projectedUnitValuation S.δ0 b X hMulLe33 hBasic3.ne hBasic3.eq
      (hBasic3.exists_nondegenerate_index 0 1 (by decide)) hDimPowNeg hX hs hz2 hErrLe23 hDegLe124
  · have hMatchedSwap : NondegenerateSolution D (swapPairs3 b) := by
      have h := (hC K F D S.projectedUnitValuation S.δ0 a (algebraMap K F z) hDimPowNeg S.generatorPencil2 hζ ha (i, true)).1
      rw [hb]; exact h
    have key := small_pair_chart_bound D S.projectedUnitValuation S.δ0 (swapPairs3 b) X hMulLe33 hMatchedSwap.ne hMatchedSwap.eq
      (hMatchedSwap.exists_nondegenerate_index 0 1 (by decide)) hDimPowNeg hX hs hz2 hErrLe23
      (by rw [min_pair_ratio_swap_pairs, swap_pairs_preserves_octic_ratio _ _ hBasic3.eq]; exact hDegLe124)
    rwa [paired_wronskian_swap_pairs, wronskian_sup_swap_pairs] at key

theorem swap_pairs_apply2 {F : Type} (b : Fin 4 → F) (i : Fin 4) :
    swapPairs3 b i = b (i + 2) := by
  fin_cases i <;> rfl

theorem fin_four_add_two_twice (i : Fin 4) : i + 2 + 2 = i := by
  fin_cases i <;> rfl

theorem coordinate_sup_shift_two {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    maxCoordValuation w (swapPairs3 b) = maxCoordValuation w b := by
  unfold maxCoordValuation
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    show w (swapPairs3 b i) ≤ _
    rw [swap_pairs_apply2]
    exact Finset.le_sup (f := fun j => w (b j)) (Finset.mem_univ _)
  · refine Finset.sup_le fun i _ => ?_
    show w (b i) ≤ _
    calc w (b i) = w (swapPairs3 b (i + 2)) := by
          rw [swap_pairs_apply2, fin_four_add_two_twice]
      _ ≤ _ := Finset.le_sup (f := fun j => w (swapPairs3 b j)) (Finset.mem_univ _)

theorem wronskian_swap_pairs_apply {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (i j : Fin 4) :
    derivativeBracket D (swapPairs3 b) i j = derivativeBracket D b (i + 2) (j + 2) := by
  simp only [derivativeBracket, swap_pairs_apply2]

theorem wronskian_sup_shift_two {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) :
    normalizedBracketSup D w (swapPairs3 b) = normalizedBracketSup D w b := by
  unfold normalizedBracketSup
  rw [coordinate_sup_shift_two]
  congr 1
  apply le_antisymm
  · refine Finset.sup_le fun q _ => ?_
    show w (derivativeBracket D (swapPairs3 b) q.1 q.2) ≤ _
    rw [wronskian_swap_pairs_apply]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D b q.1 q.2))
      (Finset.mem_univ (q.1 + 2, q.2 + 2))
  · refine Finset.sup_le fun q _ => ?_
    show w (derivativeBracket D b q.1 q.2) ≤ _
    calc w (derivativeBracket D b q.1 q.2) = w (derivativeBracket D (swapPairs3 b) (q.1 + 2) (q.2 + 2)) := by
          rw [wronskian_swap_pairs_apply, fin_four_add_two_twice, fin_four_add_two_twice]
      _ ≤ _ := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D (swapPairs3 b) q.1 q.2))
          (Finset.mem_univ (q.1 + 2, q.2 + 2))

theorem paired_wronskian_shift_two {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) :
    normalizedBracketPairMax D w (swapPairs3 b) = normalizedBracketPairMax D w b := by
  unfold normalizedBracketPairMax
  rw [coordinate_sup_shift_two, wronskian_swap_pairs_apply, wronskian_swap_pairs_apply, max_comm]
  rfl

theorem min_pair_ratio_shift_two {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    pairMaxRatio w (swapPairs3 b) = pairMaxRatio w b := by
  unfold pairMaxRatio
  rw [coordinate_sup_shift_two, min_comm]
  rfl

theorem octic_ratio_shift_two {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) : normalizedOcticDifference w (swapPairs3 b) = normalizedOcticDifference w b := by
  unfold normalizedOcticDifference
  rw [coordinate_sup_shift_two]
  congr 2
  show b 2 ^ 8 - b 3 ^ 8 = b 0 ^ 8 - b 1 ^ 8
  linear_combination (-1 : F) * heq
theorem chart_transfer_swap_pairs {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ)
    (hc : ∀ j, c j ≠ 0) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hw : w 2 < 1)
    (hDegLe124 : pairMaxRatio w c ^ 8 ≤ normalizedOcticDifference w c) (hG : normalizedBracketPairMax D w c * normalizedBracketSup D w c < X) (hs : IsAdmissibleBlock D w δ c)
    (hz2 : primaryBoundSquared D w δ c = X ^ 2) : w (sumRatioWronskian D c) = X := by
  have hle : ∀ j, w (c j) ≤ maxCoordValuation w c := fun j =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ j)
  have hpos : ∀ j, 0 < w (c j) := fun j => (Valuation.pos_iff w).2 (hc j)
  have hMaxPos6 : 0 < maxCoordValuation w c := lt_of_lt_of_le (hpos 0) (hle 0)
  have hm0 : 0 < max (w (c 0)) (w (c 1)) := lt_of_lt_of_le (hpos 0) (le_max_left _ _)
  have hmN : max (w (c 0)) (w (c 1)) ≤ maxCoordValuation w c := max_le (hle 0) (hle 1)
  have hMaxEqPairMax : maxCoordValuation w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
    apply le_antisymm
    · refine Finset.sup_le fun j _ => ?_
      show w (c j) ≤ _
      fin_cases j <;> simp
    · exact max_le hmN (max_le (hle 2) (hle 3))
  have hem : firstPairMaxRatio w c < 1 := by
    by_contra hcon
    unfold IsAdmissibleBlock at hs
    rw [if_neg hcon] at hs
    obtain ⟨h1, h2, -, -⟩ := hs
    have hFirstPairMaxEqMax : max (w (c 0)) (w (c 1)) = maxCoordValuation w c :=
      le_antisymm hmN (not_lt.1 fun h => hcon ((div_lt_one₀ hMaxPos6).2 h))
    have h23 : max (w (c 2)) (w (c 3)) = maxCoordValuation w c := by
      have : firstPairMaxRatio w (swapPairs3 c) = max (w (c 2)) (w (c 3)) / maxCoordValuation w c := by
        unfold firstPairMaxRatio; rw [coordinate_sup_shift_two]; rfl
      rw [this, div_eq_one_iff_eq hMaxPos6.ne'] at h1
      exact h1
    have hDegOne4 : pairMaxRatio w c = 1 := by
      unfold pairMaxRatio; rw [hFirstPairMaxEqMax, h23, min_self, div_self hMaxPos6.ne']
    rw [hDegOne4, one_pow] at hDegLe124
    exact absurd (lt_of_le_of_lt hDegLe124 h2) (lt_irrefl _)
  have hFirstPairMaxLtMax : max (w (c 0)) (w (c 1)) < maxCoordValuation w c := (div_lt_one₀ hMaxPos6).1 hem
  have h23 : max (w (c 2)) (w (c 3)) = maxCoordValuation w c := by
    rcases le_total (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) with h | h
    · rw [hMaxEqPairMax, max_eq_right h]
    · exfalso; rw [hMaxEqPairMax, max_eq_left h] at hFirstPairMaxLtMax; exact lt_irrefl _ hFirstPairMaxLtMax
  have hDegEq37 : pairMaxRatio w c = firstPairMaxRatio w c := by
    unfold pairMaxRatio firstPairMaxRatio; rw [h23, min_eq_left hmN]
  have hRatioNe7 : firstPairMaxRatio w c ≠ 0 := div_ne_zero hm0.ne' hMaxPos6.ne'
  have hmem : max (w (c 0)) (w (c 1)) = firstPairMaxRatio w c * maxCoordValuation w c :=
    (div_mul_cancel₀ _ hMaxPos6.ne').symm
  have hUnitBMaxLe : w (octicDifference c) ≤ max (w (c 0)) (w (c 1)) ^ 8 := by
    unfold octicDifference
    refine le_trans (Valuation.map_sub w _ _) (max_le ?_ ?_) <;> rw [Valuation.map_pow]
    · exact pow_le_pow_left₀ zero_le (le_max_left _ _) 8
    · exact pow_le_pow_left₀ zero_le (le_max_right _ _) 8
  have hnb : normalizedOcticDifference w c = firstPairMaxRatio w c ^ 8 := by
    apply le_antisymm
    · unfold normalizedOcticDifference firstPairMaxRatio
      rw [div_pow, div_le_iff₀ (pow_pos hMaxPos6 8), div_mul_cancel₀ _ (pow_ne_zero 8 hMaxPos6.ne')]
      exact hUnitBMaxLe
    · rw [← hDegEq37]; exact hDegLe124
  have hbe : w (octicDifference c) = max (w (c 0)) (w (c 1)) ^ 8 := by
    have := hnb
    unfold normalizedOcticDifference firstPairMaxRatio at this
    rw [div_pow, div_left_inj' (pow_ne_zero 8 hMaxPos6.ne')] at this
    exact this
  have hc3 : w (c 3) = maxCoordValuation w c := by
    by_contra h3
    have hCThreeLtMax : w (c 3) < maxCoordValuation w c := lt_of_le_of_ne (hle 3) h3
    have h2 : w (c 2) = maxCoordValuation w c := by
      rcases le_total (w (c 2)) (w (c 3)) with h | h
      · rw [max_eq_right h] at h23; exact absurd h23 h3
      · rw [max_eq_left h] at h23; exact h23
    have hdiff : octicDifference c = c 2 ^ 8 - c 3 ^ 8 := by unfold octicDifference; linear_combination heq
    have hWitness : w (c 2 ^ 8 - c 3 ^ 8) = maxCoordValuation w c ^ 8 := by
      rw [Valuation.map_sub_eq_of_lt_left, Valuation.map_pow, h2]
      rw [Valuation.map_pow, Valuation.map_pow, h2]
      exact pow_lt_pow_left₀ hCThreeLtMax zero_le (by norm_num)
    rw [← hdiff, hbe] at hWitness
    exact absurd hWitness (pow_lt_pow_left₀ hFirstPairMaxLtMax zero_le (by norm_num)).ne
  have hsum : w (c 0 + c 1) = max (w (c 0)) (w (c 1)) := by
    have hfac : octicDifference c =
        (c 0 + c 1) * ((c 0 - c 1) * ((c 0 ^ 2 + c 1 ^ 2) * (c 0 ^ 4 + c 1 ^ 4))) := by
      unfold octicDifference; ring
    have hSumSquaresLeMaxSq : w (c 0 ^ 2 + c 1 ^ 2) ≤ max (w (c 0)) (w (c 1)) ^ 2 := by
      refine le_trans (Valuation.map_add w _ _) (max_le ?_ ?_) <;> rw [Valuation.map_pow]
      · exact pow_le_pow_left₀ zero_le (le_max_left _ _) 2
      · exact pow_le_pow_left₀ zero_le (le_max_right _ _) 2
    have hSumFourthLeMaxFourth : w (c 0 ^ 4 + c 1 ^ 4) ≤ max (w (c 0)) (w (c 1)) ^ 4 := by
      refine le_trans (Valuation.map_add w _ _) (max_le ?_ ?_) <;> rw [Valuation.map_pow]
      · exact pow_le_pow_left₀ zero_le (le_max_left _ _) 4
      · exact pow_le_pow_left₀ zero_le (le_max_right _ _) 4
    have hFactoredProductBound : w ((c 0 - c 1) * ((c 0 ^ 2 + c 1 ^ 2) * (c 0 ^ 4 + c 1 ^ 4))) ≤
        max (w (c 0)) (w (c 1)) ^ 7 := by
      rw [Valuation.map_mul, Valuation.map_mul]
      calc _ ≤ max (w (c 0)) (w (c 1)) *
            (max (w (c 0)) (w (c 1)) ^ 2 * max (w (c 0)) (w (c 1)) ^ 4) :=
            mul_le_mul' (Valuation.map_sub w _ _) (mul_le_mul' hSumSquaresLeMaxSq hSumFourthLeMaxFourth)
        _ = _ := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    refine le_antisymm (Valuation.map_add w _ _) (not_lt.1 fun hlt => ?_)
    have hUnitBLtFirstMaxPow : w (octicDifference c) < max (w (c 0)) (w (c 1)) ^ 8 := by
      rw [hfac, Valuation.map_mul]
      calc _ ≤ w (c 0 + c 1) * max (w (c 0)) (w (c 1)) ^ 7 := mul_le_mul' le_rfl hFactoredProductBound
        _ < max (w (c 0)) (w (c 1)) * max (w (c 0)) (w (c 1)) ^ 7 :=
            mul_lt_mul_of_pos_right hlt (pow_pos hm0 7)
        _ = _ := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    exact absurd hbe hUnitBLtFirstMaxPow.ne
  have hFour8 : w 4 ≤ 1 := by
    have h4 : (4 : F) = 2 * 2 := by norm_num
    rw [h4, Valuation.map_mul]; exact mul_le_one' hw.le hw.le
  have hPowEq43 : octicPairingBoundTerm D w c = (normalizedBracketSup D w c * firstPairMaxRatio w c) ^ 4 := by
    unfold octicPairingBoundTerm
    rw [hnb, max_eq_left (mul_le_of_le_one_left' hFour8),
      div_eq_iff (mul_ne_zero (pow_ne_zero _ hRatioNe7) (pow_ne_zero _ hRatioNe7))]
    simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hPrimaryBoundEqMax : primaryBoundSquared D w δ c = max ((normalizedBracketPairMax D w c * normalizedBracketSup D w c) ^ 2) ((normalizedBracketSup D w c * firstPairMaxRatio w c) ^ 4) := by
    unfold primaryBoundSquared
    rw [if_neg (by rw [hnb]; exact lt_irrefl _), hPowEq43, max_eq_left zero_le]
  have hX : X = (normalizedBracketSup D w c * firstPairMaxRatio w c) ^ 2 := by
    have hlt : (normalizedBracketPairMax D w c * normalizedBracketSup D w c) ^ 2 < X ^ 2 := pow_lt_pow_left₀ hG zero_le two_ne_zero
    rw [hz2] at hPrimaryBoundEqMax
    have h4 : X ^ 2 = ((normalizedBracketSup D w c * firstPairMaxRatio w c) ^ 2) ^ 2 := by
      rcases le_total ((normalizedBracketPairMax D w c * normalizedBracketSup D w c) ^ 2) ((normalizedBracketSup D w c * firstPairMaxRatio w c) ^ 4) with h | h
      · calc X ^ 2 = _ := hPrimaryBoundEqMax
          _ = (normalizedBracketSup D w c * firstPairMaxRatio w c) ^ 4 := max_eq_right h
          _ = _ := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      · rw [max_eq_left h] at hPrimaryBoundEqMax; exact absurd hPrimaryBoundEqMax hlt.ne'
    rcases lt_trichotomy X ((normalizedBracketSup D w c * firstPairMaxRatio w c) ^ 2) with h | h | h
    · exact absurd h4 (pow_lt_pow_left₀ h zero_le two_ne_zero).ne
    · exact h
    · exact absurd h4 (pow_lt_pow_left₀ h zero_le two_ne_zero).ne'
  have hPos70 : 0 < normalizedBracketSup D w c := by
    by_contra h
    have h0 : normalizedBracketSup D w c = 0 := le_antisymm (not_lt.1 h) zero_le
    rw [h0, zero_mul, zero_pow two_ne_zero] at hX
    rw [hX] at hG
    exact not_lt.2 zero_le hG
  have hnn : normalizedBracketPairMax D w c < normalizedBracketSup D w c * firstPairMaxRatio w c ^ 2 := by
    refine lt_of_mul_lt_mul_right (a := normalizedBracketSup D w c) ?_ zero_le
    calc normalizedBracketPairMax D w c * normalizedBracketSup D w c < X := hG
      _ = normalizedBracketSup D w c * firstPairMaxRatio w c ^ 2 * normalizedBracketSup D w c := by
        rw [hX]; simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hP : ∀ i j, w (derivativeBracket D c i j) ≤ normalizedBracketSup D w c * maxCoordValuation w c ^ 2 := by
    intro i j
    unfold normalizedBracketSup
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hMaxPos6.ne')]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D c q.1 q.2)) (Finset.mem_univ (i, j))
  have hswap : ∀ i j, w (derivativeBracket D c j i) = w (derivativeBracket D c i j) := by
    intro i j; unfold derivativeBracket; exact Valuation.map_sub_swap w _ _
  have hProdPos : 0 < normalizedBracketSup D w c * maxCoordValuation w c ^ 2 := mul_pos hPos70 (pow_pos hMaxPos6 2)
  have hExpandedCondition2 := hs
  unfold IsAdmissibleBlock at hExpandedCondition2
  rw [if_pos hem] at hExpandedCondition2
  have hCombo01Lt2 : w (derivativeBracket D c 0 1) < firstPairMaxRatio w c * normalizedBracketSup D w c * maxCoordValuation w c ^ 2 :=
    (div_lt_iff₀ (pow_pos hMaxPos6 2)).1 hExpandedCondition2.1
  have hComboZeroOneLtScaled : w (derivativeBracket D c 0 1) < normalizedBracketSup D w c * maxCoordValuation w c ^ 2 :=
    lt_of_lt_of_le hCombo01Lt2 (mul_le_mul' (mul_le_of_le_one_left' hem.le) le_rfl)
  have hDigitBound3 : w (derivativeBracket D c 2 3) < normalizedBracketSup D w c * maxCoordValuation w c ^ 2 := by
    calc w (derivativeBracket D c 2 3) ≤ max (w (derivativeBracket D c 0 1)) (w (derivativeBracket D c 2 3)) := le_max_right _ _
      _ = normalizedBracketPairMax D w c * maxCoordValuation w c ^ 2 := (div_mul_cancel₀ _ (pow_ne_zero 2 hMaxPos6.ne')).symm
      _ < normalizedBracketSup D w c * maxCoordValuation w c ^ 2 := mul_lt_mul_of_pos_right
          (lt_of_lt_of_le hnn (mul_le_of_le_one_right' (pow_le_one' hem.le 2))) (pow_pos hMaxPos6 2)
  have hQ : max (w (derivativeBracket D c 3 0)) (w (derivativeBracket D c 3 1)) = normalizedBracketSup D w c * maxCoordValuation w c ^ 2 := by
    refine le_antisymm (max_le (hP 3 0) (hP 3 1)) (not_lt.1 fun hlt => ?_)
    have hLeftLt := lt_of_le_of_lt (le_max_left _ _) hlt
    have h31 := lt_of_le_of_lt (le_max_right _ _) hlt
    have hComboThreeImp : ∀ k, w (derivativeBracket D c 3 k) < normalizedBracketSup D w c * maxCoordValuation w c ^ 2 →
        w (derivativeBracket D c 2 k) < normalizedBracketSup D w c * maxCoordValuation w c ^ 2 := by
      intro k hk
      have hComboThreeTermIdentity : c 3 * derivativeBracket D c 2 k = c 2 * derivativeBracket D c 3 k + c k * derivativeBracket D c 2 3 := by unfold derivativeBracket; ring
      refine lt_of_mul_lt_mul_left (a := maxCoordValuation w c) ?_ zero_le
      calc maxCoordValuation w c * w (derivativeBracket D c 2 k) = w (c 3 * derivativeBracket D c 2 k) := by rw [Valuation.map_mul, hc3]
        _ = w (c 2 * derivativeBracket D c 3 k + c k * derivativeBracket D c 2 3) := by rw [hComboThreeTermIdentity]
        _ ≤ max (w (c 2 * derivativeBracket D c 3 k)) (w (c k * derivativeBracket D c 2 3)) :=      Valuation.map_add w _ _
        _ < maxCoordValuation w c * (normalizedBracketSup D w c * maxCoordValuation w c ^ 2) := by
          rw [Valuation.map_mul, Valuation.map_mul]
          refine max_lt ?_ ?_
          · calc w (c 2) * w (derivativeBracket D c 3 k) ≤ maxCoordValuation w c * w (derivativeBracket D c 3 k) := mul_le_mul' (hle 2) le_rfl
              _ < _ := mul_lt_mul_of_pos_left hk hMaxPos6
          · calc w (c k) * w (derivativeBracket D c 2 3) ≤ maxCoordValuation w c * w (derivativeBracket D c 2 3) := mul_le_mul' (hle k) le_rfl
              _ < _ := mul_lt_mul_of_pos_left hDigitBound3 hMaxPos6
    have hii : ∀ i, w (derivativeBracket D c i i) < normalizedBracketSup D w c * maxCoordValuation w c ^ 2 := fun i => by
      unfold derivativeBracket; rw [sub_self, Valuation.map_zero]; exact hProdPos
    have hBound153 := hComboThreeImp 0 hLeftLt
    have h21 := hComboThreeImp 1 h31
    have hMinorLtBound : w (derivativeBracket D c 0 2) < normalizedBracketSup D w c * maxCoordValuation w c ^ 2 := by rw [hswap]; exact hBound153
    have h12 : w (derivativeBracket D c 1 2) < normalizedBracketSup D w c * maxCoordValuation w c ^ 2 := by rw [hswap]; exact h21
    have hMinorLt : w (derivativeBracket D c 0 3) < normalizedBracketSup D w c * maxCoordValuation w c ^ 2 := by rw [hswap]; exact hLeftLt
    have h13 : w (derivativeBracket D c 1 3) < normalizedBracketSup D w c * maxCoordValuation w c ^ 2 := by rw [hswap]; exact h31
    have hCombo10LtBound : w (derivativeBracket D c 1 0) < normalizedBracketSup D w c * maxCoordValuation w c ^ 2 := by rw [hswap]; exact hComboZeroOneLtScaled
    have h32 : w (derivativeBracket D c 3 2) < normalizedBracketSup D w c * maxCoordValuation w c ^ 2 := by rw [hswap]; exact hDigitBound3
    have hAllLt4 : ∀ i j, w (derivativeBracket D c i j) < normalizedBracketSup D w c * maxCoordValuation w c ^ 2 := by
      intro i j
      fin_cases i <;> fin_cases j <;>
        first
          | exact hii _ | exact hComboZeroOneLtScaled | exact hMinorLtBound | exact hMinorLt | exact hCombo10LtBound | exact h12
          | exact h13 | exact hBound153 | exact h21 | exact hDigitBound3 | exact hLeftLt | exact h31
          | exact h32
    obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun q : Fin 4 × Fin 4 => w (derivativeBracket D c q.1 q.2))
    have hsup : normalizedBracketSup D w c * maxCoordValuation w c ^ 2 = w (derivativeBracket D c q.1 q.2) := by
      rw [← hq]; unfold normalizedBracketSup; exact div_mul_cancel₀ _ (pow_ne_zero 2 hMaxPos6.ne')
    exact lt_irrefl _ (hsup ▸ hAllLt4 q.1 q.2)
  have he : derivativeBracket D c 3 0 * c 1 - derivativeBracket D c 3 1 * c 0 = c 3 * derivativeBracket D c 1 0 := by unfold derivativeBracket; ring
  have hScaledCombo10Lt : w (c 3 * derivativeBracket D c 1 0) < max (w (c 0)) (w (c 1)) * (normalizedBracketSup D w c * maxCoordValuation w c ^ 2) := by
    rw [Valuation.map_mul, hc3, hswap, hmem]
    calc maxCoordValuation w c * w (derivativeBracket D c 0 1) < maxCoordValuation w c * (firstPairMaxRatio w c * normalizedBracketSup D w c * maxCoordValuation w c ^ 2) :=
          mul_lt_mul_of_pos_left hCombo01Lt2 hMaxPos6
      _ = firstPairMaxRatio w c * maxCoordValuation w c * (normalizedBracketSup D w c * maxCoordValuation w c ^ 2) := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hCombo30Add31Eq : w (derivativeBracket D c 3 0 + derivativeBracket D c 3 1) = normalizedBracketSup D w c * maxCoordValuation w c ^ 2 := by
    rcases le_total (w (c 1)) (w (c 0)) with hFirstValEq | hFirstValEq
    · rw [max_eq_left hFirstValEq] at hScaledCombo10Lt hsum
      have hu : w (derivativeBracket D c 3 0) = normalizedBracketSup D w c * maxCoordValuation w c ^ 2 := by
        by_contra hu
        have hu' := lt_of_le_of_ne (hP 3 0) hu
        have hWitness : w (derivativeBracket D c 3 1) = normalizedBracketSup D w c * maxCoordValuation w c ^ 2 := by
          rcases le_total (w (derivativeBracket D c 3 0)) (w (derivativeBracket D c 3 1)) with h | h
          · rw [max_eq_right h] at hQ; exact hQ
          · rw [max_eq_left h] at hQ; exact absurd hQ hu
        have h1 : w (derivativeBracket D c 3 0 * c 1) = w (derivativeBracket D c 3 1) * w (c 0) := by
          rw [show derivativeBracket D c 3 0 * c 1 = derivativeBracket D c 3 1 * c 0 + c 3 * derivativeBracket D c 1 0 by rw [← he]; ring]
          rw [Valuation.map_add_eq_of_lt_left, Valuation.map_mul]
          simp only [Valuation.map_mul] at hScaledCombo10Lt ⊢; rw [hWitness]; exact hScaledCombo10Lt.trans_eq (mul_comm _ _)
        have h2 : w (derivativeBracket D c 3 0 * c 1) < w (derivativeBracket D c 3 1) * w (c 0) := by
          rw [Valuation.map_mul, hWitness]
          calc w (derivativeBracket D c 3 0) * w (c 1) ≤ w (derivativeBracket D c 3 0) * w (c 0) := mul_le_mul' le_rfl hFirstValEq
            _ < normalizedBracketSup D w c * maxCoordValuation w c ^ 2 * w (c 0) := mul_lt_mul_of_pos_right hu' (hpos 0)
        exact absurd h1 h2.ne
      have h3 : (derivativeBracket D c 3 0 + derivativeBracket D c 3 1) * c 0 = derivativeBracket D c 3 0 * (c 0 + c 1) - c 3 * derivativeBracket D c 1 0 := by
        rw [← he]; ring
      have h4 : w ((derivativeBracket D c 3 0 + derivativeBracket D c 3 1) * c 0) = normalizedBracketSup D w c * maxCoordValuation w c ^ 2 * w (c 0) := by
        rw [h3, Valuation.map_sub_eq_of_lt_left, Valuation.map_mul, hu, hsum]
        simp only [Valuation.map_mul] at hScaledCombo10Lt ⊢; rw [hu, hsum]
        exact hScaledCombo10Lt.trans_eq (mul_comm _ _)
      rw [Valuation.map_mul] at h4
      exact mul_right_cancel₀ (hpos 0).ne' h4
    · rw [max_eq_right hFirstValEq] at hScaledCombo10Lt hsum
      have hWitness : w (derivativeBracket D c 3 1) = normalizedBracketSup D w c * maxCoordValuation w c ^ 2 := by
        by_contra hWitness
        have hv' := lt_of_le_of_ne (hP 3 1) hWitness
        have hu : w (derivativeBracket D c 3 0) = normalizedBracketSup D w c * maxCoordValuation w c ^ 2 := by
          rcases le_total (w (derivativeBracket D c 3 0)) (w (derivativeBracket D c 3 1)) with h | h
          · rw [max_eq_right h] at hQ; exact absurd hQ hWitness
          · rw [max_eq_left h] at hQ; exact hQ
        have h1 : w (derivativeBracket D c 3 0 * c 1) = normalizedBracketSup D w c * maxCoordValuation w c ^ 2 * w (c 1) := by
          rw [Valuation.map_mul, hu]
        have h2 : w (derivativeBracket D c 3 0 * c 1) < normalizedBracketSup D w c * maxCoordValuation w c ^ 2 * w (c 1) := by
          rw [show derivativeBracket D c 3 0 * c 1 = derivativeBracket D c 3 1 * c 0 + c 3 * derivativeBracket D c 1 0 by rw [← he]; ring]
          refine lt_of_le_of_lt (Valuation.map_add w _ _) (max_lt ?_ ?_)
          · rw [Valuation.map_mul]
            calc w (derivativeBracket D c 3 1) * w (c 0) ≤ w (derivativeBracket D c 3 1) * w (c 1) := mul_le_mul' le_rfl hFirstValEq
              _ < normalizedBracketSup D w c * maxCoordValuation w c ^ 2 * w (c 1) := mul_lt_mul_of_pos_right hv' (hpos 1)
          · exact hScaledCombo10Lt.trans_eq (mul_comm _ _)
        exact absurd h1 h2.ne
      have h3 : (derivativeBracket D c 3 0 + derivativeBracket D c 3 1) * c 1 = derivativeBracket D c 3 1 * (c 0 + c 1) + c 3 * derivativeBracket D c 1 0 := by
        rw [← he]; ring
      have h4 : w ((derivativeBracket D c 3 0 + derivativeBracket D c 3 1) * c 1) = normalizedBracketSup D w c * maxCoordValuation w c ^ 2 * w (c 1) := by
        rw [h3, Valuation.map_add_eq_of_lt_left, Valuation.map_mul, hWitness, hsum]
        simp only [Valuation.map_mul] at hScaledCombo10Lt ⊢; rw [hWitness, hsum]
        exact hScaledCombo10Lt.trans_eq (mul_comm _ _)
      rw [Valuation.map_mul] at h4
      exact mul_right_cancel₀ (hpos 1).ne' h4
  have htop : sumRatioWronskian D c = (derivativeBracket D c 3 0 + derivativeBracket D c 3 1) ^ 2 * (c 0 + c 1) ^ 2 / c 3 ^ 6 := by
    unfold sumRatioWronskian derivativeBracket; rw [map_add]; ring
  rw [htop, Valuation.map_div, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow,
    Valuation.map_pow, hCombo30Add31Eq, hsum, hc3, hX, hmem, div_eq_iff (pow_ne_zero 6 hMaxPos6.ne')]
  simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem swapped_selection_transfer (hR : DyadicOcticApproximationBounds) (hC : Choice) (hT : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (ha : NondegenerateSolution D a) (htop : Top S a (algebraMap K F z) X) (i : Fin 3) (b : Fin 4 → F)
    (hb : b = reorderCoordinates (algebraMap K F z) i a) (hConfig3 : ValuationAdmissibility D S.projectedUnitValuation S.δ0 b X)
    (hDegLe124 : pairMaxRatio S.projectedUnitValuation b ^ 8 ≤ normalizedOcticDifference S.projectedUnitValuation b) (hG : normalizedBracketPairMax D S.projectedUnitValuation b * normalizedBracketSup D S.projectedUnitValuation b < X) (s : Bool)
    (hs : IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (homogeneous_vanish_of_generic s b)) (hz2 : primaryBoundSquared D S.projectedUnitValuation S.δ0 (homogeneous_vanish_of_generic s b) = X ^ 2) :
    S.projectedUnitValuation (sumRatioWronskian D (homogeneous_vanish_of_generic s b)) = X := by
  have hTwoLt8 : S.projectedUnitValuation 2 < 1 := by simpa using S.small
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hMatchedBranch := (hC K F D S.projectedUnitValuation S.δ0 a (algebraMap K F z) hTwoLt8 S.generatorPencil2 hz' ha (i, s)).1
  have hMatchedFalse := (hC K F D S.projectedUnitValuation S.δ0 a (algebraMap K F z) hTwoLt8 S.generatorPencil2 hz' ha (i, false)).1
  subst hb
  refine chart_transfer_swap_pairs D S.projectedUnitValuation S.δ0 (homogeneous_vanish_of_generic s (reorderCoordinates (algebraMap K F z) i a)) X hMatchedBranch.ne
    hMatchedBranch.eq hTwoLt8 ?_ ?_ hs hz2
  · cases s
    · exact hDegLe124
    · show pairMaxRatio S.projectedUnitValuation (swapPairs3 _) ^ 8 ≤ normalizedOcticDifference S.projectedUnitValuation (swapPairs3 _)
      rw [min_pair_ratio_shift_two,
        octic_ratio_shift_two _ (reorderCoordinates (algebraMap K F z) i a) hMatchedFalse.eq]
      exact hDegLe124
  · cases s
    · exact hG
    · show normalizedBracketPairMax D S.projectedUnitValuation (swapPairs3 _) * normalizedBracketSup D S.projectedUnitValuation (swapPairs3 _) < X
      rw [paired_wronskian_shift_two, wronskian_sup_shift_two]
      exact hG

theorem nonzero_coordinate_wronskian_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0) (hw : w 2 < 1)
    (h3 : w (c 3) = maxCoordValuation w c) (hnb : normalizedOcticDifference w c = firstPairMaxRatio w c ^ 8) :
    w (sumRatioWronskian D c) ^ 2 ≤ octicPairingBoundTerm D w c := by
  have hMaxPos6 : maxCoordValuation w c ≠ 0 := by rw [← h3]; exact (map_ne_zero w).2 (hc 3)
  have hc0 : w (c 0) ≠ 0 := (map_ne_zero w).2 (hc 0)
  have hFour8 : w 4 ≤ 1 := by
    have e : (4 : F) = 2 * 2 := by norm_num
    rw [e, map_mul]; exact mul_le_one' hw.le hw.le
  have hRatioNe7 : firstPairMaxRatio w c ≠ 0 := by
    rw [firstPairMaxRatio]
    exact div_ne_zero (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hc0) (le_max_left _ _))) hMaxPos6
  have hpos : octicPairingBoundTerm D w c = normalizedBracketSup D w c ^ 4 * firstPairMaxRatio w c ^ 4 := by
    rw [octicPairingBoundTerm, hnb, max_eq_left (mul_le_of_le_one_left' hFour8)]
    rw [div_eq_iff (mul_ne_zero (pow_ne_zero 4 hRatioNe7) (pow_ne_zero 8 hRatioNe7))]
    simp only [← pow_mul, mul_assoc, ← pow_add]
  have hS : w (c 0 + c 1) ≤ firstPairMaxRatio w c * maxCoordValuation w c := by
    rw [firstPairMaxRatio, div_mul_cancel₀ _ hMaxPos6]; exact Valuation.map_add w _ _
  have hP : w (c 3 * D (c 0 + c 1) - (c 0 + c 1) * D (c 3)) ≤ normalizedBracketSup D w c * maxCoordValuation w c ^ 2 := by
    have e : c 3 * D (c 0 + c 1) - (c 0 + c 1) * D (c 3) = derivativeBracket D c 3 0 + derivativeBracket D c 3 1 := by
      simp only [derivativeBracket, map_add]; ring
    rw [e, normalizedBracketSup, div_mul_cancel₀ _ (pow_ne_zero 2 hMaxPos6)]
    refine (Valuation.map_add w _ _).trans (max_le ?_ ?_)
    · exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D c q.1 q.2))
        (Finset.mem_univ (3, 0))
    · exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D c q.1 q.2))
        (Finset.mem_univ (3, 1))
  have hT : w (sumRatioWronskian D c) ≤ normalizedBracketSup D w c ^ 2 * firstPairMaxRatio w c ^ 2 := by
    rw [sumRatioWronskian, map_div₀, map_mul, map_pow, map_pow, map_pow, h3,
      div_le_iff₀ (pow_pos (zero_lt_iff.2 hMaxPos6) 6)]
    calc w (c 3 * D (c 0 + c 1) - (c 0 + c 1) * D (c 3)) ^ 2 * w (c 0 + c 1) ^ 2
        ≤ (normalizedBracketSup D w c * maxCoordValuation w c ^ 2) ^ 2 * (firstPairMaxRatio w c * maxCoordValuation w c) ^ 2 :=
          mul_le_mul' (pow_le_pow_left' hP 2) (pow_le_pow_left' hS 2)
      _ = normalizedBracketSup D w c ^ 2 * firstPairMaxRatio w c ^ 2 * maxCoordValuation w c ^ 6 := by
          simp only [mul_pow, ← pow_mul, mul_assoc]
          rw [mul_left_comm (maxCoordValuation w c ^ (2 * 2)), ← pow_add]
  rw [hpos]
  calc w (sumRatioWronskian D c) ^ 2 ≤ (normalizedBracketSup D w c ^ 2 * firstPairMaxRatio w c ^ 2) ^ 2 := pow_le_pow_left' hT 2
    _ = normalizedBracketSup D w c ^ 4 * firstPairMaxRatio w c ^ 4 := by simp only [mul_pow, ← pow_mul]

theorem eq_of_dim_eq_order_eq2 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hl : size2 x = size2 y)
    (ho : secondaryOrder x = secondaryOrder y) : x = y := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [size2, secondaryOrder, WithZero.coe_ne_zero, ↓reduceDIte,
    WithZero.unzero_coe]
    at hl ho
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext hl (by omega)

theorem char_zero_directional_valuation {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) : S.w d 2 = S.projectedUnitValuation 2 ∧ S.projectedUnitValuation 2 < 1 := by
  have h2 : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  have hNonzero : (2 : F) ≠ 0 := by
    rw [h2]; exact (map_ne_zero_iff _ (algebraMap K F).injective).mpr two_ne_zero
  have hs := S.small
  push_cast at hs
  refine ⟨eq_of_dim_eq_order_eq2 ((Valuation.ne_zero_iff _).mpr hNonzero)
    ((Valuation.ne_zero_iff _).mpr hNonzero) (S.size d 2) ?_, hs⟩
  rw [S.real2, h2]; exact S.const d 2

theorem coordinate_sup_eq_nested_sup {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    maxCoordValuation w c = w (c 0) ⊔ (w (c 1) ⊔ (w (c 2) ⊔ w (c 3))) := by
  rw [maxCoordValuation, show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide]
  simp only [Finset.sup_insert, Finset.sup_singleton]

theorem coordinate_sup_swap_of_octic_eq {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    maxCoordValuation w (swapPairs3 c) = maxCoordValuation w c ∧ normalizedOcticDifference w (swapPairs3 c) = normalizedOcticDifference w c ∧ pairMaxRatio w (swapPairs3 c) = pairMaxRatio w c := by
  have hA : maxCoordValuation w (swapPairs3 c) = maxCoordValuation w c := by
    rw [coordinate_sup_eq_nested_sup, coordinate_sup_eq_nested_sup]
    simp only [swapPairs3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    ac_rfl
  refine ⟨hA, ?_, ?_⟩
  · have hbe : octicDifference (swapPairs3 c) = octicDifference c := by
      simp only [octicDifference, swapPairs3, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination -heq
    rw [normalizedOcticDifference, normalizedOcticDifference, hA, hbe]
  · rw [pairMaxRatio, pairMaxRatio, hA]
    simp only [swapPairs3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, min_comm]

theorem octic_ratio_orientation {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (s : Bool) :
    normalizedOcticDifference w (homogeneous_vanish_of_generic s c) = normalizedOcticDifference w c ∧ pairMaxRatio w (homogeneous_vanish_of_generic s c) = pairMaxRatio w c := by
  cases s
  · simp [homogeneous_vanish_of_generic]
  · simp only [homogeneous_vanish_of_generic, ↓reduceIte]
    exact (coordinate_sup_swap_of_octic_eq w c heq).2

theorem oriented_chart_comparison {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (hNonzero : ∀ j, b j ≠ 0)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (hDegLe124 : pairMaxRatio w b ^ 8 ≤ normalizedOcticDifference w b) (s : Bool)
    (hs : IsAdmissibleBlock D w δ (homogeneous_vanish_of_generic s b)) : firstPairMaxRatio w (homogeneous_vanish_of_generic s b) < 1 := by
  have hOrient := octic_ratio_orientation w b heq s
  have hne' : ∀ j, homogeneous_vanish_of_generic s b j ≠ 0 := by
    intro j; cases s
    · simpa [homogeneous_vanish_of_generic] using hNonzero j
    · fin_cases j <;> simp [homogeneous_vanish_of_generic, swapPairs3, hNonzero]
  have hpos : 0 < maxCoordValuation w (homogeneous_vanish_of_generic s b) := by
    rw [coordinate_sup_eq_nested_sup]
    exact lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hne' 0))) le_sup_left
  unfold IsAdmissibleBlock at hs
  split_ifs at hs with h
  · exact h
  · exfalso
    obtain ⟨h1, h2, -, -⟩ := hs
    have hA := (coordinate_sup_swap_of_octic_eq w (homogeneous_vanish_of_generic s b) (by
      cases s
      · simpa [homogeneous_vanish_of_generic] using heq
      · simp only [homogeneous_vanish_of_generic, ↓reduceIte, swapPairs3, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
        linear_combination -heq)).1
    rw [not_lt, firstPairMaxRatio, le_div_iff₀ hpos, one_mul] at h
    rw [firstPairMaxRatio, hA, div_eq_one_iff_eq hpos.ne'] at h1
    simp only [swapPairs3, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    have hDegEq37 : 1 ≤ pairMaxRatio w (homogeneous_vanish_of_generic s b) := by
      rw [pairMaxRatio, le_div_iff₀ hpos, one_mul]
      exact le_min h h1.ge
    rw [hOrient.1, hOrient.2] at *
    have := one_le_pow₀ (n := 8) hDegEq37
    exact absurd (lt_of_lt_of_le h2 (this.trans hDegLe124)) (lt_irrefl _)

theorem coordinate_choice_spec (hC : Choice) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K)
    (hz : z ^ 8 = -1) (ha : NondegenerateSolution D a) (i : Fin 3) :
    NondegenerateSolution D (reorderCoordinates (algebraMap K F z) i a) := by
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hs := S.small
  push_cast at hs
  have := (hC K F D S.projectedUnitValuation S.δ0 a (algebraMap K F z) hs S.generatorPencil2 hz' ha (i, false)).1
  simpa [selectedColumn, homogeneous_vanish_of_generic] using this

theorem nondegenerate_coordinate_selection (hC : Choice) (hT : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D)
    (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1) (ha : NondegenerateSolution D a) (i : Fin 3) (b : Fin 4 → F)
    (hb : b = reorderCoordinates (algebraMap K F z) i a) (hDegLe124 : pairMaxRatio S.projectedUnitValuation b ^ 8 ≤ normalizedOcticDifference S.projectedUnitValuation b) (s : Bool)
    (hs : IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (homogeneous_vanish_of_generic s b)) (d : S.Dir) :
    firstPairMaxRatio S.projectedUnitValuation (homogeneous_vanish_of_generic s b) < 1 ∧ IsAdmissibleBlock D (S.w d) (S.δ d) (homogeneous_vanish_of_generic s b) := by
  subst hb
  have hProperty5 := coordinate_choice_spec hC S a z hz ha i
  have hem := oriented_chart_comparison D S.projectedUnitValuation S.δ0 _ hProperty5.ne hProperty5.eq hDegLe124 s hs
  obtain ⟨-, s', hs', -, -, himp⟩ := selection_direction_comparison hC hT S a z hz ha i s hs d
  obtain rfl := himp hem
  exact ⟨hem, hs'⟩

theorem directional_selection_transfer (hC : Choice) (hT : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (ha : NondegenerateSolution D a)
    (htop : Top S a (algebraMap K F z) X) (i : Fin 3) (b : Fin 4 → F)
    (hb : b = reorderCoordinates (algebraMap K F z) i a) (hDegLe124 : pairMaxRatio S.projectedUnitValuation b ^ 8 ≤ normalizedOcticDifference S.projectedUnitValuation b) (s : Bool)
    (hs : IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (homogeneous_vanish_of_generic s b)) (d : S.Dir) (hOrderLt2 : normalizedOcticDifference (S.w d) b < pairMaxRatio (S.w d) b ^ 8) :
    primaryBoundSquared D (S.w d) (S.δ d) (homogeneous_vanish_of_generic s b) ≤ X ^ 2 ∧ normalizedOcticDifference (S.w d) (homogeneous_vanish_of_generic s b) < firstPairMaxRatio (S.w d) (homogeneous_vanish_of_generic s b) ^ 8 ∧
      S.w d (weightedSymbol D (S.δ d) (homogeneous_vanish_of_generic s b)) ≤ X := by
  have hBadPrimes3 := (nondegenerate_coordinate_selection hC hT S a z hz ha i b hb hDegLe124 s hs d).2
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hProperty5 := coordinate_choice_spec hC S a z hz ha i
  rw [← hb] at hProperty5
  have hch := (hC K F D (S.w d) (S.δ d) a (algebraMap K F z) ((char_zero_directional_valuation S d).1 ▸
    (char_zero_directional_valuation S d).2) (S.ap d) hz' ha (i, s)).2
  have hSelectEq : selectedColumn a (algebraMap K F z) (i, s) = homogeneous_vanish_of_generic s b := by simp [selectedColumn, hb]
  rw [hSelectEq] at hch
  have hz2 : primaryBoundSquared D (S.w d) (S.δ d) (homogeneous_vanish_of_generic s b) ≤ X ^ 2 := (hch hBadPrimes3).1 ▸ htop.1.2.2.2 d
  have hOrient := octic_ratio_orientation (S.w d) b hProperty5.eq s
  have hlt : normalizedOcticDifference (S.w d) (homogeneous_vanish_of_generic s b) < firstPairMaxRatio (S.w d) (homogeneous_vanish_of_generic s b) ^ 8 := by
    rw [hOrient.1]
    refine lt_of_lt_of_le hOrderLt2 ?_
    rw [← hOrient.2]
    refine pow_le_pow_left₀ zero_le ?_ 8
    rw [pairMaxRatio, firstPairMaxRatio]
    exact div_le_div_of_nonneg_right (min_le_left _ _) zero_le
  refine ⟨hz2, hlt, ?_⟩
  have hMaxPowLe : S.w d (weightedSymbol D (S.δ d) (homogeneous_vanish_of_generic s b)) ^ 2 ≤ primaryBoundSquared D (S.w d) (S.δ d) (homogeneous_vanish_of_generic s b) := by
    rw [primaryBoundSquared, ite_eq_left hlt]
    exact le_max_right _ _
  exact le_of_pow_le_pow_left₀ two_ne_zero zero_le (hMaxPowLe.trans hz2)

theorem lt_of_zero_or_dim_lt2 {x y : Γ} (hy : y ≠ 0) (h : x = 0 ∨ size2 x < size2 y) : x < y := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact zero_lt_iff.mpr hy
  rcases h with h | h
  · exact absurd h hx
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [size2, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe] at h
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, ← toLex_ofLex (Multiplicative.toAdd x),
    ← toLex_ofLex (Multiplicative.toAdd y), Prod.Lex.toLex_lt_toLex]
  exact Or.inl h

theorem dim_le_of_le_left_ne_zero {x y : Γ} (hx : x ≠ 0) (h : x ≤ y) : size2 x ≤ size2 y := by
  by_contra hc
  exact absurd h (not_le.mpr (lt_of_zero_or_dim_lt2 hx (Or.inr (not_le.mp hc))))

theorem dim_product {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    size2 (x * y) = size2 x + size2 y := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  simp only [size2, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.fst_add]

theorem order_product {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    secondaryOrder (x * y) = secondaryOrder x + secondaryOrder y := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  simp only [secondaryOrder, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.snd_add]
  ring

theorem small_octic_difference_bound {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (h1 : c 1 ≠ 0) (hTwoLt8 : w 2 < 1)
    (h : w (c 0 ^ 8 - c 1 ^ 8) < max (w (c 0)) (w (c 1)) ^ 8) :
    w (c 0) = w (c 1) ∧ w (c 0 / c 1 - 1) < 1 := by
  have heq : w (c 0) = w (c 1) := by
    by_contra hNonzero
    rcases lt_or_gt_of_ne hNonzero with hl | hl
    · have : w (c 0 ^ 8) < w (c 1 ^ 8) := by
        rw [w.map_pow, w.map_pow]; exact pow_lt_pow_left₀ hl zero_le (by norm_num)
      rw [w.map_sub_eq_of_lt_right this, w.map_pow, max_eq_right hl.le] at h
      exact lt_irrefl _ h
    · have : w (c 1 ^ 8) < w (c 0 ^ 8) := by
        rw [w.map_pow, w.map_pow]; exact pow_lt_pow_left₀ hl zero_le (by norm_num)
      rw [w.map_sub_eq_of_lt_left this, w.map_pow, max_eq_left hl.le] at h
      exact lt_irrefl _ h
  refine ⟨heq, ?_⟩
  have hc1 : 0 < w (c 1) := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr h1)
  set A := c 0 / c 1 with hADef
  have hA : w A = 1 := by rw [hADef, w.map_div, heq, div_self hc1.ne']
  have hPowSubVal : w (A ^ 8 - 1) < 1 := by
    have : A ^ 8 - 1 = (c 0 ^ 8 - c 1 ^ 8) / c 1 ^ 8 := by
      rw [hADef]; field_simp
    rw [this, w.map_div, w.map_pow, div_lt_one₀ (pow_pos hc1 8)]
    rwa [heq, max_self] at h
  by_contra hn
  have hu : w (A - 1) = 1 :=
    le_antisymm (w.map_sub_le hA.le w.map_one.le) (not_lt.mp hn)
  have step : ∀ x : F, w x = 1 → w (x + 2) = 1 := fun x hx => by
    rw [w.map_add_eq_of_lt_left (hx ▸ hTwoLt8)]; exact hx
  have e1 : w (A + 1) = 1 := by
    have := step _ hu; rwa [show A - 1 + 2 = A + 1 by ring] at this
  have e2 : w (A ^ 2 - 1) = 1 := by
    rw [show A ^ 2 - 1 = (A - 1) * (A + 1) by ring, w.map_mul, hu, e1, one_mul]
  have hValFactor : w (A ^ 4 - 1) = 1 := by
    have := step _ e2
    rw [show A ^ 2 - 1 + 2 = A ^ 2 + 1 by ring] at this
    rw [show A ^ 4 - 1 = (A ^ 2 - 1) * (A ^ 2 + 1) by ring, w.map_mul, e2, this, one_mul]
  have hMinorLe : w (A ^ 8 - 1) = 1 := by
    have := step _ hValFactor
    rw [show A ^ 4 - 1 + 2 = A ^ 4 + 1 by ring] at this
    rw [show A ^ 8 - 1 = (A ^ 4 - 1) * (A ^ 4 + 1) by ring, w.map_mul, hValFactor, this, one_mul]
  exact absurd hPowSubVal (by rw [hMinorLe]; exact lt_irrefl _)

theorem small_first_pair_ratio_bound {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (h0 : c 0 ≠ 0) (hem : firstPairMaxRatio w c < 1) (hDegLe124 : pairMaxRatio w c ^ 8 ≤ normalizedOcticDifference w c) :
    normalizedOcticDifference w c = firstPairMaxRatio w c ^ 8 ∧ pairMaxRatio w c = firstPairMaxRatio w c := by
  have hpos : 0 < maxCoordValuation w c := by
    rw [coordinate_sup_eq_nested_sup]
    exact lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr h0)) le_sup_left
  have hm : max (w (c 0)) (w (c 1)) < maxCoordValuation w c := by rwa [firstPairMaxRatio, div_lt_one₀ hpos] at hem
  have h23 : max (w (c 2)) (w (c 3)) = maxCoordValuation w c := by
    have e := coordinate_sup_eq_nested_sup w c
    rw [← sup_assoc] at e
    rcases le_total (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) with hl | hl
    · rw [e]; exact (sup_eq_right.mpr hl).symm
    · exfalso; rw [e, sup_eq_left.mpr hl] at hm; exact lt_irrefl _ hm
  have hDegEq37 : pairMaxRatio w c = firstPairMaxRatio w c := by rw [pairMaxRatio, firstPairMaxRatio, h23, min_eq_left hm.le]
  refine ⟨le_antisymm ?_ (hDegEq37 ▸ hDegLe124), hDegEq37⟩
  rw [normalizedOcticDifference, firstPairMaxRatio, div_pow]
  refine div_le_div_of_nonneg_right ?_ zero_le
  refine (w.map_sub _ _).trans ?_
  rw [w.map_pow, w.map_pow]
  exact max_le (pow_le_pow_left₀ zero_le (le_max_left _ _) 8)
    (pow_le_pow_left₀ zero_le (le_max_right _ _) 8)

theorem small_ratio_symbol_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ) (hFour8 : w 4 ≤ 1) (h0 : c 0 ≠ 0)
    (hnb : normalizedOcticDifference w c = firstPairMaxRatio w c ^ 8) (hG : normalizedBracketPairMax D w c * normalizedBracketSup D w c < X)
    (hz2 : primaryBoundSquared D w δ c = X ^ 2) : X = normalizedBracketSup D w c ^ 2 * firstPairMaxRatio w c ^ 2 := by
  have hpos : 0 < maxCoordValuation w c := by
    rw [coordinate_sup_eq_nested_sup]
    exact lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr h0)) le_sup_left
  have hRatioNe7 : firstPairMaxRatio w c ≠ 0 := by
    rw [firstPairMaxRatio]
    refine div_ne_zero ?_ hpos.ne'
    exact ((lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr h0))
      (le_max_left _ _))).ne'
  have hDimLt5 : max (normalizedOcticDifference w c) (w 4 * firstPairMaxRatio w c ^ 8) = firstPairMaxRatio w c ^ 8 := by
    rw [hnb]; exact max_eq_left (mul_le_of_le_one_left zero_le hFour8)
  have hp : octicPairingBoundTerm D w c = (normalizedBracketSup D w c ^ 2 * firstPairMaxRatio w c ^ 2) ^ 2 := by
    rw [octicPairingBoundTerm, hDimLt5, hnb]
    field_simp
  have hz : primaryBoundSquared D w δ c = max ((normalizedBracketPairMax D w c * normalizedBracketSup D w c) ^ 2) (octicPairingBoundTerm D w c) := by
    rw [primaryBoundSquared, ite_eq_right_iff.mpr (fun h => absurd h (by rw [hnb]; exact lt_irrefl _))]
    exact max_eq_left zero_le
  rw [hz] at hz2
  have hlt : (normalizedBracketPairMax D w c * normalizedBracketSup D w c) ^ 2 < X ^ 2 := pow_lt_pow_left₀ hG zero_le two_ne_zero
  rcases le_total ((normalizedBracketPairMax D w c * normalizedBracketSup D w c) ^ 2) (octicPairingBoundTerm D w c) with hl | hl
  · rw [max_eq_right hl, hp] at hz2
    exact (le_antisymm (le_of_pow_le_pow_left₀ two_ne_zero zero_le hz2.le)
      (le_of_pow_le_pow_left₀ two_ne_zero zero_le hz2.ge)).symm
  · rw [max_eq_left hl] at hz2
    exact absurd hz2 hlt.ne

theorem octic_balance_wronskian_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (c : Fin 4 → F) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (s : Bool) :
    normalizedBracketPairMax D w (homogeneous_vanish_of_generic s c) = normalizedBracketPairMax D w c ∧ normalizedBracketSup D w (homogeneous_vanish_of_generic s c) = normalizedBracketSup D w c := by
  cases s
  · simp [homogeneous_vanish_of_generic]
  simp only [homogeneous_vanish_of_generic, ↓reduceIte]
  have hA := (coordinate_sup_swap_of_octic_eq w c heq).1
  have hτ : ∀ i, swapPairs3 c i = c (![2, 3, 0, 1] i) := by
    intro i; fin_cases i <;> rfl
  have hτ' : ∀ i, c i = swapPairs3 c (![2, 3, 0, 1] i) := by
    intro i; fin_cases i <;> rfl
  refine ⟨?_, ?_⟩
  · rw [normalizedBracketPairMax, normalizedBracketPairMax, hA]
    simp only [derivativeBracket, swapPairs3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    rw [max_comm]
  · rw [normalizedBracketSup, normalizedBracketSup, hA]
    congr 1
    apply le_antisymm
    · refine Finset.sup_le fun q _ => ?_
      have : derivativeBracket D (swapPairs3 c) q.1 q.2 = derivativeBracket D c (![2, 3, 0, 1] q.1) (![2, 3, 0, 1] q.2) := by
        simp only [derivativeBracket, hτ]
      rw [this]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D c q.1 q.2))
        (Finset.mem_univ (![2, 3, 0, 1] q.1, ![2, 3, 0, 1] q.2))
    · refine Finset.sup_le fun q _ => ?_
      have : derivativeBracket D c q.1 q.2 = derivativeBracket D (swapPairs3 c) (![2, 3, 0, 1] q.1) (![2, 3, 0, 1] q.2) := by
        simp only [derivativeBracket]; rw [hτ' q.1, hτ' q.2]
      rw [this]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D (swapPairs3 c) q.1 q.2))
        (Finset.mem_univ (![2, 3, 0, 1] q.1, ![2, 3, 0, 1] q.2))

theorem small_ratio_selection_transfer (hC : Choice) (hT : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (ha : NondegenerateSolution D a)
    (htop : Top S a (algebraMap K F z) X) (i : Fin 3) (b : Fin 4 → F)
    (hb : b = reorderCoordinates (algebraMap K F z) i a) (hDegLe124 : pairMaxRatio S.projectedUnitValuation b ^ 8 ≤ normalizedOcticDifference S.projectedUnitValuation b)
    (hG : normalizedBracketPairMax D S.projectedUnitValuation b * normalizedBracketSup D S.projectedUnitValuation b < X) (s : Bool) (hs : IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (homogeneous_vanish_of_generic s b))
    (hz2 : primaryBoundSquared D S.projectedUnitValuation S.δ0 (homogeneous_vanish_of_generic s b) = X ^ 2) (d : S.Dir)
    (hOrderLt2 : normalizedOcticDifference (S.w d) b < pairMaxRatio (S.w d) b ^ 8) :
    (∀ j, homogeneous_vanish_of_generic s b j ≠ 0) ∧ firstPairMaxRatio S.projectedUnitValuation (homogeneous_vanish_of_generic s b) < 1 ∧ normalizedOcticDifference S.projectedUnitValuation (homogeneous_vanish_of_generic s b) = firstPairMaxRatio S.projectedUnitValuation (homogeneous_vanish_of_generic s b) ^ 8 ∧
      X = normalizedBracketSup D S.projectedUnitValuation (homogeneous_vanish_of_generic s b) ^ 2 * firstPairMaxRatio S.projectedUnitValuation (homogeneous_vanish_of_generic s b) ^ 2 ∧
      IsAdmissibleBlock D (S.w d) (S.δ d) (homogeneous_vanish_of_generic s b) ∧ primaryBoundSquared D (S.w d) (S.δ d) (homogeneous_vanish_of_generic s b) ≤ X ^ 2 ∧
      S.w d (weightedSymbol D (S.δ d) (homogeneous_vanish_of_generic s b)) ≤ X ∧
      S.w d (homogeneous_vanish_of_generic s b 0) = S.w d (homogeneous_vanish_of_generic s b 1) ∧
      S.w d (homogeneous_vanish_of_generic s b 0 / homogeneous_vanish_of_generic s b 1 - 1) < 1 := by
  have hProperty5 := coordinate_choice_spec hC S a z hz ha i
  rw [← hb] at hProperty5
  have hNonzero : ∀ j, homogeneous_vanish_of_generic s b j ≠ 0 := by
    intro j; cases s
    · simpa [homogeneous_vanish_of_generic] using hProperty5.ne j
    · fin_cases j <;> simp [homogeneous_vanish_of_generic, swapPairs3, hProperty5.ne]
  obtain ⟨hem, hBadPrimes3⟩ := nondegenerate_coordinate_selection hC hT S a z hz ha i b hb hDegLe124 s hs d
  have hOrient := octic_ratio_orientation S.projectedUnitValuation b hProperty5.eq s
  have hne' := octic_balance_wronskian_bound D S.projectedUnitValuation b hProperty5.eq s
  have hDegreeLeOrder : pairMaxRatio S.projectedUnitValuation (homogeneous_vanish_of_generic s b) ^ 8 ≤ normalizedOcticDifference S.projectedUnitValuation (homogeneous_vanish_of_generic s b) := by rwa [hOrient.1, hOrient.2]
  have hnb := (small_first_pair_ratio_bound S.projectedUnitValuation (homogeneous_vanish_of_generic s b) (hNonzero 0) hem hDegreeLeOrder).1
  have hTwoLt8 := S.small
  push_cast at hTwoLt8
  have hFour8 : S.projectedUnitValuation 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, S.projectedUnitValuation.map_mul]
    exact mul_le_one' hTwoLt8.le hTwoLt8.le
  have hX := small_ratio_symbol_bound D S.projectedUnitValuation S.δ0 (homogeneous_vanish_of_generic s b) X hFour8 (hNonzero 0) hnb
    (by rwa [hne'.1, hne'.2]) hz2
  obtain ⟨hDirBound, hlt, hSymbolEq⟩ :=
    directional_selection_transfer hC hT S a z X hz ha htop i b hb hDegLe124 s hs d hOrderLt2
  have hpos : 0 < maxCoordValuation (S.w d) (homogeneous_vanish_of_generic s b) := by
    rw [coordinate_sup_eq_nested_sup]
    exact lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hNonzero 0))) le_sup_left
  have hlt' : S.w d (homogeneous_vanish_of_generic s b 0 ^ 8 - homogeneous_vanish_of_generic s b 1 ^ 8) <
      max (S.w d (homogeneous_vanish_of_generic s b 0)) (S.w d (homogeneous_vanish_of_generic s b 1)) ^ 8 := by
    rw [normalizedOcticDifference, firstPairMaxRatio, div_pow, div_lt_div_iff_of_pos_right (pow_pos hpos 8)] at hlt
    exact hlt
  have hValTwoLtOne : S.w d 2 < 1 := (char_zero_directional_valuation S d).1 ▸ hTwoLt8
  obtain ⟨hFirstValEq, hA⟩ := small_octic_difference_bound (S.w d) (homogeneous_vanish_of_generic s b) (hNonzero 1) hValTwoLtOne hlt'
  exact ⟨hNonzero, hem, hnb, hX, hBadPrimes3, hDirBound, hSymbolEq, hFirstValEq, hA⟩

theorem path_succ_power_error_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsApproximateDerivation2 2 w δ) (h : F) (n : ℕ) :
    w (δ (h ^ (n + 1)) - ((n : F) + 1) * h ^ n * δ h) ≤ w 2 * w h ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hm := hap.mul h (h ^ (n + 1))
    push_cast at hm
    have key : δ (h ^ (n + 1 + 1)) - (((n + 1 : ℕ) : F) + 1) * h ^ (n + 1) * δ h =
        (δ (h * h ^ (n + 1)) - h * δ (h ^ (n + 1)) - h ^ (n + 1) * δ h) +
          h * (δ (h ^ (n + 1)) - ((n : F) + 1) * h ^ n * δ h) := by
      rw [← pow_succ']
      push_cast
      ring
    rw [key]
    apply Valuation.map_add_le
    · exact hm.trans_eq (by rw [map_pow, pow_succ' (w h) (n + 1)])
    · rw [map_mul]
      calc w h * w (δ (h ^ (n + 1)) - ((n : F) + 1) * h ^ n * δ h)
          ≤ w h * (w 2 * w h ^ (n + 1)) := by gcongr
        _ = w 2 * w h ^ (n + 1 + 1) := by rw [pow_succ' (w h) (n + 1)]; exact mul_left_comm _ _ _

theorem path_octic_product_error_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsApproximateDerivation2 2 w δ) (h u : F) :
    w (δ (h ^ 8 * u) - h ^ 8 * δ u - 8 * h ^ 7 * u * δ h) ≤ w 2 * (w h ^ 8 * w u) := by
  have hMulLe33 : w (δ (h ^ 8) - 8 * h ^ 7 * δ h) ≤ w 2 * w h ^ 8 := by
    have := path_succ_power_error_bound w δ hap h 7
    norm_num at this
    exact this
  have hm := hap.mul (h ^ 8) u
  push_cast at hm
  have key : δ (h ^ 8 * u) - h ^ 8 * δ u - 8 * h ^ 7 * u * δ h =
      (δ (h ^ 8 * u) - h ^ 8 * δ u - u * δ (h ^ 8)) + u * (δ (h ^ 8) - 8 * h ^ 7 * δ h) := by
    ring
  rw [key]
  apply Valuation.map_add_le
  · exact hm.trans_eq (by rw [map_pow])
  · rw [map_mul]
    calc w u * w (δ (h ^ 8) - 8 * h ^ 7 * δ h) ≤ w u * (w 2 * w h ^ 8) := by gcongr
      _ = w 2 * (w h ^ 8 * w u) := by rw [mul_left_comm, mul_comm (w u)]

theorem octic_ratio_error_identity {F : Type} [Field F] (h A lamH dA sh dAux shift18 E : F) (hh : h ≠ 0)
    (hu : A ^ 8 - 1 ≠ 0) (h2 : (2 : F) ≠ 0) :
    h ^ 4 * (A ^ 8 - 1) * (lamH / h) *
        (((E + h ^ 8 * shift18 + 8 * h ^ 7 * (A ^ 8 - 1) * sh) * lamH -
          sh * (8 * h ^ 7 * (A ^ 8 - 1) * lamH + h ^ 8 * (8 * A ^ 7 * dA))) /
          (h ^ 8 * (A ^ 8 - 1) * h)) / 2 -
      h ^ 4 * (lamH / h) ^ 2 * (A ^ 4 - 1) -
      h ^ 4 * (lamH / h) * A ^ 8 * 4 * ((dAux * lamH - sh * dA) / (A * h)) =
      h ^ 4 * (lamH / h) ^ 2 * ((shift18 / 2 - 4 * A ^ 7 * dAux - (A ^ 4 - 1)) + E / (2 * h ^ 8)) := by
  field_simp
  ring

theorem translation_octic_error_bound (hR : DyadicOcticApproximationBounds) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (hw : w 2 < 1) (hap : IsApproximateDerivation2 2 w δ) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0) (hbe : octicDifference c ≠ 0)
    (hA : w (c 0 / c 1 - 1) < 1) :
    w (weightedSymbol D δ c - (c 1 / c 3) ^ 4 * lam D c ^ 2 * ((c 0 / c 1) ^ 4 - 1) -
        (c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 8 * 4 * symbol D δ (c 0 / c 1) (c 1 / c 3)) ≤
      w ((c 1 / c 3) ^ 4 * lam D c ^ 2) *
        max (w (2 * ((c 0 / c 1) ^ 2 - 1))) (max (w 4) (w ((c 0 / c 1) ^ 8 - 1))) := by
  have h2 : (2 : F) ≠ 0 := by
    intro h0
    apply two_ne_zero (α := K)
    apply (algebraMap K F).injective
    rw [map_ofNat, map_zero]
    exact h0
  have hc0 := hc 0
  have hc1 := hc 1
  have hc3 := hc 3
  have hrel := (hR K F w δ hw hap).2 (c 0 / c 1) hA
  have hKA := path_octic_product_error_bound w δ hap (c 1 / c 3) ((c 0 / c 1) ^ 8 - 1)
  have hRatioNeLast : c 1 / c 3 ≠ 0 := div_ne_zero (hc 1) (hc 3)
  have hu0 : (c 0 / c 1) ^ 8 - 1 ≠ 0 := by
    intro h0
    apply hbe
    have h1 : c 0 ^ 8 = c 1 ^ 8 := by
      have := h0
      rw [div_pow, sub_eq_zero, div_eq_one_iff_eq (pow_ne_zero _ (hc 1))] at this
      exact this
    simp [octicDifference, h1]
  have hUnitVal7 : octicDifference c / c 3 ^ 8 = (c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1) := by
    simp only [octicDifference]
    field_simp
  have hla : lam D c = D (c 1 / c 3) / (c 1 / c 3) := by
    simp only [lam, derivativeBracket, Derivation.leibniz_div, smul_eq_mul]
    field_simp
  have hDerivPow3 : D ((c 0 / c 1) ^ 8 - 1) = 8 * (c 0 / c 1) ^ 7 * D (c 0 / c 1) := by
    rw [map_sub, Derivation.map_one_eq_zero, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul]
    push_cast
    ring
  have hDerivProductEq : D ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) =
      8 * (c 1 / c 3) ^ 7 * ((c 0 / c 1) ^ 8 - 1) * D (c 1 / c 3) +
        (c 1 / c 3) ^ 8 * (8 * (c 0 / c 1) ^ 7 * D (c 0 / c 1)) := by
    rw [Derivation.leibniz, hDerivPow3, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul]
    push_cast
    ring
  have hSymbolEq : weightedSymbol D δ c = (c 1 / c 3) ^ 4 * ((c 0 / c 1) ^ 8 - 1) * lam D c *
      symbol D δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) (c 1 / c 3) / 2 := by
    rw [weightedSymbol, ← hUnitVal7]
    generalize symbol D δ (octicDifference c / c 3 ^ 8) (c 1 / c 3) = S
    generalize lam D c = L
    simp only [octicDifference]
    field_simp
  have hsym : δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) =
      (δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) - (c 1 / c 3) ^ 8 * δ ((c 0 / c 1) ^ 8 - 1) -
        8 * (c 1 / c 3) ^ 7 * ((c 0 / c 1) ^ 8 - 1) * δ (c 1 / c 3)) +
      (c 1 / c 3) ^ 8 * δ ((c 0 / c 1) ^ 8 - 1) +
        8 * (c 1 / c 3) ^ 7 * ((c 0 / c 1) ^ 8 - 1) * δ (c 1 / c 3) := by ring
  have key := octic_ratio_error_identity (c 1 / c 3) (c 0 / c 1) (D (c 1 / c 3)) (D (c 0 / c 1))
    (δ (c 1 / c 3)) (δ (c 0 / c 1)) (δ ((c 0 / c 1) ^ 8 - 1))
    (δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) - (c 1 / c 3) ^ 8 * δ ((c 0 / c 1) ^ 8 - 1) -
        8 * (c 1 / c 3) ^ 7 * ((c 0 / c 1) ^ 8 - 1) * δ (c 1 / c 3)) hRatioNeLast hu0 h2
  rw [← hsym, ← hDerivProductEq, ← hla] at key
  rw [hSymbolEq]
  simp only [symbol] at key ⊢
  rw [key, Valuation.map_mul]
  gcongr
  apply Valuation.map_add_le _ hrel
  rw [Valuation.map_div, Valuation.map_mul, Valuation.map_pow]
  have hpos : 0 < w 2 * w (c 1 / c 3) ^ 8 := by
    apply mul_pos
    · exact zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr h2)
    · exact pow_pos (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hRatioNeLast)) 8
  rw [div_le_iff₀ hpos]
  calc _ ≤ w 2 * (w (c 1 / c 3) ^ 8 * w ((c 0 / c 1) ^ 8 - 1)) := hKA
    _ = w ((c 0 / c 1) ^ 8 - 1) * (w 2 * w (c 1 / c 3) ^ 8) := by ac_rfl
    _ ≤ _ := by
      gcongr
      exact le_max_of_le_right (le_max_right _ _)

theorem derivation_div_formula {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x y : F) (hy : y ≠ 0) : D (x / y) = (y * D x - x * D y) / y ^ 2 := by
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem path_determinant_expansion {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) :
    deletedRowDerivativeMinor D c (δ ∘ c) 2 = δ (c 0) * (c 1 * D (c 3) - c 3 * D (c 1)) +
      δ (c 1) * (c 3 * D (c 0) - c 0 * D (c 3)) + δ (c 3) * (c 0 * D (c 1) - c 1 * D (c 0)) := by
  have h0 : (2 : Fin 4).succAbove 0 = 0 := by decide
  have h1 : (2 : Fin 4).succAbove 1 = 1 := by decide
  have h2 : (2 : Fin 4).succAbove 2 = 3 := by decide
  simp only [deletedRowDerivativeMinor, Matrix.det_fin_three, Matrix.of_apply, h0, h1, h2, Function.comp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

theorem normalized_determinant_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0) :
    4 * symbol D δ (c 0 / c 1) (c 1 / c 3) + scaledDeletedRowMinor D δ c 2 / (c 0 * c 1 * c 3) =
      4 * ((δ (c 1 / c 3 * c 3) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) / c 1 *
          (D (c 0 / c 1) / (c 0 / c 1)) -
        (δ (c 0 / c 1 * c 1) - c 0 / c 1 * δ (c 1) - c 1 * δ (c 0 / c 1)) / c 0 *
          (D (c 1 / c 3) / (c 1 / c 3))) := by
  have h0 := hc 0
  have h1 := hc 1
  have h3 := hc 3
  rw [div_mul_cancel₀ _ h1, div_mul_cancel₀ _ h3, scaledDeletedRowMinor, path_determinant_expansion, symbol,
    derivation_div_formula D _ _ h1, derivation_div_formula D _ _ h3]
  field_simp
  ring

theorem path_determinant_error_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : IsApproximateDerivation2 2 w δ) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0) :
    w (4 * symbol D δ (c 0 / c 1) (c 1 / c 3) + scaledDeletedRowMinor D δ c 2 / (c 0 * c 1 * c 3)) ≤
      w 8 * max (w (D (c 1 / c 3) / (c 1 / c 3))) (w (D (c 0 / c 1) / (c 0 / c 1))) := by
  have h0 := hc 0
  have h1 := hc 1
  have h3 := hc 3
  have pos : ∀ j, 0 < w (c j) := fun j => zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hc j))
  have e1 := hap.mul (c 0 / c 1) (c 1)
  have e2 := hap.mul (c 1 / c 3) (c 3)
  rw [← map_mul, div_mul_cancel₀ _ h1] at e1
  rw [← map_mul, div_mul_cancel₀ _ h3] at e2
  rw [normalized_determinant_identity D δ c hc, map_mul]
  have hValEightEq : w 8 = w 4 * w 2 := by rw [← map_mul]; norm_num
  rw [hValEightEq, mul_assoc]
  refine mul_le_mul' le_rfl ?_
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · rw [map_mul, map_div₀]
    have : w (δ (c 1 / c 3 * c 3) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) / w (c 1) ≤ w 2 :=
      (div_le_iff₀ (pos 1)).mpr (by rw [div_mul_cancel₀ _ h3]; exact e2)
    exact mul_le_mul' this (le_max_right _ _)
  · rw [map_mul, map_div₀]
    have : w (δ (c 0 / c 1 * c 1) - c 0 / c 1 * δ (c 1) - c 1 * δ (c 0 / c 1)) / w (c 0) ≤ w 2 :=
      (div_le_iff₀ (pos 0)).mpr (by rw [div_mul_cancel₀ _ h1]; exact e1)
    exact mul_le_mul' this (le_max_left _ _)

theorem translated_path_determinant_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ δ' : F → F) (φ : F) (hφ : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g)
    (A h : F) (hA : A ≠ 0) (hh : h ≠ 0) :
    w (symbol D δ' A h - symbol D δ A h) ≤ w 2 * max (w (D h / h)) (w (D A / A)) := by
  have hValANeZero : w A ≠ 0 := (Valuation.ne_zero_iff w).mpr hA
  have hValHNeZero : w h ≠ 0 := (Valuation.ne_zero_iff w).mpr hh
  have key : symbol D δ' A h - symbol D δ A h =
      (δ' A - δ A - φ * D A) / A * (D h / h) - (δ' h - δ h - φ * D h) / h * (D A / A) := by
    simp only [symbol]
    field_simp
    ring
  have hErrorALeTwo : w ((δ' A - δ A - φ * D A) / A) ≤ w 2 := by
    rw [map_div₀, div_eq_mul_inv]
    calc w (δ' A - δ A - φ * D A) * (w A)⁻¹ ≤ w 2 * w A * (w A)⁻¹ :=
          mul_le_mul_left (hφ A) _
      _ = w 2 := by rw [mul_inv_cancel_right₀ hValANeZero]
  have hErrorHLeTwo : w ((δ' h - δ h - φ * D h) / h) ≤ w 2 := by
    rw [map_div₀, div_eq_mul_inv]
    calc w (δ' h - δ h - φ * D h) * (w h)⁻¹ ≤ w 2 * w h * (w h)⁻¹ :=
          mul_le_mul_left (hφ h) _
      _ = w 2 := by rw [mul_inv_cancel_right₀ hValHNeZero]
  rw [key]
  apply Valuation.map_sub_le
  · rw [map_mul]
    exact le_trans (mul_le_mul_left hErrorALeTwo _) (mul_le_mul_right (le_max_left _ _) _)
  · rw [map_mul]
    exact le_trans (mul_le_mul_left hErrorHLeTwo _) (mul_le_mul_right (le_max_right _ _) _)

theorem three_octic_terms_lt_pow {F : Type} [Field F] (w : Valuation F Γ) (x y z : F) (N : Γ)
    (hx : w x < N) (hy : w y < N) (hz : w z < N) : w (x ^ 8 + y ^ 8 - z ^ 8) < N ^ 8 := by
  have p : ∀ t : F, w t < N → w (t ^ 8) < N ^ 8 := fun t ht => by
    rw [w.map_pow]; exact pow_lt_pow_left₀ ht zero_le (by norm_num)
  exact lt_of_le_of_lt (w.map_sub _ _)
    (max_lt (lt_of_le_of_lt (w.map_add _ _) (max_lt (p x hx) (p y hy))) (p z hz))

theorem octic_maximum_balance {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (hc : ∀ j, c j ≠ 0) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hem : firstPairMaxRatio w c < 1) :
    w (c 3) = maxCoordValuation w c ∧ w (c 2) = maxCoordValuation w c := by
  have hpos : 0 < maxCoordValuation w c := by
    rw [coordinate_sup_eq_nested_sup]
    exact lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hc 0))) le_sup_left
  have hm : max (w (c 0)) (w (c 1)) < maxCoordValuation w c := by rwa [firstPairMaxRatio, div_lt_one₀ hpos] at hem
  have h0 : w (c 0) < maxCoordValuation w c := lt_of_le_of_lt (le_max_left _ _) hm
  have h1 : w (c 1) < maxCoordValuation w c := lt_of_le_of_lt (le_max_right _ _) hm
  have hle : ∀ j, w (c j) ≤ maxCoordValuation w c := fun j =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ j)
  have h23 : max (w (c 2)) (w (c 3)) = maxCoordValuation w c := by
    have e := coordinate_sup_eq_nested_sup w c
    rw [← sup_assoc] at e
    rcases le_total (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) with hl | hl
    · rw [e]; exact (sup_eq_right.mpr hl).symm
    · exfalso; rw [e, sup_eq_left.mpr hl] at hm; exact lt_irrefl _ hm
  have h3 : w (c 3) = maxCoordValuation w c := by
    by_contra hNonzero
    have hC3LtSup : w (c 3) < maxCoordValuation w c := lt_of_le_of_ne (hle 3) hNonzero
    have h2 : w (c 2) = maxCoordValuation w c := by
      rcases le_total (w (c 2)) (w (c 3)) with hl | hl
      · rw [max_eq_right hl] at h23; exact absurd h23 hNonzero
      · rwa [max_eq_left hl] at h23
    have e : c 2 ^ 8 = c 0 ^ 8 + c 3 ^ 8 - c 1 ^ 8 := by linear_combination -heq
    have := three_octic_terms_lt_pow w (c 0) (c 3) (c 1) _ h0 hC3LtSup h1
    rw [← e, w.map_pow, h2] at this
    exact lt_irrefl _ this
  refine ⟨h3, ?_⟩
  by_contra hNonzero
  have hC2LtSup : w (c 2) < maxCoordValuation w c := lt_of_le_of_ne (hle 2) hNonzero
  have e : c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8 - c 0 ^ 8 := by linear_combination heq
  have := three_octic_terms_lt_pow w (c 1) (c 2) (c 0) _ h1 hC2LtSup h0
  rw [← e, w.map_pow, h3] at this
  exact lt_irrefl _ this

theorem coordinate_max_wronskian_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hem : firstPairMaxRatio w c < 1) (hFirstValEq : w (c 0) = w (c 1))
    (hpn : normalizedFirstMinor D w c < firstPairMaxRatio w c * normalizedBracketSup D w c) (hnn : normalizedBracketPairMax D w c < normalizedBracketSup D w c * firstPairMaxRatio w c ^ 2) :
    w (c 3) = maxCoordValuation w c ∧ w (c 2) = maxCoordValuation w c ∧ w (derivativeBracket D c 1 3) = normalizedBracketSup D w c * maxCoordValuation w c ^ 2 := by
  obtain ⟨h3, h2⟩ := octic_maximum_balance w c hc heq hem
  refine ⟨h3, h2, ?_⟩
  have hpos : 0 < maxCoordValuation w c := by
    rw [← h3]; exact zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hc 3))
  have hM : 0 < w (c 1) := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hc 1))
  obtain ⟨P, hP⟩ : ∃ P, Finset.univ.sup (fun q : Fin 4 × Fin 4 => w (derivativeBracket D c q.1 q.2)) = P :=
    ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, maxCoordValuation w c = N := ⟨_, rfl⟩
  have hn2 : N ^ 2 ≠ 0 := pow_ne_zero 2 (hN ▸ hpos.ne')
  have hRatioMulEq : firstPairMaxRatio w c * N = w (c 1) := by
    rw [firstPairMaxRatio, hFirstValEq, max_self, hN, div_mul_cancel₀ _ (hN ▸ hpos.ne')]
  have hBoundMulEq : normalizedFirstMinor D w c * N ^ 2 = w (derivativeBracket D c 0 1) := by rw [normalizedFirstMinor, hN, div_mul_cancel₀ _ hn2]
  have hnn' : normalizedBracketPairMax D w c * N ^ 2 = max (w (derivativeBracket D c 0 1)) (w (derivativeBracket D c 2 3)) := by
    rw [normalizedBracketPairMax, hN, div_mul_cancel₀ _ hn2]
  have hScaledMulEq : normalizedBracketSup D w c * N ^ 2 = P := by rw [normalizedBracketSup, hP, hN, div_mul_cancel₀ _ hn2]
  rw [hN, hScaledMulEq]
  rw [hN] at hpos h3 h2
  have hle : w (derivativeBracket D c 1 3) ≤ P :=
    hP ▸ Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (derivativeBracket D c q.1 q.2)) (Finset.mem_univ (1, 3))
  refine le_antisymm hle (not_lt.mp fun hlt => ?_)
  have hProdPos : 0 < P := lt_of_le_of_lt zero_le hlt
  have hMN : w (c 1) ≤ N := by
    rw [← hRatioMulEq]; exact mul_le_of_le_one_left zero_le hem.le
  have hQ : normalizedBracketPairMax D w c * N ^ 2 < P := by
    rw [← hScaledMulEq]
    refine lt_of_lt_of_le (mul_lt_mul_of_pos_right hnn (pow_pos hpos 2)) ?_
    refine mul_le_mul_of_nonneg_right ?_ zero_le
    exact mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hem.le)
  have hCombo01Lt : w (derivativeBracket D c 0 1) < P := lt_of_le_of_lt (hnn' ▸ le_max_left _ _) hQ
  have hCombo23Lt : w (derivativeBracket D c 2 3) < P := lt_of_le_of_lt (hnn' ▸ le_max_right _ _) hQ
  have hcSecond : w (c 1) * w (derivativeBracket D c 2 3) < N * P :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hMN zero_le) (mul_lt_mul_of_pos_left hCombo23Lt hpos)
  have hCombo03Lt : w (derivativeBracket D c 0 3) < P := by
    have e : c 1 * derivativeBracket D c 0 3 = c 3 * derivativeBracket D c 0 1 + c 0 * derivativeBracket D c 1 3 := by simp only [derivativeBracket]; ring
    have h := w.map_add (c 3 * derivativeBracket D c 0 1) (c 0 * derivativeBracket D c 1 3)
    rw [← e, w.map_mul, w.map_mul, w.map_mul, h3, hFirstValEq] at h
    have hScaledCombo01Lt : N * w (derivativeBracket D c 0 1) < w (c 1) * P := by
      rw [← hBoundMulEq, ← hRatioMulEq, ← hScaledMulEq]
      have := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hpn (pow_pos hpos 2)) hpos
      refine lt_of_lt_of_eq this ?_
      ac_rfl
    have hScaledCombo13Lt : w (c 1) * w (derivativeBracket D c 1 3) < w (c 1) * P := mul_lt_mul_of_pos_left hlt hM
    exact lt_of_mul_lt_mul_left (lt_of_le_of_lt h (max_lt hScaledCombo01Lt hScaledCombo13Lt)) zero_le
  have hCombo12Lt : w (derivativeBracket D c 1 2) < P := by
    have e : c 3 * derivativeBracket D c 1 2 = c 2 * derivativeBracket D c 1 3 - c 1 * derivativeBracket D c 2 3 := by simp only [derivativeBracket]; ring
    have h := w.map_sub (c 2 * derivativeBracket D c 1 3) (c 1 * derivativeBracket D c 2 3)
    rw [← e, w.map_mul, w.map_mul, w.map_mul, h3, h2] at h
    exact lt_of_mul_lt_mul_left
      (lt_of_le_of_lt h (max_lt (mul_lt_mul_of_pos_left hlt hpos) hcSecond)) zero_le
  have hCombo02Lt : w (derivativeBracket D c 0 2) < P := by
    have e : c 3 * derivativeBracket D c 0 2 = c 2 * derivativeBracket D c 0 3 - c 0 * derivativeBracket D c 2 3 := by simp only [derivativeBracket]; ring
    have h := w.map_sub (c 2 * derivativeBracket D c 0 3) (c 0 * derivativeBracket D c 2 3)
    rw [← e, w.map_mul, w.map_mul, w.map_mul, h3, h2, hFirstValEq] at h
    exact lt_of_mul_lt_mul_left
      (lt_of_le_of_lt h (max_lt (mul_lt_mul_of_pos_left hCombo03Lt hpos) hcSecond)) zero_le
  have hd : ∀ i, w (derivativeBracket D c i i) < P := fun i => by
    simp only [derivativeBracket, sub_self, map_zero]; exact hProdPos
  have hs : ∀ i j, w (derivativeBracket D c i j) < P → w (derivativeBracket D c j i) < P := fun i j h => by
    rwa [show derivativeBracket D c j i = -derivativeBracket D c i j by simp only [derivativeBracket]; ring, w.map_neg]
  have hAllLt4 : ∀ i j : Fin 4, w (derivativeBracket D c i j) < P := by
    intro i j
    fin_cases i <;> fin_cases j
    all_goals first
      | exact hd _ | exact hCombo01Lt | exact hCombo02Lt | exact hCombo03Lt | exact hCombo12Lt | exact hlt | exact hCombo23Lt
      | exact hs 0 1 hCombo01Lt | exact hs 0 2 hCombo02Lt | exact hs 0 3 hCombo03Lt | exact hs 1 2 hCombo12Lt
      | exact hs 1 3 hlt | exact hs 2 3 hCombo23Lt
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => w (derivativeBracket D c q.1 q.2))
  rw [hP] at hq
  exact lt_irrefl P (hq ▸ hAllLt4 q.1 q.2)

theorem scaled_symbol_error_identity {F : Type} [Field F] (h u la A aDeriv coeffB3 coeffC3 coeffD E : F)
    (hh : h ≠ 0) (hu : u ≠ 0) (h2 : (2 : F) ≠ 0) :
    h ^ 4 * u / 2 * (-la) * ((coeffB3 * (-h⁻¹ ^ 2 * (la * h)) - coeffD * (8 * A ^ 7 * aDeriv)) / (u * h⁻¹)) -
        h ^ 4 * u / 2 * la * (((E + h ^ 8 * coeffB3 + 8 * h ^ 7 * u * coeffC3) * (la * h) -
          coeffC3 * (h ^ 8 * (8 * A ^ 7 * aDeriv) + 8 * h ^ 7 * u * (la * h))) / (h ^ 8 * u * h)) =
      h ^ 4 * la * A ^ 7 * aDeriv * (4 * (h * coeffD + h⁻¹ * coeffC3)) -
        h ^ 4 * la ^ 2 * u * (E / (2 * h ^ 8 * u)) := by
  field_simp
  ring

theorem path_inverse_error_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsApproximateDerivation2 2 w δ) (h : F) (hh : h ≠ 0) :
    w (h * δ h⁻¹ + h⁻¹ * δ h) ≤ w 2 := by
  have m1 := hap.mul h h⁻¹
  have m0 := hap.mul 1 1
  have hu : w h * w h⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hh, map_one]
  rw [hu, mul_one, mul_inv_cancel₀ hh] at m1
  simp only [one_mul, mul_one, map_one] at m0
  simp only [Nat.cast_ofNat] at m0 m1
  have h1 : w (δ 1) ≤ w 2 := by
    rwa [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at m0
  rw [show h * δ h⁻¹ + h⁻¹ * δ h = δ 1 - (δ 1 - h * δ h⁻¹ - h⁻¹ * δ h) by ring]
  exact (Valuation.map_sub w _ _).trans (max_le h1 m1)

theorem path_inverse_symbol_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : IsApproximateDerivation2 2 w δ) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    w (weightedSymbol D δ (swapPairs3 c) - weightedSymbol D δ c) ≤
      max (w ((c 1 / c 3) ^ 4 * lam D c ^ 2 * ((c 0 / c 1) ^ 8 - 1)))
        (w 8 * w ((c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 7 * D (c 0 / c 1))) := by
  by_cases h2 : (2 : F) = 0
  · have h0 : ∀ b, weightedSymbol D δ b = 0 := fun b => by simp [weightedSymbol, h2]
    rw [h0, h0, sub_self, map_zero]
    exact zero_le
  have hc0 := hc 0
  have hc1 := hc 1
  have hc3 := hc 3
  have hUnitSwap : octicDifference (swapPairs3 c) = octicDifference c := by
    show c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8
    linear_combination -heq
  have hLamSwap3 : lam D (swapPairs3 c) = -lam D c := by
    show (c 1 * D (c 3) - c 3 * D (c 1)) / (c 3 * c 1) =
      -((c 3 * D (c 1) - c 1 * D (c 3)) / (c 1 * c 3))
    ring
  by_cases hu : ((c 0 / c 1) ^ 8 - 1) = 0
  · have hbe : octicDifference c = 0 := by
      have e : octicDifference c = c 1 ^ 8 * ((c 0 / c 1) ^ 8 - 1) := by
        rw [octicDifference]
        field_simp
      rw [e, hu, mul_zero]
    have h0 : ∀ b, octicDifference b = 0 → weightedSymbol D δ b = 0 := fun b hb => by simp [weightedSymbol, hb]
    rw [h0 _ (hUnitSwap ▸ hbe), h0 _ hbe, sub_self, map_zero]
    exact zero_le
  have hRatioNeLast : (c 1 / c 3) ≠ 0 := div_ne_zero hc1 hc3
  have hbe : octicDifference c / (2 * c 1 ^ 4 * c 3 ^ 4) = (c 1 / c 3) ^ 4 * ((c 0 / c 1) ^ 8 - 1) / 2 := by
    rw [octicDifference]
    field_simp
    try ring
  have hUnitDivC3Pow : octicDifference c / c 3 ^ 8 = (c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1) := by
    rw [octicDifference]
    field_simp
    try ring
  have hUnitDivC1Pow : octicDifference c / c 1 ^ 8 = ((c 0 / c 1) ^ 8 - 1) := by
    rw [octicDifference]
    field_simp
  have e1 : weightedSymbol D δ c = (c 1 / c 3) ^ 4 * ((c 0 / c 1) ^ 8 - 1) / 2 * lam D c *
      symbol D δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) (c 1 / c 3) := by
    rw [weightedSymbol, hUnitDivC3Pow, ← hbe]
    ring
  have e2 : weightedSymbol D δ (swapPairs3 c) =
      (c 1 / c 3) ^ 4 * ((c 0 / c 1) ^ 8 - 1) / 2 * (-lam D c) *
        symbol D δ ((c 0 / c 1) ^ 8 - 1) (c 1 / c 3)⁻¹ := by
    rw [weightedSymbol, hUnitSwap, hLamSwap3]
    show octicDifference c * -lam D c * symbol D δ (octicDifference c / c 1 ^ 8) (c 3 / c 1) / (2 * c 3 ^ 4 * c 1 ^ 4) = _
    rw [hUnitDivC1Pow, show c 3 / c 1 = (c 1 / c 3)⁻¹ by rw [inv_div], ← hbe]
    ring
  have hDerivRatio13 : D (c 1 / c 3) = lam D c * (c 1 / c 3) := by
    rw [Derivation.leibniz_div]
    simp only [lam, derivativeBracket, smul_eq_mul]
    field_simp
    try ring
  have hDerivProduct : D ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) =
      (c 1 / c 3) ^ 8 * D ((c 0 / c 1) ^ 8 - 1) +
        8 * (c 1 / c 3) ^ 7 * ((c 0 / c 1) ^ 8 - 1) * D (c 1 / c 3) := by
    rw [Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, show 8 - 1 = 7 from rfl]
    ring
  have hDerivPow3 : D ((c 0 / c 1) ^ 8 - 1) = 8 * (c 0 / c 1) ^ 7 * D (c 0 / c 1) := by
    rw [map_sub, Derivation.map_one_eq_zero, sub_zero, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, show 8 - 1 = 7 from rfl]
    ring
  have hKA := path_octic_product_error_bound w δ hap (c 1 / c 3) ((c 0 / c 1) ^ 8 - 1)
  obtain ⟨E, hEDef⟩ : ∃ E, E = δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) -
      (c 1 / c 3) ^ 8 * δ ((c 0 / c 1) ^ 8 - 1) -
      8 * (c 1 / c 3) ^ 7 * ((c 0 / c 1) ^ 8 - 1) * δ (c 1 / c 3) := ⟨_, rfl⟩
  rw [← hEDef] at hKA
  have hδ : δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) = E +
      (c 1 / c 3) ^ 8 * δ ((c 0 / c 1) ^ 8 - 1) +
        8 * (c 1 / c 3) ^ 7 * ((c 0 / c 1) ^ 8 - 1) * δ (c 1 / c 3) := by
    rw [hEDef]
    ring
  have key := scaled_symbol_error_identity (c 1 / c 3) ((c 0 / c 1) ^ 8 - 1) (lam D c) (c 0 / c 1)
    (D (c 0 / c 1)) (δ ((c 0 / c 1) ^ 8 - 1)) (δ (c 1 / c 3))
    (δ (c 1 / c 3)⁻¹) E hRatioNeLast hu h2
  have hdiff : weightedSymbol D δ (swapPairs3 c) - weightedSymbol D δ c =
      (c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 7 * D (c 0 / c 1) *
          (4 * ((c 1 / c 3) * δ (c 1 / c 3)⁻¹ + (c 1 / c 3)⁻¹ * δ (c 1 / c 3))) -
        (c 1 / c 3) ^ 4 * lam D c ^ 2 * ((c 0 / c 1) ^ 8 - 1) *
          (E / (2 * (c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1))) := by
    rw [e1, e2, ← key]
    simp only [symbol, Derivation.leibniz_inv, hDerivProduct, hDerivPow3, hDerivRatio13, hδ, smul_eq_mul]
    try ring
  have hy := path_inverse_error_bound w δ hap (c 1 / c 3) hRatioNeLast
  have hE : w (E / (2 * (c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1))) ≤ 1 := by
    have hValTermNeZero : w (2 * (c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) ≠ 0 :=
      (Valuation.ne_zero_iff w).mpr (mul_ne_zero (mul_ne_zero h2 (pow_ne_zero 8 hRatioNeLast)) hu)
    rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr hValTermNeZero)]
    simpa [map_mul, map_pow, mul_assoc] using hKA
  rw [hdiff, max_comm]
  refine (Valuation.map_sub w _ _).trans (max_le_max ?_ ?_)
  · have h4 : w (4 * ((c 1 / c 3) * δ (c 1 / c 3)⁻¹ + (c 1 / c 3)⁻¹ * δ (c 1 / c 3))) ≤ w 8 := by
      rw [map_mul, show (8 : F) = 4 * 2 by norm_num, map_mul]
      exact mul_le_mul_right hy _
    rw [map_mul, mul_comm (w ((c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 7 * D (c 0 / c 1)))]
    exact mul_le_mul_left h4 _
  · rw [map_mul]
    calc _ ≤ w ((c 1 / c 3) ^ 4 * lam D c ^ 2 * ((c 0 / c 1) ^ 8 - 1)) * 1 := mul_le_mul_right hE _
      _ = _ := mul_one _

theorem directional_path_symbol_estimate {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (c : Fin 4 → F) (X : Γ) (hc : ∀ j, c j ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hXNe8 : X ≠ 0)
    (hem : firstPairMaxRatio S.projectedUnitValuation c < 1) (hnb : normalizedOcticDifference S.projectedUnitValuation c = firstPairMaxRatio S.projectedUnitValuation c ^ 8)
    (hX : X = normalizedBracketSup D S.projectedUnitValuation c ^ 2 * firstPairMaxRatio S.projectedUnitValuation c ^ 2) (hBadPrimes3 : IsAdmissibleBlock D S.projectedUnitValuation S.δ0 c)
    (hG : normalizedBracketPairMax D S.projectedUnitValuation c * normalizedBracketSup D S.projectedUnitValuation c < X) (d : S.Dir) (hFirstValEq : S.w d (c 0) = S.w d (c 1)) :
    S.projectedUnitValuation (c 0) = S.projectedUnitValuation (c 1) ∧ S.projectedUnitValuation (c 3) = maxCoordValuation S.projectedUnitValuation c ∧ S.projectedUnitValuation (c 0 / c 1) = 1 ∧
      S.projectedUnitValuation (c 0 / c 1 - 1) = 1 ∧ S.projectedUnitValuation ((c 1 / c 3) ^ 4 * lam D c ^ 2) = X ∧
      S.projectedUnitValuation (D (c 0 / c 1)) < S.projectedUnitValuation (lam D c) ∧
      S.projectedUnitValuation (scaledDeletedRowMinor D S.δ0 c 2 / (c 0 * c 1 * c 3)) < S.projectedUnitValuation (lam D c) := by
  have hValCoordNeZero : ∀ j, S.projectedUnitValuation (c j) ≠ 0 := fun j => (Valuation.ne_zero_iff _).mpr (hc j)
  have hValC0EqC1 : S.projectedUnitValuation (c 0) = S.projectedUnitValuation (c 1) := by
    refine eq_of_dim_eq_order_eq2 (hValCoordNeZero 0) (hValCoordNeZero 1) ?_ ?_
    · rw [← S.size d (c 0), ← S.size d (c 1), hFirstValEq]
    · rw [S.real2, S.real2]
  have hr : normalizedFirstMinor D S.projectedUnitValuation c < firstPairMaxRatio S.projectedUnitValuation c * normalizedBracketSup D S.projectedUnitValuation c ∧
      normalizedCubicMinor D S.projectedUnitValuation S.δ0 c 2 < firstPairMaxRatio S.projectedUnitValuation c * normalizedBracketSup D S.projectedUnitValuation c := by
    have h := hBadPrimes3
    unfold IsAdmissibleBlock at h
    simpa only [hem, ↓reduceIte] using h
  have hnn : normalizedBracketPairMax D S.projectedUnitValuation c < normalizedBracketSup D S.projectedUnitValuation c * firstPairMaxRatio S.projectedUnitValuation c ^ 2 := by
    by_contra hle
    rw [not_lt] at hle
    have h1 := mul_le_mul_left hle (normalizedBracketSup D S.projectedUnitValuation c)
    have e : normalizedBracketSup D S.projectedUnitValuation c ^ 2 * firstPairMaxRatio S.projectedUnitValuation c ^ 2 = normalizedBracketSup D S.projectedUnitValuation c * firstPairMaxRatio S.projectedUnitValuation c ^ 2 * normalizedBracketSup D S.projectedUnitValuation c := by
      rw [sq]; ac_rfl
    rw [hX, e] at hG
    exact absurd (lt_of_lt_of_le hG h1) (lt_irrefl _)
  obtain ⟨h3, -, hValBound⟩ := coordinate_max_wronskian_bound D S.projectedUnitValuation c hc heq hem hValC0EqC1 hr.1 hnn
  have hN : maxCoordValuation S.projectedUnitValuation c ≠ 0 := h3 ▸ hValCoordNeZero 3
  have hM : S.projectedUnitValuation (c 1) ≠ 0 := hValCoordNeZero 1
  have hRatioEq : firstPairMaxRatio S.projectedUnitValuation c = S.projectedUnitValuation (c 1) / maxCoordValuation S.projectedUnitValuation c := by rw [firstPairMaxRatio, hValC0EqC1, max_self]
  have hA1 : S.projectedUnitValuation (c 0 / c 1) = 1 := by rw [map_div₀, hValC0EqC1, div_self hM]
  have hbe : S.projectedUnitValuation (octicDifference c) = S.projectedUnitValuation (c 1) ^ 8 := by
    have h := hnb
    rw [normalizedOcticDifference, hRatioEq, div_pow] at h
    exact (div_left_inj' (pow_ne_zero 8 hN)).mp h
  have hPowSubVal : S.projectedUnitValuation ((c 0 / c 1) ^ 8 - 1) = 1 := by
    have e : (c 0 / c 1) ^ 8 - 1 = octicDifference c / c 1 ^ 8 := by
      simp only [octicDifference]
      field_simp [hc 1]
    rw [e, map_div₀, hbe, map_pow, div_self (pow_ne_zero 8 hM)]
  have hValSubOneEq : S.projectedUnitValuation (c 0 / c 1 - 1) = 1 := by
    set A := c 0 / c 1 with hADef
    have hle : S.projectedUnitValuation (A - 1) ≤ 1 :=
      (S.projectedUnitValuation.map_sub _ _).trans (by rw [hA1, map_one, max_self])
    refine le_antisymm hle (not_lt.mp fun hlt => ?_)
    have hk : ∀ k : ℕ, S.projectedUnitValuation (A ^ k + 1) ≤ 1 := fun k =>
      (S.projectedUnitValuation.map_add _ _).trans (by rw [map_pow, hA1, one_pow, map_one, max_self])
    have hQ : S.projectedUnitValuation ((A ^ 1 + 1) * (A ^ 2 + 1) * (A ^ 4 + 1)) ≤ 1 := by
      rw [map_mul, map_mul]
      exact mul_le_one' (mul_le_one' (hk 1) (hk 2)) (hk 4)
    have e : A ^ 8 - 1 = (A - 1) * ((A ^ 1 + 1) * (A ^ 2 + 1) * (A ^ 4 + 1)) := by ring
    have hMulLe33 : S.projectedUnitValuation (A ^ 8 - 1) < 1 := by
      rw [e, map_mul]
      have h2 := mul_le_mul_right hQ (S.projectedUnitValuation (A - 1))
      rw [mul_one] at h2
      exact lt_of_le_of_lt h2 hlt
    rw [hPowSubVal] at hMulLe33
    exact lt_irrefl _ hMulLe33
  have hCombo31 : S.projectedUnitValuation (derivativeBracket D c 3 1) = normalizedBracketSup D S.projectedUnitValuation c * maxCoordValuation S.projectedUnitValuation c ^ 2 := by
    rw [show derivativeBracket D c 3 1 = -derivativeBracket D c 1 3 by simp only [derivativeBracket]; ring, Valuation.map_neg, hValBound]
  have hla : S.projectedUnitValuation (lam D c) =
      normalizedBracketSup D S.projectedUnitValuation c * maxCoordValuation S.projectedUnitValuation c ^ 2 / (S.projectedUnitValuation (c 1) * maxCoordValuation S.projectedUnitValuation c) := by
    rw [lam, map_div₀, map_mul, hCombo31, h3]
  have hD : D (c 0 / c 1) = -derivativeBracket D c 0 1 / c 1 ^ 2 := by
    rw [Derivation.leibniz_div]
    simp only [derivativeBracket, smul_eq_mul]
    field_simp [hc 1]
    ring
  refine ⟨hValC0EqC1, h3, hA1, hValSubOneEq, ?_, ?_, ?_⟩
  · rw [map_mul, map_pow, map_pow, map_div₀, hla, h3, hX, hRatioEq]
    field_simp
  · have e1 : S.projectedUnitValuation (derivativeBracket D c 0 1) = normalizedFirstMinor D S.projectedUnitValuation c * maxCoordValuation S.projectedUnitValuation c ^ 2 := by
      rw [normalizedFirstMinor, div_mul_cancel₀ _ (pow_ne_zero 2 hN)]
    have hpos : 0 < maxCoordValuation S.projectedUnitValuation c ^ 2 / S.projectedUnitValuation (c 1) ^ 2 :=
      zero_lt_iff.mpr (div_ne_zero (pow_ne_zero 2 hN) (pow_ne_zero 2 hM))
    rw [hD, map_div₀, Valuation.map_neg, map_pow, e1, hla]
    calc normalizedFirstMinor D S.projectedUnitValuation c * maxCoordValuation S.projectedUnitValuation c ^ 2 / S.projectedUnitValuation (c 1) ^ 2
        = normalizedFirstMinor D S.projectedUnitValuation c * (maxCoordValuation S.projectedUnitValuation c ^ 2 / S.projectedUnitValuation (c 1) ^ 2) := mul_div_assoc _ _ _
      _ < firstPairMaxRatio S.projectedUnitValuation c * normalizedBracketSup D S.projectedUnitValuation c * (maxCoordValuation S.projectedUnitValuation c ^ 2 / S.projectedUnitValuation (c 1) ^ 2) :=
          mul_lt_mul_of_pos_right hr.1 hpos
      _ = _ := by
          rw [hRatioEq]
          field_simp
  · have e1 : S.projectedUnitValuation (scaledDeletedRowMinor D S.δ0 c 2) = normalizedCubicMinor D S.projectedUnitValuation S.δ0 c 2 * maxCoordValuation S.projectedUnitValuation c ^ 3 := by
      rw [normalizedCubicMinor, div_mul_cancel₀ _ (pow_ne_zero 3 hN)]
    have hpos : 0 < maxCoordValuation S.projectedUnitValuation c ^ 3 / (S.projectedUnitValuation (c 1) * S.projectedUnitValuation (c 1) * maxCoordValuation S.projectedUnitValuation c) :=
      zero_lt_iff.mpr (div_ne_zero (pow_ne_zero 3 hN) (mul_ne_zero (mul_ne_zero hM hM) hN))
    rw [map_div₀, map_mul, map_mul, e1, hValC0EqC1, h3, hla]
    calc normalizedCubicMinor D S.projectedUnitValuation S.δ0 c 2 * maxCoordValuation S.projectedUnitValuation c ^ 3 / (S.projectedUnitValuation (c 1) * S.projectedUnitValuation (c 1) * maxCoordValuation S.projectedUnitValuation c)
        = normalizedCubicMinor D S.projectedUnitValuation S.δ0 c 2 *
            (maxCoordValuation S.projectedUnitValuation c ^ 3 / (S.projectedUnitValuation (c 1) * S.projectedUnitValuation (c 1) * maxCoordValuation S.projectedUnitValuation c)) := mul_div_assoc _ _ _
      _ < firstPairMaxRatio S.projectedUnitValuation c * normalizedBracketSup D S.projectedUnitValuation c *
            (maxCoordValuation S.projectedUnitValuation c ^ 3 / (S.projectedUnitValuation (c 1) * S.projectedUnitValuation (c 1) * maxCoordValuation S.projectedUnitValuation c)) :=
          mul_lt_mul_of_pos_right hr.2 hpos
      _ = _ := by
          rw [hRatioEq]
          field_simp

theorem coordinate_ratio_derivative {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0) :
    D (c 1 / c 3) / (c 1 / c 3) = lam D c := by
  have h1 := hc 1
  have h3 := hc 3
  rw [lam, derivativeBracket, Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem dim_lt_of_lt_order_eq_left_ne_zero {x y : Γ} (hx : x ≠ 0) (ho : secondaryOrder x = secondaryOrder y) (h : x < y) :
    size2 x < size2 y := by
  have hy : y ≠ 0 := (lt_of_le_of_lt zero_le h).ne'
  rcases lt_trichotomy (size2 x) (size2 y) with h1 | h1 | h1
  · exact h1
  · exact absurd (eq_of_dim_eq_order_eq2 hx hy h1 ho) h.ne
  · exact absurd h (not_lt.mpr (lt_of_zero_or_dim_lt2 (x := y) (y := x) hx (Or.inr h1)).le)

theorem directional_ratio_derivative_bound {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0) (d : S.Dir)
    (hLamNe6 : lam D c ≠ 0) (hA1 : S.projectedUnitValuation (c 0 / c 1) = 1)
    (hDA : S.projectedUnitValuation (D (c 0 / c 1)) < S.projectedUnitValuation (lam D c))
    (hmi : S.projectedUnitValuation (scaledDeletedRowMinor D S.δ0 c 2 / (c 0 * c 1 * c 3)) < S.projectedUnitValuation (lam D c)) :
    S.projectedUnitValuation (4 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) < S.projectedUnitValuation (lam D c) := by
  have hTwoLt8 : S.projectedUnitValuation 2 < 1 := (char_zero_directional_valuation S d).2
  have hFour8 : S.projectedUnitValuation 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, S.projectedUnitValuation.map_mul]
    exact mul_le_one' hTwoLt8.le hTwoLt8.le
  have hEight7 : S.projectedUnitValuation 8 = S.projectedUnitValuation 4 * S.projectedUnitValuation 2 := by
    rw [← S.projectedUnitValuation.map_mul]; norm_num
  have hEightLtOne : S.projectedUnitValuation 8 < 1 := by
    rw [hEight7]; exact lt_of_le_of_lt (mul_le_mul_left hFour8 _) (by rw [one_mul]; exact hTwoLt8)
  have hValLamNeZero : S.projectedUnitValuation (lam D c) ≠ 0 := (Valuation.ne_zero_iff _).mpr hLamNe6
  have hRatio01NeZero : c 0 / c 1 ≠ 0 := div_ne_zero (hc 0) (hc 1)
  have hRatio13NeZero : c 1 / c 3 ≠ 0 := div_ne_zero (hc 1) (hc 3)
  have hmax : max (S.projectedUnitValuation (D (c 1 / c 3) / (c 1 / c 3))) (S.projectedUnitValuation (D (c 0 / c 1) / (c 0 / c 1))) =
      S.projectedUnitValuation (lam D c) := by
    rw [coordinate_ratio_derivative D c hc, S.projectedUnitValuation.map_div (D (c 0 / c 1)), hA1, div_one]
    exact max_eq_left hDA.le
  have hDimPowNeg : S.projectedUnitValuation 8 * S.projectedUnitValuation (lam D c) < S.projectedUnitValuation (lam D c) := by
    exact mul_lt_of_lt_one_left (zero_lt_iff.mpr hValLamNeZero) hEightLtOne
  have hKC := path_determinant_error_bound D S.projectedUnitValuation S.δ0 S.generatorPencil2 c hc
  rw [hmax] at hKC
  obtain ⟨φ, hφ⟩ := S.compat d
  have hDeltaRatio := translated_path_determinant_bound D S.projectedUnitValuation S.δ0 (S.δ d) φ
    (by intro g; have := hφ g; push_cast at this; exact this) (c 0 / c 1) (c 1 / c 3) hRatio01NeZero hRatio13NeZero
  rw [hmax] at hDeltaRatio
  have hsplit : 4 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3) =
      (4 * symbol D S.δ0 (c 0 / c 1) (c 1 / c 3) + scaledDeletedRowMinor D S.δ0 c 2 / (c 0 * c 1 * c 3)) -
        scaledDeletedRowMinor D S.δ0 c 2 / (c 0 * c 1 * c 3) +
        4 * (symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3) -
          symbol D S.δ0 (c 0 / c 1) (c 1 / c 3)) := by
    ring
  have h3 : S.projectedUnitValuation (4 * (symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3) -
      symbol D S.δ0 (c 0 / c 1) (c 1 / c 3))) ≤ S.projectedUnitValuation 8 * S.projectedUnitValuation (lam D c) := by
    rw [S.projectedUnitValuation.map_mul, hEight7, mul_assoc]
    exact mul_le_mul_right hDeltaRatio _
  rw [hsplit]
  refine lt_of_le_of_lt (S.projectedUnitValuation.map_add _ _) (max_lt ?_ (h3.trans_lt hDimPowNeg))
  exact lt_of_le_of_lt (S.projectedUnitValuation.map_sub _ _) (max_lt (hKC.trans_lt hDimPowNeg) hmi)


theorem directional_wronskian_comparison {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (c : Fin 4 → F) (X : Γ) (hc : ∀ j, c j ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hXNe8 : X ≠ 0) (hOrderX2 : secondaryOrder X = 0)
    (hem : firstPairMaxRatio S.projectedUnitValuation c < 1) (hnb : normalizedOcticDifference S.projectedUnitValuation c = firstPairMaxRatio S.projectedUnitValuation c ^ 8)
    (hX : X = normalizedBracketSup D S.projectedUnitValuation c ^ 2 * firstPairMaxRatio S.projectedUnitValuation c ^ 2) (hBadPrimes3 : IsAdmissibleBlock D S.projectedUnitValuation S.δ0 c)
    (hG : normalizedBracketPairMax D S.projectedUnitValuation c * normalizedBracketSup D S.projectedUnitValuation c < X) (d : S.Dir) (hFirstValEq : S.w d (c 0) = S.w d (c 1))
    (hA : S.w d (c 0 / c 1 - 1) < 1) :
    S.w d ((c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 8 * 4 *
      symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) < X := by
  obtain ⟨-, -, hA1, -, hX', hDA, hmi⟩ :=
    directional_path_symbol_estimate S c X hc heq hXNe8 hem hnb hX hBadPrimes3 hG d hFirstValEq
  have hLamNe6 : lam D c ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero, mul_zero, map_zero] at hX'
    exact hXNe8 hX'.symm
  have hRatioFact := directional_ratio_derivative_bound S c hc d hLamNe6 hA1 hDA hmi
  have hB : S.projectedUnitValuation ((c 1 / c 3) ^ 4 * lam D c) ≠ 0 := (Valuation.ne_zero_iff _).mpr
    (mul_ne_zero (pow_ne_zero _ (div_ne_zero (hc 1) (hc 3))) hLamNe6)
  have hPos70 : S.projectedUnitValuation ((c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 8 * 4 *
      symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) < X := by
    have hValTermEq : S.projectedUnitValuation ((c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 8 * 4 *
        symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) = S.projectedUnitValuation ((c 1 / c 3) ^ 4 * lam D c) *
          S.projectedUnitValuation (4 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) := by
      simp only [S.projectedUnitValuation.map_mul, S.projectedUnitValuation.map_pow, hA1, one_pow, mul_one]
      ac_rfl
    have hXs : X = S.projectedUnitValuation ((c 1 / c 3) ^ 4 * lam D c) * S.projectedUnitValuation (lam D c) := by
      rw [← hX', ← S.projectedUnitValuation.map_mul]; ring_nf
    rw [hValTermEq, hXs]
    exact mul_lt_mul_of_pos_left hRatioFact (zero_lt_iff.mpr hB)
  rcases eq_or_ne ((c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 8 * 4 *
      symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) 0 with h0 | h0
  · rw [h0, map_zero]; exact zero_lt_iff.mpr hXNe8
  have hNonzero := (Valuation.ne_zero_iff S.projectedUnitValuation).mpr h0
  have hlg := dim_lt_of_lt_order_eq_left_ne_zero hNonzero (by rw [S.real2, hOrderX2]) hPos70
  rw [← S.size d] at hlg
  exact lt_of_zero_or_dim_lt2 hXNe8 (Or.inr hlg)

theorem sum_ratio_wronskian_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0) :
    sumRatioWronskian D c - (c 1 / c 3) ^ 4 * lam D c ^ 2 * ((c 0 / c 1) ^ 4 - 1) =
      (c 1 / c 3) ^ 4 * (2 * (lam D c ^ 2 * ((c 0 / c 1 + 1) *
          (2 * (c 0 / c 1) ^ 2 + c 0 / c 1 + 1))) +
        2 * (lam D c * (c 0 / c 1 + 1) ^ 3 * D (c 0 / c 1)) +
        (c 0 / c 1 + 1) ^ 2 * D (c 0 / c 1) ^ 2) := by
  have h0 := hc 0
  have h1 := hc 1
  have h3 := hc 3
  rw [Derivation.leibniz_div]
  simp only [sumRatioWronskian, lam, derivativeBracket, map_add, smul_eq_mul]
  field_simp
  ring

theorem dim_lt_of_equal_order_bound {x X : Γ} (hx : x ≠ 0) (hXNe8 : X ≠ 0) (ho : secondaryOrder x = secondaryOrder X)
    (h : x < X) : size2 x < size2 X := by
  rcases lt_trichotomy (size2 x) (size2 X) with hl | hl | hl
  · exact hl
  · exact absurd (eq_of_dim_eq_order_eq2 hx hXNe8 hl ho) h.ne
  · exact absurd (lt_of_zero_or_dim_lt2 hx (Or.inr hl)) (not_lt.mpr h.le)


theorem directional_sum_ratio_bound {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (c : Fin 4 → F) (X : Γ) (hc : ∀ j, c j ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hXNe8 : X ≠ 0) (hOrderX2 : secondaryOrder X = 0)
    (hem : firstPairMaxRatio S.projectedUnitValuation c < 1) (hnb : normalizedOcticDifference S.projectedUnitValuation c = firstPairMaxRatio S.projectedUnitValuation c ^ 8)
    (hX : X = normalizedBracketSup D S.projectedUnitValuation c ^ 2 * firstPairMaxRatio S.projectedUnitValuation c ^ 2) (hBadPrimes3 : IsAdmissibleBlock D S.projectedUnitValuation S.δ0 c)
    (hG : normalizedBracketPairMax D S.projectedUnitValuation c * normalizedBracketSup D S.projectedUnitValuation c < X) (d : S.Dir) (hFirstValEq : S.w d (c 0) = S.w d (c 1))
    (hA : S.w d (c 0 / c 1 - 1) < 1) :
    S.w d (sumRatioWronskian D c - (c 1 / c 3) ^ 4 * lam D c ^ 2 * ((c 0 / c 1) ^ 4 - 1)) < X ∧
      S.w d (sumRatioWronskian D c) = S.w d ((c 1 / c 3) ^ 4 * lam D c ^ 2 * ((c 0 / c 1) ^ 4 - 1)) := by
  have key := sum_ratio_wronskian_identity D c hc
  obtain ⟨-, -, hA1, hDerivBound, hX', hDA, -⟩ :=
    directional_path_symbol_estimate S c X hc heq hXNe8 hem hnb hX hBadPrimes3 hG d hFirstValEq
  have hh : c 1 / c 3 ≠ 0 := div_ne_zero (hc 1) (hc 3)
  set A := c 0 / c 1 with hADef
  set h := c 1 / c 3 with hDef2
  set la := lam D c with hlaDef
  have hTwoLt8 : S.projectedUnitValuation 2 < 1 := (char_zero_directional_valuation S d).2
  have step : ∀ x : F, S.projectedUnitValuation x = 1 → S.projectedUnitValuation (x + 2) = 1 := fun x hx => by
    rw [S.projectedUnitValuation.map_add_eq_of_lt_left (hx ▸ hTwoLt8)]; exact hx
  have e1 : S.projectedUnitValuation (A + 1) = 1 := by
    have := step _ hDerivBound; rwa [show A - 1 + 2 = A + 1 by ring] at this
  have e2 : S.projectedUnitValuation (A ^ 2 - 1) = 1 := by
    rw [show A ^ 2 - 1 = (A - 1) * (A + 1) by ring, S.projectedUnitValuation.map_mul, hDerivBound, e1, one_mul]
  have hValFactor : S.projectedUnitValuation (A ^ 4 - 1) = 1 := by
    have := step _ e2
    rw [show A ^ 2 - 1 + 2 = A ^ 2 + 1 by ring] at this
    rw [show A ^ 4 - 1 = (A ^ 2 - 1) * (A ^ 2 + 1) by ring, S.projectedUnitValuation.map_mul, e2, this, one_mul]
  have hMaxNe8 : S.projectedUnitValuation (h ^ 4 * la ^ 2 * (A ^ 4 - 1)) = X := by
    rw [S.projectedUnitValuation.map_mul, hX', hValFactor, mul_one]
  have hu : 0 < S.projectedUnitValuation la := lt_of_le_of_lt zero_le hDA
  have hH : 0 < S.projectedUnitValuation (h ^ 4) :=
    zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (pow_ne_zero 4 hh))
  have hA2 : S.projectedUnitValuation (2 * A ^ 2 + A + 1) ≤ 1 := by
    refine (S.projectedUnitValuation.map_add _ _).trans (max_le ((S.projectedUnitValuation.map_add _ _).trans (max_le ?_ ?_))
      S.projectedUnitValuation.map_one.le)
    · rw [S.projectedUnitValuation.map_mul, S.projectedUnitValuation.map_pow, hA1, one_pow, mul_one]; exact hTwoLt8.le
    · exact hA1.le
  have hu2 : S.projectedUnitValuation 2 * S.projectedUnitValuation la ^ 2 < S.projectedUnitValuation la ^ 2 := mul_lt_of_lt_one_left (pow_pos hu 2) hTwoLt8
  have hS : S.projectedUnitValuation (2 * (la ^ 2 * ((A + 1) * (2 * A ^ 2 + A + 1))) +
      2 * (la * (A + 1) ^ 3 * D A) + (A + 1) ^ 2 * D A ^ 2) < S.projectedUnitValuation la ^ 2 := by
    refine S.projectedUnitValuation.map_add_lt (S.projectedUnitValuation.map_add_lt ?_ ?_) ?_
    · rw [S.projectedUnitValuation.map_mul, S.projectedUnitValuation.map_mul, S.projectedUnitValuation.map_pow, S.projectedUnitValuation.map_mul, e1, one_mul]
      exact lt_of_le_of_lt (mul_le_mul_right (mul_le_of_le_one_right' hA2) _) hu2
    · rw [S.projectedUnitValuation.map_mul, S.projectedUnitValuation.map_mul, S.projectedUnitValuation.map_mul, S.projectedUnitValuation.map_pow, e1, one_pow, mul_one]
      refine lt_of_le_of_lt (mul_le_mul_right (mul_le_mul_right hDA.le _) _) ?_
      rw [← pow_two]; exact hu2
    · rw [S.projectedUnitValuation.map_mul, S.projectedUnitValuation.map_pow, S.projectedUnitValuation.map_pow, e1, one_pow, one_mul]
      exact pow_lt_pow_left₀ hDA zero_le (by norm_num)
  have he0 : S.projectedUnitValuation (sumRatioWronskian D c - h ^ 4 * la ^ 2 * (A ^ 4 - 1)) < X := by
    rw [key, ← hX', S.projectedUnitValuation.map_mul, S.projectedUnitValuation.map_mul (h ^ 4)]
    exact mul_lt_mul_of_pos_left (hS.trans_eq (S.projectedUnitValuation.map_pow la 2).symm) hH
  have hProdNeZero : h ^ 4 * la ^ 2 * (A ^ 4 - 1) ≠ 0 := fun h0 => hXNe8 (by rw [← hMaxNe8, h0, map_zero])
  have hFourthCases : sumRatioWronskian D c - h ^ 4 * la ^ 2 * (A ^ 4 - 1) = 0 ∨
      size2 (S.w d (sumRatioWronskian D c - h ^ 4 * la ^ 2 * (A ^ 4 - 1))) < size2 X := by
    by_cases he : sumRatioWronskian D c - h ^ 4 * la ^ 2 * (A ^ 4 - 1) = 0
    · exact Or.inl he
    right
    rw [S.size]
    exact dim_lt_of_equal_order_bound ((Valuation.ne_zero_iff _).mpr he) hXNe8 (by rw [S.real2, hOrderX2]) he0
  have hDiffLtX : S.w d (sumRatioWronskian D c - h ^ 4 * la ^ 2 * (A ^ 4 - 1)) < X := by
    apply lt_of_zero_or_dim_lt2 hXNe8
    rcases hFourthCases with he | he
    · left; rw [he, map_zero]
    · exact Or.inr he
  refine ⟨hDiffLtX, ?_⟩
  have hDiffLt : S.w d (sumRatioWronskian D c - h ^ 4 * la ^ 2 * (A ^ 4 - 1)) <
      S.w d (h ^ 4 * la ^ 2 * (A ^ 4 - 1)) := by
    apply lt_of_zero_or_dim_lt2 ((Valuation.ne_zero_iff _).mpr hProdNeZero)
    rcases hFourthCases with he | he
    · left; rw [he, map_zero]
    · right; rw [S.size d (h ^ 4 * la ^ 2 * (A ^ 4 - 1)), hMaxNe8]; exact he
  rw [show sumRatioWronskian D c = h ^ 4 * la ^ 2 * (A ^ 4 - 1) + (sumRatioWronskian D c - h ^ 4 * la ^ 2 * (A ^ 4 - 1))
    by ring]
  exact (S.w d).map_add_eq_of_lt_left hDiffLt

theorem dim_neg_of_lt_one_order_zero3 {x : Γ} (hx : x ≠ 0) (ho : secondaryOrder x = 0) (h1 : x < 1) :
    size2 x < 0 := by
  have hDimOne : size2 (1 : Γ) = 0 := by
    have := dim_product (one_ne_zero : (1 : Γ) ≠ 0) one_ne_zero
    rw [one_mul] at this; linarith
  have hOrderOneZero : secondaryOrder (1 : Γ) = 0 := by
    have := order_product (one_ne_zero : (1 : Γ) ≠ 0) one_ne_zero
    rw [one_mul] at this; omega
  have hle := dim_le_of_le_left_ne_zero hx h1.le
  rw [hDimOne] at hle
  rcases hle.lt_or_eq with h | h
  · exact h
  · exact absurd (eq_of_dim_eq_order_eq2 hx one_ne_zero (by rw [h, hDimOne]) (by rw [ho, hOrderOneZero]))
      h1.ne

theorem dim_one_of_mul : size2 (1 : Γ) = 0 := by
  have := dim_product (one_ne_zero : (1 : Γ) ≠ 0) one_ne_zero
  rw [one_mul] at this; linarith

theorem directional_strict_dim_bound {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (c : Fin 4 → F) (X : Γ) (hc : ∀ j, c j ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hXNe8 : X ≠ 0) (hOrderX2 : secondaryOrder X = 0)
    (hem : firstPairMaxRatio S.projectedUnitValuation c < 1) (hnb : normalizedOcticDifference S.projectedUnitValuation c = firstPairMaxRatio S.projectedUnitValuation c ^ 8)
    (hX : X = normalizedBracketSup D S.projectedUnitValuation c ^ 2 * firstPairMaxRatio S.projectedUnitValuation c ^ 2) (hBadPrimes3 : IsAdmissibleBlock D S.projectedUnitValuation S.δ0 c)
    (hG : normalizedBracketPairMax D S.projectedUnitValuation c * normalizedBracketSup D S.projectedUnitValuation c < X) (d : S.Dir) (hFirstValEq : S.w d (c 0) = S.w d (c 1))
    (hA : S.w d (c 0 / c 1 - 1) < 1) :
    S.w d ((c 1 / c 3) ^ 4 * lam D c ^ 2) *
        max (S.w d (2 * ((c 0 / c 1) ^ 2 - 1)))
          (max (S.w d 4) (S.w d ((c 0 / c 1) ^ 8 - 1))) <
      max X (S.w d (sumRatioWronskian D c)) := by
  obtain ⟨-, -, -, hA1, hP, -, -⟩ :=
    directional_path_symbol_estimate S c X hc heq hXNe8 hem hnb hX hBadPrimes3 hG d hFirstValEq
  have hI := (directional_sum_ratio_bound S c X hc heq hXNe8 hOrderX2 hem hnb hX hBadPrimes3 hG d hFirstValEq hA).2
  obtain ⟨hValTwoLtOne2, hBound153⟩ := char_zero_directional_valuation S d
  set A := c 0 / c 1 with hADef
  set Q := (c 1 / c 3) ^ 4 * lam D c ^ 2 with hQ
  have hne2 : S.projectedUnitValuation (2 : F) ≠ 0 := by
    intro h; rw [h] at hBound153
    have hTwoNeZero : (2 : F) ≠ 0 := by
      have : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
      rw [this]; exact (map_ne_zero_iff _ (algebraMap K F).injective).mpr two_ne_zero
    exact hTwoNeZero ((Valuation.zero_iff _).mp h)
  have hOrderTwoNeg : size2 (S.projectedUnitValuation 2) < 0 := dim_neg_of_lt_one_order_zero3 hne2 (S.real2 2) hBound153
  have hValTwoNeZero2 : S.w d (2 : F) ≠ 0 := by rw [hValTwoLtOne2]; exact hne2
  have hValAddTwo : ∀ g : F, S.w d g ≠ 0 → size2 (S.w d g) = 0 → S.w d (g + 2) = S.w d g := by
    intro g hg hl
    apply Valuation.map_add_eq_of_lt_left
    exact lt_of_zero_or_dim_lt2 hg (Or.inr (by rw [hValTwoLtOne2, hl]; exact hOrderTwoNeg))
  have hu0 : S.w d (A - 1) ≠ 0 := by
    intro h
    have : A - 1 = 0 := (Valuation.zero_iff _).mp h
    rw [this, map_zero] at hA1; exact zero_ne_one hA1
  have hul : size2 (S.w d (A - 1)) = 0 := by
    rw [S.size d, hA1]; exact dim_one_of_mul
  set u := S.w d (A - 1) with hu
  have hValAddOne : S.w d (A + 1) = u := by
    rw [show A + 1 = (A - 1) + 2 by ring]; exact hValAddTwo _ hu0 hul
  have hValSqSubOne : S.w d (A ^ 2 - 1) = u ^ 2 := by
    rw [show A ^ 2 - 1 = (A - 1) * (A + 1) by ring, map_mul, hValAddOne, sq]
  have hUSqNeZero : u ^ 2 ≠ 0 := pow_ne_zero _ hu0
  have hDimUSqZero : size2 (u ^ 2) = 0 := by
    rw [sq, dim_product hu0 hu0, hul]; simp
  have hValSqAddOne : S.w d (A ^ 2 + 1) = u ^ 2 := by
    rw [show A ^ 2 + 1 = (A ^ 2 - 1) + 2 by ring, hValAddTwo _ (by rw [hValSqSubOne]; exact hUSqNeZero)
      (by rw [hValSqSubOne]; exact hDimUSqZero), hValSqSubOne]
  have hValFourthSubOne : S.w d (A ^ 4 - 1) = u ^ 2 * u ^ 2 := by
    rw [show A ^ 4 - 1 = (A ^ 2 - 1) * (A ^ 2 + 1) by ring, map_mul, hValSqSubOne, hValSqAddOne]
  set v := S.w d (A ^ 4 - 1) with hWitness
  have hVNeZero : v ≠ 0 := by rw [hValFourthSubOne]; exact mul_ne_zero hUSqNeZero hUSqNeZero
  have hOrderVZero : size2 v = 0 := by rw [hValFourthSubOne, dim_product hUSqNeZero hUSqNeZero, hDimUSqZero]; simp
  have hv1 : v < 1 := by
    rw [hValFourthSubOne]
    have hu1 : u < 1 := hA
    have hUSqLtOne : u ^ 2 < 1 := pow_lt_one₀ zero_le hu1 two_ne_zero
    calc u ^ 2 * u ^ 2 ≤ 1 * u ^ 2 := mul_le_mul_of_nonneg_right hUSqLtOne.le zero_le
      _ = u ^ 2 := one_mul _
      _ < 1 := hUSqLtOne
  have hValFourthAddOne : S.w d (A ^ 4 + 1) = v := by
    rw [show A ^ 4 + 1 = (A ^ 4 - 1) + 2 by ring]; exact hValAddTwo _ hVNeZero hOrderVZero
  have hPowSubVal : S.w d (A ^ 8 - 1) = v * v := by
    rw [show A ^ 8 - 1 = (A ^ 4 - 1) * (A ^ 4 + 1) by ring, map_mul, hValFourthAddOne]
  have hQNeZero : Q ≠ 0 := by
    intro h; rw [h, map_zero] at hP; exact hXNe8 hP.symm
  have hValQNeZero : S.w d Q ≠ 0 := (Valuation.ne_zero_iff _).mpr hQNeZero
  have hPl : size2 (S.w d Q) = size2 X := by rw [S.size d, hP]
  have hT : S.w d (sumRatioWronskian D c) = S.w d Q * v := by rw [hI, map_mul]
  have h1 : S.w d Q * S.w d (2 * (A ^ 2 - 1)) < max X (S.w d (sumRatioWronskian D c)) := by
    refine lt_max_of_lt_left (lt_of_zero_or_dim_lt2 hXNe8 (Or.inr ?_))
    rw [map_mul (S.w d) 2 (A ^ 2 - 1), hValSqSubOne, dim_product hValQNeZero (mul_ne_zero hValTwoNeZero2 hUSqNeZero),
      dim_product hValTwoNeZero2 hUSqNeZero, hPl, hDimUSqZero, hValTwoLtOne2]
    linarith
  have h2 : S.w d Q * S.w d 4 < max X (S.w d (sumRatioWronskian D c)) := by
    refine lt_max_of_lt_left (lt_of_zero_or_dim_lt2 hXNe8 (Or.inr ?_))
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul (S.w d) 2 2,
      dim_product hValQNeZero (mul_ne_zero hValTwoNeZero2 hValTwoNeZero2), dim_product hValTwoNeZero2 hValTwoNeZero2, hPl, hValTwoLtOne2]
    linarith
  have h3 : S.w d Q * S.w d (A ^ 8 - 1) < max X (S.w d (sumRatioWronskian D c)) := by
    refine lt_max_of_lt_right ?_
    rw [hT, hPowSubVal]
    have hVSqLtV : v * v < v := by
      calc v * v < 1 * v := mul_lt_mul_of_pos_right hv1 (zero_lt_iff.mpr hVNeZero)
        _ = v := one_mul _
    exact mul_lt_mul_of_pos_left hVSqLtV (zero_lt_iff.mpr hValQNeZero)
  rcases max_choice (S.w d (2 * (A ^ 2 - 1))) (max (S.w d 4) (S.w d (A ^ 8 - 1))) with h | h <;>
    rw [h]
  · exact h1
  · rcases max_choice (S.w d 4) (S.w d (A ^ 8 - 1)) with h' | h' <;> rw [h']
    · exact h2
    · exact h3

theorem directional_octic_ratio_estimate {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (c : Fin 4 → F) (X : Γ) (hXNe8 : X ≠ 0)
    (hA1 : S.projectedUnitValuation (c 0 / c 1) = 1) (hX' : S.projectedUnitValuation ((c 1 / c 3) ^ 4 * lam D c ^ 2) = X)
    (hDA : S.projectedUnitValuation (D (c 0 / c 1)) < S.projectedUnitValuation (lam D c)) (d : S.Dir) :
    S.w d 8 * S.w d ((c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 7 * D (c 0 / c 1)) < X := by
  set g := (c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 7 * D (c 0 / c 1) with hg
  rcases eq_or_ne g 0 with h0 | h0
  · rw [h0, (S.w d).map_zero, mul_zero]; exact zero_lt_iff.mpr hXNe8
  have hMulLe33 : (8 : F) ≠ 0 := by
    rw [show (8 : F) = algebraMap K F 8 from (map_ofNat (algebraMap K F) 8).symm]
    exact (map_ne_zero_iff _ (algebraMap K F).injective).mpr (by norm_num)
  have h2 : (2 : F) ≠ 0 := by
    rw [show (2 : F) = algebraMap K F 2 from (map_ofNat (algebraMap K F) 2).symm]
    exact (map_ne_zero_iff _ (algebraMap K F).injective).mpr two_ne_zero
  have hEight7 : S.w d 8 ≠ 0 := (Valuation.ne_zero_iff _).mpr hMulLe33
  have hValGNeZero2 : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).mpr h0
  have hValGNeZero : S.projectedUnitValuation g ≠ 0 := (Valuation.ne_zero_iff _).mpr h0
  have hValTwoNeZero : S.projectedUnitValuation 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr h2
  have hw01 : S.projectedUnitValuation 1 ≠ 0 := by rw [S.projectedUnitValuation.map_one]; exact one_ne_zero
  have hs := S.small
  push_cast at hs
  have hDimOne : size2 (S.projectedUnitValuation 1) = 0 := by
    have e := dim_product hw01 hw01
    rw [← S.projectedUnitValuation.map_mul, one_mul] at e
    linarith
  have hOrderTwoLtOne : size2 (S.projectedUnitValuation 2) < size2 (S.projectedUnitValuation 1) := by
    rcases (dim_le_of_le_left_ne_zero hValTwoNeZero (hs.le.trans_eq S.projectedUnitValuation.map_one.symm)).lt_or_eq with h | h
    · exact h
    · exfalso
      have e := eq_of_dim_eq_order_eq2 hValTwoNeZero hw01 h (by rw [S.real2, S.real2])
      rw [S.projectedUnitValuation.map_one] at e
      exact hs.ne e
  have hOrderEightEq : size2 (S.projectedUnitValuation 8) = 3 * size2 (S.projectedUnitValuation 2) := by
    rw [show (8 : F) = 2 * 2 * 2 by norm_num, S.projectedUnitValuation.map_mul, S.projectedUnitValuation.map_mul,
      dim_product (mul_ne_zero hValTwoNeZero hValTwoNeZero) hValTwoNeZero, dim_product hValTwoNeZero hValTwoNeZero]
    ring
  have hValGLeX : S.projectedUnitValuation g ≤ X := by
    rw [← hX', hg]
    simp only [map_mul, map_pow, hA1, one_pow, mul_one]
    rw [pow_two, ← mul_assoc]
    exact mul_le_mul_right hDA.le _
  have hlg : size2 (S.projectedUnitValuation g) ≤ size2 X := dim_le_of_le_left_ne_zero hValGNeZero hValGLeX
  refine lt_of_zero_or_dim_lt2 hXNe8 (Or.inr ?_)
  rw [dim_product hEight7 hValGNeZero2, S.size, S.size, hOrderEightEq]
  linarith

theorem directional_frame_estimate {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (c : Fin 4 → F) (X : Γ) (hc : ∀ j, c j ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hXNe8 : X ≠ 0) (hOrderX2 : secondaryOrder X = 0)
    (hem : firstPairMaxRatio S.projectedUnitValuation c < 1) (hnb : normalizedOcticDifference S.projectedUnitValuation c = firstPairMaxRatio S.projectedUnitValuation c ^ 8)
    (hX : X = normalizedBracketSup D S.projectedUnitValuation c ^ 2 * firstPairMaxRatio S.projectedUnitValuation c ^ 2) (hBadPrimes3 : IsAdmissibleBlock D S.projectedUnitValuation S.δ0 c)
    (hG : normalizedBracketPairMax D S.projectedUnitValuation c * normalizedBracketSup D S.projectedUnitValuation c < X) (d : S.Dir) (hFirstValEq : S.w d (c 0) = S.w d (c 1))
    (hA : S.w d (c 0 / c 1 - 1) < 1) :
    S.w d (weightedSymbol D (S.δ d) (swapPairs3 c) - weightedSymbol D (S.δ d) c) < max X (S.w d (sumRatioWronskian D c)) := by
  obtain ⟨-, -, hA1, -, hX', hDA, -⟩ :=
    directional_path_symbol_estimate S c X hc heq hXNe8 hem hnb hX hBadPrimes3 hG d hFirstValEq
  have hDimBound2 := directional_strict_dim_bound S c X hc heq hXNe8 hOrderX2 hem hnb hX hBadPrimes3 hG d hFirstValEq hA
  refine lt_of_le_of_lt (path_inverse_symbol_bound D (S.w d) (S.δ d) (S.ap d) c hc heq) (max_lt ?_ ?_)
  · refine lt_of_le_of_lt ?_ hDimBound2
    rw [(S.w d).map_mul]
    exact mul_le_mul_right ((le_max_right _ _).trans (le_max_right _ _)) _
  · exact lt_of_lt_of_le (directional_octic_ratio_estimate S c X hXNe8 hA1 hX' hDA d) (le_max_left _ _)

theorem translated_frame_selection_transfer (hR : DyadicOcticApproximationBounds) (hC : Choice) (hT : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (ha : NondegenerateSolution D a) (htop : Top S a (algebraMap K F z) X) (i : Fin 3) (b : Fin 4 → F)
    (hb : b = reorderCoordinates (algebraMap K F z) i a) (hConfig3 : ValuationAdmissibility D S.projectedUnitValuation S.δ0 b X)
    (hDegLe124 : pairMaxRatio S.projectedUnitValuation b ^ 8 ≤ normalizedOcticDifference S.projectedUnitValuation b) (hG : normalizedBracketPairMax D S.projectedUnitValuation b * normalizedBracketSup D S.projectedUnitValuation b < X) (s : Bool)
    (hs : IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (homogeneous_vanish_of_generic s b)) (hz2 : primaryBoundSquared D S.projectedUnitValuation S.δ0 (homogeneous_vanish_of_generic s b) = X ^ 2) (d : S.Dir)
    (hOrderLt2 : normalizedOcticDifference (S.w d) b < pairMaxRatio (S.w d) b ^ 8) :
    S.w d (sumRatioWronskian D (homogeneous_vanish_of_generic s b)) ≤ X ∧ (S.w d (sumRatioWronskian D (homogeneous_vanish_of_generic s b)) = X →
      S.w d (weightedSymbol D (S.δ d) b) = X ∧ S.w d (weightedSymbol D (S.δ d) (homogeneous_vanish_of_generic s b)) = X) := by
  obtain ⟨hNonzero, hem, hnb, hX, -, -, hSymbolEq, hFirstValEq, hA⟩ :=
    small_ratio_selection_transfer hC hT S a z X hz ha htop i b hb hDegLe124 hG s hs hz2 d hOrderLt2
  have hProperty5 := coordinate_choice_spec hC S a z hz ha i
  rw [← hb] at hProperty5
  have hOcticRelation : homogeneous_vanish_of_generic s b 0 ^ 8 + homogeneous_vanish_of_generic s b 3 ^ 8 = homogeneous_vanish_of_generic s b 1 ^ 8 + homogeneous_vanish_of_generic s b 2 ^ 8 := by
    cases s
    · simpa [homogeneous_vanish_of_generic] using hProperty5.eq
    · simp only [homogeneous_vanish_of_generic, ↓reduceIte, swapPairs3, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      linear_combination -hProperty5.eq
  have hProdLtX : normalizedBracketPairMax D S.projectedUnitValuation (homogeneous_vanish_of_generic s b) * normalizedBracketSup D S.projectedUnitValuation (homogeneous_vanish_of_generic s b) < X := by
    rw [(octic_balance_wronskian_bound D S.projectedUnitValuation b hProperty5.eq s).1, (octic_balance_wronskian_bound D S.projectedUnitValuation b hProperty5.eq s).2]
    exact hG
  have hXNe8 : X ≠ 0 := htop.1.1
  have hOrderX2 : secondaryOrder X = 0 := htop.1.2.1
  have hbc : b = homogeneous_vanish_of_generic s b ∨ b = swapPairs3 (homogeneous_vanish_of_generic s b) := by
    cases s
    · left; simp [homogeneous_vanish_of_generic]
    · right; funext j; fin_cases j <;> rfl
  generalize homogeneous_vanish_of_generic s b = c at hNonzero hem hnb hX hSymbolEq hFirstValEq hA hOcticRelation hProdLtX hs hbc ⊢
  have hbe : octicDifference c ≠ 0 := by
    intro h0
    have hpos : 0 < maxCoordValuation S.projectedUnitValuation c := by
      rw [coordinate_sup_eq_nested_sup]
      exact lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hNonzero 0))) le_sup_left
    have hRatioNe7 : firstPairMaxRatio S.projectedUnitValuation c ≠ 0 := by
      rw [firstPairMaxRatio]
      refine div_ne_zero ?_ hpos.ne'
      exact (lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hNonzero 0)))
        (le_max_left _ _)).ne'
    rw [normalizedOcticDifference, h0, map_zero, zero_div] at hnb
    exact hRatioNe7 (pow_eq_zero_iff (n := 8) (by norm_num) |>.mp hnb.symm)
  have two := char_zero_directional_valuation S d
  have hTwoLt8 : S.w d 2 < 1 := two.1 ▸ two.2
  have hExistsBound := translation_octic_error_bound hR D (S.w d) (S.δ d) hTwoLt8 (S.ap d) c hNonzero hbe hA
  have hBoundA := directional_wronskian_comparison S c X hNonzero hOcticRelation hXNe8 hOrderX2 hem hnb hX hs hProdLtX d hFirstValEq hA
  have hBoundB := directional_sum_ratio_bound S c X hNonzero hOcticRelation hXNe8 hOrderX2 hem hnb hX hs hProdLtX d hFirstValEq hA
  have hDimBound := directional_strict_dim_bound S c X hNonzero hOcticRelation hXNe8 hOrderX2 hem hnb hX hs hProdLtX d hFirstValEq hA
  have kK := directional_frame_estimate S c X hNonzero hOcticRelation hXNe8 hOrderX2 hem hnb hX hs hProdLtX d hFirstValEq hA
  have hle : X ≤ max X (S.w d (sumRatioWronskian D c)) := le_max_left _ _
  have key : S.w d (weightedSymbol D (S.δ d) c - sumRatioWronskian D c) < max X (S.w d (sumRatioWronskian D c)) := by
    have e : weightedSymbol D (S.δ d) c - sumRatioWronskian D c =
        (weightedSymbol D (S.δ d) c - (c 1 / c 3) ^ 4 * lam D c ^ 2 * ((c 0 / c 1) ^ 4 - 1) -
          (c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 8 * 4 *
            symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) +
        ((c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 8 * 4 *
            symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) +
        -(sumRatioWronskian D c - (c 1 / c 3) ^ 4 * lam D c ^ 2 * ((c 0 / c 1) ^ 4 - 1)) := by ring
    rw [e]
    refine Valuation.map_add_lt _ (Valuation.map_add_lt _ (lt_of_le_of_lt hExistsBound hDimBound)
      (lt_of_lt_of_le hBoundA hle)) ?_
    rw [Valuation.map_neg]
    exact lt_of_lt_of_le hBoundB.1 hle
  have hsplit : ∀ y : F, y = sumRatioWronskian D c + (y - sumRatioWronskian D c) := fun y => by ring
  have hWronskianLeX : S.w d (sumRatioWronskian D c) ≤ X := by
    by_contra hgt
    rw [not_le] at hgt
    rw [max_eq_right hgt.le] at key
    have : S.w d (weightedSymbol D (S.δ d) c) = S.w d (sumRatioWronskian D c) := by
      rw [hsplit (weightedSymbol D (S.δ d) c)]
      exact Valuation.map_add_eq_of_lt_left _ key
    exact absurd (this ▸ hSymbolEq) (not_le.mpr hgt)
  refine ⟨hWronskianLeX, fun hT => ?_⟩
  rw [hT, max_self] at key kK
  have hc : S.w d (weightedSymbol D (S.δ d) c) = X := by
    rw [hsplit (weightedSymbol D (S.δ d) c), Valuation.map_add_eq_of_lt_left _ (hT ▸ key), hT]
  refine ⟨?_, hc⟩
  rcases hbc with rfl | rfl
  · exact hc
  · have e : weightedSymbol D (S.δ d) (swapPairs3 c) =
        weightedSymbol D (S.δ d) c + (weightedSymbol D (S.δ d) (swapPairs3 c) - weightedSymbol D (S.δ d) c) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (hc ▸ kK), hc]

theorem coordinate_sup_eq_pairwise_max {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    maxCoordValuation w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  unfold maxCoordValuation
  rw [show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide]
  simp [Finset.sup_insert, Finset.sup_singleton, max_assoc]

theorem coordinate_sup_pair_swap_invariant {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    maxCoordValuation w (swapPairs3 c) = maxCoordValuation w c := by
  rw [coordinate_sup_eq_pairwise_max, coordinate_sup_eq_pairwise_max]
  simp [swapPairs3, max_comm]

theorem monotone_div_right (n : Γ) : Monotone fun x : Γ => x / n := by
  intro x y h
  simp only [div_eq_mul_inv]
  exact mul_le_mul_left h _

theorem min_pair_ratio_eq_min_orientations {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    pairMaxRatio w c = min (firstPairMaxRatio w c) (firstPairMaxRatio w (swapPairs3 c)) := by
  unfold pairMaxRatio firstPairMaxRatio
  rw [coordinate_sup_pair_swap_invariant]
  exact (monotone_div_right (maxCoordValuation w c)).map_min

theorem octic_ratio_le_min_pair_pow {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) : normalizedOcticDifference w c ≤ pairMaxRatio w c ^ 8 := by
  have hMaxPowEight : ∀ x y : Γ, max (x ^ 8) (y ^ 8) = max x y ^ 8 := fun x y =>
    ((pow_left_mono 8).map_max).symm
  have h1 : w (octicDifference c) ≤ max (w (c 0)) (w (c 1)) ^ 8 := by
    unfold octicDifference
    calc w (c 0 ^ 8 - c 1 ^ 8) ≤ max (w (c 0 ^ 8)) (w (c 1 ^ 8)) := Valuation.map_sub _ _ _
      _ = _ := by rw [map_pow, map_pow, hMaxPowEight]
  have h2 : w (octicDifference c) ≤ max (w (c 2)) (w (c 3)) ^ 8 := by
    have hb : octicDifference c = c 2 ^ 8 - c 3 ^ 8 := by unfold octicDifference; linear_combination heq
    rw [hb]
    calc w (c 2 ^ 8 - c 3 ^ 8) ≤ max (w (c 2 ^ 8)) (w (c 3 ^ 8)) := Valuation.map_sub _ _ _
      _ = _ := by rw [map_pow, map_pow, hMaxPowEight]
  have h3 : w (octicDifference c) ≤ min (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) ^ 8 := by
    rw [(pow_left_mono 8).map_min]
    exact le_min h1 h2
  unfold normalizedOcticDifference pairMaxRatio
  rw [div_pow]
  exact monotone_div_right _ h3

theorem oriented_octic_ratio_bound {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (s : Bool) :
    normalizedOcticDifference w (homogeneous_vanish_of_generic s b) = normalizedOcticDifference w b ∧ pairMaxRatio w (homogeneous_vanish_of_generic s b) = pairMaxRatio w b := by
  cases s
  · exact ⟨rfl, rfl⟩
  · have hbe : octicDifference (swapPairs3 b) = octicDifference b := by
      simp only [octicDifference, swapPairs3]
      simp
      linear_combination -heq
    refine ⟨?_, ?_⟩
    · simp only [homogeneous_vanish_of_generic, ite_true]
      unfold normalizedOcticDifference
      rw [hbe, coordinate_sup_pair_swap_invariant]
    · simp only [homogeneous_vanish_of_generic, ite_true]
      rw [min_pair_ratio_eq_min_orientations, min_pair_ratio_eq_min_orientations w b, min_comm]
      unfold firstPairMaxRatio
      rw [coordinate_sup_pair_swap_invariant, coordinate_sup_pair_swap_invariant]
      simp [swapPairs3]

theorem oriented_primary_bound_comparison {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F)
    (hr : IsAdmissibleBlock D w δ c) (h : pairMaxRatio w c ^ 8 ≤ normalizedOcticDifference w c) : firstPairMaxRatio w c < 1 := by
  by_contra hMaxPowLe
  unfold IsAdmissibleBlock at hr
  rw [if_neg hMaxPowLe] at hr
  obtain ⟨hac, hnb, -⟩ := hr
  have hDegEq37 : pairMaxRatio w c = 1 := by
    rw [min_pair_ratio_eq_min_orientations, hac]
    exact min_eq_right (not_lt.1 hMaxPowLe)
  rw [hDegEq37, one_pow] at h
  exact absurd (lt_of_le_of_lt h hnb) (lt_irrefl _)

theorem min_pair_ratio_eq_first_of_top_last {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (h3 : w (c 3) = maxCoordValuation w c) : pairMaxRatio w c = firstPairMaxRatio w c := by
  unfold pairMaxRatio firstPairMaxRatio
  congr 1
  apply min_eq_left
  calc max (w (c 0)) (w (c 1)) ≤ maxCoordValuation w c := by rw [coordinate_sup_eq_pairwise_max]; exact le_max_left _ _
    _ = w (c 3) := h3.symm
    _ ≤ _ := le_max_right _ _

theorem selected_frame_transfer (hR : DyadicOcticApproximationBounds) (hC : Choice) (hT : SelectionNondegeneracy) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (ha : NondegenerateSolution D a) (htop : Top S a (algebraMap K F z) X) (i : Fin 3) (b : Fin 4 → F)
    (hb : b = reorderCoordinates (algebraMap K F z) i a) (hConfig3 : ValuationAdmissibility D S.projectedUnitValuation S.δ0 b X)
    (hDegLe124 : pairMaxRatio S.projectedUnitValuation b ^ 8 ≤ normalizedOcticDifference S.projectedUnitValuation b) :
    ∀ d, selectedPrimaryBoundSquared D (S.w d) (S.δ d) a (algebraMap K F z) = X ^ 2 ∧
      (normalizedOcticDifference (S.w d) b = pairMaxRatio (S.w d) b ^ 8 ∨ S.w d (weightedSymbol D (S.δ d) b) = X) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h2 : S.projectedUnitValuation 2 < 1 := by simpa using S.small
  obtain ⟨s, hs, hz2, -⟩ := hConfig3.1
  have hG := small_pair_selection_transfer hR hC hT S a z X hz ha htop i b hb hConfig3 hDegLe124
  have hI := swapped_selection_transfer hR hC hT S a z X hz ha htop i b hb hConfig3 hDegLe124 hG s hs hz2
  have hBasic3 : NondegenerateSolution D b := by
    have := (hC K F D S.projectedUnitValuation S.δ0 a (algebraMap K F z) h2 S.generatorPencil2 hζ ha (i, false)).1
    rw [hb]; exact this
  have hPredicate : NondegenerateSolution D (homogeneous_vanish_of_generic s b) := by
    have := (hC K F D S.projectedUnitValuation S.δ0 a (algebraMap K F z) h2 S.generatorPencil2 hζ ha (i, s)).1
    rw [hb]; exact this
  have hSortedVals := fun w => oriented_octic_ratio_bound w b hBasic3.eq s
  have hRatioNe7 : firstPairMaxRatio S.projectedUnitValuation (homogeneous_vanish_of_generic s b) < 1 :=
    oriented_primary_bound_comparison D S.projectedUnitValuation S.δ0 _ hs (by rw [(hSortedVals _).1, (hSortedVals _).2]; exact hDegLe124)
  have hdir : ∀ d, S.w d 2 < 1 ∧
      selectedPrimaryBoundSquared D (S.w d) (S.δ d) a (algebraMap K F z) = primaryBoundSquared D (S.w d) (S.δ d) (homogeneous_vanish_of_generic s b) ∧
      S.w d (homogeneous_vanish_of_generic s b 3) = maxCoordValuation (S.w d) (homogeneous_vanish_of_generic s b) ∧ pairMaxRatio (S.w d) b = firstPairMaxRatio (S.w d) (homogeneous_vanish_of_generic s b) := by
    intro d
    have hsB : IsAdmissibleBlock D S.projectedUnitValuation S.δ0 (homogeneous_vanish_of_generic s (reorderCoordinates (algebraMap K F z) i a)) := by rw [← hb]; exact hs
    obtain ⟨hw, s', -, hxi, -, hss⟩ := selection_direction_comparison hC hT S a z hz ha i s hsB d
    rw [← hb] at hxi hss
    rw [hss hRatioNe7] at hxi
    obtain ⟨h3, -⟩ := directional_octic_balance S (homogeneous_vanish_of_generic s b) hPredicate.ne hPredicate.eq hRatioNe7 d
    refine ⟨hw, hxi, h3, ?_⟩
    rw [← (hSortedVals _).2]
    exact min_pair_ratio_eq_first_of_top_last _ _ h3
  have hbound : ∀ d, selectedPrimaryBoundSquared D (S.w d) (S.δ d) a (algebraMap K F z) ≤ X ^ 2 := htop.1.2.2.2
  have hNotLtEq : ∀ d, ¬ normalizedOcticDifference (S.w d) b < pairMaxRatio (S.w d) b ^ 8 → normalizedOcticDifference (S.w d) b = pairMaxRatio (S.w d) b ^ 8 ∧
      S.w d (sumRatioWronskian D (homogeneous_vanish_of_generic s b)) ^ 2 ≤ selectedPrimaryBoundSquared D (S.w d) (S.δ d) a (algebraMap K F z) := by
    intro d h
    have he : normalizedOcticDifference (S.w d) b = pairMaxRatio (S.w d) b ^ 8 :=
      le_antisymm (octic_ratio_le_min_pair_pow _ b hBasic3.eq) (not_lt.1 h)
    obtain ⟨hw, hxi, h3, hDegEq37⟩ := hdir d
    refine ⟨he, ?_⟩
    rw [hxi]
    calc S.w d (sumRatioWronskian D (homogeneous_vanish_of_generic s b)) ^ 2 ≤ octicPairingBoundTerm D (S.w d) (homogeneous_vanish_of_generic s b) :=
          nonzero_coordinate_wronskian_bound D (S.w d) _ hPredicate.ne hw h3 (by rw [(hSortedVals _).1, he, hDegEq37])
      _ ≤ primaryBoundSquared D (S.w d) (S.δ d) (homogeneous_vanish_of_generic s b) := le_trans (le_max_right _ _) (le_max_left _ _)
  have hA := square_step_all_direction_values S (sumRatioWronskian D (homogeneous_vanish_of_generic s b)) (fun d => by
    rw [hI]
    by_cases h : normalizedOcticDifference (S.w d) b < pairMaxRatio (S.w d) b ^ 8
    · exact (translated_frame_selection_transfer hR hC hT S a z X hz ha htop i b hb hConfig3 hDegLe124 hG s hs hz2 d h).1
    · exact (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).1
        ((hNotLtEq d h).2.trans (hbound d)))
  rw [hI] at hA
  intro d
  by_cases h : normalizedOcticDifference (S.w d) b < pairMaxRatio (S.w d) b ^ 8
  · obtain ⟨-, hK⟩ := translated_frame_selection_transfer hR hC hT S a z X hz ha htop i b hb hConfig3 hDegLe124 hG s hs hz2 d h
    obtain ⟨he1, hErrLe22⟩ := hK (hA d)
    refine ⟨le_antisymm (hbound d) ?_, Or.inr he1⟩
    obtain ⟨-, hxi, -, hDegEq37⟩ := hdir d
    rw [hxi]
    have hlt : normalizedOcticDifference (S.w d) (homogeneous_vanish_of_generic s b) < firstPairMaxRatio (S.w d) (homogeneous_vanish_of_generic s b) ^ 8 := by
      rw [(hSortedVals _).1, ← hDegEq37]; exact h
    unfold primaryBoundSquared
    rw [if_pos hlt, hErrLe22]
    exact le_max_right _ _
  · obtain ⟨he, hle⟩ := hNotLtEq d h
    exact ⟨le_antisymm (hbound d) (by rw [← hA d]; exact hle), Or.inl he⟩

end frame_reduction_full_to_flat

theorem frame_reduction_full_to_flat : Hypotheses2 FullTransfersToFlat := by
  intro hR hC hT K F _ _ _ _ _ D S a z X hz ha htop i hConfig3
  refine ⟨htop.1.1, htop.1.2.1, hConfig3, fun d => ?_⟩
  obtain ⟨s, hs, -, -⟩ := hConfig3.1
  obtain ⟨-, s', hs', hxi, hProp23, -⟩ := frame_reduction_full_to_flat.selection_direction_comparison hC hT S a z hz ha i s hs d
  have key : selectedPrimaryBoundSquared D (S.w d) (S.δ d) a (algebraMap K F z) = X ^ 2 ∧
      (normalizedOcticDifference (S.w d) (reorderCoordinates (algebraMap K F z) i a) = pairMaxRatio (S.w d) (reorderCoordinates (algebraMap K F z) i a) ^ 8 ∨
        S.w d (weightedSymbol D (S.δ d) (reorderCoordinates (algebraMap K F z) i a)) = X) := by
    rcases lt_or_ge (normalizedOcticDifference S.projectedUnitValuation (reorderCoordinates (algebraMap K F z) i a)) (pairMaxRatio S.projectedUnitValuation (reorderCoordinates (algebraMap K F z) i a) ^ 8)
      with h | h
    · have g := frame_reduction_full_to_flat.oriented_selection_bound hR hC hT S a z X hz ha htop i _ rfl hConfig3 h d
      exact ⟨g.1, Or.inr g.2⟩
    · exact frame_reduction_full_to_flat.selected_frame_transfer hR hC hT S a z X hz ha htop i _ rfl hConfig3 h d
  refine ⟨⟨s', hs', ?_, ?_⟩, key.2⟩
  · rw [← hxi]; exact key.1
  · rw [← hProp23]; exact htop.2.2.2 d

end ArithmeticCore.OcticBounds
