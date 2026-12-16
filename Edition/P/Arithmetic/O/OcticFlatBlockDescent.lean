/- Reading edition
Combines finite descent on a complex with valuation transport and logarithmic derivative
estimates to analyze where controlled approximation fails for flat coordinate blocks.
-/

import P.Arithmetic.O.OcticLocalReductionAssembly

noncomputable section

namespace ArithmeticCore.OcticBounds

open ArithmeticCore.PadicCubicGrowth
open Classical ArithmeticCore.ValuationComplexes

namespace FlatBlockDescent

theorem eq_of_dim_and_order2 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : size2 γ = size2 γ')
    (ho : secondaryOrder γ = secondaryOrder γ') : γ = γ' := by
  rw [← WithZero.coe_unzero h, ← WithZero.coe_unzero h']
  congr 1
  unfold size2 at hl
  unfold secondaryOrder at ho
  simp only [h, h', ↓reduceDIte] at hl ho
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext hl (neg_inj.mp ho)

theorem direction_two_eq_base {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) : S.w d 2 = S.projectedUnitValuation 2 := by
  by_cases h2 : (2 : F) = 0
  · rw [h2, map_zero, map_zero]
  · apply eq_of_dim_and_order2 ((Valuation.ne_zero_iff _).mpr h2) ((Valuation.ne_zero_iff _).mpr h2)
    · exact S.size d 2
    · rw [S.real2]
      have h := S.const d 2
      rwa [map_ofNat] at h

theorem direction_two_order_zero {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) : secondaryOrder (S.w d 2) = 0 := by
  rw [direction_two_eq_base, S.real2]

theorem two_mem_pairing_radical_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (δ : F → F) (a : Fin 4 → F) (ζ : F) : (2 : F) ∈ pairing_radical_bound D δ a ζ := by
  have h0 : 0 < (comparisonList D δ a ζ).length := by simp [comparisonList]
  refine ⟨fun i => if i = ⟨0, h0⟩ then 1 else 0, ?_, ?_⟩
  · intro i
    dsimp only
    split_ifs <;> simp
  · rw [Fintype.prod_eq_single ⟨0, h0⟩ (fun i hi => by simp [hi])]
    simp [comparisonList]

theorem base_two_eq_across_edge {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (a : Fin 4 → F) (ζ : F) (B : Set F) (C : Complex 2 K F D B fun δ => pairing_radical_bound D δ a ζ)
    {e e' : Σ x, (C.S x).Dir} (he : C.Edge e e') : (C.S e'.1).projectedUnitValuation 2 = (C.S e.1).projectedUnitValuation 2 := by
  obtain ⟨-, len, -, hg⟩ := C.edge e e' he
  obtain ⟨-, hlg, -⟩ := hg 2 (two_mem_pairing_radical_bound _ a ζ)
  rw [← direction_two_eq_base (C.S e'.1) e'.2, ← direction_two_eq_base (C.S e.1) e.2]
  by_cases h2 : (2 : F) = 0
  · rw [h2, map_zero, map_zero]
  · apply eq_of_dim_and_order2 ((Valuation.ne_zero_iff _).mpr h2) ((Valuation.ne_zero_iff _).mpr h2)
    · rw [hlg, direction_two_order_zero, Int.cast_zero, mul_zero, sub_zero]
    · rw [direction_two_order_zero, direction_two_order_zero]

theorem base_two_eq_root {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (a : Fin 4 → F) (ζ : F) (B : Set F) (C : Complex 2 K F D B fun δ => pairing_radical_bound D δ a ζ) (x : C.V) :
    (C.S x).projectedUnitValuation 2 = (C.S C.root).projectedUnitValuation 2 := by
  induction C.conn x with
  | refl => rfl
  | tail _ hyz ih =>
    obtain ⟨d, d', he⟩ := hyz
    rw [← ih]
    exact base_two_eq_across_edge a ζ B C he

theorem order_coe_eq_neg_snd (m : Multiplicative (ℝ ×ₗ ℤ)) :
    secondaryOrder (m : Γ) = -(ofLex (Multiplicative.toAdd m)).2 := by
  simp [secondaryOrder]

theorem order_mul_eq_zero (x y : Γ) (hx : secondaryOrder x = 0) (hy : secondaryOrder y = 0) : secondaryOrder (x * y) = 0 := by
  induction x using WithZero.recZeroCoe with
  | zero => simp [secondaryOrder]
  | coe m =>
    induction y using WithZero.recZeroCoe with
    | zero => simp [secondaryOrder]
    | coe n =>
      rw [← WithZero.coe_mul, order_coe_eq_neg_snd]
      rw [order_coe_eq_neg_snd] at hx hy
      simp only [toAdd_mul, ofLex_add, Prod.snd_add]
      omega

theorem order_inv_eq_zero (x : Γ) (hx : secondaryOrder x = 0) : secondaryOrder x⁻¹ = 0 := by
  induction x using WithZero.recZeroCoe with
  | zero => simp [secondaryOrder]
  | coe m =>
    rw [← WithZero.coe_inv, order_coe_eq_neg_snd]
    rw [order_coe_eq_neg_snd] at hx
    simp only [toAdd_inv, ofLex_neg, Prod.snd_neg]
    omega

theorem pair_ratio_order_zero {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : ∀ j, secondaryOrder (w (b j)) = 0) : secondaryOrder (firstPairMaxRatio w b) = 0 := by
  unfold firstPairMaxRatio maxCoordValuation
  rw [div_eq_mul_inv]
  apply order_mul_eq_zero
  · rcases max_choice (w (b 0)) (w (b 1)) with h | h <;> rw [h] <;> exact hb _
  · apply order_inv_eq_zero
    obtain ⟨i, -, hi⟩ :=
      Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => w (b i)
    rw [hi]
    exact hb i

theorem selected_entry_order_zero {K F : Type} [Field K] [Field F] [Algebra K F] (w : Valuation F Γ)
    (a : Fin 4 → F) (z : K) (hz : secondaryOrder (w (algebraMap K F z)) = 0) (ha : ∀ j, secondaryOrder (w (a j)) = 0)
    (q : Fin 3 × Bool) (j : Fin 4) : secondaryOrder (w (selectedColumn a (algebraMap K F z) q j)) = 0 := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s <;> fin_cases j <;>
    simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, map_mul] <;>
    first | exact ha _ | exact order_mul_eq_zero _ _ hz (ha _)

theorem exists_edge_of_pair_order_ne_zero (hF : BoundaryValuationNonneg) (hE : BoxIntegrality) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (a : Fin 4 → F) (z : K) (B : Set F)
    (C : Complex 2 K F D B fun δ => pairing_radical_bound D δ a (algebraMap K F z)) (hz : z ^ 8 = -1) (ha : NondegenerateSolution D a)
    (hm : HasBalancedPairMaxima K a) (hB : base_proof D a ⊆ B) (x : C.V) (q : Fin 3 × Bool) (d : (C.S x).Dir)
    (hd : secondaryOrder (firstPairMaxRatio ((C.S x).w d) (selectedColumn a (algebraMap K F z) q)) ≠ 0) :
    ∃ e', C.Edge ⟨x, d⟩ e' := by
  rcases C.kinds x d with h | h | ⟨n, hn, h⟩
  · exact h
  · exfalso
    apply hd
    have h0 := (hF K F D (C.S x) a z 0 hz ha d B hB h).2.2
    apply pair_ratio_order_zero
    apply selected_entry_order_zero
    · exact (C.S x).const d z
    · intro j
      exact h0 (a j) ⟨j, j, Or.inl rfl⟩
  · exfalso
    apply hd
    exact ((hE K F D (C.S x) a z 0 hz ha hm d n hn h).2.2.2 q).1

theorem valuation_eighth_root_neg_one {F : Type} [Field F] (v : Valuation F Γ) (x : F) (hx : x ^ 8 = -1) :
    v x = 1 := by
  have h : v x ^ 8 = 1 := by rw [← map_pow, hx, Valuation.map_neg, map_one]
  exact (pow_eq_one_iff_of_nonneg zero_le (by norm_num)).mp h

theorem coordinate_max_perm_of_values {F : Type} [Field F] (v : Valuation F Γ) (a b : Fin 4 → F)
    (π : Equiv.Perm (Fin 4)) (hb : ∀ k, v (b k) = v (a (π k))) : maxCoordValuation v b = maxCoordValuation v a := by
  unfold maxCoordValuation
  rw [show (fun i => v (b i)) = (fun i => v (a i)) ∘ π from funext hb]
  conv_rhs => rw [← Finset.map_univ_equiv π, Finset.sup_map]
  rfl

theorem label_symmetry_unit_perm {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (a b : Fin 4 → F) (π : Equiv.Perm (Fin 4)) (u : Fin 4 → K)
    (hu : ∀ k, S.projectedUnitValuation (algebraMap K F (u k)) = 1) (hb : ∀ k, b k = algebraMap K F (u k) * a (π k))
    (hSymm18 : HasNonconstantReduction S a) : HasNonconstantReduction S b := by
  have hWitness : ∀ k, S.projectedUnitValuation (b k) = S.projectedUnitValuation (a (π k)) := fun k => by rw [hb, map_mul, hu, one_mul]
  have hu0 : ∀ k, algebraMap K F (u k) ≠ 0 := fun k h => by
    have := hu k
    rw [h, map_zero] at this
    exact zero_ne_one this
  obtain ⟨i, j, hi, hj⟩ := hSymm18
  refine ⟨π.symm i, π.symm j, ?_, ?_⟩
  · rw [hWitness, Equiv.apply_symm_apply, hi, coordinate_max_perm_of_values _ _ _ π hWitness]
  intro c hc
  apply hj (c * u (π.symm i) / u (π.symm j))
  have key : a j / a i - algebraMap K F (c * u (π.symm i) / u (π.symm j)) =
      algebraMap K F (u (π.symm i) / u (π.symm j)) *
        (b (π.symm j) / b (π.symm i) - algebraMap K F c) := by
    rw [hb (π.symm j), hb (π.symm i), Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      mul_div_mul_comm]
    have h1 := hu0 (π.symm i)
    have h2 := hu0 (π.symm j)
    generalize a j / a i = r
    simp only [map_div₀, map_mul]
    field_simp
  rw [key, Valuation.map_mul, map_div₀, Valuation.map_div, hu, hu, div_one, one_mul]
  exact hc

theorem pair_max_eq_max_of_label_symmetry {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (ha : NondegenerateSolution D a) (hSymm18 : HasNonconstantReduction S a)
    (k l : Fin 4) (hklNe2 : k ≠ l) : max (S.projectedUnitValuation (a k)) (S.projectedUnitValuation (a l)) = maxCoordValuation S.projectedUnitValuation a := by
  set w := S.projectedUnitValuation with hw
  have hle : ∀ m, w (a m) ≤ maxCoordValuation w a := fun m =>
    Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ m)
  have hMaxNe6 : maxCoordValuation w a ≠ 0 := by
    intro h
    have := hle 0
    rw [h, le_zero_iff, Valuation.zero_iff] at this
    exact ha.ne 0 this
  obtain ⟨i, j, hi, hj⟩ := hSymm18
  have hai : a i ≠ 0 := fun h => by rw [h, Valuation.map_zero] at hi; exact hMaxNe6 hi.symm
  have hwi : 0 < w (a i) := by rw [hi]; exact zero_lt_iff.mpr hMaxNe6
  have hj0 : w (a j) = maxCoordValuation w a := by
    by_contra h
    apply hj 0
    rw [map_zero, sub_zero, Valuation.map_div, div_lt_one₀ hwi, hi]
    exact lt_of_le_of_ne (hle j) h
  have hij : i ≠ j := by
    rintro rfl
    apply hj 1
    rw [div_self hai, map_one, sub_self, Valuation.map_zero]
    exact zero_lt_one
  by_contra hNonzero
  have hlt : max (w (a k)) (w (a l)) < maxCoordValuation w a := lt_of_le_of_ne (max_le (hle k) (hle l)) hNonzero
  have hk : w (a k) < maxCoordValuation w a := lt_of_le_of_lt (le_max_left _ _) hlt
  have hl : w (a l) < maxCoordValuation w a := lt_of_le_of_lt (le_max_right _ _) hlt
  have hki : k ≠ i := fun h => by rw [h, hi] at hk; exact lt_irrefl _ hk
  have hkj : k ≠ j := fun h => by rw [h, hj0] at hk; exact lt_irrefl _ hk
  have hli : l ≠ i := fun h => by rw [h, hi] at hl; exact lt_irrefl _ hl
  have hlj : l ≠ j := fun h => by rw [h, hj0] at hl; exact lt_irrefl _ hl
  have hOtherLt : ∀ m, m ≠ i → m ≠ j → w (a m) < maxCoordValuation w a := by
    intro m hmi hmNe
    have h4 : ∀ i j k l m : Fin 4, k ≠ l → i ≠ j → k ≠ i → k ≠ j → l ≠ i → l ≠ j → m ≠ i →
        m ≠ j → m = k ∨ m = l := by decide
    have : m = k ∨ m = l := h4 i j k l m hklNe2 hij hki hkj hli hlj hmi hmNe
    rcases this with rfl | rfl
    · exact hk
    · exact hl
  let s : Fin 4 → K := ![1, -1, -1, 1]
  have hss : ∀ m, s m * s m = 1 := by intro m; fin_cases m <;> simp [s]
  have hUnitVal : ∀ m, w (algebraMap K F (s m)) = 1 := by
    intro m; fin_cases m <;> simp [s]
  let f : Fin 4 → F := fun m => algebraMap K F (s m) * (a m / a i) ^ 8
  have hsum : ∑ m, f m = 0 := by
    have h0 : ∑ m, algebraMap K F (s m) * a m ^ 8 = 0 := by
      simp only [Fin.sum_univ_four, s]
      simp
      linear_combination ha.eq
    have : ∑ m, f m = (∑ m, algebraMap K F (s m) * a m ^ 8) / a i ^ 8 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [f]
      rw [div_pow, mul_div_assoc]
    rw [this, h0, zero_div]
  have hRestSumLt : w (∑ m ∈ (Finset.univ.erase i).erase j, f m) < 1 := by
    apply Valuation.map_sum_lt _ one_ne_zero
    intro m hm
    have hmNe := Finset.ne_of_mem_erase hm
    have hmi := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hm)
    simp only [f]
    rw [Valuation.map_mul, hUnitVal, one_mul, Valuation.map_pow, Valuation.map_div]
    apply pow_lt_one₀ zero_le _ (by norm_num)
    rw [div_lt_one₀ hwi, hi]
    exact hOtherLt m hmi hmNe
  have hsplit : f i + (f j + ∑ m ∈ (Finset.univ.erase i).erase j, f m) = 0 := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
      Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    exact hsum
  set r := a j / a i with hr
  have hfi : f i = algebraMap K F (s i) := by simp only [f]; rw [div_self hai, one_pow, mul_one]
  have htop : w (r ^ 8 + algebraMap K F (s i * s j)) < 1 := by
    have e : r ^ 8 + algebraMap K F (s i * s j) =
        -(algebraMap K F (s j) * ∑ m ∈ (Finset.univ.erase i).erase j, f m) := by
      have hj2 : algebraMap K F (s j) * algebraMap K F (s j) = 1 := by
        rw [← map_mul, hss, map_one]
      rw [hfi] at hsplit
      simp only [f] at hsplit
      rw [map_mul]
      linear_combination (algebraMap K F (s j)) * hsplit - r ^ 8 * hj2
    rw [e, Valuation.map_neg, Valuation.map_mul, hUnitVal, one_mul]
    exact hRestSumLt
  let P : Polynomial K := Polynomial.X ^ 8 + Polynomial.C (s i * s j)
  have hP : P.Monic := Polynomial.monic_X_pow_add_C _ (by norm_num)
  have hPs : P = (P.roots.map fun x => Polynomial.X - Polynomial.C x).prod :=
    (IsAlgClosed.splits P).eq_prod_roots_of_monic hP
  have hEvalProd : Polynomial.aeval r P = ((P.roots.map fun x => r - algebraMap K F x)).prod := by
    conv_lhs => rw [hPs]
    rw [map_multiset_prod, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun x _ => ?_
    simp
  have hEvalEq : Polynomial.aeval r P = r ^ 8 + algebraMap K F (s i * s j) := by simp [P]
  have hOneLeEval : 1 ≤ w (Polynomial.aeval r P) := by
    rw [hEvalProd, map_multiset_prod, Multiset.map_map]
    apply Multiset.one_le_prod_map
    intro x _
    exact not_lt.mp (hj x)
  rw [hEvalEq] at hOneLeEval
  exact absurd htop (not_lt.mpr hOneLeEval)

theorem selected_symmetry_and_min_ratio_one {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1) (ha : NondegenerateSolution D a)
    (q : Fin 3 × Bool) (hSymm18 : HasNonconstantReduction S a) :
    HasNonconstantReduction S (selectedColumn a (algebraMap K F z) q) ∧ pairMaxRatio S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q) = 1 := by
  have hζ : S.projectedUnitValuation (algebraMap K F z) = 1 :=
    valuation_eighth_root_neg_one _ _ (by rw [← map_pow, hz, map_neg, map_one])
  obtain ⟨π, u, hu, hb⟩ : ∃ (π : Equiv.Perm (Fin 4)) (u : Fin 4 → K),
      (∀ k, S.projectedUnitValuation (algebraMap K F (u k)) = 1) ∧
        ∀ k, selectedColumn a (algebraMap K F z) q k = algebraMap K F (u k) * a (π k) := by
    obtain ⟨i, s⟩ := q
    fin_cases i <;> cases s
    · exact ⟨1, 1, fun k => by simp, fun k => by simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates]⟩
    · exact ⟨⟨![2, 3, 0, 1], ![2, 3, 0, 1], (by decide : ∀ x : Fin 4, _),
        (by decide : ∀ x : Fin 4, _)⟩, 1, fun k => by simp,
        fun k => by fin_cases k <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]⟩
    · exact ⟨⟨![0, 2, 1, 3], ![0, 2, 1, 3], (by decide : ∀ x : Fin 4, _),
        (by decide : ∀ x : Fin 4, _)⟩, 1, fun k => by simp,
        fun k => by fin_cases k <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates]⟩
    · exact ⟨⟨![1, 3, 0, 2], ![2, 0, 3, 1], (by decide : ∀ x : Fin 4, _),
        (by decide : ∀ x : Fin 4, _)⟩, 1, fun k => by simp,
        fun k => by fin_cases k <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]⟩
    · exact ⟨⟨![0, 3, 2, 1], ![0, 3, 2, 1], (by decide : ∀ x : Fin 4, _),
        (by decide : ∀ x : Fin 4, _)⟩, ![1, z, 1, z], fun k => by fin_cases k <;> simp [hζ],
        fun k => by fin_cases k <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates]⟩
    · exact ⟨⟨![2, 1, 0, 3], ![2, 1, 0, 3], (by decide : ∀ x : Fin 4, _),
        (by decide : ∀ x : Fin 4, _)⟩, ![1, z, 1, z], fun k => by fin_cases k <;> simp [hζ],
        fun k => by fin_cases k <;> simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]⟩
  refine ⟨label_symmetry_unit_perm S a _ π u hu hb hSymm18, ?_⟩
  have hWitness : ∀ k, S.projectedUnitValuation (selectedColumn a (algebraMap K F z) q k) = S.projectedUnitValuation (a (π k)) := fun k => by
    rw [hb, map_mul, hu, one_mul]
  have hN : maxCoordValuation S.projectedUnitValuation a ≠ 0 := by
    intro h
    have := Finset.le_sup (f := fun i => S.projectedUnitValuation (a i)) (Finset.mem_univ 0)
    change S.projectedUnitValuation (a 0) ≤ maxCoordValuation S.projectedUnitValuation a at this
    rw [h, le_zero_iff, Valuation.zero_iff] at this
    exact ha.ne 0 this
  unfold pairMaxRatio
  simp only [hWitness]
  rw [coordinate_max_perm_of_values _ _ _ π hWitness,
    pair_max_eq_max_of_label_symmetry S a ha hSymm18 _ _ (π.injective.ne (by decide)),
    pair_max_eq_max_of_label_symmetry S a ha hSymm18 _ _ (π.injective.ne (by decide)), min_self, div_self hN]

theorem coordinate_max_eq_pair_max {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) :
    maxCoordValuation w a = max (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    fin_cases i <;> simp
  · refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
      exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ _)

theorem values_eq_of_eighth_pow_diff_lt {F : Type} [Field F] (w : Valuation F Γ) (g h : F) (M : Γ)
    (hM : max (w g) (w h) = M) (hlt : w (g ^ 8 - h ^ 8) < M ^ 8) : w g = w h := by
  by_contra hNonzero
  rcases lt_or_gt_of_ne hNonzero with h1 | h1
  · have hMulLe33 : w (g ^ 8) < w (h ^ 8) := by
      rw [map_pow, map_pow]
      exact pow_lt_pow_left₀ h1 zero_le (by norm_num)
    rw [w.map_sub_eq_of_lt_right hMulLe33, map_pow, ← hM, max_eq_right h1.le] at hlt
    exact lt_irrefl _ hlt
  · have hMulLe33 : w (h ^ 8) < w (g ^ 8) := by
      rw [map_pow, map_pow]
      exact pow_lt_pow_left₀ h1 zero_le (by norm_num)
    rw [w.map_sub_eq_of_lt_left hMulLe33, map_pow, ← hM, max_eq_left h1.le] at hlt
    exact lt_irrefl _ hlt

theorem flat_pair_values_and_minor_bound {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (b : Fin 4 → F) (X L : Γ) (hb : NondegenerateSolution D b) (hF : Flat S b X) (hS : normalizedField S b L)
    (hem : firstPairMaxRatio S.projectedUnitValuation b < 1) (hN : ¬ LocalConfiguration S.projectedUnitValuation b) (hX : X = S.projectedUnitValuation 2 * firstPairMaxRatio S.projectedUnitValuation b ^ 4 * L ^ 2) :
    S.projectedUnitValuation (b 0) = S.projectedUnitValuation (b 1) ∧ S.projectedUnitValuation (b 2) = maxCoordValuation S.projectedUnitValuation b ∧ S.projectedUnitValuation (b 3) = maxCoordValuation S.projectedUnitValuation b ∧
      S.projectedUnitValuation (derivativeBracket D b 0 1) ≤ S.projectedUnitValuation 4 * firstPairMaxRatio S.projectedUnitValuation b ^ 2 * normalizedBracketSup D S.projectedUnitValuation b * maxCoordValuation S.projectedUnitValuation b ^ 2 := by
  have hA := coordinate_max_eq_pair_max S.projectedUnitValuation b
  have hNonzero : ∀ i, S.projectedUnitValuation (b i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).2 (hb.ne i)
  have hMaxPos : 0 < maxCoordValuation S.projectedUnitValuation b :=
    lt_of_lt_of_le (zero_lt_iff.2 (hNonzero 0)) (by rw [hA]; exact le_max_of_le_left (le_max_left _ _))
  have hPairMaxPos : 0 < max (S.projectedUnitValuation (b 0)) (S.projectedUnitValuation (b 1)) :=
    lt_of_lt_of_le (zero_lt_iff.2 (hNonzero 0)) (le_max_left _ _)
  have hRatioDef : firstPairMaxRatio S.projectedUnitValuation b = max (S.projectedUnitValuation (b 0)) (S.projectedUnitValuation (b 1)) / maxCoordValuation S.projectedUnitValuation b := rfl
  have hPairLtMax : max (S.projectedUnitValuation (b 0)) (S.projectedUnitValuation (b 1)) < maxCoordValuation S.projectedUnitValuation b := by
    have h := hem
    rwa [hRatioDef, div_lt_iff₀ hMaxPos, one_mul] at h
  have hPairEqMax : max (S.projectedUnitValuation (b 2)) (S.projectedUnitValuation (b 3)) = maxCoordValuation S.projectedUnitValuation b := by
    rcases le_max_iff.1 (le_of_eq hA) with h | h
    · exact absurd h (not_le.2 hPairLtMax)
    · exact le_antisymm (by rw [hA]; exact le_max_right _ _) h
  have hDegreeEq18 : pairMaxRatio S.projectedUnitValuation b = firstPairMaxRatio S.projectedUnitValuation b := by
    unfold pairMaxRatio
    rw [hPairEqMax, min_eq_left hPairLtMax.le, hRatioDef]
  have he0 : firstPairMaxRatio S.projectedUnitValuation b ≠ 0 := div_ne_zero hPairMaxPos.ne' hMaxPos.ne'
  have hComboNe : S.projectedUnitValuation (derivativeBracket D b 0 1) ≠ 0 := (Valuation.ne_zero_iff _).2 (hb.exists_nondegenerate_index 0 1 (by decide))
  have hCostNe : normalizedBracketSup D S.projectedUnitValuation b ≠ 0 := by
    unfold normalizedBracketSup
    refine div_ne_zero (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hComboNe) ?_)) (pow_ne_zero _ hMaxPos.ne')
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.projectedUnitValuation (derivativeBracket D b q.1 q.2))
      (Finset.mem_univ (0, 1))
  have hp : normalizedBracketSup D S.projectedUnitValuation b = L * firstPairMaxRatio S.projectedUnitValuation b := by
    have h := hS.1
    unfold pairNormalizedMinorBound at h
    rw [hDegreeEq18] at h
    exact (div_eq_iff he0).1 h
  have hXe : X = S.projectedUnitValuation 2 * (firstPairMaxRatio S.projectedUnitValuation b * normalizedBracketSup D S.projectedUnitValuation b) ^ 2 := by
    rw [hX, hp]
    simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]
  have h4 : S.projectedUnitValuation 4 = S.projectedUnitValuation 2 * S.projectedUnitValuation 2 := by
    rw [← map_mul]
    norm_num
  have hTwoSmall : S.projectedUnitValuation 2 < 1 := by simpa using S.small
  obtain ⟨-, -, ⟨⟨s, hSplitData, hz2, hZBound⟩, -⟩, -⟩ := hF
  cases s with
  | true =>
    exfalso
    have hac : swapPairs3 (swapPairs3 b) = b := by
      funext i
      fin_cases i <;> rfl
    have hNormalizedRatioOne : firstPairMaxRatio S.projectedUnitValuation (swapPairs3 b) = 1 := by
      unfold firstPairMaxRatio
      have hNormalizedMaxEq : maxCoordValuation S.projectedUnitValuation (swapPairs3 b) = maxCoordValuation S.projectedUnitValuation b := by
        rw [coordinate_max_eq_pair_max, hA]
        simp [swapPairs3, max_comm]
      rw [hNormalizedMaxEq]
      simp only [swapPairs3]
      simp [hPairEqMax, hMaxPos.ne']
    unfold homogeneous_vanish_of_generic IsAdmissibleBlock at hSplitData
    simp only [ite_true, hNormalizedRatioOne, lt_irrefl, ite_false] at hSplitData
    rw [hac] at hSplitData
    exact absurd hSplitData.1 (ne_of_lt hem)
  | false =>
    have hFlipFalse : homogeneous_vanish_of_generic false b = b := rfl
    rw [hFlipFalse] at hSplitData hz2 hZBound
    have hbe : S.projectedUnitValuation (octicDifference b) ≤ max (S.projectedUnitValuation (b 0)) (S.projectedUnitValuation (b 1)) ^ 8 := by
      unfold octicDifference
      refine Valuation.map_sub_le _ ?_ ?_ <;> rw [map_pow] <;>
        exact pow_le_pow_left₀ zero_le (by simp) 8
    have hQ : 0 < normalizedBracketSup D S.projectedUnitValuation b ^ 4 * firstPairMaxRatio S.projectedUnitValuation b ^ 4 :=
      zero_lt_iff.2 (mul_ne_zero (pow_ne_zero _ hCostNe) (pow_ne_zero _ he0))
    have hnb : normalizedOcticDifference S.projectedUnitValuation b ≠ firstPairMaxRatio S.projectedUnitValuation b ^ 8 := by
      intro h
      have hmax : max (normalizedOcticDifference S.projectedUnitValuation b) (S.projectedUnitValuation 4 * firstPairMaxRatio S.projectedUnitValuation b ^ 8) = firstPairMaxRatio S.projectedUnitValuation b ^ 8 := by
        rw [h]
        refine max_eq_left (mul_le_of_le_one_left zero_le ?_)
        rw [h4]
        exact mul_le_one' hTwoSmall.le hTwoSmall.le
      have hpos : octicPairingBoundTerm D S.projectedUnitValuation b = normalizedBracketSup D S.projectedUnitValuation b ^ 4 * firstPairMaxRatio S.projectedUnitValuation b ^ 4 := by
        unfold octicPairingBoundTerm
        rw [hmax, h, div_eq_iff (mul_ne_zero (pow_ne_zero _ he0) (pow_ne_zero _ he0))]
        simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]
      have hle : octicPairingBoundTerm D S.projectedUnitValuation b ≤ X ^ 2 := by
        rw [← hz2]
        unfold primaryBoundSquared
        exact le_max_of_le_left (le_max_right _ _)
      have hX2 : X ^ 2 = S.projectedUnitValuation 2 * (S.projectedUnitValuation 2 * (normalizedBracketSup D S.projectedUnitValuation b ^ 4 * firstPairMaxRatio S.projectedUnitValuation b ^ 4)) := by
        rw [hXe]
        simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]
      rw [hpos, hX2] at hle
      have h1 := mul_lt_of_lt_one_left hQ hTwoSmall
      have h2 := mul_le_of_le_one_left (zero_le (a := S.projectedUnitValuation 2 * (normalizedBracketSup D S.projectedUnitValuation b ^ 4 * firstPairMaxRatio S.projectedUnitValuation b ^ 4)))
        hTwoSmall.le
      exact absurd (hle.trans h2) (not_le.2 h1)
    have hlt : S.projectedUnitValuation (octicDifference b) < max (S.projectedUnitValuation (b 0)) (S.projectedUnitValuation (b 1)) ^ 8 := by
      refine lt_of_le_of_ne hbe fun h => hnb ?_
      unfold normalizedOcticDifference
      rw [h, hRatioDef, div_pow]
    have hVal01_2 : S.projectedUnitValuation (b 0) = S.projectedUnitValuation (b 1) := values_eq_of_eighth_pow_diff_lt S.projectedUnitValuation (b 0) (b 1) _ rfl hlt
    have hUnitBDef : octicDifference b = b 2 ^ 8 - b 3 ^ 8 := by
      unfold octicDifference
      linear_combination hb.eq
    have hDiffLtPow : S.projectedUnitValuation (b 2 ^ 8 - b 3 ^ 8) < maxCoordValuation S.projectedUnitValuation b ^ 8 := by
      rw [← hUnitBDef]
      exact hlt.trans (pow_lt_pow_left₀ hPairLtMax zero_le (by norm_num))
    have h23 : S.projectedUnitValuation (b 2) = S.projectedUnitValuation (b 3) := values_eq_of_eighth_pow_diff_lt S.projectedUnitValuation (b 2) (b 3) _ hPairEqMax hDiffLtPow
    have h2 : S.projectedUnitValuation (b 2) = maxCoordValuation S.projectedUnitValuation b := by rw [← hPairEqMax, ← h23, max_self]
    refine ⟨hVal01_2, h2, h23 ▸ h2, ?_⟩
    have hProductBound34 : normalizedBracketPairMax D S.projectedUnitValuation b * normalizedBracketSup D S.projectedUnitValuation b ≤ S.projectedUnitValuation 2 * X := by
      unfold secondaryBound at hZBound
      split_ifs at hZBound with hc
      · exact hZBound
      · exact absurd (by rw [hz2, hXe]) hc
    have hnn : normalizedBracketPairMax D S.projectedUnitValuation b ≤ S.projectedUnitValuation 4 * firstPairMaxRatio S.projectedUnitValuation b ^ 2 * normalizedBracketSup D S.projectedUnitValuation b := by
      refine le_of_mul_le_mul_right (hProductBound34.trans (le_of_eq ?_)) (zero_lt_iff.2 hCostNe)
      rw [hXe, h4]
      simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]
    have hA2 : 0 < maxCoordValuation S.projectedUnitValuation b ^ 2 := pow_pos hMaxPos 2
    have hDigitLe4 : S.projectedUnitValuation (derivativeBracket D b 0 1) ≤ normalizedBracketPairMax D S.projectedUnitValuation b * maxCoordValuation S.projectedUnitValuation b ^ 2 := by
      rw [← div_le_iff₀ hA2]
      exact div_le_div_of_nonneg_right (le_max_left _ _) zero_le
    exact hDigitLe4.trans (mul_le_mul_of_nonneg_right hnn zero_le)

theorem valuation_le_of_mul_eq {F : Type} [Field F] (w : Valuation F Γ) {c x y : F} {B : Γ}
    (hc : c ≠ 0) (hxy : c * x = y) (hy : w y ≤ w c * B) : w x ≤ B := by
  have hc0 : 0 < w c := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hc)
  rw [← hxy, map_mul] at hy
  exact (mul_le_mul_iff_right₀ hc0).1 hy

theorem eight_ne_zero_of_char_zero_base {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] :
    (8 : F) ≠ 0 := by
  have := (algebraMap K F).injective.ne (show (8 : K) ≠ 0 by norm_num)
  rwa [map_ofNat, map_zero] at this

theorem matched_eighth_power_derivative {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (hb : NondegenerateSolution D b) :
    b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2) := by
  have h := congrArg D hb.eq
  simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul] at h
  norm_num at h
  apply mul_left_cancel₀ (eight_ne_zero_of_char_zero_base (K := K) (F := F))
  linear_combination h

theorem log_derivative_sub_eight_mul {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (hb : NondegenerateSolution D b) (κ : K) :
    D (octicDifference b / b 3 ^ 8) / (octicDifference b / b 3 ^ 8) - algebraMap K F (8 * κ) =
      8 * (lam D b - algebraMap K F κ) - 8 * (b 0 ^ 7 * derivativeBracket D b 0 1 / (b 1 * octicDifference b)) := by
  have hNonzero := hb.ne
  have hbe : octicDifference b ≠ 0 := sub_ne_zero.2 hb.off.1
  have hD : D (octicDifference b) = 8 * b 0 ^ 7 * D (b 0) - 8 * b 1 ^ 7 * D (b 1) := by
    simp only [octicDifference, map_sub, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
    norm_num
    ring
  have hDerivPow : D (b 3 ^ 8) = 8 * b 3 ^ 7 * D (b 3) := by
    simp only [Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
    norm_num
    ring
  have h0 := hNonzero 0
  have h1 := hNonzero 1
  have h3 := hNonzero 3
  rw [Derivation.leibniz_div, hD, hDerivPow, map_mul, map_ofNat]
  simp only [smul_eq_mul, lam, derivativeBracket]
  field_simp
  unfold octicDifference
  ring

theorem exists_common_log_derivative_approx {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (b : Fin 4 → F) (L : Γ) (hb : NondegenerateSolution D b) (hS : normalizedField S b L) (hem : firstPairMaxRatio S.projectedUnitValuation b < 1)
    (hN : ¬ LocalConfiguration S.projectedUnitValuation b) (hVal01_2 : S.projectedUnitValuation (b 0) = S.projectedUnitValuation (b 1)) (h2 : S.projectedUnitValuation (b 2) = maxCoordValuation S.projectedUnitValuation b)
    (h3 : S.projectedUnitValuation (b 3) = maxCoordValuation S.projectedUnitValuation b)
    (hp : S.projectedUnitValuation (derivativeBracket D b 0 1) ≤ S.projectedUnitValuation 4 * firstPairMaxRatio S.projectedUnitValuation b ^ 2 * normalizedBracketSup D S.projectedUnitValuation b * maxCoordValuation S.projectedUnitValuation b ^ 2) :
    ∃ κ : K, S.projectedUnitValuation (lam D b - algebraMap K F κ) < S.projectedUnitValuation (algebraMap K F κ) ∧
      S.projectedUnitValuation (D (octicDifference b / b 3 ^ 8) / (octicDifference b / b 3 ^ 8) - algebraMap K F (8 * κ)) <
        S.projectedUnitValuation (algebraMap K F (8 * κ)) := by
  obtain ⟨κ, hκ⟩ := hS.2.2 hVal01_2 (h2.trans h3.symm)
  refine ⟨κ, hκ, ?_⟩
  have hNonzero := hb.ne
  have hbe : octicDifference b ≠ 0 := sub_ne_zero.2 hb.off.1
  have hpos : ∀ i, 0 < S.projectedUnitValuation (b i) := fun i => zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (hNonzero i))
  have hlk : S.projectedUnitValuation (lam D b) = S.projectedUnitValuation (algebraMap K F κ) := Valuation.map_eq_of_sub_lt _ hκ
  have hKappaPos : 0 < S.projectedUnitValuation (algebraMap K F κ) := lt_of_le_of_lt zero_le hκ
  set w := S.projectedUnitValuation with hw
  set N := maxCoordValuation w b with hNSpec
  set m := w (b 0) with hmDef
  set E := normalizedBracketSup D w b with hEEq
  set T := max (w (lam D b)) E with hTDef
  have hMaxNe6 : 0 < N := h2 ▸ hpos 2
  have hm0 : 0 < m := hpos 0
  have hRatioEq11 : firstPairMaxRatio w b = m / N := by
    unfold firstPairMaxRatio
    rw [← hVal01_2, max_self]
  have hmN : m < N := by
    have := hem
    rwa [hRatioEq11, div_lt_one₀ hMaxNe6] at this
  have hmLeN : m ≤ N := hmN.le
  have hDegreeEq18 : pairMaxRatio w b = m / N := by
    unfold pairMaxRatio
    rw [← hVal01_2, max_self, h2, h3, max_self, min_eq_left hmLeN]
  have hnb : w 4 * m ^ 8 ≤ w (octicDifference b) := by
    simp only [LocalConfiguration, normalizedOcticDifference, not_lt] at hN
    rw [hDegreeEq18, div_pow, le_div_iff₀ (pow_pos hMaxNe6 8), mul_assoc,
      div_mul_cancel₀ _ (pow_ne_zero 8 hMaxNe6.ne')] at hN
    exact hN
  have hComboBound : w (derivativeBracket D b 0 1) ≤ w 4 * m ^ 2 * E := by
    refine hp.trans (le_of_eq ?_)
    rw [hRatioEq11, div_pow, div_eq_mul_inv]
    calc w 4 * (m ^ 2 * (N ^ 2)⁻¹) * E * N ^ 2 = w 4 * m ^ 2 * E * ((N ^ 2)⁻¹ * N ^ 2) := by
          ac_rfl
      _ = w 4 * m ^ 2 * E := by rw [inv_mul_cancel₀ (pow_ne_zero 2 hMaxNe6.ne'), mul_one]
  have hFourLeOne : w 4 ≤ 1 := by
    have e : (4 : F) = 2 * 2 := by norm_num
    rw [e, map_mul]
    exact mul_le_one' S.small.le S.small.le
  have hLamLeT : w (lam D b) ≤ T := le_max_left _ _
  have hELeT : E ≤ T := le_max_right _ _
  have hUnitBBound : w (octicDifference b) ≤ m ^ 8 := by
    unfold octicDifference
    refine Valuation.map_sub_le _ ?_ ?_
    · rw [map_pow]
    · rw [map_pow, ← hVal01_2]
  have hComboLe : w (derivativeBracket D b 0 1) ≤ m * N * T := by
    refine hComboBound.trans ?_
    calc w 4 * m ^ 2 * E ≤ 1 * (m * N) * T := by
          rw [sq]
          gcongr
      _ = m * N * T := by rw [one_mul]
  have hScaledComboZeroOne : N * w (derivativeBracket D b 0 1) ≤ m * (m * N * T) := by
    calc N * w (derivativeBracket D b 0 1) ≤ N * (w 4 * m ^ 2 * E) := mul_le_mul_right hComboBound _
      _ = w 4 * (m * (m * N * E)) := by
          simp only [pow_succ, pow_zero, one_mul]
          ac_rfl
      _ ≤ 1 * (m * (m * N * T)) := by gcongr
      _ = m * (m * N * T) := one_mul _
  have hComboThreeOne : w (derivativeBracket D b 3 1) ≤ m * N * T := by
    have e : derivativeBracket D b 3 1 = lam D b * (b 1 * b 3) := by
      unfold lam
      field_simp [hNonzero 1, hNonzero 3]
    rw [e, map_mul, map_mul, ← hVal01_2, h3]
    exact (mul_comm _ _).trans_le (mul_le_mul_right hLamLeT _)
  have hComboThreeZero : w (derivativeBracket D b 3 0) ≤ m * N * T := by
    refine valuation_le_of_mul_eq w (hNonzero 1)
      (show b 1 * derivativeBracket D b 3 0 = b 0 * derivativeBracket D b 3 1 - b 3 * derivativeBracket D b 0 1 by unfold derivativeBracket; ring) ?_
    rw [← hVal01_2]
    refine Valuation.map_sub_le _ ?_ ?_
    · rw [map_mul]
      exact mul_le_mul_right hComboThreeOne _
    · rw [map_mul, h3]
      exact hScaledComboZeroOne
  have hComboTwoThree : w (derivativeBracket D b 2 3) ≤ m * N * T := by
    have hd := matched_eighth_power_derivative D b hb
    refine valuation_le_of_mul_eq w (c := b 0 * b 1 * b 2 ^ 8)
      (by simp [hNonzero 0, hNonzero 1, hNonzero 2])
      (show b 0 * b 1 * b 2 ^ 8 * derivativeBracket D b 2 3 =
        b 0 ^ 8 * b 2 * b 3 * derivativeBracket D b 0 1 - octicDifference b * b 0 * b 2 * derivativeBracket D b 3 1 by
        unfold derivativeBracket octicDifference
        linear_combination (b 0 * b 1 * b 2 * b 3) * hd - (b 0 * b 1 * b 2 * D (b 3)) * hb.eq) ?_
    have hc : w (b 0 * b 1 * b 2 ^ 8) = m * m * N ^ 8 := by
      rw [map_mul, map_mul, map_pow, ← hVal01_2, h2]
    rw [hc]
    refine Valuation.map_sub_le _ ?_ ?_
    · rw [map_mul, map_mul, map_mul, map_pow, h2, h3]
      calc m ^ 8 * N * N * w (derivativeBracket D b 0 1) ≤ m ^ 8 * N * N * (w 4 * m ^ 2 * E) :=
            mul_le_mul_right hComboBound _
        _ = w 4 * ((m ^ 3 * N ^ 2 * E) * m ^ 7) := by
            simp only [pow_succ, pow_zero, one_mul]
            ac_rfl
        _ ≤ 1 * ((m ^ 3 * N ^ 2 * T) * N ^ 7) := by gcongr
        _ = m * m * N ^ 8 * (m * N * T) := by
            simp only [pow_succ, pow_zero, one_mul]
            ac_rfl
    · rw [map_mul, map_mul, map_mul, h2]
      calc w (octicDifference b) * m * N * w (derivativeBracket D b 3 1) ≤ m ^ 8 * m * N * (m * N * T) := by gcongr
        _ = (m ^ 3 * N ^ 2 * T) * m ^ 7 := by
            simp only [pow_succ, pow_zero, one_mul]
            ac_rfl
        _ ≤ (m ^ 3 * N ^ 2 * T) * N ^ 7 := by gcongr
        _ = m * m * N ^ 8 * (m * N * T) := by
            simp only [pow_succ, pow_zero, one_mul]
            ac_rfl
  have hComboTwoOne : w (derivativeBracket D b 2 1) ≤ m * N * T := by
    refine valuation_le_of_mul_eq w (hNonzero 3)
      (show b 3 * derivativeBracket D b 2 1 = b 2 * derivativeBracket D b 3 1 + b 1 * derivativeBracket D b 2 3 by unfold derivativeBracket; ring) ?_
    rw [h3]
    refine Valuation.map_add_le _ ?_ ?_
    · rw [map_mul, h2]
      exact mul_le_mul_right hComboThreeOne _
    · rw [map_mul, ← hVal01_2]
      exact mul_le_mul' hmLeN hComboTwoThree
  have hComboTwoZero : w (derivativeBracket D b 2 0) ≤ m * N * T := by
    refine valuation_le_of_mul_eq w (hNonzero 1)
      (show b 1 * derivativeBracket D b 2 0 = b 0 * derivativeBracket D b 2 1 - b 2 * derivativeBracket D b 0 1 by unfold derivativeBracket; ring) ?_
    rw [← hVal01_2]
    refine Valuation.map_sub_le _ ?_ ?_
    · rw [map_mul]
      exact mul_le_mul_right hComboTwoOne _
    · rw [map_mul, h2]
      exact hScaledComboZeroOne
  have hsym : ∀ i j, w (derivativeBracket D b i j) = w (derivativeBracket D b j i) := by
    intro i j
    rw [show derivativeBracket D b i j = -derivativeBracket D b j i by unfold derivativeBracket; ring, Valuation.map_neg]
  have hDigitBound4 : ∀ i j, w (derivativeBracket D b i j) ≤ m * N * T := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      first
      | exact hComboLe | exact hComboThreeOne | exact hComboThreeZero | exact hComboTwoThree | exact hComboTwoOne | exact hComboTwoZero
      | exact (hsym _ _).trans_le hComboLe | exact (hsym _ _).trans_le hComboThreeOne
      | exact (hsym _ _).trans_le hComboThreeZero | exact (hsym _ _).trans_le hComboTwoThree
      | exact (hsym _ _).trans_le hComboTwoOne | exact (hsym _ _).trans_le hComboTwoZero
      | simp [derivativeBracket]
  have hELtLam : E < w (lam D b) := by
    have hs : E * N ^ 2 ≤ m * N * T := by
      rw [hEEq]
      unfold normalizedBracketSup
      rw [div_mul_cancel₀ _ (pow_ne_zero 2 hMaxNe6.ne')]
      exact Finset.sup_le fun q _ => hDigitBound4 q.1 q.2
    by_contra hc
    push Not at hc
    have hEPos : 0 < E := lt_of_lt_of_le (hlk ▸ hKappaPos) hc
    rw [hTDef, max_eq_right hc] at hs
    have h' : (E * N) * N ≤ (E * N) * m := by
      calc (E * N) * N = E * N ^ 2 := by rw [sq, mul_assoc]
        _ ≤ m * N * E := hs
        _ = (E * N) * m := by ac_rfl
    exact absurd ((mul_le_mul_iff_right₀ (mul_pos hEPos hMaxNe6)).1 h') (not_le.2 hmN)
  have hX : w (b 0 ^ 7 * derivativeBracket D b 0 1 / (b 1 * octicDifference b)) ≤ E := by
    refine valuation_le_of_mul_eq w (mul_ne_zero (hNonzero 1) hbe)
      (show b 1 * octicDifference b * (b 0 ^ 7 * derivativeBracket D b 0 1 / (b 1 * octicDifference b)) = b 0 ^ 7 * derivativeBracket D b 0 1 by
        field_simp [hNonzero 1, hbe]) ?_
    rw [map_mul, map_mul, map_pow, ← hVal01_2]
    calc m ^ 7 * w (derivativeBracket D b 0 1) ≤ m ^ 7 * (w 4 * m ^ 2 * E) := mul_le_mul_right hComboBound _
      _ = m * (w 4 * m ^ 8) * E := by
          simp only [pow_succ, pow_zero, one_mul]
          ac_rfl
      _ ≤ m * w (octicDifference b) * E := by gcongr
  have hEightPos : 0 < w 8 := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (eight_ne_zero_of_char_zero_base (K := K)))
  rw [log_derivative_sub_eight_mul D b hb κ, map_mul, map_ofNat]
  refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
  · rw [map_mul, map_mul]
    exact mul_lt_mul_of_pos_left hκ hEightPos
  · rw [map_mul, map_mul]
    exact mul_lt_mul_of_pos_left (hX.trans_lt (hELtLam.trans_eq hlk)) hEightPos

theorem valuation_order_coe2 (x : Multiplicative (ℝ ×ₗ ℤ)) :
    secondaryOrder (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by
  simp [secondaryOrder]

theorem dim_coe3 (x : Multiplicative (ℝ ×ₗ ℤ)) :
    size2 (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by
  simp [size2]

theorem valuation_order_mul5 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    secondaryOrder (γ * γ') = secondaryOrder γ + secondaryOrder γ' := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  rw [← WithZero.coe_mul, valuation_order_coe2, valuation_order_coe2, valuation_order_coe2,
    toAdd_mul, ofLex_add, Prod.snd_add]
  ring

theorem valuation_order_inv4 (γ : Γ) : secondaryOrder γ⁻¹ = -secondaryOrder γ := by
  rcases eq_or_ne γ 0 with rfl | h
  · simp [secondaryOrder]
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  rw [← WithZero.coe_inv, valuation_order_coe2, valuation_order_coe2, toAdd_inv, ofLex_neg,
    Prod.snd_neg]

theorem valuation_order_div5 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    secondaryOrder (γ / γ') = secondaryOrder γ - secondaryOrder γ' := by
  rw [div_eq_mul_inv, valuation_order_mul5 h (inv_ne_zero h'), valuation_order_inv4,
    sub_eq_add_neg]

theorem valuation_order_pow4 {γ : Γ} (h : γ ≠ 0) (n : ℕ) : secondaryOrder (γ ^ n) = n * secondaryOrder γ := by
  induction n with
  | zero => rw [pow_zero, ← WithZero.coe_one, valuation_order_coe2]; simp
  | succ n ih =>
    rw [pow_succ, valuation_order_mul5 (pow_ne_zero _ h) h, ih]
    push_cast
    ring

theorem lt_of_dim_lt {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : size2 γ < size2 γ') :
    γ < γ' := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  rw [dim_coe3, dim_coe3] at hl
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt]
  exact (Prod.Lex.toLex_lt_toLex (x := ofLex (Multiplicative.toAdd x))
    (y := ofLex (Multiplicative.toAdd y))).mpr (Or.inl hl)

theorem dim_lt_of_lt_of_order_eq {γ γ' : Γ} (h : γ ≠ 0) (hlt : γ < γ') (ho : secondaryOrder γ = secondaryOrder γ') :
    size2 γ < size2 γ' := by
  have h' : γ' ≠ 0 := (lt_of_le_of_lt zero_le hlt).ne'
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  rw [valuation_order_coe2, valuation_order_coe2, neg_inj] at ho
  rw [dim_coe3, dim_coe3]
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt] at hlt
  rcases (Prod.Lex.toLex_lt_toLex (x := ofLex (Multiplicative.toAdd x))
    (y := ofLex (Multiplicative.toAdd y))).mp hlt with hlt | ⟨-, hlt⟩
  · exact hlt
  · exact absurd ho hlt.ne

theorem direction_lt_of_base_lt2 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) {g h : F} (hgh : S.projectedUnitValuation g < S.projectedUnitValuation h) : S.w d g < S.w d h := by
  have hh : h ≠ 0 := by
    rintro rfl
    rw [map_zero] at hgh
    exact not_lt_zero hgh
  have hWhNe : S.w d h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  rcases eq_or_ne g 0 with rfl | hg
  · rw [map_zero]
    exact zero_lt_iff.mpr hWhNe
  have hWgNe : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  apply lt_of_dim_lt hWgNe hWhNe
  rw [S.size, S.size]
  exact dim_lt_of_lt_of_order_eq ((Valuation.ne_zero_iff _).mpr hg) hgh (by rw [S.real2, S.real2])


theorem false_of_restriction_and_log_approx {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (b : Fin 4 → F) (X : Γ) (d : S.Dir) (κ : K) (hb : NondegenerateSolution D b) (hX : secondaryOrder X = 0)
    (hem : firstPairMaxRatio S.projectedUnitValuation b < 1) (h23 : S.projectedUnitValuation (b 2) = S.projectedUnitValuation (b 3))
    (hl : S.projectedUnitValuation (lam D b - algebraMap K F κ) < S.projectedUnitValuation (algebraMap K F κ))
    (hg : S.projectedUnitValuation (D (octicDifference b / b 3 ^ 8) / (octicDifference b / b 3 ^ 8) - algebraMap K F (8 * κ)) <
      S.projectedUnitValuation (algebraMap K F (8 * κ)))
    (hres : IsLogDerivativeCompatible S d) (hd : S.w d (scaledLambdaSquare D b) = X ∨ secondaryOrder (normalizedOcticDifference (S.w d) b) = 0) : False := by
  have hcz : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hNonzero := hb.ne
  obtain ⟨c, -, hc⟩ := hres
  have hRatioNe : b 1 / b 3 ≠ 0 := div_ne_zero (hNonzero 1) (hNonzero 3)
  have hUnitBNe : octicDifference b ≠ 0 := sub_ne_zero.mpr hb.off.1
  have hUnitQuotNe : octicDifference b / b 3 ^ 8 ≠ 0 := div_ne_zero hUnitBNe (pow_ne_zero _ (hNonzero 3))
  have hLogDerivRatio : D (b 1 / b 3) / (b 1 / b 3) = lam D b := by
    simp only [lam, derivativeBracket, Derivation.leibniz_div, smul_eq_mul]
    field_simp
  have hκ : S.projectedUnitValuation (algebraMap K F κ) ≠ 0 := (lt_of_le_of_lt zero_le hl).ne'
  have hMulLe33 : S.projectedUnitValuation (algebraMap K F (8 * κ)) = S.projectedUnitValuation 4 * S.projectedUnitValuation 2 * S.projectedUnitValuation (algebraMap K F κ) := by
    rw [map_mul, map_ofNat, show (8 : F) = 4 * 2 by norm_num, Valuation.map_mul,
      Valuation.map_mul]
  have h4 : S.projectedUnitValuation 4 ≠ 0 := (Valuation.ne_zero_iff _).mpr (by norm_num)
  have hwEightKappaNeZero : S.projectedUnitValuation (algebraMap K F (8 * κ)) ≠ 0 := by
    rw [hMulLe33]
    exact mul_ne_zero (mul_ne_zero h4 ((Valuation.ne_zero_iff _).mpr two_ne_zero)) hκ
  have hm := (hc (b 1 / b 3) hRatioNe).2 κ (by rw [hLogDerivRatio]; exact hl)
  have hG := (hc (octicDifference b / b 3 ^ 8) hUnitQuotNe).2 (8 * κ) hg
  rcases hd with hd | hd
  · have hDirLt2 := direction_lt_of_base_lt2 S d hl
    have hLamEqKappa : S.w d (lam D b) = S.w d (algebraMap K F κ) := by
      have e := Valuation.map_add_eq_of_lt_left (S.w d) hDirLt2
      rwa [add_sub_cancel] at e
    have hLamNe : lam D b ≠ 0 := by
      intro h0
      rw [h0, zero_sub, Valuation.map_neg] at hl
      exact lt_irrefl _ hl
    have hOrderTwoZero : secondaryOrder (S.w d 2) = 0 := by
      have e := S.const d 2
      rwa [map_ofNat] at e
    have hFormula15 : scaledLambdaSquare D b = lam D b ^ 2 * (octicDifference b / b 3 ^ 8) / (2 * (b 1 / b 3) ^ 4) := by
      have := hNonzero 1
      have := hNonzero 3
      unfold scaledLambdaSquare
      field_simp
    have nz : ∀ g : F, g ≠ 0 → S.w d g ≠ 0 := fun g hg => (Valuation.ne_zero_iff _).mpr hg
    have hOrderZero13 : secondaryOrder (S.w d (scaledLambdaSquare D b)) = 2 * secondaryOrder (S.w d (lam D b)) + secondaryOrder (S.w d (octicDifference b / b 3 ^ 8)) -
        (secondaryOrder (S.w d 2) + 4 * secondaryOrder (S.w d (b 1 / b 3))) := by
      rw [hFormula15, map_div₀, map_mul, map_mul, map_pow, map_pow,
        valuation_order_div5 (mul_ne_zero (pow_ne_zero _ (nz _ hLamNe)) (nz _ hUnitQuotNe))
          (mul_ne_zero (nz _ two_ne_zero) (pow_ne_zero _ (nz _ hRatioNe))),
        valuation_order_mul5 (pow_ne_zero _ (nz _ hLamNe)) (nz _ hUnitQuotNe),
        valuation_order_mul5 (nz _ two_ne_zero) (pow_ne_zero _ (nz _ hRatioNe)),
        valuation_order_pow4 (nz _ hLamNe), valuation_order_pow4 (nz _ hRatioNe)]
      push_cast
      ring
    rw [hd, hX, hLamEqKappa, S.const d κ, hOrderTwoZero] at hOrderZero13
    have hOrderQuot : secondaryOrder (S.w d (octicDifference b / b 3 ^ 8)) = 4 * secondaryOrder (S.w d (b 1 / b 3)) := by linarith
    rw [hOrderQuot, hMulLe33] at hG
    push_cast at hG
    rw [mul_assoc, Valuation.map_mul, hm] at hG
    rw [mul_right_comm (S.projectedUnitValuation 4)] at hG
    have h2 : S.projectedUnitValuation 2 = 1 :=
      mul_left_cancel₀ (mul_ne_zero h4 hκ) (hG.symm.trans (mul_one _).symm)
    have hs := S.small
    rw [Nat.cast_ofNat, h2] at hs
    exact lt_irrefl _ hs
  · have hpos : 0 < maxCoordValuation S.projectedUnitValuation b := lt_of_lt_of_le
      (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hNonzero 3)))
      (Finset.le_sup (f := fun i => S.projectedUnitValuation (b i)) (Finset.mem_univ 3))
    have hMaxLt4 : max (S.projectedUnitValuation (b 0)) (S.projectedUnitValuation (b 1)) < maxCoordValuation S.projectedUnitValuation b := by
      have e := hem
      unfold firstPairMaxRatio at e
      rwa [div_lt_one₀ hpos] at e
    have hMaxEqLast : maxCoordValuation S.projectedUnitValuation b = S.projectedUnitValuation (b 3) := by
      obtain ⟨i, -, hi⟩ :=
        Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => S.projectedUnitValuation (b i)
      have hi' : maxCoordValuation S.projectedUnitValuation b = S.projectedUnitValuation (b i) := hi
      fin_cases i
      · exact absurd hi' (ne_of_gt (lt_of_le_of_lt (le_max_left _ _) hMaxLt4))
      · exact absurd hi' (ne_of_gt (lt_of_le_of_lt (le_max_right _ _) hMaxLt4))
      · exact hi'.trans h23
      · exact hi'
    rw [hMaxEqLast] at hMaxLt4
    have h0 : S.projectedUnitValuation (b 0) < S.projectedUnitValuation (b 3) := lt_of_le_of_lt (le_max_left _ _) hMaxLt4
    have h1 : S.projectedUnitValuation (b 1) < S.projectedUnitValuation (b 3) := lt_of_le_of_lt (le_max_right _ _) hMaxLt4
    have hbe : S.projectedUnitValuation (octicDifference b) < S.projectedUnitValuation (b 3 ^ 8) := by
      unfold octicDifference
      refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
      · rw [map_pow, map_pow]
        exact pow_lt_pow_left₀ h0 zero_le (by norm_num)
      · rw [map_pow, map_pow]
        exact pow_lt_pow_left₀ h1 zero_le (by norm_num)
    have hDirLt := direction_lt_of_base_lt2 S d hbe
    have hThirdLeLast : S.w d (b 2) ≤ S.w d (b 3) := by
      have e : b 2 ^ 8 = b 3 ^ 8 + octicDifference b := by
        unfold octicDifference
        linear_combination -hb.eq
      have hPowEq : S.w d (b 2) ^ 8 = S.w d (b 3) ^ 8 := by
        rw [← map_pow, ← map_pow, e, Valuation.map_add_eq_of_lt_left _ hDirLt]
      by_contra hlt
      replace hlt := lt_of_not_ge hlt
      exact (pow_lt_pow_left₀ hlt zero_le (by norm_num : (8 : ℕ) ≠ 0)).ne' hPowEq
    have hDirMaxEqLast : maxCoordValuation (S.w d) b = S.w d (b 3) := by
      refine le_antisymm (Finset.sup_le fun i _ => ?_)
        (Finset.le_sup (f := fun i => S.w d (b i)) (Finset.mem_univ 3))
      fin_cases i
      · exact (direction_lt_of_base_lt2 S d h0).le
      · exact (direction_lt_of_base_lt2 S d h1).le
      · exact hThirdLeLast
      · exact le_rfl
    have hnb : normalizedOcticDifference (S.w d) b = S.w d (octicDifference b / b 3 ^ 8) := by
      unfold normalizedOcticDifference
      rw [hDirMaxEqLast, map_div₀, map_pow]
    rw [hnb] at hd
    rw [hd, Int.cast_zero, zero_mul, map_zero] at hG
    exact hwEightKappaNeZero hG.symm

theorem lt_iff_dim_order {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    γ < γ' ↔ size2 γ < size2 γ' ∨ (size2 γ = size2 γ' ∧ secondaryOrder γ' < secondaryOrder γ) := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨u', rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [size2, secondaryOrder, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, WithZero.coe_lt_coe]
  rw [← Multiplicative.toAdd_lt, Prod.Lex.lt_iff]
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, by omega⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, by omega⟩

theorem dim_order_mul5 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    size2 (γ * γ') = size2 γ + size2 γ' ∧ secondaryOrder (γ * γ') = secondaryOrder γ + secondaryOrder γ' := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨u', rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  rw [← WithZero.coe_mul]
  simp only [size2, secondaryOrder, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul]
  constructor
  · rfl
  · show -((ofLex (Multiplicative.toAdd u)).2 + (ofLex (Multiplicative.toAdd u')).2) = _
    ring

theorem eq_of_nonzero_dim_order_eq {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (h1 : size2 γ = size2 γ')
    (h2 : secondaryOrder γ = secondaryOrder γ') : γ = γ' := by
  rcases lt_trichotomy γ γ' with h3 | h3 | h3
  · rcases (lt_iff_dim_order h h').mp h3 with h4 | ⟨-, h4⟩ <;> [linarith; omega]
  · exact h3
  · rcases (lt_iff_dim_order h' h).mp h3 with h4 | ⟨-, h4⟩ <;> [linarith; omega]

def eraseOrder : Γ →*₀ Γ :=
  WithZero.map'
    { toFun := fun x => Multiplicative.ofAdd (toLex ((ofLex (Multiplicative.toAdd x)).1, (0 : ℤ)))
      map_one' := rfl
      map_mul' := fun x y => by
        show Multiplicative.ofAdd (toLex (_, (0 : ℤ))) =
          Multiplicative.ofAdd (toLex (_ + _, 0 + 0))
        simp <;> rfl }

theorem erase_order_coe (x : Multiplicative (ℝ ×ₗ ℤ)) :
    eraseOrder (x : Γ) =
      ((Multiplicative.ofAdd (toLex ((ofLex (Multiplicative.toAdd x)).1, (0 : ℤ))) :
        Multiplicative (ℝ ×ₗ ℤ)) : Γ) :=
  rfl

theorem erase_order_monotone : Monotone eraseOrder := by
  intro γ γ' h
  rcases eq_or_ne γ 0 with rfl | h0
  · simp
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  obtain ⟨u', rfl⟩ := WithZero.ne_zero_iff_exists.mp (ne_bot_of_le_ne_bot h0 h)
  rw [erase_order_coe, erase_order_coe, WithZero.coe_le_coe]
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff] at h
  rw [← Multiplicative.toAdd_le, toAdd_ofAdd, toAdd_ofAdd, Prod.Lex.le_iff]
  simp only [ofLex_toLex]
  rcases h with h | ⟨h, -⟩
  · exact Or.inl h
  · exact Or.inr ⟨h, le_rfl⟩

theorem erase_order_dim_and_order (γ : Γ) :
    size2 (eraseOrder γ) = size2 γ ∧ secondaryOrder (eraseOrder γ) = 0 := by
  rcases eq_or_ne γ 0 with rfl | h0
  · simp [size2, secondaryOrder]
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  rw [erase_order_coe]
  simp [size2, secondaryOrder]

theorem compare_erase_order_iff {γ : Γ} (h : γ ≠ 0) :
    (γ < eraseOrder γ ↔ 0 < secondaryOrder γ) ∧ (eraseOrder γ < γ ↔ secondaryOrder γ < 0) ∧
      (eraseOrder γ = γ ↔ secondaryOrder γ = 0) := by
  have h' : eraseOrder γ ≠ 0 := by
    obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
    rw [erase_order_coe]; exact WithZero.coe_ne_zero
  obtain ⟨h1, h2⟩ := erase_order_dim_and_order γ
  refine ⟨?_, ?_, ?_⟩
  · rw [lt_iff_dim_order h h', h1, h2]; constructor
    · rintro (h | ⟨-, h⟩) <;> [exact absurd h (lt_irrefl _); exact h]
    · intro h; exact Or.inr ⟨rfl, h⟩
  · rw [lt_iff_dim_order h' h, h1, h2]; constructor
    · rintro (h | ⟨-, h⟩) <;> [exact absurd h (lt_irrefl _); exact h]
    · intro h; exact Or.inr ⟨rfl, h⟩
  · constructor
    · intro e; rw [← e, h2]
    · intro e; exact eq_of_nonzero_dim_order_eq h' h h1 (h2.trans e.symm)


theorem erase_order_ne_zero {γ : Γ} (h : γ ≠ 0) : eraseOrder γ ≠ 0 := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  rw [erase_order_coe]; exact WithZero.coe_ne_zero

theorem erase_order_coordinate_max {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    eraseOrder (maxCoordValuation w b) = maxCoordValuation (w.map eraseOrder erase_order_monotone) b := by
  unfold maxCoordValuation
  rw [Finset.comp_sup_eq_sup_comp_of_is_total _ erase_order_monotone (by simp)]
  rfl

theorem erase_order_block_ratios {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    eraseOrder (firstPairMaxRatio w b) = firstPairMaxRatio (w.map eraseOrder erase_order_monotone) b ∧
    eraseOrder (pairMaxRatio w b) = pairMaxRatio (w.map eraseOrder erase_order_monotone) b ∧
    eraseOrder (normalizedOcticDifference w b) = normalizedOcticDifference (w.map eraseOrder erase_order_monotone) b := by
  refine ⟨?_, ?_, ?_⟩
  · unfold firstPairMaxRatio
    rw [map_div₀, erase_order_coordinate_max, Monotone.map_max erase_order_monotone]
    rfl
  · unfold pairMaxRatio
    rw [map_div₀, erase_order_coordinate_max, Monotone.map_min erase_order_monotone,
      Monotone.map_max erase_order_monotone, Monotone.map_max erase_order_monotone]
    rfl
  · unfold normalizedOcticDifference
    rw [map_div₀, map_pow, erase_order_coordinate_max]
    rfl

theorem erase_order_valuations_eq_base {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) :
    S.projectedUnitValuation.map eraseOrder erase_order_monotone = S.projectedUnitValuation ∧
      (S.w d).map eraseOrder erase_order_monotone = S.projectedUnitValuation := by
  have h0 : ∀ g, eraseOrder (S.projectedUnitValuation g) = S.projectedUnitValuation g := by
    intro g
    rcases eq_or_ne g 0 with rfl | hg
    · simp
    exact (compare_erase_order_iff ((Valuation.ne_zero_iff _).mpr hg)).2.2.mpr (S.real2 g)
  refine ⟨Valuation.ext fun g => h0 g, Valuation.ext fun g => ?_⟩
  rw [Valuation.map_apply, ← h0 g]
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  have ha := (Valuation.ne_zero_iff (S.w d)).mpr hg
  have hb := (Valuation.ne_zero_iff S.projectedUnitValuation).mpr hg
  exact eq_of_nonzero_dim_order_eq (erase_order_ne_zero ha) (erase_order_ne_zero hb)
    (by rw [(erase_order_dim_and_order _).1, (erase_order_dim_and_order _).1, S.size])
    (by rw [(erase_order_dim_and_order _).2, (erase_order_dim_and_order _).2])

theorem pair_ratio_le_one {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    firstPairMaxRatio w b ≤ 1 := by
  unfold firstPairMaxRatio
  rcases eq_or_ne (maxCoordValuation w b) 0 with h | h
  · rw [h, div_zero]; exact zero_le_one
  rw [div_le_one₀ (zero_lt_iff.mpr h)]
  exact max_le (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0))
    (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 1))

theorem base_eq_of_direction_order_zero {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (g : F) (X : Γ) (hX : X ≠ 0) (hOrderZero13 : secondaryOrder X = 0) (d : S.Dir) (h : S.w d g = X) :
    S.projectedUnitValuation g = X := by
  have hg : g ≠ 0 := by rintro rfl; simp at h; exact hX h.symm
  exact eq_of_nonzero_dim_order_eq ((Valuation.ne_zero_iff _).mpr hg) hX (by rw [← h, S.size])
    (by rw [S.real2, hOrderZero13])

theorem controlled_approx_of_base {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (b : Fin 4 → F) (hb : ∀ k, b k ≠ 0) (h : LocalConfiguration S.projectedUnitValuation b) (d : S.Dir) :
    LocalConfiguration (S.w d) b := by
  unfold LocalConfiguration at *
  by_contra hc
  have h1 := erase_order_monotone (not_lt.mp hc)
  rw [map_mul, map_pow, (erase_order_block_ratios _ _).2.1, (erase_order_block_ratios _ _).2.2,
    ← Valuation.map_apply eraseOrder erase_order_monotone (S.w d),
    (erase_order_valuations_eq_base S d).2] at h1
  exact absurd h (not_lt.mpr h1)


theorem coordinate_max_four_entries {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    maxCoordValuation w b = max (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) := by
  unfold maxCoordValuation
  rw [show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide]
  simp [Finset.sup_insert, max_assoc]

theorem pair_ratio_one_of_min_ratio_one {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (h : pairMaxRatio w b = 1) : firstPairMaxRatio w b = 1 := by
  refine le_antisymm (pair_ratio_le_one w b) ?_
  rw [← h]
  unfold pairMaxRatio firstPairMaxRatio
  rw [div_eq_mul_inv, div_eq_mul_inv]
  first | (gcongr; exact min_le_left _ _) | gcongr

theorem not_both_pair_ratios_lt_one {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : b 0 ≠ 0) (h1 : firstPairMaxRatio w b < 1) (h2 : firstPairMaxRatio w (swapPairs3 b) < 1) : False := by
  have hN : maxCoordValuation w (swapPairs3 b) = maxCoordValuation w b := by
    rw [coordinate_max_four_entries, coordinate_max_four_entries]
    simp only [swapPairs3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three]
    exact max_comm _ _
  unfold firstPairMaxRatio at h1 h2
  rw [hN] at h2
  have h : maxCoordValuation w b ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr hb))
    (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0)))
  rw [div_lt_one₀ (zero_lt_iff.mpr h)] at h1 h2
  have h3 := coordinate_max_four_entries w b
  simp only [swapPairs3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three] at h2
  rcases max_choice (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) with h4 | h4
  · rw [h4] at h3; exact absurd h3 h1.ne'
  · rw [h4] at h3; exact absurd h3 h2.ne'

theorem order_pos_of_pair_ratio_drop {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (b : Fin 4 → F) (d : S.Dir) (h1 : firstPairMaxRatio S.projectedUnitValuation b = 1) (h : firstPairMaxRatio (S.w d) b < 1) :
    0 < secondaryOrder (firstPairMaxRatio (S.w d) b) := by
  have hr : eraseOrder (firstPairMaxRatio (S.w d) b) = 1 := by
    rw [(erase_order_block_ratios _ _).1, (erase_order_valuations_eq_base S d).2, h1]
  have h0 : firstPairMaxRatio (S.w d) b ≠ 0 := by
    intro h0; rw [h0, map_zero] at hr; exact zero_ne_one hr
  exact (compare_erase_order_iff h0).1.mp (hr ▸ h)

theorem opposite_blocks_positive_directions (hI : FlatApproximationBounds) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] {D : Derivation K F F} (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K)
    (hz : z ^ 8 = -1) (i : Fin 3) (X L : Γ)
    (hMatched10 : ∀ s, NondegenerateSolution D (homogeneous_vanish_of_generic s (reorderCoordinates (algebraMap K F z) i a)))
    (hFlatNorm : ∀ s, Flat S (homogeneous_vanish_of_generic s (reorderCoordinates (algebraMap K F z) i a)) X ∧
      normalizedField S (homogeneous_vanish_of_generic s (reorderCoordinates (algebraMap K F z) i a)) L)
    (hlt : X < S.projectedUnitValuation 2 * L ^ 2)
    (hSymm18 : ∀ s, HasNonconstantReduction S (homogeneous_vanish_of_generic s (reorderCoordinates (algebraMap K F z) i a)) ∧
      pairMaxRatio S.projectedUnitValuation (homogeneous_vanish_of_generic s (reorderCoordinates (algebraMap K F z) i a)) = 1) :
    ∃ d1 d2 : S.Dir, d1 ≠ d2 ∧ 0 < secondaryOrder (firstPairMaxRatio (S.w d1) (homogeneous_vanish_of_generic false (reorderCoordinates (algebraMap K F z) i a))) ∧
      0 < secondaryOrder (firstPairMaxRatio (S.w d2) (homogeneous_vanish_of_generic true (reorderCoordinates (algebraMap K F z) i a))) ∧
      ∀ s, LocalConfiguration S.projectedUnitValuation (homogeneous_vanish_of_generic s (reorderCoordinates (algebraMap K F z) i a)) := by
  have hIn := fun s => (hI K F D S _ z X hz (hMatched10 s) L (hFlatNorm s).1 (hFlatNorm s).2).2 hlt (hSymm18 s).2
  obtain ⟨-, ⟨d1, h1⟩, ⟨d2, h2⟩⟩ := (hIn false).2 (hSymm18 false).1
  have he : swapPairs3 (homogeneous_vanish_of_generic false (reorderCoordinates (algebraMap K F z) i a)) =
      homogeneous_vanish_of_generic true (reorderCoordinates (algebraMap K F z) i a) := by simp [homogeneous_vanish_of_generic]
  rw [he] at h2
  refine ⟨d1, d2, ?_, order_pos_of_pair_ratio_drop S _ d1 (pair_ratio_one_of_min_ratio_one _ _ (hSymm18 false).2) h1,
    order_pos_of_pair_ratio_drop S _ d2 (pair_ratio_one_of_min_ratio_one _ _ (hSymm18 true).2) h2, fun s => (hIn s).1⟩
  intro hDirNe
  rw [hDirNe] at h1
  rw [← he] at h2
  exact not_both_pair_ratios_lt_one _ _ ((hMatched10 false).ne 0) h1 h2


theorem zpow_prod_mem_bounded_products {F : Type} [Field F] (L : List F) {n : ℕ} (x : Fin n → F)
    (hx : ∀ j, x j ∈ L) (hNonzero : ∀ j, x j ≠ 0) (k : Fin n → ℤ) (N : ℕ) (hN : ∑ j, |k j| ≤ N) :
    ∏ j, x j ^ k j ∈ boundedLaurentProducts N L := by
  choose idx hidx using fun j => List.mem_iff_get.mp (hx j)
  have key : ∀ (c : F) (s : Finset (Fin n)), (∀ j ∈ s, x j = c) →
      ∏ j ∈ s, x j ^ k j = c ^ ∑ j ∈ s, k j := by
    intro c s
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      intro h
      have hjc := h j (Finset.mem_insert_self j s)
      rw [Finset.prod_insert hj, Finset.sum_insert hj,
        ih (fun j' hj' => h j' (Finset.mem_insert_of_mem hj')), hjc, zpow_add₀ (hjc ▸ hNonzero j)]
  refine ⟨fun i => ∑ j with idx j = i, k j, fun i => ?_, ?_⟩
  · calc |∑ j with idx j = i, k j| ≤ ∑ j with idx j = i, |k j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, |k j| := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => abs_nonneg _)
      _ ≤ N := hN
  · rw [← Finset.prod_fiberwise Finset.univ idx (fun j => x j ^ k j)]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hc : ∀ j ∈ Finset.univ.filter (fun j => idx j = i), x j = L.get i := by
      intro j hj
      rw [← hidx j, (Finset.mem_filter.mp hj).2]
    exact key _ _ hc


theorem eighth_pow_neg_one_value_one {F : Type} [Field F] (v : Valuation F Γ) (ζ : F) (hζ : ζ ^ 8 = -1) :
    v ζ = 1 := by
  have hMulLe33 : v ζ ^ 8 = 1 := by rw [← Valuation.map_pow, hζ, Valuation.map_neg, Valuation.map_one]
  rcases lt_trichotomy (v ζ) 1 with h | h | h
  · exact absurd hMulLe33 (pow_lt_one₀ zero_le h (by norm_num)).ne
  · exact h
  · exact absurd hMulLe33 (one_lt_pow₀ h (by norm_num)).ne'

theorem exists_block_value_witness {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hZetaConst2 : D ζ = 0)
    (ha : NondegenerateSolution D a) (δ : F → F) (q : Fin 3 × Bool) (hq : NondegenerateSolution D (selectedColumn a ζ q)) :
    ∃ g ∈ pairing_radical_bound D δ a ζ, ∀ v : Valuation F Γ, v (scaledLambdaSquare D (selectedColumn a ζ q)) = v g := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hWitness := fun v => eighth_pow_neg_one_value_one v ζ hζ
  have hZetaNe : ζ ≠ 0 := by rintro rfl; norm_num at hζ
  obtain ⟨m, n, p, r, c, c1, thirdScalar, hmn, hDigitLe4, h1, h3, hc⟩ : ∃ (m n p r : Fin 4) (c c1 thirdScalar : F), m ≠ n ∧
      derivativeBracket D (selectedColumn a ζ q) 3 1 = c * derivativeBracket D a m n ∧ selectedColumn a ζ q 1 = c1 * a p ∧ selectedColumn a ζ q 3 = thirdScalar * a r ∧
      ∀ v : Valuation F Γ, v c = 1 ∧ v c1 = 1 ∧ v thirdScalar = 1 := by
    obtain ⟨i, s⟩ := q
    fin_cases i <;> cases s
    · exact ⟨3, 1, 1, 3, 1, 1, 1, by decide, by simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates], by simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates],
        by simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates], fun v => by simp⟩
    · exact ⟨1, 3, 3, 1, 1, 1, 1, by decide, by simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, derivativeBracket],
        by simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3], by simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3], fun v => by simp⟩
    · exact ⟨3, 2, 2, 3, 1, 1, 1, by decide, by simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, derivativeBracket],
        by simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates], by simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates], fun v => by simp⟩
    · exact ⟨2, 3, 3, 2, 1, 1, 1, by decide, by simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, derivativeBracket],
        by simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3], by simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3], fun v => by simp⟩
    · refine ⟨1, 3, 3, 1, ζ ^ 2, ζ, ζ, by decide, ?_, by simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates],
        by simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates], fun v => by simp [hWitness v]⟩
      simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, derivativeBracket, Derivation.leibniz, hZetaConst2]
      ring
    · refine ⟨3, 1, 1, 3, ζ ^ 2, ζ, ζ, by decide, ?_, by simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3],
        by simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3], fun v => by simp [hWitness v]⟩
      simp [selectedColumn, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3, derivativeBracket, Derivation.leibniz, hZetaConst2]
      ring
  have hbe : octicDifference (selectedColumn a ζ q) ≠ 0 := sub_ne_zero.mpr hq.off.1
  have hmem : ∀ j, ![2, a p, a r, derivativeBracket D a m n, octicDifference (selectedColumn a ζ q)] j ∈ comparisonList D δ a ζ := by
    intro j
    fin_cases j
    · simp [comparisonList]
    · simp [comparisonList]
      fin_cases p <;> simp
    · simp [comparisonList]
      fin_cases r <;> simp
    · simp only [comparisonList, List.mem_cons, List.mem_append, List.mem_ofFn, List.mem_flatMap,
        List.mem_finRange, true_and]
      simp
    · obtain ⟨i, s⟩ := q
      simp [comparisonList]
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, if s then 2 else 0, Or.inl ?_⟩)))))
      cases s <;> simp [selectedColumn, homogeneous_vanish_of_generic, kleinFourPermute]
  have hNonzero : ∀ j, ![2, a p, a r, derivativeBracket D a m n, octicDifference (selectedColumn a ζ q)] j ≠ 0 := by
    intro j
    fin_cases j <;> simp [ha.ne, ha.exists_nondegenerate_index m n hmn, hbe]
  refine ⟨∏ j, ![2, a p, a r, derivativeBracket D a m n, octicDifference (selectedColumn a ζ q)] j ^ ![(-1 : ℤ), -6, -6, 2, 1] j,
    zpow_prod_mem_bounded_products _ _ hmem hNonzero _ 200 (by simp [Fin.sum_univ_five]), fun v => ?_⟩
  obtain ⟨hc0, hc1, hc3⟩ := hc v
  have hn1 : c1 ≠ 0 := by rintro rfl; rw [map_zero] at hc1; exact zero_ne_one hc1
  have hn3 : thirdScalar ≠ 0 := by rintro rfl; rw [map_zero] at hc3; exact zero_ne_one hc3
  have hBlockFormula : scaledLambdaSquare D (selectedColumn a ζ q) = c ^ 2 / (c1 ^ 6 * thirdScalar ^ 6) *
      ∏ j, ![2, a p, a r, derivativeBracket D a m n, octicDifference (selectedColumn a ζ q)] j ^ ![(-1 : ℤ), -6, -6, 2, 1] j := by
    unfold scaledLambdaSquare lam
    rw [hDigitLe4, h1, h3]
    have := ha.ne p
    have := ha.ne r
    simp [Fin.prod_univ_five, zpow_neg]
    field_simp
    try ring
  rw [hBlockFormula, map_mul, map_div₀, map_mul, map_pow, map_pow, map_pow, hc0, hc1, hc3]
  simp


theorem pair_ratio_ne_zero {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : ∀ k, b k ≠ 0) : firstPairMaxRatio w b ≠ 0 := by
  unfold firstPairMaxRatio
  have h0 := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hb 0))
  have hm : max (w (b 0)) (w (b 1)) ≠ 0 := ne_of_gt (lt_of_lt_of_le h0 (le_max_left _ _))
  have hn : maxCoordValuation w b ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le h0 (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0)))
  exact div_ne_zero hm hn

theorem block_value_eq_across_edge {K F : Type} [Field K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1)
    (hZetaConst2 : D ζ = 0) (ha : NondegenerateSolution D a) (B : Set F) (C : Complex 2 K F D B fun δ => pairing_radical_bound D δ a ζ)
    (X : Γ) (hX : X ≠ 0) (hOrderZero13 : secondaryOrder X = 0) (q : Fin 3 × Bool) (hq : NondegenerateSolution D (selectedColumn a ζ q)) {x y : C.V}
    {d : (C.S x).Dir} {d' : (C.S y).Dir} (he : C.Edge ⟨x, d⟩ ⟨y, d'⟩)
    (h : (C.S x).w d (scaledLambdaSquare D (selectedColumn a ζ q)) = X) : (C.S y).w d' (scaledLambdaSquare D (selectedColumn a ζ q)) = X := by
  obtain ⟨-, len, -, hE⟩ := C.edge _ _ he
  obtain ⟨g, hg, hWitness⟩ := exists_block_value_witness D a ζ hζ hZetaConst2 ha ((C.S x).δ d) q hq
  obtain ⟨ho, hl, -⟩ := hE g hg
  rw [hWitness] at h ⊢
  have hg0 : g ≠ 0 := by rintro rfl; rw [map_zero] at h; exact hX h.symm
  have hOrderZero : secondaryOrder ((C.S y).w d' g) = 0 := by rw [ho, h, hOrderZero13, neg_zero]
  exact eq_of_nonzero_dim_order_eq ((Valuation.ne_zero_iff _).mpr hg0) hX (by rw [hl, h, hOrderZero13]; simp)
    (by rw [hOrderZero, hOrderZero13])

theorem block_order_and_approx_edge_transport (hM : EquivalentValuationsAgree) {K F : Type} [Field K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1)
    (ha : NondegenerateSolution D a) (B : Set F) (C : Complex 2 K F D B fun δ => pairing_radical_bound D δ a ζ) (X : Γ)
    (hX : X ≠ 0) (hOrderZero13 : secondaryOrder X = 0) (hZetaConst2 : D ζ = 0) (q : Fin 3 × Bool) (hq : NondegenerateSolution D (selectedColumn a ζ q))
    {x y : C.V}
    {d : (C.S x).Dir} {d' : (C.S y).Dir} (he : C.Edge ⟨x, d⟩ ⟨y, d'⟩) :
    secondaryOrder (firstPairMaxRatio ((C.S y).w d') (selectedColumn a ζ q)) = -secondaryOrder (firstPairMaxRatio ((C.S x).w d) (selectedColumn a ζ q)) ∧
      (0 < secondaryOrder (firstPairMaxRatio ((C.S x).w d) (selectedColumn a ζ q)) →
        firstPairMaxRatio (C.S y).projectedUnitValuation (selectedColumn a ζ q) < firstPairMaxRatio (C.S x).projectedUnitValuation (selectedColumn a ζ q)) ∧
      (secondaryOrder (firstPairMaxRatio ((C.S x).w d) (selectedColumn a ζ q)) < 0 →
        firstPairMaxRatio (C.S x).projectedUnitValuation (selectedColumn a ζ q) < firstPairMaxRatio (C.S y).projectedUnitValuation (selectedColumn a ζ q)) ∧
      (LocalConfiguration ((C.S x).w d) (selectedColumn a ζ q) → LocalConfiguration ((C.S y).w d') (selectedColumn a ζ q)) ∧
      ((C.S x).w d (scaledLambdaSquare D (selectedColumn a ζ q)) = X → (C.S y).w d' (scaledLambdaSquare D (selectedColumn a ζ q)) = X) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨-, len, hlen, hE⟩ := C.edge _ _ he
  have hT : ∀ g ∈ pairing_radical_bound D ((C.S x).δ d) a ζ, ((C.S x).w d g ≤ 1 ↔ (C.S y).w d' g ≤ 1) :=
    fun g hg => (hE g hg).2.2
  obtain ⟨-, hq'⟩ := hM K F D ((C.S x).w d) ((C.S y).w d') ((C.S x).δ d) a ζ hζ ha hT
  obtain ⟨-, hqProp, hf⟩ := hq' q
  obtain ⟨g, hg, h1, h2⟩ := hf _ (Set.mem_insert _ _)
  beta_reduce at h1 h2
  have hgMem : g ∈ pairing_radical_bound D ((C.S x).δ d) a ζ := by
    obtain ⟨e, hEdgeMem, rfl⟩ := hg
    exact ⟨e, fun k => (hEdgeMem k).trans (by norm_num), rfl⟩
  obtain ⟨ho, hl, -⟩ := hE g hgMem
  have hEraseX : firstPairMaxRatio (C.S x).projectedUnitValuation (selectedColumn a ζ q) = eraseOrder (firstPairMaxRatio ((C.S x).w d) (selectedColumn a ζ q)) := by
    rw [(erase_order_block_ratios _ _).1, (erase_order_valuations_eq_base _ d).2]
  have hEraseY : firstPairMaxRatio (C.S y).projectedUnitValuation (selectedColumn a ζ q) = eraseOrder (firstPairMaxRatio ((C.S y).w d') (selectedColumn a ζ q)) := by
    rw [(erase_order_block_ratios _ _).1, (erase_order_valuations_eq_base _ d').2]
  have hEraseNeX := erase_order_ne_zero (pair_ratio_ne_zero ((C.S x).w d) _ hq.ne)
  have ny := erase_order_ne_zero (pair_ratio_ne_zero ((C.S y).w d') _ hq.ne)
  have hlg : size2 (eraseOrder (firstPairMaxRatio ((C.S y).w d') (selectedColumn a ζ q))) =
      size2 (eraseOrder (firstPairMaxRatio ((C.S x).w d) (selectedColumn a ζ q))) -
        len * secondaryOrder (firstPairMaxRatio ((C.S x).w d) (selectedColumn a ζ q)) := by
    rw [(erase_order_dim_and_order _).1, (erase_order_dim_and_order _).1, h1, h2, hl]
  refine ⟨by rw [h1, h2, ho], fun hp => ?_, fun hn => ?_, hqProp.mp,
    block_value_eq_across_edge D a ζ hζ hZetaConst2 ha B C X hX hOrderZero13 q hq he⟩
  · rw [hEraseX, hEraseY, lt_iff_dim_order ny hEraseNeX]
    left
    rw [hlg]
    have : (0 : ℝ) < len * secondaryOrder (firstPairMaxRatio ((C.S x).w d) (selectedColumn a ζ q)) := mul_pos hlen (by exact_mod_cast hp)
    linarith
  · rw [hEraseX, hEraseY, lt_iff_dim_order hEraseNeX ny]
    left
    rw [hlg]
    have : len * secondaryOrder (firstPairMaxRatio ((C.S x).w d) (selectedColumn a ζ q)) < 0 :=
      mul_neg_of_pos_of_neg hlen (by exact_mod_cast hn)
    linarith


theorem pair_ratio_eq_coord_quotient {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (hb : ∀ k, b k ≠ 0) (h4 : w 4 ≤ 1)
    (hN : LocalConfiguration w b) (hem : firstPairMaxRatio w b < 1) : firstPairMaxRatio w b = w (b 0 / b 3) := by
  have h0 := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hb 0))
  have hA := coordinate_max_four_entries w b
  have hn : maxCoordValuation w b ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le h0 (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0)))
  have hlt : max (w (b 0)) (w (b 1)) < maxCoordValuation w b := by
    unfold firstPairMaxRatio at hem; rwa [div_lt_one₀ (zero_lt_iff.mpr hn)] at hem
  have h23 : maxCoordValuation w b = max (w (b 2)) (w (b 3)) := by
    rcases max_choice (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) with h | h
    · rw [h] at hA; exact absurd hA hlt.ne'
    · rw [h] at hA; exact hA
  have hDegreeEq18 : pairMaxRatio w b = firstPairMaxRatio w b := by
    unfold pairMaxRatio firstPairMaxRatio; rw [min_eq_left (h23 ▸ hlt.le)]
  have hbe : w (octicDifference b) < max (w (b 0)) (w (b 1)) ^ 8 := by
    unfold LocalConfiguration normalizedOcticDifference at hN
    rw [hDegreeEq18] at hN; unfold firstPairMaxRatio at hN
    rw [div_lt_iff₀ (zero_lt_iff.mpr (pow_ne_zero 8 hn)), div_pow, mul_assoc,
      div_mul_cancel₀ _ (pow_ne_zero 8 hn)] at hN
    exact lt_of_lt_of_le hN (mul_le_of_le_one_left zero_le h4)
  have hVal01_2 : w (b 0) = w (b 1) := by
    by_contra hNonzero
    rcases lt_or_gt_of_ne hNonzero with h | h
    · have hMulLe33 : w (b 0 ^ 8) < w (b 1 ^ 8) := by
        rw [Valuation.map_pow, Valuation.map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      have := Valuation.map_sub_eq_of_lt_right w hMulLe33
      unfold octicDifference at hbe; rw [this, Valuation.map_pow, max_eq_right h.le] at hbe
      exact lt_irrefl _ hbe
    · have hMulLe33 : w (b 1 ^ 8) < w (b 0 ^ 8) := by
        rw [Valuation.map_pow, Valuation.map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      have := Valuation.map_sub_eq_of_lt_left w hMulLe33
      unfold octicDifference at hbe; rw [this, Valuation.map_pow, max_eq_left h.le] at hbe
      exact lt_irrefl _ hbe
  have hUnitBDef2 : octicDifference b = b 2 ^ 8 - b 3 ^ 8 := by unfold octicDifference; linear_combination heq
  have hm : max (w (b 0)) (w (b 1)) ^ 8 < maxCoordValuation w b ^ 8 := pow_lt_pow_left₀ hlt zero_le (by norm_num)
  have hThirdEqLast : w (b 2) = w (b 3) := by
    by_contra hNonzero
    rw [hUnitBDef2] at hbe
    rcases lt_or_gt_of_ne hNonzero with h | h
    · have hMulLe33 : w (b 2 ^ 8) < w (b 3 ^ 8) := by
        rw [Valuation.map_pow, Valuation.map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [Valuation.map_sub_eq_of_lt_right w hMulLe33, Valuation.map_pow] at hbe
      rw [h23, max_eq_right h.le] at hm
      exact lt_asymm hbe hm
    · have hMulLe33 : w (b 3 ^ 8) < w (b 2 ^ 8) := by
        rw [Valuation.map_pow, Valuation.map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [Valuation.map_sub_eq_of_lt_left w hMulLe33, Valuation.map_pow] at hbe
      rw [h23, max_eq_left h.le] at hm
      exact lt_asymm hbe hm
  unfold firstPairMaxRatio
  rw [h23, hVal01_2, hThirdEqLast, max_self, max_self, ← hVal01_2, Valuation.map_div]

theorem exists_direction_opposite_order {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (b : Fin 4 → F) (hb : NondegenerateSolution D b) (hN : LocalConfiguration S.projectedUnitValuation b) (hem : firstPairMaxRatio S.projectedUnitValuation b < 1)
    (d : S.Dir) (hd : secondaryOrder (firstPairMaxRatio (S.w d) b) ≠ 0) :
    ∃ d', secondaryOrder (firstPairMaxRatio (S.w d') b) * secondaryOrder (firstPairMaxRatio (S.w d) b) < 0 := by
  have key : ∀ e, firstPairMaxRatio (S.w e) b = S.w e (b 0 / b 3) := by
    intro e
    have hN' := controlled_approx_of_base S b hb.ne hN e
    have hr : eraseOrder (firstPairMaxRatio (S.w e) b) = firstPairMaxRatio S.projectedUnitValuation b := by
      rw [(erase_order_block_ratios _ _).1, (erase_order_valuations_eq_base S e).2]
    have hMaxLt4 : firstPairMaxRatio (S.w e) b < 1 := by
      by_contra hc
      have := erase_order_monotone (not_lt.mp hc)
      rw [map_one, hr] at this
      exact absurd hem (not_lt.mpr this)
    have h2 : S.w e 2 < 1 := by
      by_contra hc
      have := erase_order_monotone (not_lt.mp hc)
      rw [map_one, ← Valuation.map_apply eraseOrder erase_order_monotone (S.w e),
        (erase_order_valuations_eq_base S e).2] at this
      exact absurd (by simpa using S.small) (not_lt.mpr this)
    have h4 : S.w e 4 ≤ 1 := by
      have : (4 : F) = 2 * 2 := by norm_num
      rw [this, map_mul]; exact mul_le_one' h2.le h2.le
    exact pair_ratio_eq_coord_quotient (S.w e) b hb.eq hb.ne h4 hN' hMaxLt4
  have hs := S.sum (b 0 / b 3)
  have hf : Function.HasFiniteSupport fun e => secondaryOrder (S.w e (b 0 / b 3)) := S.fin _
  simp only [key] at hd ⊢
  by_contra hc
  push Not at hc
  rcases lt_or_gt_of_ne hd with hneg | hpos
  · have hDigitBound4 : ∀ e, 0 ≤ -secondaryOrder (S.w e (b 0 / b 3)) := fun e => by nlinarith [hc e]
    have hf' : Function.HasFiniteSupport fun e => -secondaryOrder (S.w e (b 0   / b 3)) := by
      simpa [Function.HasFiniteSupport] using hf
    have := finsum_pos hDigitBound4 ⟨d, by linarith⟩ hf'
    rw [finsum_neg_distrib, hs] at this
    simp at this
  · have hDigitBound4 : ∀ e, 0 ≤ secondaryOrder (S.w e (b 0 / b 3)) := fun e => by nlinarith [hc e]
    have := finsum_pos hDigitBound4 ⟨d, hpos⟩ hf
    rw [hs] at this
    exact lt_irrefl _ this


theorem direction_ratio_one_of_residue_approx {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (b : Fin 4 → F) (hb : ∀ k, b k ≠ 0) (j : Fin 4) (hj : j = 0 ∨ j = 1)
    (hjm : S.projectedUnitValuation (b j) = maxCoordValuation S.projectedUnitValuation b)
    (hr : ∀ k, ∃ c : K, S.projectedUnitValuation (b k / b j - algebraMap K F c) < 1) (e : S.Dir) :
    firstPairMaxRatio (S.w e) b = 1 := by
  have hEraseEq : ∀ g, eraseOrder (S.w e g) = S.projectedUnitValuation g := fun g => by
    rw [← Valuation.map_apply eraseOrder erase_order_monotone (S.w e),
      (erase_order_valuations_eq_base S e).2]
  have hbjNe : S.w e (b j) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hb j)
  have hle : ∀ k, S.w e (b k) ≤ S.w e (b j) := by
    intro k
    obtain ⟨c, hc⟩ := hr k
    have hr' : S.w e (b k / b j - algebraMap K F c) < 1 := by
      by_contra h
      have := erase_order_monotone (not_lt.mp h)
      rw [map_one, hEraseEq] at this
      exact absurd hc (not_lt.mpr this)
    have hkj : S.projectedUnitValuation (b k / b j) ≤ 1 := by
      rw [Valuation.map_div, div_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hb j))),
        hjm]
      exact Finset.le_sup (f := fun i => S.projectedUnitValuation (b i)) (Finset.mem_univ k)
    have hc1 : S.projectedUnitValuation (algebraMap K F c) ≤ 1 := by
      by_contra h
      have h' := lt_trans hc (not_le.mp h)
      have : b k / b j = algebraMap K F c + (b k / b j - algebraMap K F c) := by ring
      rw [this, Valuation.map_add_eq_of_lt_left _ h'] at hkj
      exact absurd hkj h
    have hce : S.w e (algebraMap K F c) ≤ 1 := by
      rcases eq_or_ne c 0 with rfl | hc0
      · simp
      have hNonzero : S.w e (algebraMap K F c) ≠ 0 :=
        (Valuation.ne_zero_iff _).mpr ((map_ne_zero _).mpr hc0)
      rw [← (compare_erase_order_iff hNonzero).2.2.mpr (S.const e c), hEraseEq]
      exact hc1
    have hq : S.w e (b k / b j) ≤ 1 := by
      have : b k / b j = algebraMap K F c + (b k / b j - algebraMap K F c) := by ring
      rw [this]
      exact le_trans (Valuation.map_add _ _ _) (max_le hce hr'.le)
    rwa [Valuation.map_div, div_le_one₀ (zero_lt_iff.mpr hbjNe)] at hq
  have hn : maxCoordValuation (S.w e) b = S.w e (b j) :=
    le_antisymm (Finset.sup_le fun k _ => hle k)
      (Finset.le_sup (f := fun i => S.w e (b i)) (Finset.mem_univ j))
  have hm : max (S.w e (b 0)) (S.w e (b 1)) = S.w e (b j) := by
    refine le_antisymm (max_le (hle 0) (hle 1)) ?_
    rcases hj with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  unfold firstPairMaxRatio
  rw [hm, hn, div_self hbjNe]

theorem ratio_approx_of_no_label_symmetry {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (a b : Fin 4 → F) (ha : ∀ k, a k ≠ 0) (hSymm18 : ¬ HasNonconstantReduction S a) (π : Fin 4 → Fin 4)
    (hπ : Function.Surjective π) (u : Fin 4 → K) (hu : ∀ k, S.projectedUnitValuation (algebraMap K F (u k)) = 1)
    (hb : ∀ k, b k = algebraMap K F (u k) * a (π k)) (j : Fin 4) (hj : S.projectedUnitValuation (b j) = maxCoordValuation S.projectedUnitValuation b) :
    ∀ k, ∃ c : K, S.projectedUnitValuation (b k / b j - algebraMap K F c) < 1 := by
  have hwb : ∀ k, S.projectedUnitValuation (b k) = S.projectedUnitValuation (a (π k)) := fun k => by rw [hb, map_mul, hu, one_mul]
  have hn : maxCoordValuation S.projectedUnitValuation b = maxCoordValuation S.projectedUnitValuation a := by
    unfold maxCoordValuation
    refine le_antisymm (Finset.sup_le fun k _ => ?_) (Finset.sup_le fun k _ => ?_)
    · rw [hwb]; exact Finset.le_sup (f := fun i => S.projectedUnitValuation (a i)) (Finset.mem_univ _)
    · obtain ⟨k', rfl⟩ := hπ k
      rw [← hwb]; exact Finset.le_sup (f := fun i => S.projectedUnitValuation (b i)) (Finset.mem_univ _)
  have hj' : S.projectedUnitValuation (a (π j)) = maxCoordValuation S.projectedUnitValuation a := by rw [← hwb, hj, hn]
  intro k
  unfold HasNonconstantReduction at hSymm18
  push Not at hSymm18
  obtain ⟨c, hc⟩ := hSymm18 (π j) (π k) hj'
  have hujNe : algebraMap K F (u j) ≠ 0 := by
    intro h; have := hu j; rw [h, map_zero] at this; exact zero_ne_one this
  have huJNeZero : u j ≠ 0 := fun h => hujNe (by rw [h, map_zero])
  refine ⟨u k / u j * c, ?_⟩
  have : b k / b j - algebraMap K F (u k / u j * c) =
      algebraMap K F (u k) / algebraMap K F (u j) * (a (π k) / a (π j) - algebraMap K F c) := by
    rw [hb, hb, map_mul, map_div₀]
    field_simp [ha (π j)]
  rw [this, map_mul, map_div₀, hu, hu, div_one, one_mul]
  exact hc

theorem block_order_zero_of_no_symmetry {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1) (ha : NondegenerateSolution D a) (i : Fin 3)
    (s : Bool) (hSymm18 : ¬ HasNonconstantReduction S a) (h1 : firstPairMaxRatio S.projectedUnitValuation (homogeneous_vanish_of_generic s (reorderCoordinates (algebraMap K F z) i a)) = 1)
    (d : S.Dir) : secondaryOrder (firstPairMaxRatio (S.w d) (homogeneous_vanish_of_generic s (reorderCoordinates (algebraMap K F z) i a))) = 0 := by
  have hzUnit : S.projectedUnitValuation (algebraMap K F z) = 1 := by
    have hMulLe33 : S.projectedUnitValuation (algebraMap K F z) ^ 8 = 1 := by
      rw [← Valuation.map_pow, ← map_pow, hz, map_neg, map_one, Valuation.map_neg,
        Valuation.map_one]
    rcases lt_trichotomy (S.projectedUnitValuation (algebraMap K F z)) 1 with h | h | h
    · exact absurd hMulLe33 (pow_lt_one₀ zero_le h (by norm_num)).ne
    · exact h
    · exact absurd hMulLe33 (one_lt_pow₀ h (by norm_num)).ne'
  set b := homogeneous_vanish_of_generic s (reorderCoordinates (algebraMap K F z) i a) with hPermEq3
  have key : ∃ (π : Fin 4 → Fin 4) (u : Fin 4 → K), Function.Surjective π ∧
      (∀ k, S.projectedUnitValuation (algebraMap K F (u k)) = 1) ∧ ∀ k, b k = algebraMap K F (u k) * a (π k) := by
    fin_cases i <;> cases s
    · exact ⟨![0, 1, 2, 3], ![1, 1, 1, 1], by decide, fun k => by fin_cases k <;> simp,
        fun k => by fin_cases k <;> simp [hPermEq3, homogeneous_vanish_of_generic, reorderCoordinates]⟩
    · exact ⟨![2, 3, 0, 1], ![1, 1, 1, 1], by decide, fun k => by fin_cases k <;> simp,
        fun k => by fin_cases k <;> simp [hPermEq3, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]⟩
    · exact ⟨![0, 2, 1, 3], ![1, 1, 1, 1], by decide, fun k => by fin_cases k <;> simp,
        fun k => by fin_cases k <;> simp [hPermEq3, homogeneous_vanish_of_generic, reorderCoordinates]⟩
    · exact ⟨![1, 3, 0, 2], ![1, 1, 1, 1], by decide, fun k => by fin_cases k <;> simp,
        fun k => by fin_cases k <;> simp [hPermEq3, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]⟩
    · exact ⟨![0, 3, 2, 1], ![1, z, 1, z], by decide, fun k => by fin_cases k <;> simp [hzUnit],
        fun k => by fin_cases k <;> simp [hPermEq3, homogeneous_vanish_of_generic, reorderCoordinates]⟩
    · exact ⟨![2, 1, 0, 3], ![1, z, 1, z], by decide, fun k => by fin_cases k <;> simp [hzUnit],
        fun k => by fin_cases k <;> simp [hPermEq3, homogeneous_vanish_of_generic, reorderCoordinates, swapPairs3]⟩
  obtain ⟨π, u, hπ, hu, hb⟩ := key
  have hbNe : ∀ k, b k ≠ 0 := by
    intro k h
    rw [hb] at h
    rcases mul_eq_zero.mp h with h | h
    · have := hu k; rw [h, map_zero] at this; exact zero_ne_one this
    · exact ha.ne _ h
  have hmax : ∃ j : Fin 4, (j = 0 ∨ j = 1) ∧ S.projectedUnitValuation (b j) = maxCoordValuation S.projectedUnitValuation b := by
    have hn : maxCoordValuation S.projectedUnitValuation b ≠ 0 := ne_of_gt (lt_of_lt_of_le
      (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hbNe 0)))
      (Finset.le_sup (f := fun i => S.projectedUnitValuation (b i)) (Finset.mem_univ 0)))
    have he : max (S.projectedUnitValuation (b 0)) (S.projectedUnitValuation (b 1)) = maxCoordValuation S.projectedUnitValuation b := by
      unfold firstPairMaxRatio at h1; rwa [div_eq_one_iff_eq hn] at h1
    rcases max_choice (S.projectedUnitValuation (b 0)) (S.projectedUnitValuation (b 1)) with h | h
    · exact ⟨0, Or.inl rfl, h ▸ he⟩
    · exact ⟨1, Or.inr rfl, h ▸ he⟩
  obtain ⟨j, hj, hjm⟩ := hmax
  have hem := direction_ratio_one_of_residue_approx S b hbNe j hj hjm
    (ratio_approx_of_no_label_symmetry S a b ha.ne hSymm18 π hπ u hu hb j hjm) d
  rw [hem]
  first | (simp [secondaryOrder]; rfl) | simp [secondaryOrder]

theorem lt_of_eq_mul_fourth_pow_of_lt {X c e e' L : Γ} (hX : X ≠ 0) (h : X = c * e ^ 4 * L ^ 2)
    (he : e < e') :
    X < c * e' ^ 4 * L ^ 2 := by
  have hc : c ≠ 0 := by rintro rfl; simp at h; exact hX h
  have hL : L ≠ 0 := by rintro rfl; simp at h; exact hX h
  rw [h]
  have h4 : e ^ 4 < e' ^ 4 := pow_lt_pow_left₀ he zero_le (by norm_num)
  have hc' : 0 < c := zero_lt_iff.mpr hc
  have hL' : 0 < L ^ 2 := zero_lt_iff.mpr (pow_ne_zero _ hL)
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h4 hc') hL'

theorem lt_mul_fourth_pow_of_le {X c e e' L : Γ} (h : X < c * e ^ 4 * L ^ 2) (he : e ≤ e') :
    X < c * e' ^ 4 * L ^ 2 := lt_of_lt_of_le h (by gcongr)

theorem finite_induction_on_value {V : Type} [Finite V] {β : Type} [LinearOrder β] (f : V → β)
    (P : V → Prop) (h : ∀ x, (∀ y, f y < f x → P y) → P x) : ∀ x, P x := by
  have wf : WellFounded (fun y x : V => f y < f x) := by
    have : IsTrans V (fun y x : V => f y < f x) := ⟨fun _ _ _ h1 h2 => h1.trans h2⟩
    have : Std.Irrefl (fun y x : V => f y < f x) := ⟨fun _ h => lt_irrefl _ h⟩
    exact Finite.wellFounded_of_trans_of_irrefl _
  intro x
  exact wf.induction x h


theorem exists_approx_failure_by_descent {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {B : Set F} {T : (F → F) → Set F} (C : Complex 2 K F D B T) (H : Core C) (a : Fin 4 → F)
    (b : Bool → Fin 4 → F)
    (X L : Γ) (hX : X ≠ 0) (h2 : ∀ x y, (C.S x).projectedUnitValuation 2 = (C.S y).projectedUnitValuation 2)
    (hEdgeSpec2 : ∀ s x y (d : (C.S x).Dir) (d' : (C.S y).Dir), C.Edge ⟨x, d⟩ ⟨y, d'⟩ →
      secondaryOrder (firstPairMaxRatio ((C.S y).w d') (b s)) = -secondaryOrder (firstPairMaxRatio ((C.S x).w d) (b s)) ∧
      (0 < secondaryOrder (firstPairMaxRatio ((C.S x).w d) (b s)) → firstPairMaxRatio (C.S y).projectedUnitValuation (b s) < firstPairMaxRatio (C.S x).projectedUnitValuation (b s)) ∧
      (secondaryOrder (firstPairMaxRatio ((C.S x).w d) (b s)) < 0 → firstPairMaxRatio (C.S x).projectedUnitValuation (b s) < firstPairMaxRatio (C.S y).projectedUnitValuation (b s)) ∧
      (LocalConfiguration ((C.S x).w d) (b s) → LocalConfiguration ((C.S y).w d') (b s)) ∧
      ((C.S x).w d (scaledLambdaSquare D (b s)) = X → (C.S y).w d' (scaledLambdaSquare D (b s)) = X))
    (hEdgeOfPos : ∀ s x (d : (C.S x).Dir), 0 < secondaryOrder (firstPairMaxRatio ((C.S x).w d) (b s)) → ∃ e', C.Edge ⟨x, d⟩ e')
    (hEdgeExists : ∀ s x (d : (C.S x).Dir), LocalConfiguration ((C.S x).w d) (b s) → secondaryOrder (firstPairMaxRatio ((C.S x).w d) (b s)) < 0 →
      ∃ e', C.Edge ⟨x, d⟩ e')
    (hControlAll : ∀ s x, LocalConfiguration (C.S x).projectedUnitValuation (b s) → ∀ d, LocalConfiguration ((C.S x).w d) (b s))
    (hDirChoice : ∀ s x, LocalConfiguration (C.S x).projectedUnitValuation (b s) → firstPairMaxRatio (C.S x).projectedUnitValuation (b s) < 1 → ∀ d,
      secondaryOrder (firstPairMaxRatio ((C.S x).w d) (b s)) ≠ 0 →
        ∃ d', secondaryOrder (firstPairMaxRatio ((C.S x).w d') (b s)) * secondaryOrder (firstPairMaxRatio ((C.S x).w d) (b s)) < 0)
    (hFirstPair2 : ∀ s x, ¬ HasNonconstantReduction (C.S x) a → firstPairMaxRatio (C.S x).projectedUnitValuation (b s) = 1 →
      ∀ d, secondaryOrder (firstPairMaxRatio ((C.S x).w d) (b s)) = 0)
    (hle : ∀ s x, firstPairMaxRatio (C.S x).projectedUnitValuation (b s) ≤ 1)
    (hCompare9 : ∀ s x d0, firstPairMaxRatio (C.S x).projectedUnitValuation (b s) < 1 → ¬ LocalConfiguration (C.S x).projectedUnitValuation (b s) →
      LocalConfiguration ((C.S x).w d0) (b s) →
      X = (C.S x).projectedUnitValuation 2 * firstPairMaxRatio (C.S x).projectedUnitValuation (b s) ^ 4 * L ^ 2 ∧
      ((∃ d, (LocalConfiguration ((C.S x).w d) (b s) ∧ secondaryOrder (firstPairMaxRatio ((C.S x).w d) (b s)) < 0) ∧
          (C.S x).w d (scaledLambdaSquare D (b s)) = X) ∨
        ∃ d d', d ≠ d' ∧ (LocalConfiguration ((C.S x).w d) (b s) ∧ secondaryOrder (firstPairMaxRatio ((C.S x).w d) (b s)) < 0) ∧
          (LocalConfiguration ((C.S x).w d') (b s) ∧ secondaryOrder (firstPairMaxRatio ((C.S x).w d') (b s)) < 0)))
    (hCases12 : ∀ s x, LocalConfiguration (C.S x).projectedUnitValuation (b s) →
      (C.S x).projectedUnitValuation (scaledLambdaSquare D (b s)) < X ∨ ∀ d, (C.S x).w d (scaledLambdaSquare D (b s)) = X)
    (hSumLe11 : ∀ s x, HasNonconstantReduction (C.S x) a → (C.S x).projectedUnitValuation (scaledLambdaSquare D (b s)) < X)
    (hw0 : ∀ s x d, (C.S x).w d (scaledLambdaSquare D (b s)) = X → (C.S x).projectedUnitValuation (scaledLambdaSquare D (b s)) = X)
    (hsplit : ∀ x, HasNonconstantReduction (C.S x) a → ∃ d1 d2 : (C.S x).Dir, d1 ≠ d2 ∧
      0 < secondaryOrder (firstPairMaxRatio ((C.S x).w d1) (b false)) ∧
      0 < secondaryOrder (firstPairMaxRatio ((C.S x).w d2) (b true)) ∧ ∀ s, LocalConfiguration (C.S x).projectedUnitValuation (b s))
    (hTest : ∃ x, HasNonconstantReduction (C.S x) a) :
    ∃ x s, ∃ d0 : (C.S x).Dir, firstPairMaxRatio (C.S x).projectedUnitValuation (b s) < 1 ∧ ¬ LocalConfiguration (C.S x).projectedUnitValuation (b s) ∧
      LocalConfiguration ((C.S x).w d0) (b s) ∧ ∀ d, IsContractedDirection (C.S x) (b s) d → IsLogDerivativeCompatible (C.S x) d := by
  have hfin : Finite C.V := C.finite
  have hFormula15 : ∀ s x, (∃ d, 0 < secondaryOrder (firstPairMaxRatio ((C.S x).w d) (b s)) ∧ LocalConfiguration ((C.S x).w d) (b s) ∧
      (C.S x).w d (scaledLambdaSquare D (b s)) = X) →
      X < (C.S x).projectedUnitValuation 2 * firstPairMaxRatio (C.S x).projectedUnitValuation (b s) ^ 4 * L ^ 2 → False := by
    intro s
    refine finite_induction_on_value (fun x => OrderDual.toDual (firstPairMaxRatio (C.S x).projectedUnitValuation (b s))) _ ?_
    rintro x IH ⟨d, hd, hN, hEdge4⟩ hlt
    have hw := hw0 s x d hEdge4
    rcases (hle s x).lt_or_eq with hem | hem
    · by_cases hMaxNe6 : LocalConfiguration (C.S x).projectedUnitValuation (b s)
      · rcases hCases12 s x hMaxNe6 with h | h
        · exact absurd hw h.ne
        · obtain ⟨d', hd'⟩ := hDirChoice s x hMaxNe6 hem d hd.ne'
          have hneg : secondaryOrder (firstPairMaxRatio ((C.S x).w d') (b s)) < 0 := by
            by_contra hc; have := not_lt.mp hc; nlinarith
          obtain ⟨e', hEdgeMem⟩ := hEdgeExists s x d' (hControlAll s x hMaxNe6 d') hneg
          obtain ⟨hOrderZero13, -, hOrderLt, hNe, hXe⟩ := hEdgeSpec2 s x e'.1 d' e'.2 hEdgeMem
          exact IH e'.1 (OrderDual.toDual_lt_toDual.mpr (hOrderLt hneg))
            ⟨e'.2, by rw [hOrderZero13]; omega, hNe (hControlAll s x hMaxNe6 d'), hXe (h d')⟩
            (lt_mul_fourth_pow_of_le (h2 e'.1 x ▸ hlt) (hOrderLt hneg).le)
      · have := (hCompare9 s x d hem hMaxNe6 hN).1
        exact lt_irrefl _ (this ▸ hlt)
    · by_cases hSymm18 : HasNonconstantReduction (C.S x) a
      · exact absurd hw (hSumLe11 s x hSymm18).ne
      · have := hFirstPair2 s x hSymm18 hem d
        omega
  have hNonCoreNeg : ∀ s y, ¬ H.core y → firstPairMaxRatio (C.S y).projectedUnitValuation (b s) < 1 → secondaryOrder (firstPairMaxRatio ((C.S y).w (H.up y)) (b s)) < 0 →
      LocalConfiguration ((C.S y).w (H.up y)) (b s) → ∃ r, ¬ H.core r ∧ H.height r ≤ H.height y ∧
      firstPairMaxRatio (C.S r).projectedUnitValuation (b s) < 1 ∧ ¬ LocalConfiguration (C.S r).projectedUnitValuation (b s) ∧ ∃ d0, LocalConfiguration ((C.S r).w d0) (b s) := by
    intro s
    refine finite_induction_on_value H.height _ ?_
    intro y IH hc hem hu hNe84
    by_cases hMaxNe6 : LocalConfiguration (C.S y).projectedUnitValuation (b s)
    · obtain ⟨d, hd⟩ := hDirChoice s y hMaxNe6 hem (H.up y) hu.ne
      have hpos : 0 < secondaryOrder (firstPairMaxRatio ((C.S y).w d) (b s)) := by
        by_contra h; have := not_lt.mp h; nlinarith
      obtain ⟨e', hEdgeMem⟩ := hEdgeOfPos s y d hpos
      rcases H.side _ _ hEdgeMem with ⟨hc', hu', hh⟩ | ⟨-, hdu⟩ | ⟨hEdgeY, -⟩
      · obtain ⟨hOrderZero13, hdn, -, hNe, -⟩ := hEdgeSpec2 s y e'.1 d e'.2 hEdgeMem
        rw [hu'] at hOrderZero13 hNe
        obtain ⟨r, hr1, hRootLt, hReach3⟩ := IH e'.1 hh hc' ((hdn hpos).trans hem) (by rw [hOrderZero13]; omega)
          (hNe (hControlAll s y hMaxNe6 d))
        exact ⟨r, hr1, hRootLt.trans hh.le, hReach3⟩
      · have hdAux6 : d = H.up y := hdu
        rw [hdAux6] at hpos; omega
      · exact absurd hEdgeY hc
    · exact ⟨y, hc, le_rfl, hem, hMaxNe6, _, hNe84⟩
  have hNonCorePos : ∀ s y, ¬ H.core y → 0 < secondaryOrder (firstPairMaxRatio ((C.S y).w (H.up y)) (b s)) →
      LocalConfiguration ((C.S y).w (H.up y)) (b s) →
      X < (C.S y).projectedUnitValuation 2 * firstPairMaxRatio (C.S y).projectedUnitValuation (b s) ^ 4 * L ^ 2 →
      ∃ m, ¬ H.core m ∧ H.height m ≤ H.height y ∧ HasNonconstantReduction (C.S m) a := by
    intro s
    refine finite_induction_on_value H.height _ ?_
    intro y IH hc hu hNe84 hlt
    rcases (hle s y).lt_or_eq with hem | hem
    · by_cases hMaxNe6 : LocalConfiguration (C.S y).projectedUnitValuation (b s)
      · obtain ⟨d, hd⟩ := hDirChoice s y hMaxNe6 hem (H.up y) hu.ne'
        have hneg : secondaryOrder (firstPairMaxRatio ((C.S y).w d) (b s)) < 0 := by
          by_contra h; have := not_lt.mp h; nlinarith
        obtain ⟨e', hEdgeMem⟩ := hEdgeExists s y d (hControlAll s y hMaxNe6 d) hneg
        rcases H.side _ _ hEdgeMem with ⟨hc', hu', hh⟩ | ⟨-, hdu⟩ | ⟨hEdgeY, -⟩
        · obtain ⟨hOrderZero13, -, hOrderLt, hNe, -⟩ := hEdgeSpec2 s y e'.1 d e'.2 hEdgeMem
          rw [hu'] at hOrderZero13 hNe
          obtain ⟨m, hm1, hMonotone8, hStepBound30⟩ := IH e'.1 hh hc' (by rw [hOrderZero13]; omega) (hNe (hControlAll s y hMaxNe6 d))
            (lt_mul_fourth_pow_of_le (h2 e'.1 y ▸ hlt) (hOrderLt hneg).le)
          exact ⟨m, hm1, hMonotone8.trans hh.le, hStepBound30⟩
        · have hdAux6 : d = H.up y := hdu
          rw [hdAux6] at hneg; omega
        · exact absurd hEdgeY hc
      · have := (hCompare9 s y _ hem hMaxNe6 hNe84).1
        exact absurd (this ▸ hlt) (lt_irrefl _)
    · by_cases hSymm18 : HasNonconstantReduction (C.S y) a
      · exact ⟨y, hc, le_rfl, hSymm18⟩
      · have := hFirstPair2 s y hSymm18 hem (H.up y)
        omega
  have hUncontrolledStep : ∀ s r d0, firstPairMaxRatio (C.S r).projectedUnitValuation (b s) < 1 → ¬ LocalConfiguration (C.S r).projectedUnitValuation (b s) →
      LocalConfiguration ((C.S r).w d0) (b s) →
      X = (C.S r).projectedUnitValuation 2 * firstPairMaxRatio (C.S r).projectedUnitValuation (b s) ^ 4 * L ^ 2 ∧
      ∃ d d', d ≠ d' ∧ (LocalConfiguration ((C.S r).w d) (b s) ∧ secondaryOrder (firstPairMaxRatio ((C.S r).w d) (b s)) < 0) ∧
        (LocalConfiguration ((C.S r).w d') (b s) ∧ secondaryOrder (firstPairMaxRatio ((C.S r).w d') (b s)) < 0) := by
    intro s r d0 hem hMaxNe6 hN
    obtain ⟨hXe, h | h⟩ := hCompare9 s r d0 hem hMaxNe6 hN
    · obtain ⟨d, ⟨hControlled7, hneg⟩, hEdge4⟩ := h
      obtain ⟨e', hEdgeMem⟩ := hEdgeExists s r d hControlled7 hneg
      obtain ⟨hOrderZero13, -, hOrderLt, hNe, hStepConclusion4⟩ := hEdgeSpec2 s r e'.1 d e'.2 hEdgeMem
      exact (hFormula15 s e'.1 ⟨e'.2, by rw [hOrderZero13]; omega, hNe hControlled7, hStepConclusion4 hEdge4⟩
        (h2 e'.1 r ▸ lt_of_eq_mul_fourth_pow_of_lt hX hXe (hOrderLt hneg))).elim
    · exact ⟨hXe, h⟩
  have hEdgeStep : ∀ s r (d : (C.S r).Dir) (e' : Σ x, (C.S x).Dir),
      X = (C.S r).projectedUnitValuation 2 * firstPairMaxRatio (C.S r).projectedUnitValuation (b s) ^ 4 * L ^ 2 → LocalConfiguration ((C.S r).w d) (b s) →
      secondaryOrder (firstPairMaxRatio ((C.S r).w d) (b s)) < 0 → C.Edge ⟨r, d⟩ e' → ¬ H.core e'.1 → e'.2 = H.up e'.1 →
      ∃ m, ¬ H.core m ∧ H.height m ≤ H.height e'.1 ∧ HasNonconstantReduction (C.S m) a := by
    intro s r d e' hXe hControlled7 hneg hEdgeMem hc' hu'
    obtain ⟨hOrderZero13, -, hOrderLt, hNe, -⟩ := hEdgeSpec2 s r e'.1 d e'.2 hEdgeMem
    rw [hu'] at hOrderZero13 hNe
    exact hNonCorePos s e'.1 hc' (by rw [hOrderZero13]; omega) (hNe hControlled7)
      (h2 e'.1 r ▸ lt_of_eq_mul_fourth_pow_of_lt hX hXe (hOrderLt hneg))
  have hrd : ∀ s r d0, ¬ H.core r → firstPairMaxRatio (C.S r).projectedUnitValuation (b s) < 1 → ¬ LocalConfiguration (C.S r).projectedUnitValuation (b s) →
      LocalConfiguration ((C.S r).w d0) (b s) → ∃ m, ¬ H.core m ∧ H.height m < H.height r ∧ HasNonconstantReduction (C.S m) a := by
    intro s r d0 hc hem hMaxNe6 hN
    obtain ⟨hXe, d, d', hDirNe, ⟨hControlled7, hd⟩, ⟨hControlledPrime, hd'⟩⟩ := hUncontrolledStep s r d0 hem hMaxNe6 hN
    have key : ∀ dir3 : (C.S r).Dir, dir3 ≠ H.up r → LocalConfiguration ((C.S r).w dir3) (b s) →
        secondaryOrder (firstPairMaxRatio ((C.S r).w dir3) (b s)) < 0 →
        ∃ m, ¬ H.core m ∧ H.height m < H.height r ∧ HasNonconstantReduction (C.S m) a := by
      intro dir3 hNonzero dir hn
      obtain ⟨e', hEdgeMem⟩ := hEdgeExists s r dir3 dir hn
      rcases H.side _ _ hEdgeMem with ⟨hc', hu', hh⟩ | ⟨-, hdu⟩ | ⟨hEdgeY, -⟩
      · obtain ⟨m, hm1, hMonotone8, hStepBound30⟩ := hEdgeStep s r dir3 e' hXe dir hn hEdgeMem hc' hu'
        exact ⟨m, hm1, lt_of_le_of_lt hMonotone8 hh, hStepBound30⟩
      · exact absurd hdu hNonzero
      · exact absurd hEdgeY hc
    by_cases h : d = H.up r
    · exact key d' (fun h' => hDirNe (h.trans h'.symm)) hControlledPrime hd'
    · exact key d h hControlled7 hd
  have hno : ∀ x, ¬ H.core x → ¬ HasNonconstantReduction (C.S x) a := by
    refine finite_induction_on_value H.height _ ?_
    intro x IH hc hSymm18
    obtain ⟨d1, d2, hDirNe, hp1, hp2, hN⟩ := hsplit x hSymm18
    have key : ∀ s (d : (C.S x).Dir), d ≠ H.up x → 0 < secondaryOrder (firstPairMaxRatio ((C.S x).w d) (b s)) → False := by
      intro s d hNonzero hpos
      obtain ⟨e', hEdgeMem⟩ := hEdgeOfPos s x d hpos
      rcases H.side _ _ hEdgeMem with ⟨hc', hu', hh⟩ | ⟨-, hdu⟩ | ⟨hEdgeY, -⟩
      · obtain ⟨hOrderZero13, hdn, -, hNe, -⟩ := hEdgeSpec2 s x e'.1 d e'.2 hEdgeMem
        rw [hu'] at hOrderZero13 hNe
        obtain ⟨r, hr1, hRootLt, hReach3, hRootSpec9, d0, hRootDir⟩ :=
          hNonCoreNeg s e'.1 hc' (lt_of_lt_of_le (hdn hpos) (hle s x))
          (by rw [hOrderZero13]; omega) (hNe (hControlAll s x (hN s) d))
        obtain ⟨m, hm1, hMonotone8, hStepBound30⟩ := hrd s r d0 hr1 hReach3 hRootSpec9 hRootDir
        exact IH m ((lt_of_lt_of_le hMonotone8 hRootLt).trans hh) hm1 hStepBound30
      · exact hNonzero hdu
      · exact hc hEdgeY
    by_cases h : d1 = H.up x
    · exact key true d2 (fun h' => hDirNe (h.trans h'.symm)) hp2
    · exact key false d1 h hp1
  have hrc : ∀ s r d0, firstPairMaxRatio (C.S r).projectedUnitValuation (b s) < 1 → ¬ LocalConfiguration (C.S r).projectedUnitValuation (b s) →
      LocalConfiguration ((C.S r).w d0) (b s) →
      H.core r := by
    intro s r d0 hem hMaxNe6 hN
    by_contra hc
    obtain ⟨m, hm1, -, hStepBound30⟩ := hrd s r d0 hc hem hMaxNe6 hN
    exact hno m hm1 hStepBound30
  have hCorePos : ∀ s x (d : (C.S x).Dir), H.core x → 0 < secondaryOrder (firstPairMaxRatio ((C.S x).w d) (b s)) →
      LocalConfiguration ((C.S x).w d) (b s) → firstPairMaxRatio (C.S x).projectedUnitValuation (b s) ≤ 1 → ∃ y, H.core y ∧
      firstPairMaxRatio (C.S y).projectedUnitValuation (b s) < firstPairMaxRatio (C.S x).projectedUnitValuation (b s) ∧ ∃ d', secondaryOrder (firstPairMaxRatio ((C.S y).w d') (b s)) < 0 ∧
      LocalConfiguration ((C.S y).w d') (b s) := by
    intro s x d hcx hpos hControlled7 hEdgeCond
    obtain ⟨e', hEdgeMem⟩ := hEdgeOfPos s x d hpos
    obtain ⟨hOrderZero13, hdn, -, hNe, -⟩ := hEdgeSpec2 s x e'.1 d e'.2 hEdgeMem
    rcases H.side _ _ hEdgeMem with ⟨hc', hu', hh⟩ | ⟨hScaledIntegral2, -⟩ | ⟨-, hEdgeY, -⟩
    · rw [hu'] at hOrderZero13 hNe
      obtain ⟨r, hr1, -, hReach3, hRootSpec9, d0, hRootDir⟩ := hNonCoreNeg s e'.1 hc' (lt_of_lt_of_le (hdn hpos) hEdgeCond)
        (by rw [hOrderZero13]; omega) (hNe hControlled7)
      exact absurd (hrc s r d0 hReach3 hRootSpec9 hRootDir) hr1
    · exact absurd hcx hScaledIntegral2
    · exact ⟨e'.1, hEdgeY, hdn hpos, e'.2, by rw [hOrderZero13]; omega, hNe hControlled7⟩
  have hcf : ∀ s x, H.core x → firstPairMaxRatio (C.S x).projectedUnitValuation (b s) < 1 → (∃ d', secondaryOrder (firstPairMaxRatio ((C.S x).w d') (b s)) < 0 ∧
      LocalConfiguration ((C.S x).w d') (b s)) → ∃ y, ∃ d0 : (C.S y).Dir, firstPairMaxRatio (C.S y).projectedUnitValuation (b s) < 1 ∧
      ¬ LocalConfiguration (C.S y).projectedUnitValuation (b s) ∧ LocalConfiguration ((C.S y).w d0) (b s) ∧
      ∀ d, IsContractedDirection (C.S y) (b s) d → IsLogDerivativeCompatible (C.S y) d := by
    intro s
    refine finite_induction_on_value (fun x => firstPairMaxRatio (C.S x).projectedUnitValuation (b s)) _ ?_
    rintro x IH hcx hem ⟨d', hd', hControlledPrime⟩
    by_cases hMaxNe6 : LocalConfiguration (C.S x).projectedUnitValuation (b s)
    · obtain ⟨d, hd⟩ := hDirChoice s x hMaxNe6 hem d' hd'.ne
      have hpos : 0 < secondaryOrder (firstPairMaxRatio ((C.S x).w d) (b s)) := by
        by_contra h; have := not_lt.mp h; nlinarith
      obtain ⟨y, hEdgeY, hlt, hy⟩ := hCorePos s x d hcx hpos (hControlAll s x hMaxNe6 d) hem.le
      exact IH y hlt hEdgeY (hlt.trans hem) hy
    · refine ⟨x, d', hem, hMaxNe6, hControlledPrime, fun d hg => ?_⟩
      have hg' : LocalConfiguration ((C.S x).w d) (b s) ∧ secondaryOrder (firstPairMaxRatio ((C.S x).w d) (b s)) < 0 := hg
      obtain ⟨hXe, -⟩ := hUncontrolledStep s x d' hem hMaxNe6 hControlledPrime
      obtain ⟨e', hEdgeMem⟩ := hEdgeExists s x d hg'.1 hg'.2
      rcases H.side _ _ hEdgeMem with ⟨hc', hu', -⟩ | ⟨hScaledIntegral2, -⟩ | ⟨-, -, hres, -⟩
      · obtain ⟨m, hm1, -, hStepBound30⟩ := hEdgeStep s x d e' hXe hg'.1 hg'.2 hEdgeMem hc' hu'
        exact absurd hStepBound30 (hno m hm1)
      · exact absurd hcx hScaledIntegral2
      · exact hres
  obtain ⟨x0, hx0⟩ := hTest
  have hc0 : H.core x0 := by_contra fun h => hno x0 h hx0
  obtain ⟨d1, -, -, hp1, -, hN⟩ := hsplit x0 hx0
  obtain ⟨y, hEdgeY, hlt, hy⟩ := hCorePos false x0 d1 hc0 hp1 (hControlAll false x0 (hN false) d1) (hle false x0)
  obtain ⟨r, hr⟩ := hcf false y hEdgeY (lt_of_lt_of_le hlt (hle false x0)) hy
  exact ⟨r, false, hr⟩

theorem exists_weighted_block_approx_failure (hC : Choice) (hF : BoundaryValuationNonneg) (hE : BoxIntegrality) (hM : EquivalentValuationsAgree) (hL : CoreAttainsTopLevel)
    (hI : FlatApproximationBounds) (hS : FlatNormalizationSwapInvariant) (hR : ContractedFlatCase) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (a : Fin 4 → F) (z : K) (B : Set F)
    (C : Complex 2 K F D B fun δ => pairing_radical_bound D δ a (algebraMap K F z)) (hz : z ^ 8 = -1) (ha : NondegenerateSolution D a)
    (hm : HasBalancedPairMaxima K a) (hB : base_proof D a ⊆ B) (H : Core C) (X L : Γ) (i : Fin 3)
    (hFlatNorm : ∀ x s, Flat (C.S x) (homogeneous_vanish_of_generic s (reorderCoordinates (algebraMap K F z) i a)) X ∧
      normalizedField (C.S x) (homogeneous_vanish_of_generic s (reorderCoordinates (algebraMap K F z) i a)) L)
    (hlt : ∀ x, X < (C.S x).projectedUnitValuation 2 * L ^ 2)
    (hEdgeExists : ∀ x s (d : (C.S x).Dir), IsContractedDirection (C.S x) (homogeneous_vanish_of_generic s (reorderCoordinates (algebraMap K F z) i a)) d →
      ∃ e', C.Edge ⟨x, d⟩ e')
    (hSymm18 : ∀ x s, HasNonconstantReduction (C.S x) a → HasNonconstantReduction (C.S x) (homogeneous_vanish_of_generic s (reorderCoordinates (algebraMap K F z) i a)) ∧
      pairMaxRatio (C.S x).projectedUnitValuation (homogeneous_vanish_of_generic s (reorderCoordinates (algebraMap K F z) i a)) = 1) :
    ∃ x s, ∃ d0 : (C.S x).Dir, firstPairMaxRatio (C.S x).projectedUnitValuation (homogeneous_vanish_of_generic s (reorderCoordinates (algebraMap K F z) i a)) < 1 ∧
      ¬ LocalConfiguration (C.S x).projectedUnitValuation (homogeneous_vanish_of_generic s (reorderCoordinates (algebraMap K F z) i a)) ∧
      LocalConfiguration ((C.S x).w d0) (homogeneous_vanish_of_generic s (reorderCoordinates (algebraMap K F z) i a)) ∧
      ∀ d, IsContractedDirection (C.S x) (homogeneous_vanish_of_generic s (reorderCoordinates (algebraMap K F z) i a)) d → IsLogDerivativeCompatible (C.S x) d := by
  have hZetaPow5 : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hMatched10 : ∀ s, NondegenerateSolution D (homogeneous_vanish_of_generic s (reorderCoordinates (algebraMap K F z) i a)) := fun s =>
    ((hC K F D (C.S C.root).projectedUnitValuation (C.S C.root).δ0 a (algebraMap K F z)
      (by simpa using (C.S C.root).small) (C.S C.root).generatorPencil2 hZetaPow5 ha) (i, s)).1
  have hX : X ≠ 0 := (hFlatNorm C.root false).1.1
  have hOrderZero13 : secondaryOrder X = 0 := (hFlatNorm C.root false).1.2.1
  have hIn := fun x s => hI K F D (C.S x) _ z X hz (hMatched10 s) L (hFlatNorm x s).1 (hFlatNorm x s).2
  obtain ⟨hTest, -⟩ := hL K F D a z B C hz ha hm hB H
  refine exists_approx_failure_by_descent C H a (fun s => homogeneous_vanish_of_generic s (reorderCoordinates (algebraMap K F z) i a)) X L hX
    (fun x y => (base_two_eq_root a _ B C x).trans (base_two_eq_root a _ B C y).symm)
    (fun s x y d d' he => block_order_and_approx_edge_transport hM D a _ hZetaPow5 ha B C X hX hOrderZero13
      (D.map_algebraMap z) (i, s) (hMatched10 s) he)
    (fun s x d hd => exists_edge_of_pair_order_ne_zero hF hE D a z B C hz ha hm hB x (i, s) d hd.ne')
    (fun s x d h1 h2 => hEdgeExists x s d ⟨h1, h2⟩)
    (fun s x h d => controlled_approx_of_base (C.S x) _ (hMatched10 s).ne h d)
    (fun s x hN hem d hd => exists_direction_opposite_order (C.S x) _ (hMatched10 s) hN hem d hd)
    (fun s x hSymm18 h1 d => block_order_zero_of_no_symmetry (C.S x) a z hz ha i s hSymm18 h1 d)
    (fun s x => pair_ratio_le_one _ _) ?_
    (fun s x hN => (hIn x s).1 hN)
    (fun s x h => (((hIn x s).2 (hlt x) (hSymm18 x s h).2).2 (hSymm18 x s h).1).1)
    (fun s x d h => base_eq_of_direction_order_zero (C.S x) _ X hX hOrderZero13 d h)
    (fun x h => opposite_blocks_positive_directions hI (C.S x) a z hz i X L hMatched10 (hFlatNorm x) (hlt x)
      (fun s => hSymm18 x s h)) hTest
  intro s x d0 hem hN hMaxNe6
  obtain ⟨h1, h2 | ⟨h3, -⟩⟩ := hR K F D (C.S x) _ z X hz (hMatched10 s) L d0 (hFlatNorm x s).1 (hFlatNorm x s).2 hem
    hN hMaxNe6
  · exact ⟨h1, Or.inl h2⟩
  · exact ⟨h1, Or.inr h3⟩

end FlatBlockDescent

open FlatBlockDescent in
theorem flat_block_iteration_reduction : SubmoduleIterationReduction := by
  intro hC hF hE hM hL hI hS hR K F _ _ _ _ _ D a z B C hz ha hm hB H X i L hFlatNorm x
  have hZetaPow5 : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hMatched10 : ∀ s, NondegenerateSolution D (homogeneous_vanish_of_generic s (reorderCoordinates (algebraMap K F z) i a)) := fun s =>
    ((hC K F D (C.S C.root).projectedUnitValuation (C.S C.root).δ0 a (algebraMap K F z)
      (by simpa using (C.S C.root).small) (C.S C.root).generatorPencil2 hZetaPow5 ha) (i, s)).1
  have hFlat11 : ∀ y s, Flat (C.S y) (homogeneous_vanish_of_generic s (reorderCoordinates (algebraMap K F z) i a)) X ∧
      normalizedField (C.S y) (homogeneous_vanish_of_generic s (reorderCoordinates (algebraMap K F z) i a)) L := by
    intro y s
    cases s
    · simpa [homogeneous_vanish_of_generic] using hFlatNorm y
    · have h0 : NondegenerateSolution D (reorderCoordinates (algebraMap K F z) i a) := by simpa [homogeneous_vanish_of_generic] using hMatched10 false
      simpa [homogeneous_vanish_of_generic] using hS K F D (C.S y) (reorderCoordinates (algebraMap K F z) i a) z X hz h0 L (hFlatNorm y).1 (hFlatNorm y).2
  by_contra hx
  have hlt : ∀ y, X < (C.S y).projectedUnitValuation 2 * L ^ 2 := by
    intro y
    rw [base_two_eq_root a _ B C y, ← base_two_eq_root a _ B C x]
    exact not_le.mp hx
  obtain ⟨y, s, d0, hem, hN, hMaxNe6, hres⟩ := exists_weighted_block_approx_failure hC hF hE hM hL hI hS hR D a z B C hz ha hm
    hB H X L i hFlat11 hlt (fun y s d hd => exists_edge_of_pair_order_ne_zero hF hE D a z B C hz ha hm hB y (i, s) d hd.2.ne)
    (fun y s hSymm18 => selected_symmetry_and_min_ratio_one (C.S y) a z hz ha (i, s) hSymm18)
  obtain ⟨hReduced, hReducedBound⟩ := hR K F D (C.S y) _ z X hz (hMatched10 s) L d0 (hFlat11 y s).1 (hFlat11 y s).2 hem hN hMaxNe6
  obtain ⟨hVal01_2, h2, h3, hp⟩ := flat_pair_values_and_minor_bound (C.S y) _ X L (hMatched10 s) (hFlat11 y s).1 (hFlat11 y s).2 hem hN hReduced
  obtain ⟨κ, hl, hg⟩ := exists_common_log_derivative_approx (C.S y) _ L (hMatched10 s) (hFlat11 y s).2 hem hN hVal01_2 h2 h3 hp
  have hOrderZero13 : secondaryOrder X = 0 := (hFlat11 y s).1.2.1
  rcases hReducedBound with ⟨d, hgd, hd⟩ | ⟨⟨d, -, -, hgd, -⟩, hnb⟩
  · exact false_of_restriction_and_log_approx (C.S y) _ X d κ (hMatched10 s) hOrderZero13 hem (h2.trans h3.symm) hl hg (hres d hgd) (Or.inl hd)
  · exact false_of_restriction_and_log_approx (C.S y) _ X d κ (hMatched10 s) hOrderZero13 hem (h2.trans h3.symm) hl hg (hres d hgd)
      (Or.inr (hnb d))

end ArithmeticCore.OcticBounds
