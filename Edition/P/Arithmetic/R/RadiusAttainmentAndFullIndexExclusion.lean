/- Reading edition
Derives a seventh power formula for the radius from attainment at two indices and uses a
cancellation hypothesis to establish the full index gap exclusion reduction.
-/

import P.Arithmetic.P.PairSumOrdersAndAuxiliaryApproximation

namespace ArithmeticCore.DiophantineExamples
open ArithmeticCore.ValuationComplexes Classical

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem radius_product_of_two_attainments [IsAlgClosed K] [CharZero K] (hA : LowPairAttainment) (hL : Loc) {v : Fin 4 → F} (s : NondegenerateSolution D v) {w : Valuation F Γ}
    {δ q : F → F} (h2 : w 2 < 1) (ap : IsApproximateDerivation2 2 w δ) (fr : QuadraticCorrectionBounds w δ q) (hrZeroCond : IsActiveIndex D w δ q v 0)
    (r1 : IsActiveIndex D w δ q v 1) (o : FirstTwoBelowLast w v) :
    (w (weightedLogDerivSeventhPower D v 0 1 3) * w (weightedLogDerivSeventhPower D v 1 3 3)) ^ 7 = pairingGrowth D w δ v ∧ w (weightedLogDerivSeventhPower D v 0 3 3) = w (weightedLogDerivSeventhPower D v 1 3 3) := by
  have hyPolar := hL.2.1 K F D v s w δ q h2 ap fr
  have sampleDegrees := (o.last_two_eq_max s).2
  have a := hA hL K F D v s w δ q h2 ap fr (sampleDegrees ▸ o.1) (sampleDegrees ▸ o.2) hrZeroCond
  have b := hA hL K F D _ (s.comp_perm (Equiv.swap 0 1)) w δ q h2 ap fr (by rw [max_valuation_comp_perm, ← sampleDegrees]; exact o.2)
    (by rw [max_valuation_comp_perm, ← sampleDegrees]; exact o.1) ((radius_attainment_perm_iff _ (hyPolar.2.1 _) 0).2 r1)
  rw [pp_perm, pp_perm, hyPolar.2.1, ← a] at b
  change (pp D w v 1 0 * pp D w v 0 3) ^ 7 = _ at b
  rw [pp_comm w s.ne 1 0] at b
  simp only [pp_eq_valuation_of_maximal_coord sampleDegrees] at a b
  exact ⟨a, mul_left_cancel₀ (fun z => hyPolar.1 (by rw [← a, z]; simp)) ((pow_left_inj₀ zero_le' zero_le' (by norm_num)).1 b)⟩

theorem full_index_exclusion_of_cancellation (hD : CrossPairBounds) : FullIndexGapExclusionReduction := by
  rintro ⟨hL, -, -, -, -, -, -, -, -, hE⟩ K F _ _ _ _ _ D u s f B hB C ⟨⟨X, hX⟩, ty⟩ σ x0 m unitBound3
  have sub : ∀ δ q, pairing_radical_bound D δ u ⊆ extendedComparisonSet D δ q u := fun δ q => (hE K F D u s 1 1 δ q).2.1
  have bs : ∀ x, ∃ t, IsDerivativeControlParameter2 (C.S x) t := fun x => have ⟨t, h, _⟩ := C.localSpec x; ⟨t, h⟩
  have hq : ∀ x, ∃ q, QuadraticCorrectionBounds (C.S x).projectedUnitValuation (C.S x).δ0 q := fun x =>
    have ⟨t, h⟩ := bs x; hL.1.1 K F D u s _ _ t (two_small_all_dirs _).1 (C.S x).alpha_grade_zero_projection h.1
  choose q0 hq using hq
  have firstCost := s.comp_perm σ
  have hyPolar := fun x d => hL.2.1 K F D u s _ _ _ ((two_small_all_dirs (C.S x)).2 d) ((C.S x).ap d) (C.frob x d)
  have relIndex_ne_zero3 := fun x d k => radius_attainment_iff_mem_source_set hL hE s _ (bs x) (hq x) (C.frob x) (ty x) d (σ k)
  have s0 := fun x => hL.2.1 K F D u s _ _ _ (two_small_all_dirs _).1 (C.S x).alpha_grade_zero_projection (hq x)
  have hNonneg7 : X ≠ 0 := hX x0 ▸ (s0 x0).1
  have hSubsetX : secondaryOrder X = 0 := by
    obtain ⟨g, -, g1, -⟩ := (hE K F D u s (C.S x0).projectedUnitValuation _ (C.S x0).δ0 (q0 x0)).1 fun _ _ => Iff.rfl
    rw [← hX x0, g1, (C.S x0).real2]
  have firstStandardForm : ∀ x d, pairingGrowth D ((C.S x).w d) ((C.S x).δ d) u = X := fun x d => eq_of_dim_eq_of_valuation_order_eq4 (hyPolar x d).1 hNonneg7
    (hX x ▸ hL.2.2.1 K F D u s _ _ _ (bs x) (hq x) (C.frob x) d) (((ty x).1 d).trans hSubsetX.symm)
  have gatherAt := fun x d k => (radius_attainment_perm_iff σ ((hyPolar x d).2.1 σ) k).2 ((relIndex_ne_zero3 x d k).2.2 trivial)
  have CoordinateFieldData := fun x d o => radius_product_of_two_attainments (radius_eq_pair_product_of_two_small hD) hL firstCost ((two_small_all_dirs (C.S x)).2 d) ((C.S x).ap d) (C.frob x d) (gatherAt x d 0)
    (gatherAt x d 1) o
  have hCost2 := fun x => hL.2.1 K F D _ firstCost _ _ _ (two_small_all_dirs _).1 (C.S x).alpha_grade_zero_projection (hq x)
  have firstSixCoordinate : ∀ x, pairingGrowth D (C.S x).projectedUnitValuation (C.S x).δ0 (u ∘ σ) = X := fun x => ((s0 x).2.1 σ).trans (hX x)
  have hOpp3 : ∀ x d, pairingGrowth D ((C.S x).w d) ((C.S x).δ d) (u ∘ σ) = X := fun x d => ((hyPolar x d).2.1 σ).trans (firstStandardForm x d)
  simp only [hOpp3] at CoordinateFieldData
  have doubleD := fun d => pairing_gap_transfer_dir s.ne (C.S x0) d σ unitBound3
  replace doubleD := fun d => (doubleD d).trans_eq (derivative_bound_comp_perm _ u σ).symm
  replace unitBound3 := unitBound3.trans_eq (derivative_bound_comp_perm _ u σ).symm
  have hPairE2 := fun e => exists_edge_or_pair_sum_order_ge s hB C sub e (i := σ 0) (j := σ 1) (σ.injective.ne (by decide))
  have hMeasA2 := fun δ => mem_bounded_products_of_mem4 one_pos (pair_sum_mem_cone_generators (D := D) δ u (σ 0) (σ 1))
  have hNormLeR := fun w => max_valuation_comp_perm w u σ
  have hPt := outgoing_edge_or_pair_order_bounds s.ne f hB C sub
  have mu := fun δ a => mem_bounded_products_of_mem4 one_pos (coord_mem_comparison_list D δ u (σ a))
  have normExponent := fun δ a b => mem_bounded_products_of_mem4 one_pos (log_deriv_ratio_mem_cone_generators2 (D := D) δ u (σ a) (σ b))
  have hMeetEq := fun δ a b c => weighted_log_deriv_mem_bounded_products (D := D) δ s.ne (σ a) (σ b) (σ c)
  have nm := fun i => not_label_symmetry_of_common_max s.ne (C.S x0) (i := σ i)
  have hFixed7 := fun i j => C.full _ (hB (.inl ⟨σ i, rfl⟩)) _ (hB (.inl ⟨σ j, rfl⟩))
  set v := u ∘ σ
  obtain ⟨one_le_I_one, three_le_two_pow_I_one⟩ := firstCost.log_deriv_ratio_sub_and_weighted_sum
  have v0 := firstCost.ne 0; have v1 := firstCost.ne 1; have v2 := firstCost.ne 2; have v3 := firstCost.ne 3
  have hBetaPos := firstCost.off 0 1 (by decide)
  have pos : ∀ (w : Valuation F Γ) {a : F}, a ≠ 0 → 0 < w a := fun w _ h => zero_lt_iff.2 (by simpa)
  have back : ∀ x d {a b : F}, (C.S x).w d a = (C.S x).w d b → (C.S x).projectedUnitValuation a = (C.S x).projectedUnitValuation b := fun x d _ _ h =>
    le_antisymm (DirectionalValuationSystem.base_indicator_le_of_direction_le _ d h.le) (DirectionalValuationSystem.base_indicator_le_of_direction_le _ d h.ge)
  have units : ∀ x d, FirstTwoBelowLast ((C.S x).w d) v → ¬ FirstTwoBelowLast (C.S x).projectedUnitValuation v → (C.S x).projectedUnitValuation (v 0) = (C.S x).projectedUnitValuation (v 1) →
      ∀ i, (C.S x).projectedUnitValuation (v i) = n746359 (C.S x).projectedUnitValuation v := fun x d o n e i => by
    have hMul7 : (C.S x).projectedUnitValuation (v 3) = n746359 (C.S x).projectedUnitValuation v := valuation_eq_max_iff.2 fun j => DirectionalValuationSystem.base_indicator_le_of_direction_le _ d (valuation_eq_max_iff.1 (o.last_two_eq_max firstCost).2 j)
    have hWidthBound : (C.S x).projectedUnitValuation (v 1) = (C.S x).projectedUnitValuation (v 3) := le_antisymm (valuation_eq_max_iff.1 hMul7 1) (not_lt.1 fun c => n ⟨e ▸ c, c⟩)
    fin_cases i
    exacts [e.trans (hWidthBound.trans hMul7), hWidthBound.trans hMul7, (back x d (o.last_two_eq_max firstCost).1).trans hMul7, hMul7]
  have exists_analytic_extension : ¬ FirstTwoBelowLast (C.S x0).projectedUnitValuation v := fun o => nm 3 (fun d =>
    (FirstTwoBelowLast.last_two_eq_max firstCost ⟨DirectionalValuationSystem.direction_lt_of_base_lt9 _ d o.1, DirectionalValuationSystem.direction_lt_of_base_lt9 _ d o.2⟩).2.trans (hNormLeR _)) m
  obtain ⟨d0, real2⟩ : ∃ d, FirstTwoBelowLast ((C.S x0).w d) v := by
    by_contra c
    exact nm 1 (fun d => ((maximal_pairs_of_pair_sum_lt_sup firstCost (hD K F D _ firstCost _ (doubleD d)).1).resolve_right fun p =>
      c ⟨d, p.1.trans_eq p.2.2.2.symm, p.2.1.trans_eq p.2.2.2.symm⟩).2.trans (hNormLeR _)) m
  obtain ⟨hBetaLower2, hrZeroCond⟩ := hD K F D _ firstCost _ unitBound3
  have pu := (maximal_pairs_of_pair_sum_lt_sup firstCost hBetaLower2).resolve_right fun p => exists_analytic_extension ⟨p.1.trans_eq p.2.2.2.symm, p.2.1.trans_eq p.2.2.2.symm⟩
  have un := units x0 d0 real2 exists_analytic_extension (pu.1.trans pu.2.symm)
  have ne : weightedLogDerivSeventhPower D v 0 1 3 ≠ 0 ∧ weightedLogDerivSeventhPower D v 1 3 3 ≠ 0 := by
    constructor <;> intro z <;> exact hNonneg7 (by rw [← (CoordinateFieldData x0 d0 real2).1, z]; simp)
  have hPair01_2 : logDeriv2 D (v 0 / v 1) ≠ 0 := fun z => ne.1 (by simp [weightedLogDerivSeventhPower, z])
  have hRatioOneThreeNe : logDeriv2 D (v 1 / v 3) ≠ 0 := fun z => ne.2 (by simp [weightedLogDerivSeventhPower, z])
  have radius2 : ∀ x d, FirstTwoBelowLast ((C.S x).w d) v → (C.S x).w d (logDeriv2 D (v 0 / v 1)) < (C.S x).w d (logDeriv2 D (v 0 / v 3)) →
      (C.S x).w d (logDeriv2 D (v 1 / v 3)) = (C.S x).w d (logDeriv2 D (v 0 / v 3)) ∧ (C.S x).w d (v 0) = (C.S x).w d (v 1) :=
    fun x d o r => by
      have a : (C.S x).w d (logDeriv2 D (v 1 / v 3)) = (C.S x).w d (logDeriv2 D (v 0 / v 3)) :=
        Valuation.map_eq_of_sub_lt _ (by rwa [Valuation.map_sub_swap, ← one_le_I_one])
      have b := (CoordinateFieldData x d o).2
      simp only [weightedLogDerivSeventhPower, map_mul, map_pow, ← a] at b
      exact ⟨a, mul_right_cancel₀ (by simp [v3, hRatioOneThreeNe]) (mul_left_cancel₀ (by simp [v3]) b)⟩
  have c0 : ∀ x d, FirstTwoBelowLast ((C.S x).w d) v → (C.S x).projectedUnitValuation (weightedLogDerivSeventhPower D v 0 1 3 * weightedLogDerivSeventhPower D v 1 3 3) ^ 7 = X := fun x d o => by
    rw [← map_pow]
    exact eq_of_dim_eq_of_valuation_order_eq4 (by simp [ne]) hNonneg7 (by rw [← (CoordinateFieldData x d o).1, ← map_mul, ← map_pow, (C.S x).size]) (by rw [hSubsetX, (C.S x).real2])
  obtain ⟨g, hg⟩ : ∃ g, g = ((v 0 + v 1) / v 3) ^ 7 * (weightedLogDerivSeventhPower D v 1 3 3 ^ 2 * (v 3 / v 1) ^ 6) := ⟨_, rfl⟩
  have hStepAux5 : g ≠ 0 := by rw [hg]; simp [hBetaPos, v1, v3, ne]
  have start : (C.S x0).w d0 (g ^ 7) = X * (C.S x0).w d0 ((v 3 / v 1) ^ 7) := by
    obtain ⟨τ, t0, t1, t2, hEstimate13⟩ : ∃ τ : Equiv.Perm (Fin 4), τ 0 = 2 ∧ τ 1 = 3 ∧ τ 2 = 0 ∧ τ 3 = 1 := by decide
    have hIdentity5 : (C.S x0).projectedUnitValuation (v 2 + v 3) < n746359 (C.S x0).projectedUnitValuation v := by
      rwa [show v 2 + v 3 = -(v 0 + v 1) by linear_combination firstCost.sum_four_eq_zero, Valuation.map_neg]
    have N : LocalConfiguration D (C.S x0).projectedUnitValuation (v ∘ τ) := ⟨by rwa [derivative_bound_comp_perm _ v τ, o153732, pp_perm _ v τ 0 1, pp_perm _ v τ 2 3, t0, t1, t2, hEstimate13, max_comm],
      by simpa [t0, t1, un] using hIdentity5, by simpa [t0, t1, hEstimate13, un] using hIdentity5⟩
    have a := nu_corrected_difference_lt_radius hL.2.1 (firstCost.comp_perm τ) (two_small_all_dirs _).1 (C.S x0).alpha_grade_zero_projection (hq x0) N (fun i => (un _).trans (max_valuation_comp_perm _ v τ).symm)
      (by rw [(hCost2 x0).2.1, firstSixCoordinate, ← c0 x0 d0 real2, derivative_bound_comp_perm _ v τ, map_mul, ← pp_eq_valuation_of_maximal_coord (un 3), ← pp_eq_valuation_of_maximal_coord (un 3),
            show 14 = 2 * 7 from rfl, pow_mul, sq]
          exact pow_lt_pow_left₀ ((mul_le_mul_right (pp_le_pair_max _ _ _ _) _).trans_lt (mul_lt_mul_of_pos_right
            ((le_max_left _ _).trans_lt unitBound3) (zero_le'.trans_lt unitBound3))) zero_le' (by norm_num))
    obtain ⟨ρ, E, hRhoPositive, algE, hEvenRename⟩ := gatherAt x0 d0 2
    have b := (hL.2.2.2.2.1 K F D _ (firstCost.comp_perm τ) _ _ _ (bs x0) (hq x0) (C.frob x0) d0 (τ⁻¹ * ρ) _ E
      (by simp [hRhoPositive, ← t0]) (.inl ⟨N, rfl⟩) (by convert algE using 1; ext; simp)).trans_lt (mul_lt_of_lt_one_left
        (zero_lt_iff.2 (by rw [(hCost2 x0).2.1]; exact (hCost2 x0).1)) (pow_lt_one₀ zero_le' (two_small_all_dirs _).1 (by norm_num)))
    rw [nu_comp_perm_eq _ v τ, (hCost2 x0).2.1, firstSixCoordinate] at a b
    rw [nu_comp_perm_eq _ v ρ, hOpp3, hRhoPositive] at hEvenRename
    simp only [Function.comp_apply, t0, t1, t2, hEstimate13] at a b
    generalize hAConditions D _ _ _ / v 2 = hCastNonneg2 at a b
    have hPowEqX : ((C.S x0).projectedUnitValuation ((∏ i, v i) ^ 2 / v 2) * (C.S x0).projectedUnitValuation E ^ 7) ^ 7 = X := by
      rw [← map_pow _ E, ← map_mul, ← map_pow] at hEvenRename ⊢
      exact eq_of_dim_eq_of_valuation_order_eq4 (fun z => hNonneg7 (hEvenRename ▸ (Valuation.zero_iff _).2 ((Valuation.zero_iff _).1 z))) hNonneg7 (by rw [← hEvenRename, (C.S x0).size]) (by rw [hSubsetX, (C.S x0).real2])
    have c := (C.S x0).projectedUnitValuation.map_sub_lt (lt_of_mul_seventh_pow_seventh_lt (b.trans_eq hPowEqX.symm)) (lt_of_mul_seventh_pow_seventh_lt (a.trans_eq hPowEqX.symm))
    rw [sub_sub_sub_cancel_left] at c
    rw [← ((C.S x0).w d0).map_eq_of_sub_lt (DirectionalValuationSystem.direction_lt_of_base_lt9 _ d0 c), ← map_pow _ _ 7, ← map_mul,
      show logDeriv2 D (v 3 / v 1) = -logDeriv2 D (v 1 / v 3) by rw [log_deriv_div10 v3 v1, log_deriv_div10 v1 v3]; ring, Fin.prod_univ_four] at hEvenRename
    obtain ⟨-, hEntry01⟩ := radius2 x0 d0 real2 (DirectionalValuationSystem.direction_lt_of_base_lt9 _ d0 (hrZeroCond un))
    have hPP23Eq := (real2.last_two_eq_max firstCost).1
    have p := (CoordinateFieldData x0 d0 real2).1
    have one_le_Co : (v 0 + v 1) * logDeriv2 D (v 1 / v 3) = -(v 2 * logDeriv2 D (v 2 / v 3) + v 0 * logDeriv2 D (v 0 / v 1)) := by
      rw [one_le_I_one]; linear_combination three_le_two_pow_I_one
    have hRealProp := real2.2
    have p1 := pos ((C.S x0).w d0) v1; have hStep16 := pos ((C.S x0).w d0) v3; have projectiveDenominator := pos ((C.S x0).w d0) hRatioOneThreeNe
    have pt := pos ((C.S x0).w d0) hPair01_2
    have eq := (pow_left_inj₀ zero_le' zero_le' (by norm_num)).1 (hEvenRename.trans p.symm)
    rw [hg, ← hEvenRename]
    unfold weightedLogDerivSeventhPower at eq ⊢
    generalize logDeriv2 D (v 1 / v 3) = y at eq one_le_Co projectiveDenominator ⊢
    generalize logDeriv2 D (v 2 / v 3) = z at eq one_le_Co ⊢
    generalize logDeriv2 D (v 0 / v 1) = t at eq one_le_Co pt
    have := p1.ne'; have := hStep16.ne'; have := projectiveDenominator.ne'
    have lt : (C.S x0).w d0 (v 0 * t) < (C.S x0).w d0 (v 2 * z) := by
      refine lt_of_pow_lt_pow_left₀ 7 zero_le' ?_
      have : (C.S x0).w d0 (v 2 * z) ^ 7 = (C.S x0).w d0 (v 0 * t) ^ 7 * ((C.S x0).w d0 (v 3) / (C.S x0).w d0 (v 1)) := by
        simp only [map_mul, map_pow, map_div₀, map_inv₀, Valuation.map_neg, hEntry01, hPP23Eq] at eq ⊢
        have k := congrArg (· * ((C.S x0).w d0 (v 3) ^ 4 * (C.S x0).w d0 (v 1) ^ 3 / (C.S x0).w d0 y ^ 7)) eq
        refine Eq.trans ?_ (k.trans ?_) <;> field_simp
      rw [this]
      exact lt_mul_of_one_lt_right (pow_pos (by rw [map_mul, hEntry01]; exact mul_pos p1 pt) _) ((one_lt_div₀ p1).2 hRealProp)
    have eβ : (C.S x0).w d0 (v 0 + v 1) = (C.S x0).w d0 (v 3) * (C.S x0).w d0 z / (C.S x0).w d0 y := by
      rw [eq_div_iff projectiveDenominator.ne', ← map_mul, one_le_Co, Valuation.map_neg, Valuation.map_add_eq_of_lt_left _ lt, map_mul, hPP23Eq]
    simp only [map_mul, map_pow, map_div₀, map_inv₀, Valuation.map_neg, hEntry01, hPP23Eq, eβ]
    field_simp
  let P := fun w : Valuation F Γ => FirstTwoBelowLast w v ∧ w (logDeriv2 D (v 0 / v 1)) < w (logDeriv2 D (v 0 / v 3))
  let val := fun e : Σ x, (C.S x).Dir => if P ((C.S e.1).w e.2) then (C.S e.1).w e.2 (g ^ 7) else 0
  have h2 : ∀ e e', C.Edge e e' → val e ≠ 0 →
      val e' ≠ 0 ∧ ∃ l : ℝ, 0 < l ∧ size2 (val e') = size2 (val e) - l * secondaryOrder (val e) := fun e e' he n => by
    obtain ⟨-, -, l, -, t⟩ := C.edge e e' he
    have c : ∀ a b : F, a ∈ boundedLaurentProducts 1 (comparisonList D ((C.S e.1).δ e.2) u) → b ∈ boundedLaurentProducts 1 (comparisonList D ((C.S e.1).δ e.2) u) →
        (C.S e.1).w e.2 a < (C.S e.1).w e.2 b → (C.S e'.1).w e'.2 a < (C.S e'.1).w e'.2 b := fun a b ha hb => by
      rw [← not_le, ← not_le, valuation_le_iff_of_agree (fun g hg => (t g (sub _ _ hg)).2.2) (mem_bounded_products_mono (by norm_num) hb)
        (mem_bounded_products_mono (by norm_num) ha)]
      exact id
    have p : P ((C.S e.1).w e.2) := by by_contra k; exact n (if_neg k)
    have p' : P ((C.S e'.1).w e'.2) :=
      ⟨⟨c _ _ (mu _ 0) (mu _ 3) p.1.1, c _ _ (mu _ 1) (mu _ 3) p.1.2⟩, c _ _ (normExponent _ 0 1) (normExponent _ 0 3) p.2⟩
    simp only [val, if_pos p, if_pos p']
    refine C.dim_sub_order_of_edge he (sub _ _ ?_) (by simp [hStepAux5])
    rw [hg]
    exact mem_bounded_products_mono (by norm_num) (bounded_products_pow 7 (bounded_products_mul (pow_ne_zero 7 (div_ne_zero hBetaPos v3)) (bounded_products_pow 7
      (div_mem_bounded_products one_pos (pair_sum_mem_cone_generators _ u (σ 0) (σ 1)) (coord_mem_comparison_list D _ u (σ 3)) v3)) (bounded_products_mul (pow_ne_zero 2 ne.2)
      (bounded_products_pow 2 (hMeetEq _ 1 3 3)) (bounded_products_pow 6 (div_mem_bounded_products one_pos (coord_mem_comparison_list D _ u (σ 3)) (coord_mem_comparison_list D _ u (σ 1)) v1)))))
  have h3 : ∀ e, (∃ e', C.Edge e e') ∨ 0 ≤ secondaryOrder (val e) := fun ⟨x, d⟩ => (hPt ⟨x, d⟩).elim .inl fun ⟨h1, h2⟩ =>
    (hPairE2 ⟨x, d⟩).imp_right fun h4 => by
      by_cases p : P ((C.S x).w d)
      swap
      · simp only [val, if_neg p]; simp [secondaryOrder]
      have sampleDegrees := (p.1.last_two_eq_max firstCost).2.trans (hNormLeR _)
      have c : 0 ≤ secondaryOrder ((C.S x).w d (weightedLogDerivSeventhPower D v 1 3 3)) := (h2 _ _ _ sampleDegrees ne.2).1
      have k := h1 (σ 1)
      rw [normalizedCoordOrder, ← sampleDegrees] at k
      change secondaryOrder ((C.S x).w d (v 1)) - secondaryOrder ((C.S x).w d (v 3)) = 0 ∨ 7 ≤ secondaryOrder ((C.S x).w d (v 1)) - secondaryOrder ((C.S x).w d (v 3)) at k
      change min (secondaryOrder ((C.S x).w d (v 0))) (secondaryOrder ((C.S x).w d (v 1))) ≤ secondaryOrder ((C.S x).w d (v 0 + v 1)) at h4
      rw [(radius2 x d p.1 p.2).2, min_self] at h4
      simp only [val, if_pos p]
      rw [map_pow, valuation_order_pow16 (by simp [hStepAux5]), hg, map_mul, map_mul, map_pow, map_pow, map_pow,
        valuation_order_mul29 (by simp [hBetaPos, v3]) (by simp [ne, v1, v3]), valuation_order_mul29 (by simp [ne]) (by simp [v1, v3]), valuation_order_pow16 (by simp [hBetaPos, v3]),
        valuation_order_pow16 (by simp [ne]), valuation_order_pow16 (by simp [v1, v3]), valuation_order_div3 hBetaPos v3, valuation_order_div3 v3 v1]
      push_cast; omega
  have p0 : P ((C.S x0).w d0) := ⟨real2, DirectionalValuationSystem.direction_lt_of_base_lt9 _ d0 (hrZeroCond un)⟩
  have q0 : (C.S x0).w d0 ((v 3 / v 1) ^ 7) ≠ 0 := by simp [v1, v3]
  have b_le_T : size2 ((C.S x0).w d0 ((v 3 / v 1) ^ 7)) = 0 := by
    rw [(C.S x0).size, map_pow, map_div₀, (un 3).trans (un 1).symm, div_self (pos _ v1).ne', one_pow, dim_one17]
  have relativeMass : size2 (val ⟨x0, d0⟩) = size2 X := by simp only [val, if_pos p0]; rw [start, dim_mul23 hNonneg7 q0, b_le_T, add_zero]
  have hUnitPoint : secondaryOrder (val ⟨x0, d0⟩) < 0 := by
    have : 1 < (C.S x0).w d0 ((v 3 / v 1) ^ 7) := by
      rw [map_pow, map_div₀]; exact one_lt_pow₀ ((one_lt_div₀ (pos _ v1)).2 real2.2) (by norm_num)
    rw [lt_iff_dim_lt_or_eq_and_order_gt one_ne_zero q0, b_le_T, dim_one17, valuation_order_one5] at this
    simp only [val, if_pos p0]; rw [start, valuation_order_mul29 hNonneg7 q0, hSubsetX, zero_add]
    exact (this.resolve_left (lt_irrefl _)).2
  obtain ⟨e1, he⟩ := (h3 ⟨x0, d0⟩).resolve_right hUnitPoint.not_ge
  obtain ⟨n1, l, hl, e⟩ := h2 _ _ he (by simp only [val, if_pos p0]; simp [hStepAux5])
  have b1 : size2 X < size2 (val e1) := by
    have : (secondaryOrder (val ⟨x0, d0⟩) : ℝ) < 0 := by exact_mod_cast hUnitPoint
    rw [e, relativeMass]; nlinarith
  refine (C.max val (size2 X < ·) (fun _ _ => lt_of_lt_of_le) (fun x d n b => ?_) h2 h3 n1 b1).elim fun Y y =>
    hUnitPoint.ne ((congrArg secondaryOrder (y.2.2 _)).trans y.2.1)
  have p : P ((C.S x).w d) := by by_contra k; exact n (if_neg k)
  simp only [val, if_pos p] at b
  have pc : P (C.S x).projectedUnitValuation := by
    by_contra k
    refine absurd (dim_le_of_le20 (a := (C.S x).projectedUnitValuation (g ^ 7)) (b := X) (by simp [hStepAux5]) ?_) (not_le.2 ((C.S x).size d _ ▸ b))
    obtain ⟨a1, a2⟩ := radius2 x d p.1 p.2
    have a1 := back x d a1; have a2 := back x d a2
    have hAddLe : (C.S x).projectedUnitValuation (v 0 + v 1) ≤ (C.S x).projectedUnitValuation (v 1) := (C.S x).projectedUnitValuation.map_add_le a2.le le_rfl
    rw [map_pow]
    by_cases o : FirstTwoBelowLast (C.S x).projectedUnitValuation v
    · rw [← c0 x d p.1, show g = weightedLogDerivSeventhPower D v 0 1 3 * weightedLogDerivSeventhPower D v 1 3 3 * (((v 0 + v 1) / v 1) ^ 7 *
        (logDeriv2 D (v 1 / v 3) / logDeriv2 D (v 0 / v 1)) ^ 7 * (v 1 / v 0)) by
          rw [hg]; unfold weightedLogDerivSeventhPower; generalize logDeriv2 D (v 1 / v 3) = y; generalize logDeriv2 D (v 0 / v 1) = t at hPair01_2 ⊢; field_simp,
        map_mul _ _ (_ * (v 1 / v 0))]
      refine pow_le_pow_left₀ zero_le' (mul_le_of_le_one_right' ?_) 7
      rw [map_mul, map_mul, map_pow, map_pow, map_div₀, map_div₀, map_div₀, a2, div_self (pos _ v1).ne', mul_one, a1]
      exact mul_le_one' (pow_le_one₀ zero_le' ((div_le_one₀ (pos _ v1)).2 hAddLe))
        (pow_le_one₀ zero_le' ((div_le_one₀ (pos _ hPair01_2)).2 (not_lt.1 fun c => k ⟨o, c⟩)))
    have un := units x d p.1 o a2
    have hPos13 : n746359 (C.S x).projectedUnitValuation v ≠ 0 := un 1 ▸ (pos _ v1).ne'
    have normalize_permutation_endpoints := pp_le_pair_max (D := D) (C.S x).projectedUnitValuation v 1 3
    rw [← firstSixCoordinate x, hg, map_mul, map_mul, map_pow, map_pow, map_pow, map_div₀, map_div₀, un 3, un 1, div_self hPos13, one_pow, mul_one,
      ← pp_eq_valuation_of_maximal_coord (un 3)]
    by_cases z : o153732 D (C.S x).projectedUnitValuation v < f670928 D (C.S x).projectedUnitValuation v
    · rw [(hCost2 x).2.2 z]
      refine le_max_of_le_left (le_max_of_le_right ?_)
      rw [pairMaxRatio, un 0, un 1, un 2, un 3, max_self, min_self, div_self hPos13, one_pow, div_one]
      gcongr
    have nz : ¬ HasSubmaximalPairing D (C.S x).projectedUnitValuation v := by
      rintro ⟨i, hi⟩
      have := (hD K F D _ (firstCost.comp_perm (Equiv.swap 1 i.succ)) _ (by rw [derivative_bound_comp_perm]; exact pairing_gap_transfer_dir firstCost.ne _ d _ hi)).1
      rw [max_valuation_comp_perm, ← (p.1.last_two_eq_max firstCost).2] at this
      fin_cases i
      · exact z (by rw [permutePairing, o153732, pp_perm _ v _ 0 1, pp_perm _ v _ 2 3] at hi; exact hi)
      · exact this.ne ((Valuation.map_add_eq_of_lt_right _ ((p.1.last_two_eq_max firstCost).1 ▸ p.1.1)).trans (p.1.last_two_eq_max firstCost).1)
      · exact this.ne (Valuation.map_add_eq_of_lt_right _ p.1.1)
    rw [pairingGrowth, dif_neg nz, show 14 = 2 * 7 from rfl, pow_mul]
    exact pow_le_pow_left₀ zero_le' ((mul_le_of_le_one_left' (pow_le_one₀ zero_le' ((div_le_one₀ (zero_lt_iff.2 hPos13)).2
      (un 1 ▸ hAddLe)))).trans (pow_le_pow_left₀ zero_le' (le_max_of_le_left normalize_permutation_endpoints) 2)) 7
  have all : ∀ d', P ((C.S x).w d') := fun d' =>
    ⟨⟨DirectionalValuationSystem.direction_lt_of_base_lt9 _ d' pc.1.1, DirectionalValuationSystem.direction_lt_of_base_lt9 _ d' pc.1.2⟩, DirectionalValuationSystem.direction_lt_of_base_lt9 _ d' pc.2⟩
  simp only [val, if_pos (all _)]
  exact ⟨fun d' => ⟨by simp [hStepAux5], by simp only [(C.S x).size]⟩,
    fun h => eq_zero_of_nonneg_of_finsum_nonpos ((C.S x).fin _) h ((C.S x).sum _).le⟩

end ArithmeticCore.DiophantineExamples
