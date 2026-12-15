/- Reading edition
Constructs quadrilateral valuation data from logarithmic derivative approximations using a
finite test set, rescaling the derivation and normalizing the constant parameters.
-/

import P.Arithmetic.Q.QuadrilateralBoundaryOrderPropagation

noncomputable section
namespace ArithmeticCore.QuadrilateralBound
open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth ArithmeticCore.DiophantineExamples

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F}
  {B : Set F} {T : (F → F) → (F → F) → Set F} {C : SquareStepGraph D B T}
local notation "ι" => algebraMap K F
def labelVector (a b : K) : Fin 4 → K := ![a - b, a, b, 0]
def deltaLabelVector (δ : F → F) (r : K) (i : Fin 4) : F := labelVector (δ (ι 1)) (δ (ι r)) i
variable (D u) in
def quadrilateralTestSet (a b : K) (δ : F → F) : Set F :=
  (⋃ m, Set.image2 (· / ·) {x | x ∈ valuationTestList (a⁻¹ • D) (permutePairs m u) (permutePairs m fun i => ι (labelVector 1 (b / a) i)) (permutePairs m (deltaLabelVector δ (b / a))) δ}
    {x | x ∈ valuationTestList (a⁻¹ • D) (permutePairs m u) (permutePairs m fun i => ι (labelVector 1 (b / a) i)) (permutePairs m (deltaLabelVector δ (b / a))) δ}) ∪
  ⋃ q : Fin 4 × Fin 4, {logDerivError D u (fun i => ι (labelVector a b i)) q.1 q.2, u q.1 / u q.2, ι 2, ι (labelVector a b q.1 - labelVector a b q.2)}
theorem finite_quadrilateral_test_set (a b : K) (δ : F → F) : (quadrilateralTestSet D u a b δ).Finite :=
  (Set.finite_iUnion fun _ => (List.finite_toSet _).image2 _ (List.finite_toSet _)).union
    (Set.finite_iUnion fun _ => Set.toFinite _)
theorem log_deriv_smul (c : K) (g : F) : logDeriv2 (c • D) g = ι c * logDeriv2 D g := by
  rw [logDeriv2, logDeriv2, Derivation.smul_apply, Algebra.smul_def, mul_div_assoc]
theorem triple_form_smul_derivation (c : K) (δ q : F → F) (g h : F) : quadraticSymbol (c • D) δ q g h = ι c ^ 2 * quadraticSymbol D δ q g h := by
  simp only [quadraticSymbol, log_deriv_smul, halfSymbol, symbol, Derivation.smul_apply, Algebra.smul_def]; ring
theorem parameter_tuple_algebra_map (a b : K) : ∀ i, labelVector (ι a) (ι b) i = ι (labelVector a b i) :=
  fin_four_elim (map_sub _ _ _).symm rfl rfl (map_zero _).symm
theorem log_deriv_diff_eq_log_deriv_ratio (hu : ∀ i, u i ≠ 0) (i j : Fin 4) : logDerivDiff D u i j = logDeriv2 D (u i / u j) := (log_deriv_div10 (hu i) (hu j)).symm
theorem edge_or_nonneg_log_deriv_error_order (N : ∀ i, u i ≠ 0) (hB : ∀ i, u i ∈ B) (mem_roots_map_of_eval_eq_zero : ∀ e i j, u i / u j ∈ directionTestSet C e) (e : VertexDirection C) {i j : Fin 4} (c : K)
    (hT : logDeriv2 D (u i / u j) - ι c ∈ directionTestSet C e) (a : W C e (u i) = W C e (u j)) :
    (∃ e', C.Edge e e') ∨ 0 ≤ secondaryOrder (W C e (logDeriv2 D (u i / u j) - ι c)) := by
  refine (C.kinds e.1 e.2).imp_right fun b => ?_
  rcases b with ⟨R, r1, r2⟩ | ⟨v, valuation_second_log_deriv_diff_eq_one, -, first_index_card_le_two_pow_T, -, first_size_le_two_pow_T⟩
  · have : ∀ i, D (u i) / u i ∈ R := fun i => by
      rw [div_eq_mul_inv]; exact mul_mem (r2 _ (r1 _ (hB i)).1).1 (r1 _ (hB i)).2
    rw [log_deriv_div10 (N i) (N j)]
    exact (r2 _ (sub_mem (sub_mem (this i) (this j)) (R.algebraMap_mem c))).2.2.2
  · have k : v (u i / u j) = 1 := valuation_eq_one_of_order_eq_zero valuation_second_log_deriv_diff_eq_one (div_ne_zero (N i) (N j)) (by
      rw [← (first_size_le_two_pow_T _ (mem_roots_map_of_eval_eq_zero e i j)).1, map_div₀, a, div_self (valuation_pos_of_ne_zero _ (N j)).ne', valuation_order_one5])
    have := smul_derivation_mem_valuationSubring valuation_second_log_deriv_diff_eq_one first_index_card_le_two_pow_T 1 _ k.le
    rw [one_smul] at this
    rw [(first_size_le_two_pow_T _ hT).1, logDeriv2, div_eq_mul_inv (D _)]
    exact (valuation_le_one_iff_order_nonneg2 valuation_second_log_deriv_diff_eq_one).1 (sub_mem (mul_mem this (inv_mem_valuation_subring_of_eq_one k)) (algebra_map_mem_valuation_subring2 valuation_second_log_deriv_diff_eq_one c))

theorem exists_quadrilateral_data [IsAlgClosed K] [CharZero K] (s : DiophantineExamples.NondegenerateSolution D u) (f : AtNormalizedPlaces K u fun _ e => e = 0 ∨ 7 ≤ e) {a b : K}
    (hB : ∀ m, u m ∈ B ∧ logDerivWronskian (a⁻¹ • D) (permutePairs m u) ∈ B) (hT : ∀ δ q, quadrilateralTestSet D u a b δ ⊆ T δ q) {l : K → K}
    (hl : ∀ x d c, (C.S x).δ d (ι c) = ι (l c)) (mv : ∃ e : VertexDirection C, HasNonconstantReduction u (C.S e.1))
    (hNormHeight2 : ∀ e m, BelowMaximum u m (W C e) → withinBounds u m (W C e)) {L : Γ} (hNonneg2 : L ≠ 0) (hCoordAux : secondaryOrder L = 0)
    (hL : ∀ x, AllCoordinatesMaximal u (C.S x).projectedUnitValuation → (∀ i j, i ≠ j → (C.S x).projectedUnitValuation (logDeriv2 D (u i / u j)) = L) ∧
      (C.S x).projectedUnitValuation (sumLogDerivRatios D u) ≤ (C.S x).projectedUnitValuation 2 * L ∧ ∀ d i j k, i ≠ j → i ≠ k → j ≠ k →
        (C.S x).projectedUnitValuation (quadraticSymbol D ((C.S x).δ d) (C.q x d) (-u i / u k) (-u j / u k)) < L ^ 2)
    {e0 : VertexDirection C} {v : Valuation F Γ} (hWitness : agreesWithPlaceOn (C.S e0.1) (C.q e0.1 e0.2) (directionTestSet C e0) e0.2 v) (v0 : v (u 0) < n746359 v u)
    (va : v (u 1) = v (u 3) → v (logDeriv2 D (u 1 / u 3) - ι a) < 1) (vb : v (u 2) = v (u 3) → v (logDeriv2 D (u 2 / u 3) - ι b) < 1) :
    ∃ E θ η t, QuadrilateralValuationData E u θ η C t := by
  haveI : CharZero F := (RingHom.charZero_iff (algebraMap K F).injective).1 inferInstance
  obtain ⟨p, hp⟩ : ∃ p : Fin 4 → Fin 4 → F, ∀ i j, p i j = logDeriv2 D (u i / u j) - ι (labelVector a b i - labelVector a b j) := ⟨_, fun _ _ => rfl⟩
  have hp' : ∀ i j, p i j = logDerivError D u (fun i => ι (labelVector a b i)) i j := fun i j => by rw [hp, logDerivError, log_deriv_diff_eq_log_deriv_ratio s.ne, map_sub]
  have tm : ∀ e i j, p i j ∈ directionTestSet C e ∧ u i / u j ∈ directionTestSet C e ∧ ι 2 ∈ directionTestSet C e ∧ ι (labelVector a b i - labelVector a b j) ∈ directionTestSet C e :=
    fun e i j => ⟨hT _ _ (Or.inr (Set.mem_iUnion.2 ⟨(i, j), Or.inl (hp' i j)⟩)),
      hT _ _ (Or.inr (Set.mem_iUnion.2 ⟨(i, j), Or.inr (Or.inl rfl)⟩)),
      hT _ _ (Or.inr (Set.mem_iUnion.2 ⟨(i, j), Or.inr (Or.inr (Or.inl rfl))⟩)),
      hT _ _ (Or.inr (Set.mem_iUnion.2 ⟨(i, j), Or.inr (Or.inr (Or.inr rfl))⟩))⟩
  have N : QuadrilateralCompatibility u C := ⟨s.ne, fun e i j => (tm e i j).2.1, hNormHeight2, mv⟩
  have two : ∀ x, (C.S x).projectedUnitValuation 2 = (C.S C.root).projectedUnitValuation 2 := fun x => by
    simpa only [map_ofNat] using base_valuation_algebra_map_eq C 2 (fun e => (tm e 0 0).2.2.1) C.root x
  have t0 := (valuation_pos_of_ne_zero (C.S C.root).projectedUnitValuation (two_ne_zero (α := F))).ne'
  have option_elim_map_eq_comp := fun j => maximal_of_ratio_bounds_transfer (j := j) s.ne fun i j => (hWitness.2.2.2.2 _ (N.mem_roots_map_of_eval_eq_zero e0 i j)).2
  have s0 : BelowMaximum u 0 (W C e0) := (valuation_le_coordinate_sup _ _ _).lt_of_ne fun z => v0.ne (option_elim_map_eq_comp 0 z)
  have hUnitPoint : withinBounds u 0 v := fun i hi => option_elim_map_eq_comp i (hNormHeight2 e0 0 s0 i hi)
  have co : ∀ i j k, p i k - p i j = p j k := fun i j k => by simp only [hp', logDerivError, logDerivDiff]; ring
  have pa : ∀ I J : Fin 4 → Fin 4, (∀ m, I m ≠ m ∧ J m ≠ m) → v (p (I 0) (J 0)) < 1 →
      (∀ m, p (I m) (J m) = p (I 0) (J 0) ∨ p (I 0) (J 0) - p (I m) (J m) = sumLogDerivRatios D u) →
      ∀ x m, withinBounds u m (C.S x).projectedUnitValuation → (C.S x).projectedUnitValuation (p (I m) (J m)) ≤ (C.S C.root).projectedUnitValuation 2 * L := fun I J h1 h2 h3 => by
    have r : ∀ e m, withinBounds u m (W C e) → (∃ e', C.Edge e e') ∨ 0 ≤ secondaryOrder (W C e (p (I m) (J m))) := fun e m o => by
      rw [hp]
      exact edge_or_nonneg_log_deriv_error_order s.ne (fun i => (hB i).1) N.mem_roots_map_of_eval_eq_zero e _ (hp _ _ ▸ (tm e _ _).1) ((o _ (h1 m).1).trans (o _ (h1 m).2).symm)
    refine ((N.uniform_bound_or_order_eq_zero (fun m => p (I m) (J m)) (p (I 0) (J 0)) (mul_ne_zero t0 hNonneg2)
      (by rw [valuation_order_mul29 t0 hNonneg2, hCoordAux, (C.S _).real2, add_zero]) (fun e m => ⟨(tm e _ _).1, (tm e _ _).1⟩) (fun x m c k => ?_)
      (fun e m c => r e m (hNormHeight2 e m c)) fun e c => r e 0 (c.within_bounds 0)).resolve_right fun k => ?_).2
    · rcases h3 m with z | z
      · simp only [z] at k ⊢; exact target_matches (k.elim id id)
      · have g := (hL x c).2.1
        rw [two, ← z] at g
        rw [Valuation.map_sub_swap]
        exact g.trans_lt (k.elim (fun y => y.trans_eq ((C.S x).projectedUnitValuation.map_eq_of_sub_lt (g.trans_lt y)).symm) id)
    · exact h2.ne (valuation_eq_one_of_order_eq_zero hWitness.1 (k e0 0 s0).1 ((hWitness.2.2.2.2 _ (tm e0 _ _).1).1.symm.trans (k e0 0 s0).2))
  have v1 : v (p 1 3) < 1 := by
    rw [hp, show labelVector a b 1 - labelVector a b 3 = a from sub_zero a]; exact va ((hUnitPoint 1 (by decide)).trans (hUnitPoint 3 (by decide)).symm)
  have v2 : v (p 2 3) < 1 := by
    rw [hp, show labelVector a b 2 - labelVector a b 3 = b from sub_zero b]; exact vb ((hUnitPoint 2 (by decide)).trans (hUnitPoint 3 (by decide)).symm)
  have eg : p 2 3 - p 1 0 = sumLogDerivRatios D u := by
    simp only [hp', logDerivError, sumLogDerivRatios, ← log_deriv_diff_eq_log_deriv_ratio s.ne, logDerivDiff, map_sub, map_zero, labelVector,
      Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hConjEq4 : p 2 1 - p 3 0 = sumLogDerivRatios D u := by linear_combination eg - co 2 1 3 + co 1 3 0
  have hFirstProduct := pa ![2, 2, 1, 1] ![3, 3, 0, 0] (by decide) v2 (fin_four_elim (Or.inl rfl) (Or.inl rfl) (Or.inr eg) (Or.inr eg))
  have hSecondProduct := pa ![2, 3, 3, 2] ![1, 0, 0, 1] (by decide) ((congrArg v (show p 2 1 = p 2 3 - p 1 3 by
    linear_combination -co 2 1 3)).trans_lt
    (v.map_sub_lt v2 v1)) (fin_four_elim (Or.inl rfl) (Or.inr hConjEq4) (Or.inr hConjEq4) (Or.inl rfl))
  have pp : ∀ x i j, (C.S x).projectedUnitValuation (u i) = n746359 (C.S x).projectedUnitValuation u → (C.S x).projectedUnitValuation (u j) = n746359 (C.S x).projectedUnitValuation u →
      (C.S x).projectedUnitValuation (p i j) ≤ (C.S C.root).projectedUnitValuation 2 * L := fun x i j hi hj => by
    obtain ⟨m, o, m1, rho_inv_mul_rho⟩ : ∃ m, withinBounds u m (C.S x).projectedUnitValuation ∧ i ≠ m ∧ j ≠ m := by
      rcases all_maximal_or_exists_below_max (C.S x).projectedUnitValuation u with c | ⟨m, c⟩
      · exact ((by decide : ∀ i j : Fin 4, ∃ m, i ≠ m ∧ j ≠ m) i j).imp fun m z => ⟨c.within_bounds m, z⟩
      · exact ⟨m, (hNormHeight2 ⟨x, (N.nonempty_dir x).some⟩ m (c.of_base2 _)).up, fun z => c.ne (z ▸ hi), fun z => c.ne (z ▸ hj)⟩
    have hrZeroCond : ∀ i, (C.S x).projectedUnitValuation (p i i) ≤ (C.S C.root).projectedUnitValuation 2 * L := fun i => by rw [← co i i i, sub_self, map_zero]; exact zero_le'
    have tr : ∀ {i j k}, (C.S x).projectedUnitValuation (p i j) ≤ (C.S C.root).projectedUnitValuation 2 * L → (C.S x).projectedUnitValuation (p i k) ≤ (C.S C.root).projectedUnitValuation 2 * L →
        (C.S x).projectedUnitValuation (p j k) ≤ (C.S C.root).projectedUnitValuation 2 * L := fun {i j k} c c' => by
      rw [← co i j k]; exact (C.S x).projectedUnitValuation.map_sub_le c' c
    have key : ∀ m, withinBounds u m (C.S x).projectedUnitValuation → ∀ i, i ≠ m → (C.S x).projectedUnitValuation (p (permutePairs m id 2) i) ≤ (C.S C.root).projectedUnitValuation 2 * L :=
      fin_four_elim (fun o => fin_four_elim (fun z => (z rfl).elim) (fun _ => hSecondProduct x 0 o) (fun _ => hrZeroCond 2) fun _ => hFirstProduct x 0 o)
        (fun o => fin_four_elim (fun _ => hSecondProduct x 1 o) (fun z => (z rfl).elim) (fun _ => tr (hFirstProduct x 1 o) (hrZeroCond 2)) fun _ => hrZeroCond 3)
        (fun o => fin_four_elim (fun _ => hrZeroCond 0) (fun _ => tr (hFirstProduct x 2 o) (hrZeroCond 1)) (fun z => (z rfl).elim)
          fun _ => tr (hSecondProduct x 2 o) (hrZeroCond 3))
        fun o => fin_four_elim (fun _ => hFirstProduct x 3 o) (fun _ => hrZeroCond 1) (fun _ => tr (hSecondProduct x 3 o) (hrZeroCond 2)) fun z => (z rfl).elim
    exact tr (key m o i m1) (key m o j rho_inv_mul_rho)
  have sz : ∀ x i j, i ≠ j → (C.S x).projectedUnitValuation (ι (labelVector a b i - labelVector a b j)) = L := fun x i j c => by
    obtain ⟨e, m⟩ := mv
    have k := (hL _ (N.all_coordinates_maximal_of_label_symmetry m)).1 i j c
    have k' := (pp _ i j (N.all_coordinates_maximal_of_label_symmetry m i) (N.all_coordinates_maximal_of_label_symmetry m j)).trans_lt (mul_lt_of_lt_one_left (zero_lt_iff.2 hNonneg2) GaussNorm.base_two_lt_one)
    rw [hp, Valuation.map_sub_swap, ← k] at k'
    rw [base_valuation_algebra_map_eq C _ (fun e => (tm e i j).2.2.2) e.1 x, (C.S e.1).projectedUnitValuation.map_eq_of_sub_lt k', k]
  have haStep : ∀ x, (C.S x).projectedUnitValuation (ι a⁻¹) = L⁻¹ := fun x => by
    rw [map_inv₀, map_inv₀, ← sz x 1 3 (by decide), show labelVector a b 1 - labelVector a b 3 = a from sub_zero a]
  have a0 : a ≠ 0 := fun z => inv_ne_zero hNonneg2 (by rw [← haStep C.root, z]; simp)
  have ta : ∀ i, ι (labelVector 1 (b / a) i) = ι a⁻¹ * ι (labelVector a b i) := fun i => by
    rw [← map_mul]
    exact congrArg ι (fin_four_elim (P := fun i => labelVector 1 (b / a) i = a⁻¹ * labelVector a b i) (show 1 - b / a = a⁻¹ * (a - b) by field_simp)
      (inv_mul_cancel₀ a0).symm (div_eq_inv_mul b a) (mul_zero _).symm i)
  have un : ∀ x i j, i ≠ j → (C.S x).projectedUnitValuation (ι (labelVector 1 (b / a) i) - ι (labelVector 1 (b / a) j)) = 1 := fun x i j c => by
    rw [ta, ta, ← mul_sub, ← map_sub, map_mul, haStep, sz x i j c, inv_mul_cancel₀ hNonneg2]
  have sum : ∀ x y : K, ι (labelVector x y 0) + ι (labelVector x y 2) = ι (labelVector x y 1) + ι (labelVector x y 3) := fun x y => by
    rw [← map_add, ← map_add]; exact congrArg ι (show x - y + y = x + 0 by ring)
  refine ⟨a⁻¹ • D, fun i => ι (labelVector 1 (b / a) i), fun i => ι (labelVector (l 1) (l (b / a)) i), _, N,
    ⟨(Fin.sum_univ_four u).symm.trans s.eq, s.ne, sum _ _, sum _ _, fun i => Derivation.map_algebraMap _ _⟩,
    ⟨_, inv_ne_zero a0, rfl⟩, f, hB, fun i => ⟨⟨_, rfl⟩, _, rfl⟩, fun e m x hx y hy => ?_, two, un, fun x i j hi hj => ?_,
    fun x i j => ?_, fun x c d i j k c1 c2 finiteness_branch_of_auxiliary_results => ?_⟩
  · rw [show (fun i => ι (labelVector (l 1) (l (b / a)) i)) = deltaLabelVector (directionDelta C e) (b / a) from funext fun i => by
      rw [deltaLabelVector, directionDelta, hl, hl, parameter_tuple_algebra_map]] at hx hy
    exact hT _ _ (Or.inl (Set.mem_iUnion.2 ⟨m, x, hx, y, hy, rfl⟩))
  · rw [show logDerivError (a⁻¹ • D) u (fun i => ι (labelVector 1 (b / a) i)) i j = p i j * ι a⁻¹ by
      simp only [hp', logDerivError, logDerivDiff, log_deriv_smul, ta]; ring, map_mul, haStep, mul_inv_le_iff₀ (zero_lt_iff.2 hNonneg2), two]
    exact pp x i j hi hj
  · obtain ⟨r, hr⟩ := IsAlgClosed.exists_eq_mul_self (labelVector 1 (b / a) i - labelVector 1 (b / a) j)
    have e1 : ι r * ι r = ι (labelVector 1 (b / a) i) - ι (labelVector 1 (b / a) j) := by rw [← map_mul, ← hr, map_sub]
    refine ⟨ι r, r * l r - (labelVector (l 1) (l (b / a)) i - labelVector (l 1) (l (b / a)) j) / 2, fun d => ⟨e1, ?_, ?_⟩⟩
    · rw [hl, map_sub, map_div₀, map_mul, map_sub, map_ofNat]; ring
    have ap := base_derivation_approximation (C.S x) d
    have o : ∀ i, (C.S x).projectedUnitValuation (ι (labelVector 1 (b / a) i)) ≤ (C.S x).projectedUnitValuation 1 := fun i => by
      rcases eq_or_ne i 3 with rfl | c
      · simp [labelVector]
      · have := un x i 3 c
        rw [show labelVector 1 (b / a) 3 = 0 from rfl, map_zero, sub_zero] at this
        rw [this, map_one]
    have k : ∀ i, ∃ y ∈ (C.S x).projectedUnitValuation.valuationSubring,
        (C.S x).δ d (ι (labelVector 1 (b / a) i)) = ι (labelVector (l 1) (l (b / a)) i) + 2 * 1 * y := by
      refine fin_four_elim ?_ ⟨0, zero_mem _, by rw [hl, mul_zero, add_zero]; rfl⟩ ⟨0, zero_mem _, by rw [hl, mul_zero, add_zero]; rfl⟩
        ⟨0, zero_mem _, by simp [labelVector, delta_zero4 ap]⟩
      have := sub_error_mem_two_mul ap (o 1) (o 2)
      rwa [hl x d (labelVector 1 (b / a) 1), hl x d (labelVector 1 (b / a) 2), ← map_sub, ← map_sub] at this
    obtain ⟨one_le_y, _, k1_2⟩ := k i
    obtain ⟨y2, _, k2⟩ := k j
    obtain ⟨hCubeAux, _, hLower8⟩ := sub_error_mem_two_mul ap (o i) (o j)
    obtain ⟨hTripleLeQuadruple, _, hFirstTerm⟩ := mul_error_mem_two_mul ap (ι r) (ι r)
    have : ι r * ι r ∈ (C.S x).projectedUnitValuation.valuationSubring :=
      (congrArg (C.S x).projectedUnitValuation e1).trans_le (((C.S x).projectedUnitValuation.map_sub_le (o i) (o j)).trans_eq (map_one _))
    rw [← e1] at hLower8
    rw [hl x d r] at hFirstTerm
    rw [show ι (r * l r - (labelVector (l 1) (l (b / a)) i - labelVector (l 1) (l (b / a)) j) / 2) = one_le_y - y2 + hCubeAux - ι r * ι r * hTripleLeQuadruple by
      rw [map_sub, map_div₀, map_mul, map_sub, map_ofNat]; linear_combination (hLower8 - hFirstTerm + k1_2 - k2) / 2]
    vr
  · rw [triple_form_smul_derivation, map_mul, map_pow, haStep, inv_pow, inv_mul_lt_iff₀ (pow_pos (zero_lt_iff.2 hNonneg2) 2), mul_one]
    exact (hL x c).2.2 d i j k c1 c2 finiteness_branch_of_auxiliary_results

end ArithmeticCore.QuadrilateralBound
