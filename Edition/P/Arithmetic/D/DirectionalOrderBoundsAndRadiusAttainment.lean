/- Reading edition
Derives valuation order bounds for directions without outgoing edges and characterizes
which indices attain the total radius at the base and directional valuations.
-/

import P.Arithmetic.V.ValuationTransferForPairingGaps
import P.Arithmetic.C.CrossPairCoordinateBoundStatements

namespace ArithmeticCore.DiophantineExamples
open ArithmeticCore.ValuationComplexes Classical

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem normalized_pair_order_lower_bound {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) {v : Valuation F Γ} {i j n} (hn : secondaryOrder (v (u n)) = secondaryOrder (maxCoordValuation v u))
    (h1 : ∀ g, D g ≠ 0 → (0 ≤ secondaryOrder (v g) → 0 ≤ secondaryOrder (v (D g))) ∧ -1 ≤ secondaryOrder (v (D g)) - secondaryOrder (v g))
    (f : ∀ i, normalizedCoordOrder v u i = 0 ∨ 7 ≤ normalizedCoordOrder v u i) (n0 : weightedLogDerivSeventhPower D u i j n ≠ 0) :
    normalizedCoordOrder v u i + normalizedCoordOrder v u j - 7 ≤ secondaryOrder (v (weightedLogDerivSeventhPower D u i j n)) := by
  have hVectorNeZero : logDeriv2 D (u i / u j) ≠ 0 := fun z => n0 (by simp [weightedLogDerivSeventhPower, z])
  have d0 : D (u i / u j) ≠ 0 := fun z => hVectorNeZero (by simp [logDeriv2, z])
  have hRatioNeZero := div_ne_zero (hu i) (hu j)
  have M : ∀ a b : F, a ≠ 0 → b ≠ 0 → secondaryOrder (v (a * b)) = secondaryOrder (v a) + secondaryOrder (v b) := fun a b ha hb => by
    rw [map_mul, valuation_order_mul29 (by simpa) (by simpa)]
  have P : ∀ (a : F) (k : ℕ), a ≠ 0 → secondaryOrder (v (a ^ k)) = k * secondaryOrder (v a) := fun a k ha => by
    rw [map_pow, valuation_order_pow16 (by simpa)]
  have a1 := M _ _ hRatioNeZero (hu j)
  have a2 := M _ _ hVectorNeZero hRatioNeZero
  have a3 := M _ _ (inv_ne_zero (hu n)) (hu n)
  rw [div_mul_cancel₀ _ (hu j)] at a1
  rw [show logDeriv2 D (u i / u j) * (u i / u j) = D (u i / u j) from div_mul_cancel₀ _ hRatioNeZero] at a2
  rw [inv_mul_cancel₀ (hu n), map_one, valuation_order_one5] at a3
  have := h1 _ d0; have hFiniteI := f i; have fj := f j
  unfold normalizedCoordOrder at hFiniteI fj ⊢
  rw [weightedLogDerivSeventhPower, M _ _ (by simp [hu]) (by simp [hu, hVectorNeZero]), M _ _ (hu i) (by simp [hu, hVectorNeZero]), M _ _ (hu j) (by simp [hVectorNeZero]),
    P _ _ (inv_ne_zero (hu n)), P _ _ hVectorNeZero]
  push_cast; omega

theorem outgoing_edge_or_pair_order_bounds {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (f : AtNormalizedPlaces K u fun _ e => e = 0 ∨ 7 ≤ e) {B : Set F}
    (hB : base_proof u ⊆ B) (C : SquareStepGraph D B fun δ q => extendedComparisonSet D δ q u) (sub : ∀ δ q, pairing_radical_bound D δ u ⊆ extendedComparisonSet D δ q u)
    (e : Σ x, (C.S x).Dir) : (∃ e', C.Edge e e') ∨ ((∀ i, normalizedCoordOrder ((C.S e.1).w e.2) u i = 0 ∨ 7 ≤ normalizedCoordOrder ((C.S e.1).w e.2) u i) ∧
      ∀ i j n, (C.S e.1).w e.2 (u n) = maxCoordValuation ((C.S e.1).w e.2) u → weightedLogDerivSeventhPower D u i j n ≠ 0 →
        0 ≤ secondaryOrder ((C.S e.1).w e.2 (weightedLogDerivSeventhPower D u i j n)) ∧
        normalizedCoordOrder ((C.S e.1).w e.2) u i + normalizedCoordOrder ((C.S e.1).w e.2) u j - 7 ≤ secondaryOrder ((C.S e.1).w e.2 (weightedLogDerivSeventhPower D u i j n))) := by
  refine (C.kinds e.1 e.2).imp_right ?_
  rintro (h | ⟨v, hvProp5, to_absolute_value_apply, h1, -, h3⟩)
  · have o : ∀ i, normalizedCoordOrder ((C.S e.1).w e.2) u i = 0 := fun i => by
      obtain ⟨n, hn⟩ := exists_coordinate_eq_sup2 ((C.S e.1).w e.2) u
      rw [normalizedCoordOrder, ← hn, boundary_order_zero h (hB (.inl ⟨i, rfl⟩)), boundary_order_zero h (hB (.inl ⟨n, rfl⟩))]; rfl
    obtain ⟨R, h1, h2⟩ := h
    refine ⟨fun i => .inl (o i), fun i j n _ _ => ?_⟩
    have r := fun i => h1 _ (hB (.inl ⟨i, rfl⟩))
    have q : ∀ i j, u i / u j ∈ R := fun i j => div_eq_mul_inv (u i) (u j) ▸ R.mul_mem (r i).1 (r j).2
    have : logDeriv2 D (u i / u j) ∈ R := by
      rw [logDeriv2, div_eq_mul_inv (D _), inv_div]; exact R.mul_mem (h2 _ (q i j)).1 (q j i)
    have : 0 ≤ secondaryOrder ((C.S e.1).w e.2 (weightedLogDerivSeventhPower D u i j n)) :=
      (h2 _ (R.mul_mem (R.pow_mem (r n).2 2) (R.mul_mem (r i).1 (R.mul_mem (r j).1 (R.pow_mem this 7))))).2.2.2
    rw [o, o]; omega
  · have o := normalized_coord_order_eq_of_agree hu fun g hg => h3 g (sub _ _ hg)
    refine ⟨fun i => o i ▸ f v hvProp5 to_absolute_value_apply i, fun i j n hn n0 => ?_⟩
    have := o n
    rw [normalizedCoordOrder, normalizedCoordOrder, hn] at this
    rw [o, o, (h3 _ (sub _ _ (mem_bounded_products_mono (by norm_num) (weighted_log_deriv_mem_bounded_products _ hu i j n)))).1]
    exact ⟨pair_witness_order_nonneg hu (by omega) h1 (f v hvProp5 to_absolute_value_apply) n0, normalized_pair_order_lower_bound hu (by omega) h1 (f v hvProp5 to_absolute_value_apply) n0⟩

theorem not_label_symmetry_of_common_max {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (S : DirectionalValuationSystem 2 K F D) {i : Fin 4}
    (h : ∀ d, S.w d (u i) = maxCoordValuation (S.w d) u) : ¬ HasNonconstantReduction u S := by
  rintro ⟨n, j, hn, mv⟩
  have le : ∀ d, size2 (S.w d (u n)) = size2 (S.w d (u i)) ∧ secondaryOrder (S.w d (u i)) ≤ secondaryOrder (S.w d (u n)) := fun d => by
    have := (le_iff_dim_lt_or_eq_and_order_ge2 (by simp [hu]) (by simp [hu])).1 (valuation_eq_max_iff.1 (h d) n)
    have e : S.projectedUnitValuation (u n) = S.projectedUnitValuation (u i) := le_antisymm (DirectionalValuationSystem.base_indicator_le_of_direction_le S d (valuation_eq_max_iff.1 (h d) n)) (valuation_eq_max_iff.1 hn i)
    rw [S.size, S.size, e] at this ⊢
    exact this.resolve_left (lt_irrefl _)
  have z := eq_zero_of_nonneg_of_finsum_nonpos (S.fin (u n / u i)) (fun d => by rw [valuation_order_div3 (hu n) (hu i)]; have := (le d).2; omega)
    (S.sum _).le
  obtain ⟨c, hc⟩ := S.regular (u j / u n) fun d => by
    have := z d
    rw [valuation_order_div3 (hu n) (hu i)] at this
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 (by simp [hu])), eq_of_dim_eq_of_valuation_order_eq4 (by simp [hu]) (by simp [hu]) (le d).1 (by omega)]
    exact valuation_eq_max_iff.1 (h d) j
  exact mv c hc

theorem radius_attainment_iff_mem_source_set [IsAlgClosed K] [CharZero K] (hL : Loc) (hE : ComparisonSetRepresentations) {u : Fin 4 → F} (s : NondegenerateSolution D u)
    (S : DirectionalValuationSystem 2 K F D) {q0 q I} (b : ∃ t, IsDerivativeControlParameter2 S t) (h0 : QuadraticCorrectionBounds S.projectedUnitValuation S.δ0 q0) (h : ∀ d, QuadraticCorrectionBounds (S.w d) (S.δ d) (q d))
    (ty : FlatWithActiveSet u S q I) (d : S.Dir) (k : Fin 4) :
    (IsActiveIndex D S.projectedUnitValuation S.δ0 q0 u k ↔ k ∈ I) ∧ (IsActiveIndex D (S.w d) (S.δ d) (q d) u k ↔ k ∈ I) := by
  obtain ⟨-, hS, hC, hN, hA, -⟩ := hL
  obtain ⟨s0, s2⟩ := two_small_all_dirs S
  have hS0 := hS K F D u s _ _ _ s0 S.generatorPencil2 h0
  have sd := hS K F D u s _ _ _ (s2 d) (S.ap d) (h d)
  have hPowLt : ∀ {a X : Γ}, a < 1 → X ≠ 0 → a ^ 49 * X < X := fun ha hX =>
    mul_lt_of_lt_one_left (zero_lt_iff.2 hX) (pow_lt_one₀ zero_le' ha (by norm_num))
  have hRadiusOrderZero : secondaryOrder (pairingGrowth D S.projectedUnitValuation S.δ0 u) = 0 := by
    obtain ⟨g, -, g1, -⟩ := (hE K F D u s S.projectedUnitValuation _ S.δ0 q0).1 fun _ _ => Iff.rfl
    rw [g1, S.real2]
  have hTransferEq := eq_of_dim_eq_of_valuation_order_eq4 sd.1 hS0.1 (hC K F D u s S _ _ b h0 h d) ((ty.1 d).trans hRadiusOrderZero.symm)
  obtain ⟨τ, E, e⟩ := (hN K F D u s _ _ _ (s2 d) (S.ap d) (h d)).1 k
  have h' : ∃ c : Equiv.Perm (Fin 4) × F, c.1 0 = k ∧ IsAdmissibleAuxiliaryValue D (S.w d) (S.δ d) (q d) (u ∘ c.1) c.2 := ⟨(τ, E), e⟩
  have t := ty.2 k d
  rw [to_absolute_value_apply, dif_pos h'] at t
  obtain ⟨hChoiceLeft, hChoiceRight⟩ := h'.choose_spec
  generalize h'.choose.1 = ρ at t hChoiceLeft hChoiceRight
  generalize h'.choose.2 = G at t hChoiceRight
  have mv : ∀ σ : Equiv.Perm (Fin 4), σ 0 = k → (σ⁻¹ * ρ) 0 = 0 ∧ IsAdmissibleAuxiliaryValue D (S.w d) (S.δ d) (q d) ((u ∘ σ) ∘ ⇑(σ⁻¹ * ρ)) G ∧
      ∀ w, nu2 w (u ∘ σ) G = nu2 w (u ∘ ρ) G := fun σ c =>
    ⟨by simp [hChoiceLeft, ← c], by convert hChoiceRight using 1; ext; simp, fun w => by rw [nu_comp_perm_eq, nu_comp_perm_eq, c, hChoiceLeft]⟩
  have hPermValueBound : ∀ (w : Valuation F Γ) (σ : Equiv.Perm (Fin 4)) E X, nu2 w (u ∘ σ) (E - G) < X →
      (nu2 w (u ∘ σ) E = X ↔ nu2 w (u ∘ σ) G = X) := fun w σ E X lt => by
    simp only [nu_comp_perm_eq] at lt ⊢
    constructor <;> intro c
    · rw [← c] at lt ⊢; rw [w.map_eq_of_sub_lt (x := E) (y := G) (by rw [Valuation.map_sub_swap]; exact lt_of_mul_seventh_pow_seventh_lt lt)]
    · rw [← c] at lt ⊢; rw [w.map_eq_of_sub_lt (lt_of_mul_seventh_pow_seventh_lt lt)]
  have id : nu2 (S.w d) (u ∘ ρ) G = pairingGrowth D S.projectedUnitValuation S.δ0 u ↔ k ∈ I :=
    ⟨fun c => by by_contra n; obtain ⟨Y, -, hYLe12, y2⟩ := t.2 n; exact (hYLe12.trans_lt y2).ne c, t.1⟩
  have i0 : nu2 S.projectedUnitValuation (u ∘ ρ) G = pairingGrowth D S.projectedUnitValuation S.δ0 u ↔ k ∈ I := by
    unfold nu2 at t ⊢
    rw [← map_pow] at t ⊢
    generalize (_ : F) ^ 7 = G at t ⊢
    refine ⟨fun c => ?_, fun c => ?_⟩
    · by_contra n
      obtain ⟨Y, hYSpec, hYLe12, y2⟩ := t.2 n
      have normalized_ratio_properties : G ≠ 0 := fun z => hS0.1 (by simp [← c, z])
      have hYNeZero : Y ≠ 0 := fun z => normalized_ratio_properties (by simpa [z] using hYLe12)
      rw [le_iff_dim_lt_or_eq_and_order_ge2 (by simpa) hYNeZero, S.size, c] at hYLe12
      rw [lt_iff_dim_lt_or_eq_and_order_gt hYNeZero hS0.1, hRadiusOrderZero, hYSpec] at y2
      rcases hYLe12 with hYLe12 | hYLe12 <;> rcases y2 with y2 | y2 <;> first | linarith [hYLe12.1] | linarith | exact y2.2.false
    · have normalized_ratio_properties : G ≠ 0 := fun z => hS0.1 (by simp [← t.1 c, z])
      exact eq_of_dim_eq_of_valuation_order_eq4 (by simpa) hS0.1 (by rw [← t.1 c, S.size]) (by rw [hRadiusOrderZero, S.real2])
  have a0 := fun σ c E hEmbed13 => hPermValueBound S.projectedUnitValuation σ E _ ((hA K F D _ (s.comp_perm σ) S _ _ b h0 h d _ E G (mv σ c).1 hEmbed13
    (mv σ c).2.1).trans_lt (by rw [hS0.2.1]; exact hPowLt s0 hS0.1))
  refine ⟨⟨fun ⟨σ, E, c, hEmbed13, r⟩ => i0.1 ((mv σ c).2.2 _ ▸ (a0 σ c E hEmbed13).1 r), fun c => ?_⟩,
    ⟨fun ⟨σ, E, c, hEmbed13, r⟩ => id.1 ?_, fun c => ⟨ρ, G, hChoiceLeft, hChoiceRight, hTransferEq ▸ id.2 c⟩⟩⟩
  · obtain ⟨σ, E, c0, hEmbed13⟩ := (hN K F D u s _ _ _ s0 S.generatorPencil2 h0).1 k
    exact ⟨σ, E, c0, hEmbed13, (a0 σ c0 E hEmbed13).2 (((mv σ c0).2.2 _).trans (i0.2 c))⟩
  · rw [← hTransferEq, ← (mv σ c).2.2]
    exact (hPermValueBound _ σ E _ ((((hN K F D _ (s.comp_perm σ) _ _ _ (s2 d) (S.ap d) (h d)).2 E hEmbed13).2 _ G (mv σ c).1
      (mv σ c).2.1).trans_lt (by rw [sd.2.1]; exact hPowLt (s2 d) sd.1))).1 r

theorem radius_attainment_perm_iff {w : Valuation F Γ} {δ q : F → F} {u : Fin 4 → F} (τ : Equiv.Perm (Fin 4))
    (h : pairingGrowth D w δ (u ∘ τ) = pairingGrowth D w δ u) (k : Fin 4) : IsActiveIndex D w δ q (u ∘ τ) k ↔ IsActiveIndex D w δ q u (τ k) := by
  refine ⟨fun ⟨σ, E, c, i, r⟩ => ⟨τ * σ, E, by simp [c], i, h ▸ r⟩, fun ⟨σ, E, c, i, r⟩ => ?_⟩
  have e : (u ∘ τ) ∘ ⇑(τ⁻¹ * σ) = u ∘ σ := by ext; simp
  exact ⟨τ⁻¹ * σ, E, by simp [c], e ▸ i, by rw [e, h]; exact r⟩

theorem pp_perm (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by unfold pp; rw [max_valuation_comp_perm]; rfl
theorem derivative_bound_comp_perm (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) : pairValuationSup D w (u ∘ σ) = pairValuationSup D w u :=
  le_antisymm (Finset.sup_le fun c _ => (pp_perm w u σ _ _).trans_le (pp_le_pair_max w u _ _)) <| Finset.sup_le fun c _ => by
    simpa [pp_perm] using pp_le_pair_max (D := D) w (u ∘ σ) (σ.symm c.1) (σ.symm c.2)
theorem log_deriv_div10 {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : logDeriv2 D (a / b) = D a / a - D b / b := by
  rw [logDeriv2, D.leibniz_div]; simp only [smul_eq_mul]; field_simp
theorem pp_comm (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (i j : Fin 4) : pp D w u i j = pp D w u j i := by
  unfold pp
  rw [log_deriv_div10 (hu i) (hu j), log_deriv_div10 (hu j) (hu i), map_mul, map_mul w (u j * u i), mul_comm (u j), map_pow, map_pow,
    Valuation.map_sub_swap]

end ArithmeticCore.DiophantineExamples
