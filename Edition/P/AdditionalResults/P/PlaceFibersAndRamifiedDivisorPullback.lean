/- Reading edition
Establishes surjectivity and finiteness of place fibers, sums ramification indices to
obtain the morphism degree, and derives divisor pushforward and pullback formulas.
-/

module
public import P.AdditionalResults.F.FunctionFieldGenusAndDivisorSpaces

@[expose] public section

open Module IntermediateField
open scoped WithZero NNReal
noncomputable section
namespace coordinateData.V

variable {k F k' E k'' G : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [hasGraphSizeBound k F] [Field k']
  [IsAlgClosed k'] [Field E] [Algebra k' E] [hasGraphSizeBound k' E] [Field k''] [IsAlgClosed k''] [Field G]
  [Algebra k'' G] [hasGraphSizeBound k'' G]

omit [hasGraphSizeBound k F] [hasGraphSizeBound k' E] in
theorem map_transcendental (m : FunctionFieldMorphism k F k' E) {t : F} (h : Transcendental k t) : Transcendental k' (m.φ t) :=
  transcendental_iff_not_constant.2 fun ⟨a, ha⟩ => transcendental_iff_not_constant.1 h ⟨m.σ.symm a, m.φ.injective (by rw [m.comm, m.σ.apply_symm_apply, ha])⟩

omit [IsAlgClosed k] [hasGraphSizeBound k F] in
theorem transcendental_ne_zero {t : F} (h : Transcendental k t) : t ≠ 0 := fun z => h (z ▸ isAlgebraic_zero)

omit [IsAlgClosed k] [hasGraphSizeBound k F] [IsAlgClosed k'] [hasGraphSizeBound k' E] in
theorem adjoin_map_toSubfield_eq_map (m : FunctionFieldMorphism k F k' E) (t : F) : k'⟮m.φ t⟯.toSubfield = k⟮t⟯.toSubfield.map m.φ := by
  rw [adjoin_toSubfield, adjoin_toSubfield, RingHom.map_field_closure, Set.image_union,
    Set.image_singleton, ← Set.range_comp, show m.φ ∘ algebraMap k F = algebraMap k' E ∘ m.σ from
      funext m.comm, m.σ.surjective.range_comp]

omit [IsAlgClosed k] [hasGraphSizeBound k F] [IsAlgClosed k'] [hasGraphSizeBound k' E] in
theorem finrank_map_subfield_eq_mul_degree (m : FunctionFieldMorphism k F k' E) (A : Subfield F) : finrank (A.map m.φ) E = finrank A F * m.indexWeight := by
  rw [FunctionFieldMorphism.indexWeight, m.φ.fieldRange_eq_map, ← Subfield.relfinrank_mul_finrank_top ((Subfield.gc_map_comap m.φ).monotone_l le_top),
    Subfield.relfinrank_map_map, Subfield.relfinrank_top_right]

theorem over_induced_place (m : FunctionFieldMorphism k F k' E) (Q : Place2 k' E) : m.Over Q (m.upper_companion Q) := by
  obtain ⟨t, ht, -⟩ := hasGraphSizeBound.ex (k := k) (F := F)
  obtain ⟨P, hP⟩ := exists_place_of_valuation_subring (k := k) (Q.1.valuationSubring.comap m.φ) (fun z => by
    have w : ∀ f, Q.1 (m.φ f) ≤ 1 := fun f => z.ge (ValuationSubring.mem_top f)
    have a := Q.valuation_sub_ev_lt_one (w t)
    have b := w (t - algebraMap k F (m.σ.symm (Q.ev (m.φ t))))⁻¹
    rw [map_inv₀, map_sub, m.comm, m.σ.apply_symm_apply, map_inv₀, inv_le_one₀ (Q.1.pos_iff.2
      fun e => transcendental_iff_not_constant.1 (map_transcendental m ht) ⟨_, (sub_eq_zero.1 e).symm⟩)] at b
    exact a.not_ge b) fun a => (Q.order_nonneg_iff_valuation_le_one2 _).1 (by rw [m.comm, Q.order_algebraMap])
  exact Classical.epsilon_spec (p := m.Over Q) ⟨P, hP⟩

theorem exists_transcendental_unique_zero (P : Place2 k F) : ∃ t : F, Transcendental k t ∧ ∀ R : Place2 k F, 0 < R.ord2 t ↔ R = P := by
  obtain ⟨t, ht, -⟩ := hasGraphSizeBound.ex (k := k) (F := F)
  obtain ⟨n, a, b, ha, hb, -, rfl⟩ := exists_div_of_single_pole_functions P t
  obtain ⟨s, s1, s2⟩ : ∃ s ∈ combinedStageValue (n • point2 P), Transcendental k s := by
    by_contra! c
    exact ht ((div_eq_mul_inv a b).symm ▸ (not_not.1 (c a ha)).mul (not_not.1 (c b hb)).inv)
  have i : Transcendental k s⁻¹ := fun h => s2 (IsAlgebraic.inv_iff.1 h)
  have k : ∀ R : Place2 k F, 0 < R.ord2 s⁻¹ → R = P := fun R h => by
    by_contra c
    have := (mem_riemann_roch_iff_neg_le_order (transcendental_ne_zero s2)).1 s1 R
    rw [← zpow_neg_one, R.order_zpow2] at h
    simp [Ne.symm c] at this
    omega
  refine ⟨_, i, fun R => ⟨k R, fun e => ?_⟩⟩
  obtain ⟨R', h⟩ := exists_place_valuation_sub_constant_lt_one i 0
  rw [map_zero, sub_zero, ← R'.order_pos_iff_valuation_lt_one (transcendental_ne_zero i)] at h
  rwa [e, ← k R' h]

theorem FunctionFieldMorphism.finite_pairs (m : FunctionFieldMorphism k F k' E) : FiniteDimensional m.φ.fieldRange E := by
  obtain ⟨t, ht, -⟩ := hasGraphSizeBound.ex (k := k) (F := F)
  have := finite_dimensional_over_parameter (map_transcendental m ht)
  have h : k'⟮m.φ t⟯.toSubfield ≤ m.φ.fieldRange := by
    rw [adjoin_map_toSubfield_eq_map, m.φ.fieldRange_eq_map]
    exact (Subfield.gc_map_comap m.φ).monotone_l le_top
  let _ : Algebra k'⟮m.φ t⟯ m.φ.fieldRange := (Subfield.inclusion h).toAlgebra
  have : IsScalarTower k'⟮m.φ t⟯ m.φ.fieldRange E := .of_algebraMap_eq fun _ => rfl
  exact Module.Finite.of_restrictScalars_finite k'⟮m.φ t⟯ _ _

theorem FunctionFieldMorphism.degree_pos2 (m : FunctionFieldMorphism k F k' E) : 0 < m.indexWeight := have := m.finite_pairs; finrank_pos

theorem FunctionFieldMorphism.degree_comp (n : FunctionFieldMorphism k' E k'' G) (m : FunctionFieldMorphism k F k' E) :
    (n.comp m).indexWeight = n.indexWeight * m.indexWeight := by
  rw [mul_comm, FunctionFieldMorphism.indexWeight, ← show _ = (n.comp m).φ.fieldRange from RingHom.map_fieldRange n.φ m.φ]
  exact finrank_map_subfield_eq_mul_degree n _

theorem FunctionFieldMorphism.degree_eq_one_iff_surjective (m : FunctionFieldMorphism k F k' E) : m.indexWeight = 1 ↔ Function.Surjective m.φ := by
  rw [FunctionFieldMorphism.indexWeight, ← Subfield.relfinrank_top_right, Subfield.relfinrank_eq_one_iff, top_le_iff,
    RingHom.fieldRange_eq_top_iff]

theorem FunctionFieldMorphism.over_iff_image_eq (m : FunctionFieldMorphism k F k' E) (Q : Place2 k' E) (P : Place2 k F) :
    m.Over Q P ↔ m.upper_companion Q = P := ⟨fun h => Place2.eq_of_valuation_subring_le fun f hf => (h f).1 ((over_induced_place m Q f).2 hf), fun h => h ▸ over_induced_place m Q⟩

theorem FunctionFieldMorphism.image_eq_of_preserves_regularity (m : FunctionFieldMorphism k F k' E) {Q : Place2 k' E} {P : Place2 k F}
    (h : ∀ f, P.1 f ≤ 1 → Q.1 (m.φ f) ≤ 1) : m.upper_companion Q = P := (Place2.eq_of_valuation_subring_le fun f hf => (over_induced_place m Q f).1 (h f hf)).symm

theorem FunctionFieldMorphism.ramification_index_pos (m : FunctionFieldMorphism k F k' E) (Q : Place2 k' E) : 0 < m.e Q := by
  have h := (m.upper_companion Q).uniformizer_spec
  by_contra! c
  have := (Place2.order_nonneg_iff_valuation_le_one2 _ _).2 ((over_induced_place m Q ((m.upper_companion Q).u ^ (-1 : ℤ))).1 ((Q.order_nonneg_iff_valuation_le_one2 _).1 (by
    rw [map_zpow₀, Q.order_zpow2]; exact (neg_one_mul (m.e Q)).symm ▸ neg_nonneg.2 c)))
  rw [Place2.order_zpow2, h.2.1] at this
  omega

theorem FunctionFieldMorphism.order_map (m : FunctionFieldMorphism k F k' E) (Q : Place2 k' E) (f : F) :
    Q.ord2 (m.φ f) = m.e Q * (m.upper_companion Q).ord2 f := by
  rcases eq_or_ne f 0 with rfl | hfNeZero3
  · simp [Place2.ord2]
  obtain ⟨-, u1, u0⟩ := (m.upper_companion Q).uniformizer_spec
  have z := zpow_ne_zero (-(m.upper_companion Q).ord2 f) u0
  have k : ∀ n : ℤ, 0 ≤ Q.ord2 (m.φ ((f * (m.upper_companion Q).u ^ (-(m.upper_companion Q).ord2 f)) ^ n)) := fun n =>
    (Q.order_nonneg_iff_valuation_le_one2 _).2 ((over_induced_place m Q _).2 ((Place2.order_nonneg_iff_valuation_le_one2 _ _).1 (by
      rw [Place2.order_zpow2, Place2.order_mul3 _ hfNeZero3 z, Place2.order_zpow2, u1]; simp)))
  have a := k 1
  have b := k (-1)
  rw [map_zpow₀, Q.order_zpow2, map_mul, Q.order_mul3 ((map_ne_zero _).2 hfNeZero3) ((map_ne_zero _).2 z),
    map_zpow₀, Q.order_zpow2] at a b
  rw [FunctionFieldMorphism.e]
  linarith

theorem valuation_map_lt_one_iff2 (m : FunctionFieldMorphism k F k' E) (Q : Place2 k' E) (f : F) : Q.1 (m.φ f) < 1 ↔ (m.upper_companion Q).1 f < 1 := by
  rcases eq_or_ne f 0 with rfl | hfNeZero3
  · simp
  rw [← Q.order_pos_iff_valuation_lt_one ((map_ne_zero _).2 hfNeZero3), ← Place2.order_pos_iff_valuation_lt_one _ hfNeZero3, m.order_map, mul_pos_iff_of_pos_left (m.ramification_index_pos Q)]

theorem FunctionFieldMorphism.ev_map (m : FunctionFieldMorphism k F k' E) (Q : Place2 k' E) (f : F) :
    Q.ev (m.φ f) = m.σ ((m.upper_companion Q).ev f) := by
  rcases le_or_gt ((m.upper_companion Q).1 f) 1 with h | h
  · refine Q.ev_eq_of_residue ?_
    rw [← m.comm, ← map_sub, valuation_map_lt_one_iff2]
    exact Place2.valuation_sub_ev_lt_one _ h
  · rw [Place2.ev_eq_zero_of_one_lt _ h, map_zero, Q.ev_eq_zero_of_one_lt (not_le.1 fun c => h.not_ge ((over_induced_place m Q f).1 c))]

theorem FunctionFieldMorphism.comp_image_and_ramification_index (n : FunctionFieldMorphism k' E k'' G) (m : FunctionFieldMorphism k F k' E) (Q : Place2 k'' G) :
    (n.comp m).upper_companion Q = m.upper_companion (n.upper_companion Q) ∧ (n.comp m).e Q = n.e Q * m.e (n.upper_companion Q) := by
  have h : (n.comp m).upper_companion Q = m.upper_companion (n.upper_companion Q) :=
    ((n.comp m).over_iff_image_eq _ _).1 fun f => (over_induced_place n Q _).trans (over_induced_place m _ f)
  exact ⟨h, by rw [FunctionFieldMorphism.e, h]; exact n.order_map Q _⟩

theorem FunctionFieldMorphism.one_image (P : Place2 k F) : (1 : FunctionFieldMorphism k F k F).upper_companion P = P := FunctionFieldMorphism.image_eq_of_preserves_regularity _ fun _ h => h

theorem FunctionFieldMorphism.induced_place_surjective (m : FunctionFieldMorphism k F k' E) : Function.Surjective m.upper_companion := fun P => by
  obtain ⟨t, ht, h⟩ := exists_transcendental_unique_zero P
  obtain ⟨Q, hQ⟩ := exists_place_valuation_sub_constant_lt_one (map_transcendental m ht) 0
  rw [map_zero, sub_zero, valuation_map_lt_one_iff2] at hQ
  exact ⟨Q, (h _).1 ((Place2.order_pos_iff_valuation_lt_one _ (transcendental_ne_zero ht)).2 hQ)⟩

theorem FunctionFieldMorphism.finite_preimage (m : FunctionFieldMorphism k F k' E) (P : Place2 k F) : {Q | m.upper_companion Q = P}.Finite := by
  obtain ⟨t, ht, h⟩ := exists_transcendental_unique_zero P
  exact (finite_valuation_ne_one3 (transcendental_ne_zero (map_transcendental m ht))).subset fun Q hQ =>
    ((valuation_map_lt_one_iff2 m Q t).2 ((Place2.order_pos_iff_valuation_lt_one _ (transcendental_ne_zero ht)).1 ((h _).2 hQ))).ne

theorem finsum_fiber_eq_finset_sum {A : Type} [AddCommMonoid A] (m : FunctionFieldMorphism k F k' E) (P : Place2 k F) (f : Place2 k' E → A) :
    ∑ᶠ (Q) (_ : m.upper_companion Q = P), f Q = ∑ Q ∈ (m.finite_preimage P).toFinset, f Q :=
  finsum_mem_eq_finite_toFinset_sum f (m.finite_preimage P)

theorem pull_place_eq_sum_fiber (m : FunctionFieldMorphism k F k' E) (P : Place2 k F) :
    m.pull (point2 P) = ∑ Q ∈ (m.finite_preimage P).toFinset, m.e Q • point2 Q := by
  rw [FunctionFieldMorphism.pull, Finsupp.linearCombination_single, one_smul, finsum_fiber_eq_finset_sum]

open Classical in
theorem pull_place_apply (m : FunctionFieldMorphism k F k' E) (P : Place2 k F) (Q : Place2 k' E) :
    m.pull (point2 P) Q = if m.upper_companion Q = P then m.e Q else 0 := by
  simp [pull_place_eq_sum_fiber, Finsupp.finsetSum_apply, Finsupp.single_apply]

theorem FunctionFieldMorphism.finsum_ramification_eq_degree (m : FunctionFieldMorphism k F k' E) (P : Place2 k F) :
    ∑ᶠ (Q) (_ : m.upper_companion Q = P), m.e Q = m.indexWeight := by
  classical
  obtain ⟨t, ht, h⟩ := exists_transcendental_unique_zero P
  have p := (h P).2 rfl
  have a : (principalDivisorOfFunction k t)⁺ = P.ord2 t • point2 P := Finsupp.ext fun R => by
    change (principalDivisorOfFunction k t R)⁺ = _
    rw [principal_divisor_apply, Finsupp.smul_apply, Finsupp.single_apply]
    split_ifs with c
    · simp [← c, p.le]
    · simpa using not_lt.1 fun d => c ((h R).1 d).symm
  have b : (principalDivisorOfFunction k' (m.φ t))⁺ = P.ord2 t • m.pull (point2 P) := Finsupp.ext fun Q => by
    change (principalDivisorOfFunction k' (m.φ t) Q)⁺ = _
    rw [principal_divisor_apply, m.order_map, Finsupp.smul_apply, pull_place_apply]
    have := m.ramification_index_pos Q
    split_ifs with c
    · rw [c, posPart_eq_self.2 (by positivity), smul_eq_mul, mul_comm]
    · rw [smul_zero, posPart_eq_zero]
      exact mul_nonpos_of_nonneg_of_nonpos this.le (not_lt.1 fun d => c ((h _).1 d))
  have c := degree_zero_divisor_eq_finrank ht
  have d := degree_zero_divisor_eq_finrank (map_transcendental m ht)
  rw [a] at c
  rw [b, show finrank k'⟮m.φ t⟯ E = finrank k'⟮m.φ t⟯.toSubfield E from rfl, adjoin_map_toSubfield_eq_map, finrank_map_subfield_eq_mul_degree,
    Nat.cast_mul, show finrank k⟮t⟯.toSubfield F = finrank k⟮t⟯ F from rfl, ← c, pull_place_eq_sum_fiber] at d
  rw [finsum_fiber_eq_finset_sum]
  refine mul_left_cancel₀ p.ne' ?_
  simpa using d

theorem FunctionFieldMorphism.IsUnramified2.card {m : FunctionFieldMorphism k F k' E} (h : m.IsUnramified2) (P : Place2 k F) :
    {Q | m.upper_companion Q = P}.ncard = m.indexWeight := by
  have := m.finsum_ramification_eq_degree P
  rw [finsum_fiber_eq_finset_sum, Finset.sum_congr rfl fun Q _ => h Q] at this
  rw [Set.ncard_eq_toFinset_card _ (m.finite_preimage P)]
  simpa using this

theorem FunctionFieldMorphism.pull_apply (m : FunctionFieldMorphism k F k' E) (D : Divisor3 k F) (Q : Place2 k' E) :
    m.pull D Q = m.e Q * D (m.upper_companion Q) := by
  classical
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D D' h h' => simp [h, h', mul_add]
  | single P n =>
    rw [← mul_one n, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, Finsupp.smul_apply, pull_place_apply]
    simp [Finsupp.single_apply, eq_comm, mul_comm]

theorem FunctionFieldMorphism.map_mem_riemann_roch_pull_iff (m : FunctionFieldMorphism k F k' E) (D : Divisor3 k F) (f : F) :
    m.φ f ∈ combinedStageValue (m.pull D) ↔ f ∈ combinedStageValue D := by
  rcases eq_or_ne f 0 with rfl | hfNeZero3
  · simp
  simp only [mem_riemann_roch_iff_neg_le_order hfNeZero3, mem_riemann_roch_iff_neg_le_order ((map_ne_zero m.φ).2 hfNeZero3), m.pull_apply, m.order_map, ← mul_neg,
    mul_le_mul_iff_right₀ (m.ramification_index_pos _)]
  exact ⟨fun h => m.induced_place_surjective.forall.2 h, fun h Q => h _⟩

theorem FunctionFieldMorphism.push_pull_eq_degree_smul (m : FunctionFieldMorphism k F k' E) (D : Divisor3 k F) : m.push (m.pull D) = m.indexWeight • D := by
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D D' h h' => simp [h, h']
  | single P n =>
    rw [← mul_one n, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul, smul_comm, pull_place_eq_sum_fiber,
      map_sum, ← natCast_zsmul, ← m.finsum_ramification_eq_degree P, finsum_fiber_eq_finset_sum, Finset.sum_smul]
    refine congrArg _ (Finset.sum_congr rfl fun Q hQ => ?_)
    rw [map_smul, ← (Set.Finite.mem_toFinset _).1 hQ]
    simp [FunctionFieldMorphism.push]

theorem FunctionFieldMorphism.degree_push (m : FunctionFieldMorphism k F k' E) (D : Divisor3 k' E) : (m.push D).degree = D.degree := by
  induction D using Finsupp.induction_linear <;> simp_all [FunctionFieldMorphism.push, Finsupp.mapDomain_add]

theorem FunctionFieldMorphism.degree_pull (m : FunctionFieldMorphism k F k' E) (D : Divisor3 k F) :
    (m.pull D).degree = m.indexWeight * D.degree := by
  rw [← m.degree_push, m.push_pull_eq_degree_smul, map_nsmul, nsmul_eq_mul]

end coordinateData.V

end
