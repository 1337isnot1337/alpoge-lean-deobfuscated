/- Reading edition
Develops orders and residue evaluation at function field places, proves simultaneous
approximation, and gives a valuative criterion for integrality over a subalgebra
containing a transcendental element.
-/

module
public import P.AdditionalResults.F.FunctionFieldPlacesAndWeakApproximation

@[expose] public section

open Module IntermediateField
open scoped WithZero NNReal
noncomputable section
namespace coordinateData.V

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [hasGraphSizeBound k F]

omit [IsAlgClosed k] [hasGraphSizeBound k F] in
theorem mem_riemann_roch_iff_valuation_le {D : Divisor3 k F} {f : F} : f ∈ combinedStageValue D ↔ ∀ P, P.1 f ≤ WithZero.exp (D P) := Iff.rfl

omit [IsAlgClosed k] [hasGraphSizeBound k F] in
theorem mem_riemann_roch_iff_neg_le_order {D : Divisor3 k F} {f : F} (hf : f ≠ 0) : f ∈ combinedStageValue D ↔ ∀ P, -D P ≤ P.ord2 f := forall_congr' fun P => by
  change P.1 f ≤ _ ↔ _
  rw [Place2.ord2, neg_le_neg_iff, WithZero.log_le_iff_le_exp ((map_ne_zero _).2 hf)]

omit [IsAlgClosed k] [hasGraphSizeBound k F] in
theorem divisor_space_mono {D E : Divisor3 k F} (h : D ≤ E) : combinedStageValue D ≤ combinedStageValue E := fun _ hf P => (hf P).trans (WithZero.exp_le_exp.2 (h P))

omit [IsAlgClosed k] [hasGraphSizeBound k F] in
theorem mul_mem_combinedStageValue {D E : Divisor3 k F} {f g : F} (hf : f ∈ combinedStageValue D) (hg : g ∈ combinedStageValue E) :
    f * g ∈ combinedStageValue (D + E) := fun v => by
  change v.1 (f * g) ≤ _
  rw [map_mul, Finsupp.add_apply, WithZero.exp_add]
  exact mul_le_mul' (hf v) (hg v)

omit [IsAlgClosed k] [hasGraphSizeBound k F] in
theorem Place2.v_eq_sum_V (P : Place2 k F) {f : F} (hf : f ≠ 0) : P.1 f = WithZero.exp (-P.ord2 f) := by
  rw [Place2.ord2, neg_neg, WithZero.exp_log ((map_ne_zero _).2 hf)]

omit [IsAlgClosed k] [hasGraphSizeBound k F] in
theorem Place2.order_mul3 (P : Place2 k F) {f g : F} (hf : f ≠ 0) (hg : g ≠ 0) :
    P.ord2 (f * g) = P.ord2 f + P.ord2 g := by
  rw [Place2.ord2, map_mul, WithZero.log_mul ((map_ne_zero _).2 hf) ((map_ne_zero _).2 hg), neg_add]
  rfl

omit [IsAlgClosed k] [hasGraphSizeBound k F] in
theorem Place2.order_zpow2 (P : Place2 k F) (f : F) (n : ℤ) : P.ord2 (f ^ n) = n * P.ord2 f := by
  rw [Place2.ord2, map_zpow₀, WithZero.log_zpow, Place2.ord2, smul_eq_mul, mul_neg]

omit [IsAlgClosed k] [hasGraphSizeBound k F] in
theorem Place2.order_algebraMap (P : Place2 k F) (a : k) : P.ord2 (algebraMap k F a) = 0 := by
  rcases eq_or_ne a 0 with rfl | h
  · simp [Place2.ord2]
  · simp [Place2.ord2, P.2.2 a h]

omit [IsAlgClosed k] [hasGraphSizeBound k F] in
theorem Place2.order_nonneg_iff_valuation_le_one2 (P : Place2 k F) (f : F) : 0 ≤ P.ord2 f ↔ P.1 f ≤ 1 := by
  rcases eq_or_ne f 0 with rfl | h
  · simp [Place2.ord2]
  · rw [P.v_eq_sum_V h, ← WithZero.exp_zero, WithZero.exp_le_exp, neg_nonpos]

omit [IsAlgClosed k] [hasGraphSizeBound k F] in
theorem Place2.order_pos_iff_valuation_lt_one (P : Place2 k F) {f : F} (hf : f ≠ 0) : 0 < P.ord2 f ↔ P.1 f < 1 := by
  rw [P.v_eq_sum_V hf, ← WithZero.exp_zero, WithZero.exp_lt_exp, neg_lt_zero]

omit [IsAlgClosed k] [hasGraphSizeBound k F] in
theorem Place2.uniformizer_spec (P : Place2 k F) : P.1 P.u = WithZero.exp (-1) ∧ P.ord2 P.u = 1 ∧ P.u ≠ 0 := ⟨valuation_uniformizer P, by rw [Place2.ord2, valuation_uniformizer, WithZero.log_exp, neg_neg], uniformizer_ne_zero2 P⟩

omit [IsAlgClosed k] [hasGraphSizeBound k F] in
theorem Place2.eq_of_valuation_subring_le {P Q : Place2 k F} (h : ∀ f, P.1 f ≤ 1 → Q.1 f ≤ 1) : P = Q := place_eq_of_valuation_subring_le h

omit [hasGraphSizeBound k F] in
theorem transcendental_iff_not_constant {f : F} : Transcendental k f ↔ f ∉ Set.range (algebraMap k F) := ⟨fun h ⟨a, e⟩ => h (e ▸ isAlgebraic_algebraMap a), fun h => transcendental_of_not_constant fun a e => h ⟨a, e⟩⟩

omit [IsAlgClosed k] in
theorem finite_dimensional_over_parameter {t : F} (ht : Transcendental k t) : FiniteDimensional k⟮t⟯ F := finite_dimensional_of_transcendental ht

theorem exists_separating_function : ∃ t : F, Transcendental k t ∧ Algebra.IsSeparable k⟮t⟯ F := exists_separating_parameter

theorem separable_of_order_eq_one (P : Place2 k F) {t : F} (ht : P.ord2 t = 1) : Algebra.IsSeparable k⟮t⟯ F := by
  have t0 : t ≠ 0 := fun e => by simp [e, Place2.ord2] at ht
  refine separable_of_no_proper_power (transcendental_of_val_ne_one P t0 ((P.order_pos_iff_valuation_lt_one t0).1 (by omega)).ne) fun p hp x e => hp ?_
  rw [← e, ← zpow_natCast, Place2.order_zpow2] at ht
  exact_mod_cast Int.eq_one_of_mul_eq_one_right (Int.natCast_nonneg p) ht

theorem Place2.valuation_sub_ev_lt_one (P : Place2 k F) {f : F} (hf : P.1 f ≤ 1) :
    P.1 (f - algebraMap k F (P.ev f)) < 1 := by
  rw [Place2.ev, dif_pos (exists_residue_representative P hf)]
  exact (exists_residue_representative P hf).choose_spec

omit [IsAlgClosed k] [hasGraphSizeBound k F] in
theorem Place2.ev_eq_of_residue (P : Place2 k F) {f : F} {a : k} (ha : P.1 (f - algebraMap k F a) < 1) :
    P.ev f = a := by
  rw [Place2.ev, dif_pos ⟨a, ha⟩]
  exact residue_representative_unique P (Exists.choose_spec (p := fun a : k => P.1 (f - algebraMap k F a) < 1) ⟨a, ha⟩) ha

omit [IsAlgClosed k] [hasGraphSizeBound k F] in
theorem Place2.ev_eq_zero_of_one_lt (P : Place2 k F) {f : F} (hf : 1 < P.1 f) : P.ev f = 0 := dif_neg fun ⟨_, h⟩ => hf.not_ge (val_le_one_of_sub_constant_lt_one P h)

theorem Place2.ev_eq_zero_iff_lt_one (P : Place2 k F) {f : F} (hf : P.1 f ≤ 1) : P.ev f = 0 ↔ P.1 f < 1 :=
  ⟨fun e => by simpa [e] using P.valuation_sub_ev_lt_one hf, fun e => P.ev_eq_of_residue (by simpa using e)⟩

theorem Place2.ev_add (P : Place2 k F) {f g : F} (hf : P.1 f ≤ 1) (hg : P.1 g ≤ 1) :
    P.ev (f + g) = P.ev f + P.ev g := P.ev_eq_of_residue (by
  rw [map_add, add_sub_add_comm]
  exact P.1.map_add_lt (Place2.valuation_sub_ev_lt_one P hf) (Place2.valuation_sub_ev_lt_one P hg))

theorem Place2.ev_mul (P : Place2 k F) {f g : F} (hf : P.1 f ≤ 1) (hg : P.1 g ≤ 1) :
    P.ev (f * g) = P.ev f * P.ev g := P.ev_eq_of_residue (by
  rw [map_mul, show f * g - _ = (f - algebraMap k F (P.ev f)) * g +
    algebraMap k F (P.ev f) * (g - algebraMap k F (P.ev g)) by ring]
  refine P.1.map_add_lt ?_ ?_ <;> rw [map_mul]
  · exact (mul_le_of_le_one_right' hg).trans_lt (Place2.valuation_sub_ev_lt_one P hf)
  · exact (mul_le_of_le_one_left' (valuation_constant_le_one P _)).trans_lt (Place2.valuation_sub_ev_lt_one P hg))

theorem Place2.exists_residue_ring_hom (P : Place2 k F) : ∃ φ : P.1.valuationSubring →+* k, ∀ f, φ f = P.ev f :=
  ⟨{ toFun f := P.ev f
     map_one' := P.ev_eq_of_residue (by simp)
     map_zero' := P.ev_eq_of_residue (by simp)
     map_mul' f g := P.ev_mul f.2 g.2
     map_add' f g := P.ev_add f.2 g.2 }, fun _ => rfl⟩

theorem Place2.valuation_le_one_and_ev_aeval (P : Place2 k F) {σ : Type} (f : σ → F) (hf : ∀ i, P.1 (f i) ≤ 1)
    (G : MvPolynomial σ k) : P.1 (MvPolynomial.aeval f G) ≤ 1 ∧
      P.ev (MvPolynomial.aeval f G) = MvPolynomial.eval (fun i => P.ev (f i)) G := by
  induction G using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C, MvPolynomial.eval_C]
    exact ⟨valuation_constant_le_one P a, P.ev_eq_of_residue (by simp)⟩
  | add p q hp hq =>
    rw [map_add (MvPolynomial.aeval f), map_add (MvPolynomial.eval _)]
    exact ⟨P.1.map_add_le hp.1 hq.1, by rw [Place2.ev_add P hp.1 hq.1, hp.2, hq.2]⟩
  | mul_X p i hp =>
    rw [map_mul, map_mul (MvPolynomial.eval _), MvPolynomial.aeval_X, MvPolynomial.eval_X]
    exact ⟨(map_mul P.1 _ _).trans_le (mul_le_one' hp.1 (hf i)), by
      rw [Place2.ev_mul P hp.1 (hf i), hp.2]⟩

theorem exists_place_of_valuation_subring (O : ValuationSubring F) (hO : O ≠ ⊤) (hk : ∀ a : k, algebraMap k F a ∈ O) :
    ∃ P : Place2 k F, ∀ f, f ∈ O ↔ P.1 f ≤ 1 := by
  obtain ⟨t, ht, _⟩ := exists_separating_function (k := k) (F := F)
  have := finite_dimensional_of_transcendental ht
  suffices ∃ P : Place2 k F, P.1.valuationSubring = O from this.imp fun P e f => by rw [← e]; rfl
  rcases O.mem_or_inv_mem t with h | h
  · exact exists_place_of_valuation_subring2 ht O hO hk h
  · have e : k⟮t⁻¹⟯ = k⟮t⟯ := le_antisymm
      (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self k t)))
      (adjoin_simple_le_iff.2 (inv_mem_iff.1 (mem_adjoin_simple_self k t⁻¹)))
    have ht' : Transcendental k t⁻¹ := fun c => ht (IsAlgebraic.inv_iff.1 c)
    have := finite_dimensional_of_transcendental ht'
    have : Algebra.IsSeparable k⟮t⁻¹⟯ F := by rwa [e]
    exact exists_place_of_valuation_subring2 ht' O hO hk h

theorem exists_place_over_nonzero_ideal (A : Subalgebra k F) (I : Ideal A) (h0 : I ≠ ⊥) (h1 : I ≠ ⊤) :
    ∃ P : Place2 k F, (∀ f ∈ A, P.1 f ≤ 1) ∧ ∀ f ∈ I, P.1 (f : F) < 1 := by
  obtain ⟨O, h2, h3⟩ := Ideal.image_subset_nonunits_valuationSubring (A := A.toSubring) I h1
  have h4 : ∀ f ∈ I, (f : F) ≠ 0 → (f : F)⁻¹ ∉ O := fun f hf h =>
    (O.mem_nonunits_iff_or.1 (h3 ⟨f, hf, rfl⟩)).resolve_left h
  obtain ⟨x, hx, x0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  obtain ⟨P, hP⟩ := exists_place_of_valuation_subring (k := k) O (fun e => h4 x hx (fun c => x0 (Subtype.ext c))
    (e ▸ trivial)) fun a => h2 (A.algebraMap_mem a)
  refine ⟨P, fun f hf => (hP f).1 (h2 hf), fun f hf => ?_⟩
  rcases eq_or_ne (f : F) 0 with e | e
  · simp [e]
  · have := h4 f hf e
    rwa [hP, not_le, map_inv₀, one_lt_inv₀ (zero_lt_iff.2 ((map_ne_zero _).2 e))] at this

theorem exists_place_valuation_sub_constant_lt_one {t : F} (ht : Transcendental k t) (a : k) :
    ∃ P : Place2 k F, P.1 (t - algebraMap k F a) < 1 := by
  have h0 : t - algebraMap k F a ≠ 0 := fun e => ht (sub_eq_zero.1 e ▸ isAlgebraic_algebraMap a)
  let x : Algebra.adjoin k {t} := ⟨t - algebraMap k F a,
    sub_mem (Algebra.self_mem_adjoin_singleton k t) (Subalgebra.algebraMap_mem _ a)⟩
  obtain ⟨P, -, h⟩ := exists_place_over_nonzero_ideal (Algebra.adjoin k {t}) (Ideal.span {x})
    (fun e => h0 (congrArg Subtype.val (Ideal.span_singleton_eq_bot.1 e))) fun e => by
      obtain ⟨⟨y, hy⟩, e⟩ := (Ideal.span_singleton_eq_top.1 e).exists_right_inv
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hy
      obtain ⟨q, rfl⟩ := hy
      have : (Polynomial.X - Polynomial.C a) * q = 1 := transcendental_iff_injective.1 ht (by
        simpa using congrArg Subtype.val e)
      simpa using congrArg (Polynomial.eval a) this
  exact ⟨P, h x (Ideal.mem_span_singleton_self x)⟩

instance infinitePlaces : Infinite (Place2 k F) := by
  obtain ⟨t, ht, -⟩ := hasGraphSizeBound.ex (k := k) (F := F)
  choose P hP using exists_place_valuation_sub_constant_lt_one ht
  exact Infinite.of_injective P fun a b e => residue_representative_unique (P b) (e ▸ hP a) (hP b)

theorem lead (D : Divisor3 k F) (P : Place2 k F) : ∃ l : combinedStageValue D →ₗ[k] k,
    (∀ f : combinedStageValue D, l f = P.ev (f * P.u ^ (D P))) ∧
      ∀ f : combinedStageValue D, l f = 0 ↔ (f : F) ∈ combinedStageValue (D - point2 P) := by
  classical
  have e : ∀ f, P.1 (f * P.u ^ D P) = P.1 f / WithZero.exp (D P) := fun f => by
    rw [map_mul, map_zpow₀, valuation_uniformizer P, ← WithZero.exp_zsmul, smul_eq_mul, mul_neg_one,
      WithZero.exp_neg, div_eq_mul_inv]
  have hNormLe : ∀ f : combinedStageValue D, P.1 (f * P.u ^ D P) ≤ 1 := fun f => by
    rw [e, div_le_one₀ WithZero.exp_pos]
    exact mem_riemann_roch_iff_valuation_le.1 f.2 P
  refine ⟨⟨⟨fun f => P.ev (f * P.u ^ D P), fun f g => by
    rw [Submodule.coe_add, add_mul, Place2.ev_add P (hNormLe f) (hNormLe g)]⟩, fun a f => by
      dsimp only
      rw [Submodule.coe_smul, Algebra.smul_def, mul_assoc, Place2.ev_mul P (valuation_constant_le_one P a) (hNormLe f),
        P.ev_eq_of_residue (a := a) (by simp)]
      rfl⟩, fun _ => rfl, fun f => ?_⟩
  refine (Place2.ev_eq_zero_iff_lt_one P (hNormLe f)).trans ?_
  rw [e, div_lt_one₀ WithZero.exp_pos, mem_riemann_roch_iff_valuation_le]
  refine ⟨fun c v => ?_, fun c => (c P).trans_lt (WithZero.exp_lt_exp.2 (by simp))⟩
  rcases eq_or_ne v P with rfl | hWitness
  · rw [← WithZero.lt_mul_exp_iff_le WithZero.exp_ne_zero, ← WithZero.exp_add]
    simpa using c
  · simpa [Finsupp.single_eq_of_ne hWitness] using mem_riemann_roch_iff_valuation_le.1 f.2 v

omit [IsAlgClosed k] [hasGraphSizeBound k F] in
theorem approx (S : Finset (Place2 k F)) (a : Place2 k F → F) (n : Place2 k F → ℤ) :
    ∃ f : F, ∀ P ∈ S, P.1 (f - a P) = WithZero.exp (n P) := weak_approximation_exact_valuations S a n

theorem isIntegral_of_valuation_bounds (A : Subalgebra k F) {f : F}
    (h : ∀ P : Place2 k F, (∀ a ∈ A, P.1 a ≤ 1) → P.1 f ≤ 1) (hA : ∃ t ∈ A, Transcendental k t) :
    IsIntegral A f := by
  have h1 : f ∈ (integralClosure (Subring.closure (A : Set F)) F).toSubring := by
    rw [← iInf_valuationSubring_superset, Subring.mem_iInf]
    rintro ⟨O, hO⟩
    rcases eq_or_ne O ⊤ with rfl | c
    · trivial
    obtain ⟨P, hP⟩ := exists_place_of_valuation_subring (k := k) O c fun a => hO (A.algebraMap_mem a)
    exact (hP f).2 (h P fun a ha => (hP a).1 (hO ha))
  rw [show Subring.closure (A : Set F) = A.toSubring from Subring.closure_eq A.toSubring] at h1
  exact h1

end coordinateData.V

end
