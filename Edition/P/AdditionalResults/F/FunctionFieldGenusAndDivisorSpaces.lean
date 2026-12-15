/- Reading edition
Bounds degree minus the dimension of a divisor space to establish genus existence,
eventual Riemann–Roch equality, and genus zero for rational function fields.
-/

module
public import P.AdditionalResults.P.PrincipalDivisorsAndRiemannRochSpaces

@[expose] public section

open Module IntermediateField
open scoped WithZero NNReal
noncomputable section
namespace coordinateData.V

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [hasGraphSizeBound k F]

theorem degree_sub_dim_mono {D E : Divisor3 k F} (hD : D ≤ E) : D.degree - divisorSpaceDimension D ≤ E.degree - divisorSpaceDimension E := by
  have := dim_le_sub_effective_add_degree E (sub_nonneg.2 hD)
  rw [sub_sub_cancel, map_sub] at this
  omega

omit [IsAlgClosed k] [hasGraphSizeBound k F] in
theorem principal_divisor_mem_span (f : F) : principalDivisorOfFunction k f ∈ principalDivisors k F := Submodule.subset_span ⟨f, rfl⟩

omit [IsAlgClosed k] [hasGraphSizeBound k F] in
theorem exists_ne_zero_of_dim_pos {D : Divisor3 k F} (hD : 0 < divisorSpaceDimension D) : ∃ f ∈ combinedStageValue D, f ≠ 0 :=
  (combinedStageValue D).exists_mem_ne_zero_of_ne_bot fun e => by
    rw [divisorSpaceDimension, e, finrank_bot] at hD
    exact hD.false

theorem exists_effective_shift_of_dim_pos {D : Divisor3 k F} (hD : 0 < divisorSpaceDimension D) :
    ∃ A : Divisor3 k F, A.degree = 0 ∧ 0 ≤ D + A ∧ ∀ E, divisorSpaceDimension (E + A) = divisorSpaceDimension E := by
  obtain ⟨f, f1, hfNeZero3⟩ := exists_ne_zero_of_dim_pos hD
  exact ⟨principalDivisorOfFunction k f, degree_principal_divisor f, add_comm D _ ▸ (mem_riemann_roch_iff_effective hfNeZero3).1 f1, dim_add_principal (principal_divisor_mem_span f)⟩

theorem exists_effective_divisor_mem (f : F) : ∃ E : Divisor3 k F, 0 ≤ E ∧ f ∈ combinedStageValue E := by
  rcases eq_or_ne f 0 with rfl | hfNeZero3
  · exact ⟨0, le_rfl, zero_mem _⟩
  exact ⟨-principalDivisorOfFunction k f ⊔ 0, le_sup_right, divisor_space_mono le_sup_left ((mem_riemann_roch_iff_effective hfNeZero3).2 (by simp))⟩

omit [IsAlgClosed k] [hasGraphSizeBound k F] in
theorem pow_mem_divisor_space_nsmul {H : Divisor3 k F} {t : F} (hH : t ∈ combinedStageValue H) (i : ℕ) : t ^ i ∈ combinedStageValue (i • H) := by
  induction i with
  | zero => exact mem_riemann_roch_iff_valuation_le.2 fun v => by simp
  | succ i ih =>
    rw [pow_succ, succ_nsmul]
    exact mul_mem_combinedStageValue ih hH

omit [IsAlgClosed k] [hasGraphSizeBound k F] in
theorem linear_independent_powers_of_trans {t : F} (h : Transcendental k t) : LinearIndependent k fun i : ℕ => t ^ i := by
  have := (Polynomial.basisMonomials k).linearIndependent.map'
    (Polynomial.aeval t).toLinearMap (LinearMap.ker_eq_bot.2 (transcendental_iff_injective.1 h))
  simpa [Function.comp_def, Polynomial.aeval_monomial] using this

theorem degree_sub_dim_pole_multiples_bdd {t : F} (h : Transcendental k t) :
    ∃ M : ℤ, ∀ n : ℕ, (n • (principalDivisorOfFunction k t)⁻).degree - divisorSpaceDimension (n • (principalDivisorOfFunction k t)⁻) ≤ M := by
  have := finite_dimensional_over_parameter h
  have t0 : t ≠ 0 := fun c => h (c ▸ isAlgebraic_zero)
  have hH : t ∈ combinedStageValue (principalDivisorOfFunction k t)⁻ := (mem_riemann_roch_iff_effective t0).2 (by
    rw [← eq_add_of_sub_eq (posPart_sub_negPart (principalDivisorOfFunction k t))]
    exact posPart_nonneg _)
  have hd := degree_pole_divisor_eq_finrank h
  have H0 := negPart_nonneg (principalDivisorOfFunction k t)
  generalize (principalDivisorOfFunction k t)⁻ = H at hH hd H0
  let e := finBasis k⟮t⟯ F
  choose E hENonneg3 hESpec9 using fun j => exists_effective_divisor_mem (k := k) (e j)
  have s0 : 0 ≤ ∑ j, E j := Finset.sum_nonneg fun j _ => hENonneg3 j
  refine ⟨(∑ j, E j).degree, fun n => (degree_sub_dim_mono (le_add_of_nonneg_right s0)).trans ?_⟩
  have hGenPowersIndependent : LinearIndependent k fun i : Fin n => AdjoinSimple.gen k t ^ i.val :=
    .of_comp k⟮t⟯.val.toLinearMap ((linear_independent_powers_of_trans h).comp _ Fin.val_injective)
  have hSmulIndependent := linearIndependent_smul hGenPowersIndependent e.linearIndependent
  have m : ∀ q : Fin n × Fin (finrank k⟮t⟯ F),
      AdjoinSimple.gen k t ^ q.1.val • e q.2 ∈ combinedStageValue (n • H + ∑ j, E j) := fun q =>
    mul_mem_combinedStageValue (divisor_space_mono (nsmul_le_nsmul_left H0 q.1.2.le) (pow_mem_divisor_space_nsmul hH _))
      (divisor_space_mono (Finset.single_le_sum (fun j _ => hENonneg3 j) (Finset.mem_univ _)) (hESpec9 q.2))
  have hSubtypeIndependent := (LinearIndependent.of_comp (v := fun q => (⟨_, m q⟩ : combinedStageValue _)) (combinedStageValue _).subtype
    hSmulIndependent).fintype_card_le_finrank
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hSubtypeIndependent
  rw [map_add, map_nsmul, hd, nsmul_eq_mul, divisorSpaceDimension]
  have : (n : ℤ) * finrank k⟮t⟯ F ≤ finrank k (combinedStageValue (n • H + ∑ j, E j)) := by exact_mod_cast hSubtypeIndependent
  omega

theorem degree_sub_dim_bounded_above : ∃ M : ℤ, ∀ D : Divisor3 k F, D.degree - divisorSpaceDimension D ≤ M := by
  obtain ⟨t, h, _⟩ := hasGraphSizeBound.ex (k := k) (F := F)
  obtain ⟨M, hM⟩ := degree_sub_dim_pole_multiples_bdd h
  have hd := degree_pole_divisor_eq_finrank h
  generalize (principalDivisorOfFunction k t)⁻ = H at hM hd
  refine ⟨M, fun D => (degree_sub_dim_mono (le_sup_left (b := 0))).trans ?_⟩
  let n := (M + (D ⊔ 0).degree + 1).toNat
  have h1 := hM n
  have h2 := dim_le_sub_effective_add_degree (n • H) (le_sup_right : 0 ≤ D ⊔ 0)
  have h3 : (n : ℤ) ≤ (n • H).degree := by
    rw [map_nsmul, hd, nsmul_eq_mul]
    exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast finrank_pos)
  obtain ⟨A, a1, a2, a3⟩ := exists_effective_shift_of_dim_pos (D := n • H - D ⊔ 0) (by omega)
  have h4 := degree_sub_dim_mono (D := D ⊔ 0 - A) (E := n • H) (by
    rw [← sub_nonneg]; convert a2 using 1; abel)
  rw [← a3, sub_add_cancel, map_sub, a1] at h4
  omega

theorem exists_genus : ∃ g, Genus2 k F g := by
  obtain ⟨M, hM⟩ := degree_sub_dim_bounded_above (k := k) (F := F)
  obtain ⟨_, ⟨D₀, rfl⟩, h⟩ := Int.exists_greatest_of_bdd
    (P := fun z => ∃ D : Divisor3 k F, D.degree - divisorSpaceDimension D = z) ⟨M, by rintro _ ⟨D, rfl⟩; exact hM D⟩
    ⟨_, 0, rfl⟩
  replace h := fun D : Divisor3 k F => h _ ⟨D, rfl⟩
  have hAtZero := h 0
  have hZeroCase := riemann_roch_dim_le_degree_add_one (k := k) (F := F) (D := 0) (by simp)
  rw [map_zero] at hAtZero hZeroCase
  refine ⟨(D₀.degree - divisorSpaceDimension D₀ + 1).toNat, D₀.degree + (D₀.degree - divisorSpaceDimension D₀ + 1), fun D hD => ?_⟩
  have hAtSub := h (D - D₀)
  rw [map_sub] at hAtSub
  obtain ⟨A, a1, a2, a3⟩ := exists_effective_shift_of_dim_pos (D := D - D₀) (by omega)
  have hDivisorComparison := degree_sub_dim_mono (D := D₀) (E := D + A) (by rw [← sub_nonneg]; convert a2 using 1; abel)
  have hAtD := h D
  rw [a3, map_add, a1] at hDivisorComparison
  omega

omit [IsAlgClosed k] [hasGraphSizeBound k F] in
theorem valuation_le_exp_pred_of_lt {P : Place2 k F} {f : F} {n : ℤ} (h : P.1 f < WithZero.exp n) :
    P.1 f ≤ WithZero.exp (n - 1) := by
  rcases eq_or_ne (P.1 f) 0 with z | z
  · rw [z]; exact zero_le
  rw [← WithZero.exp_log z, WithZero.exp_lt_exp] at h
  rw [← WithZero.exp_log z, WithZero.exp_le_exp]
  omega

omit [IsAlgClosed k] [hasGraphSizeBound k F] in
theorem valuation_eq_of_mem_not_mem_sub_point {D : Divisor3 k F} {P : Place2 k F} {f : F} (h : f ∈ combinedStageValue D) (h' : f ∉ combinedStageValue (D - point2 P)) :
    P.1 f = WithZero.exp (D P) := by
  by_contra c
  refine h' (mem_riemann_roch_iff_valuation_le.2 fun v => ?_)
  rcases eq_or_ne v P with rfl | e
  · rw [Finsupp.sub_apply, Finsupp.single_eq_same]
    exact valuation_le_exp_pred_of_lt (lt_of_le_of_ne (mem_riemann_roch_iff_valuation_le.1 h v) c)
  · rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne e, sub_zero]
    exact mem_riemann_roch_iff_valuation_le.1 h v

omit [IsAlgClosed k] [hasGraphSizeBound k F] in
theorem not_mem_sub_point_of_valuation_eq {D : Divisor3 k F} {P : Place2 k F} {f : F} (h : P.1 f = WithZero.exp (D P)) :
    f ∉ combinedStageValue (D - point2 P) := fun c => by
  have := mem_riemann_roch_iff_valuation_le.1 c P
  rw [h, WithZero.exp_le_exp, Finsupp.sub_apply, Finsupp.single_eq_same] at this
  omega

omit [hasGraphSizeBound k F] in
theorem exists_simultaneous_valuation_eq {A : Divisor3 k F} {W : Submodule k F} (hW : W ≤ combinedStageValue A) (S : Finset (Place2 k F))
    (h : ∀ P ∈ S, ¬ W ≤ combinedStageValue (A - point2 P)) : ∃ f ∈ W, ∀ P ∈ S, P.1 f = WithZero.exp (A P) := by
  obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun P : S => (combinedStageValue (A - point2 P.1)).comap W.subtype) fun P e => h P P.2 fun x hx =>
      e.ge (Submodule.mem_top (x := (⟨x, hx⟩ : W)))
  exact ⟨x, x.2, fun P hP => valuation_eq_of_mem_not_mem_sub_point (hW x.2) (hx ⟨P, hP⟩)⟩

omit [IsAlgClosed k] [hasGraphSizeBound k F] in
theorem ord_eq_neg_of_valuation_eq_exp {P : Place2 k F} {f : F} {n : ℤ} (h : P.1 f = WithZero.exp n) : P.ord2 f = -n := by
  rw [Place2.ord2, h, WithZero.log_exp]

theorem genus_spec : Genus2 k F (genus2 k F) := by
  rw [genus2, dif_pos exists_genus]
  exact exists_genus.choose_spec

theorem Genus2.eq {g : ℕ} (h : Genus2 k F g) : g = genus2 k F := by
  obtain ⟨N, hN⟩ := h
  obtain ⟨N', hN'⟩ := genus_spec (k := k) (F := F)
  obtain ⟨P⟩ := (infinitePlaces (k := k) (F := F)).nonempty
  have a := hN (Finsupp.single P (max N N')) (by simp)
  have b := hN' (Finsupp.single P (max N N')) (by simp)
  omega

theorem degree_add_one_le_dimension_add_genus (D : Divisor3 k F) : D.degree + 1 ≤ (divisorSpaceDimension D : ℤ) + genus2 k F := by
  obtain ⟨N, hN⟩ := genus_spec (k := k) (F := F)
  obtain ⟨P⟩ := (infinitePlaces (k := k) (F := F)).nonempty
  have a := hN (D + Finsupp.single P ((N - D.degree).toNat : ℤ)) (by
    rw [map_add, Finsupp.degree_single]; omega)
  have b := degree_sub_dim_mono (D := D) (E := D + Finsupp.single P ((N - D.degree).toNat : ℤ))
    (le_add_of_nonneg_right (Finsupp.single_nonneg.2 (by omega)))
  omega

theorem riemann_roch_eq_of_le {D E : Divisor3 k F} (h : D ≤ E) (hD : (divisorSpaceDimension D : ℤ) + genus2 k F = D.degree + 1) :
    (divisorSpaceDimension E : ℤ) + genus2 k F = E.degree + 1 := by
  have := degree_sub_dim_mono h
  have := degree_add_one_le_dimension_add_genus E
  omega

theorem exists_covering_functions {A : Divisor3 k F} (L : Submodule k F) (hL : L ≤ combinedStageValue A)
    (hb : ∀ P : Place2 k F, ∃ s ∈ L, P.1 s = WithZero.exp (A P)) :
    ∃ a ∈ L, ∃ b ∈ L, ∀ P : Place2 k F, P.1 a = WithZero.exp (A P) ∨ P.1 b = WithZero.exp (A P) := by
  obtain ⟨P₀⟩ := (infinitePlaces (k := k) (F := F)).nonempty
  obtain ⟨s, hs, hi⟩ := hb P₀
  have s0 : s ≠ 0 := fun c => by simpa [c] using hi.symm
  obtain ⟨b, b₁, b₂⟩ := exists_simultaneous_valuation_eq hL (A + principalDivisorOfFunction k s).support fun P _ c =>
    (hb P).elim fun j hj => not_mem_sub_point_of_valuation_eq hj.2 (c hj.1)
  refine ⟨s, hs, b, b₁, fun P => ?_⟩
  by_cases c : P ∈ (A + principalDivisorOfFunction k s).support
  · exact .inr (b₂ P c)
  · rw [Finsupp.notMem_support_iff, Finsupp.add_apply, principal_divisor_apply] at c
    exact .inl (by rw [P.v_eq_sum_V s0, show -P.ord2 s = A P by omega])

theorem eventually_rr_eq_and_basepoint_free : ∃ N : ℕ, (∀ D : Divisor3 k F, (N : ℤ) ≤ D.degree →
    (divisorSpaceDimension D : ℤ) + genus2 k F = D.degree + 1) ∧ ∀ A : Divisor3 k F, (N : ℤ) ≤ A.degree →
      ∀ P : Place2 k F, ∃ s ∈ combinedStageValue A, P.1 s = WithZero.exp (A P) := by
  obtain ⟨N, hN⟩ := genus_spec (k := k) (F := F)
  refine ⟨(N + 1).toNat, fun D h => hN D (by omega), fun A h P => ?_⟩
  have b := hN A (by omega)
  have b' := hN (A - point2 P) (by rw [map_sub, Finsupp.degree_single]; omega)
  rw [map_sub, Finsupp.degree_single] at b'
  obtain ⟨s, s1, s2⟩ := SetLike.not_le_iff_exists.1 fun c : combinedStageValue A ≤ combinedStageValue (A - point2 P) => by
    have a : divisorSpaceDimension _ ≤ divisorSpaceDimension _ := Submodule.finrank_mono c
    omega
  exact ⟨s, s1, valuation_eq_of_mem_not_mem_sub_point s1 s2⟩

theorem exists_div_of_single_pole_functions (o : Place2 k F) (f : F) : ∃ (n : ℕ) (a b : F), a ∈ combinedStageValue (n • point2 o) ∧
    b ∈ combinedStageValue (n • point2 o) ∧ b ≠ 0 ∧ f = a / b := by
  obtain ⟨E, hENonneg3, hE⟩ := exists_effective_divisor_mem (k := k) f
  let n := (E.degree + genus2 k F).toNat
  have r := degree_add_one_le_dimension_add_genus (n • point2 o - E)
  rw [map_sub, map_nsmul, Finsupp.degree_single, nsmul_eq_mul, mul_one] at r
  obtain ⟨b, hb, hBSpec⟩ := exists_ne_zero_of_dim_pos (D := n • point2 o - E) (by omega)
  refine ⟨n, f * b, b, ?_, divisor_space_mono (sub_le_self _ hENonneg3) hb, hBSpec, (mul_div_cancel_right₀ f hBSpec).symm⟩
  simpa using mul_mem_combinedStageValue hE hb

theorem genus_eq_zero_of_adjoin_eq_top {t : F} (ht : k⟮t⟯ = ⊤) : genus2 k F = 0 := by
  obtain ⟨e, e1, e2⟩ := exists_equiv_places_of_generator ht
  obtain ⟨N, hN⟩ := genus_spec (k := k) (F := F)
  have tr : Transcendental k t := transcendental_iff_not_constant.2 (by
    rintro ⟨a, rfl⟩
    rw [Place2.order_algebraMap] at e1
    omega)
  have t0 : t ≠ 0 := fun c => tr (c ▸ isAlgebraic_zero)
  have hH : t ∈ combinedStageValue (point2 (e none)) := (mem_riemann_roch_iff_effective t0).2 (by
    have := e2 0
    rw [map_zero, sub_zero] at this
    rw [this, sub_add_cancel]
    exact Finsupp.single_nonneg.2 zero_le_one)
  have m : ∀ i : Fin (N.toNat + 1), t ^ i.1 ∈ combinedStageValue (N.toNat • point2 (e none)) := fun i =>
    divisor_space_mono (nsmul_le_nsmul_left (Finsupp.single_nonneg.2 zero_le_one) (Nat.le_of_lt_succ i.2))
      (pow_mem_divisor_space_nsmul hH _)
  have l := (LinearIndependent.of_comp (v := fun i => (⟨_, m i⟩ : combinedStageValue _)) (combinedStageValue _).subtype
    ((linear_independent_powers_of_trans tr).comp _ Fin.val_injective)).fintype_card_le_finrank
  have d : (N.toNat • point2 (e none)).degree = N.toNat := by simp
  have := hN (N.toNat • point2 (e none)) (by omega)
  rw [Fintype.card_fin] at l
  rw [divisorSpaceDimension] at this
  omega

end coordinateData.V

end
