/- Reading edition
Uses Chow-form style coefficient polynomials and relative algebraic closures to extract
quotient schemes from generic points and twisted iterates, transferring relations along
non-sparse index sets.
-/

import P.AdditionalResults.C.ChowFormTransportAndDegreeBounds
set_option maxSynthPendingDepth 3

set_option autoImplicit false

namespace BoundContext.ProjectiveIncidence
open MvPolynomial IntermediateField ArithmeticBackground
noncomputable section
variable {k Ω ν : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed k] [CharZero k] [Fintype ν]

theorem normPreserving_of_generic (S : Scheme2 k) {y : S.ι → Ω} (hy : IsGenericPoint3 S y) : IsNormPreservingHomogeneousMap y S.F S.d :=
  ⟨lt_of_lt_of_le two_pos S.two_le, S.mapFilt, fun _ _ _ _ O hO hz => sup_norm_scheme_map S (on_of_generic_specialization S hy hz) O hO⟩

theorem exists_quotient_of_stable_join (S T : Scheme2 k) (hd : T.d = S.d) {y : S.ι → Ω} {q : T.ι → Ω} (hy : IsGenericPoint3 S y) (hq : IsGenericPoint3 T q) {m : ℕ}
    (hs : bihomogeneousJoinIdeal k (S.map_mem2 y) (T.map_mem2 q) = bihomogeneousJoinIdeal k y q) (hr : embed2 q ⊆ adjoin k (embed2 y ∪ embed2 (T.map_mem2 q)))
    (hm : translateWitt (adjoin k (embed2 q)) (embed2 y) = m)
    (hf : ∀ (K : Type) [Field K] [Algebra k K] (y' : S.ι → K) (q' : T.ι → K), bihomogeneousJoinIdeal k y q ≤ defectIdeal k (Sum.elim y' q') → q' ≠ 0 →
      translateWitt (adjoin k (embed2 q')) (embed2 y') ≤ m) :
    ∃ (Q : Quot S) (q' : Q.T.ι → Ω), Q.b = 1 ∧ Q.m = m ∧ Q.D = bihomogeneousJoinIdeal k y q' ∧ IsGenericPoint3 Q.T q' ∧ embed2 q' = embed2 q ∧
      Set.range q' = Set.range q := by
  obtain ⟨K, _, _, _, _, _, t, ht⟩ := exists_graded_extension_with_bounds k Ω
  have hg := scaled_pair_ideal_eq_bihom_ideal (k := k) ht y q
  set Y : S.ι → K := t 0 • (algebraMap Ω K ∘ y)
  set Q : T.ι → K := t 1 • (algebraMap Ω K ∘ q)
  have hy0 := point_ne_zero_of_rel S hy
  have hQNe := point_ne_zero_of_rel T hq
  have hY : S.GeneralPosition2 Y := by
    unfold PolarizedDynamicalSystem.GeneralPosition2
    rw [← bihom_ideal_comap_inl S hy q, ← hg]
    ext P
    simp [defectIdeal, aeval_rename]
  have hQ : T.GeneralPosition2 Q := by
    unfold PolarizedDynamicalSystem.GeneralPosition2
    rw [← comap_inr_join_ideal T hq y, ← hg]
    ext P
    simp [defectIdeal, aeval_rename]
  have hQNe2 : Q ≠ 0 := point_ne_zero_of_rel T fun m P _ => by rw [← hQ]; rfl
  obtain ⟨h1, h2⟩ := join_stability_and_ratio_inclusion_of_generic S T hd hs hr hg
  have hTransDegEq : translateWitt k (Set.range (Sum.elim Y Q)) = translateWitt k (embed2 y ∪ embed2 q) + 2 := by
    rw [D.trdeg_eq_of_generators, hg, trdeg_bihom_quotient hy0 hQNe]
  have hn := trdeg_ratios_add_one_eq_dim S hy
  have hn' := trdeg_ratios_add_one_eq_dim T hq
  obtain ⟨h3, h4⟩ := trdeg_and_relfinrank_of_stable_join S T hd hY hQ.ge hQNe2 (h1.trans hg.symm) h2 (by
    rw [hTransDegEq, trdeg_union, ← hn, add_assoc, add_assoc, one_add_one_eq_two]
    gcongr
    exact le_add_self)
  have hdim : T.n + m = S.n := by
    rw [hTransDegEq, Set.union_comm, trdeg_union, hm] at h3
    have : ((T.n + m + 1 : ℕ) : Cardinal) = (S.n + 1 : ℕ) := by
      push_cast
      rw [← h3, ← hn']
      ring
    have := Nat.cast_injective this
    omega
  refine ⟨{ T := T, b := 1, m := m, b_pos := one_pos, deg := by rw [pow_one, hd], dim := hdim, D := bihomogeneousJoinIdeal k y q
            prime := join_ideal_is_prime y q, left := bihom_ideal_comap_inl S hy q, right := comap_inr_join_ideal T hq y, scale := join_ideal_le_of_scaling y q
            trdeg := by rw [← hg, ← D.trdeg_eq_of_generators, h3]
            step := fun _ _ _ _ _ h => join_stability_and_ratio_inclusion_of_generic S T hd hs hr h
            jet_block_map_eq_top := fun _ _ _ _ y' q' hy' h => ?_
            fibre := hf }, q, rfl, rfl, rfl, hq, rfl, rfl⟩
  rw [← hg]
  refine lift_pair_specialization_of_fiber_aut S T hY hQ.ge (fun Y' hY' he => ?_) hy' (h1.trans_le h)
  obtain ⟨φ, a, b⟩ := exists_fiber_aut_of_full_degree S hY.ge _ h4 hY' he
  exact ⟨φ, a, funext fun i => b _ (subset_adjoin _ _ ⟨i, rfl⟩)⟩

theorem algEquiv_mem_relClosure_iff (φ : Ω ≃ₐ[k] Ω) {s : Set Ω} (h : algebraicClosureOfAdjoin k (φ '' s) = algebraicClosureOfAdjoin k s) (a : Ω) : φ a ∈ algebraicClosureOfAdjoin k s ↔ a ∈ algebraicClosureOfAdjoin k s := by
  rw [← map_mem_closure_image_iff (φ : Ω →ₐ[k] Ω) s a]
  exact (show φ a ∈ algebraicClosureOfAdjoin k (φ '' s) ↔ _ by rw [h]).symm

theorem specializes_smul_both_ways (Ψ : IntermediateField k Ω) {ι : Type} [Fintype ι] (y : ι → Ω) {t : Ω} (ht : t ≠ 0) :
    ForAllHomogeneousData Ψ y (t • y) ∧ ForAllHomogeneousData Ψ (t • y) y :=
  ⟨specializes_smul y t, by simpa [smul_smul, ht] using specializes_smul (Ψ := Ψ) (t • y) t⁻¹⟩

theorem IsChowFormOver.fixes_coeffs_iff_mutual_specialization {ι : Type} [Fintype ι] {Ψ : IntermediateField k Ω} {y : ι → Ω} {m : ℕ}
    {C : MvPolynomial (Fin (m + 1) × ι) Ω} (h : IsChowFormOver Ψ y m C) {α} (h1 : C.coeff α = 1) (φ : Ω ≃ₐ[k] Ω)
    (hφ : ∀ a, φ a ∈ Ψ ↔ a ∈ Ψ) : (∀ β, φ (C.coeff β) = C.coeff β) ↔ ForAllHomogeneousData Ψ y (φ ∘ y) ∧ ForAllHomogeneousData Ψ (φ ∘ y) y := by
  rw [← h.eq_iff2 (h.map φ hφ) h1 (by simp [coeff_map, h1]), MvPolynomial.ext_iff]
  simp [coeff_map]

omit [IsAlgClosed k] [CharZero k] in
theorem subset_relClosure {s : Set Ω} : s ⊆ algebraicClosureOfAdjoin k s := fun _ h => mem_relative_algebraic_closure_iff2.2 (is_algebraic_of_mem (subset_adjoin _ _ h))
omit [IsAlgClosed k] [CharZero k] in
theorem relClosure_mono {s s' : Set Ω} (h : s ⊆ s') : algebraicClosureOfAdjoin k s ≤ algebraicClosureOfAdjoin k s' := closure_le_of_subset_closure (h.trans subset_relClosure)
theorem image_eq_of_fixes {X : Type} (f : X → X) {s : Set X} (h : ∀ a ∈ s, f a = a) : f '' s = s :=
  (Set.image_congr h).trans (Set.image_id' s)

section
variable {ι : Type} [Fintype ι] {Ψ : IntermediateField k Ω} {y y' : ι → Ω} {m : ℕ} {C : MvPolynomial (Fin (m + 1) × ι) Ω}
omit [IsAlgClosed k] [CharZero k] in
theorem IsChowFormOver.congr (h : IsChowFormOver Ψ y m C) (h' : ForAllHomogeneousData Ψ y y' ∧ ForAllHomogeneousData Ψ y' y) : IsChowFormOver Ψ y' m C :=
  h.imp fun _ h₀ => ⟨chow_form_of_mutual_specialization h₀.1 h'.1 h'.2, h₀.2⟩
theorem IsChowFormOver.transfer_coefficient_sum_vanishing (h : IsChowFormOver Ψ y m C) : VanishesToOrder y C := by
  obtain ⟨C₀, h₀, rfl⟩ := h
  haveI : Infinite Ψ := .of_injective _ (algebraMap k Ψ).injective
  exact (specializes_iff_chow_form_vanishes h₀ (chow_form_point_ne_zero h₀)).1 fun _ _ _ h => h
omit [IsAlgClosed k] [CharZero k] in
theorem IsChowFormOver.mem_hom_iff_intertwines (h : IsChowFormOver Ψ y m C) (α) : C.coeff α ∈ Ψ := by
  obtain ⟨C₀, _, rfl⟩ := h
  rw [coeff_map]
  exact (C₀.coeff α).2
theorem IsChowFormOver.chowForm_coeffs_fixed_iff {e : ν → (Fin (m + 1) × ι →₀ ℕ)} {c : ν → Ω} (h : IsChowFormOver Ψ y m (sumMonomials e c)) (he : e.Injective)
    (h1 : ∃ i, c i = 1) (φ : Ω ≃ₐ[k] Ω) (hφ : ∀ a, φ a ∈ Ψ ↔ a ∈ Ψ) :
    (∀ i, φ (c i) = c i) ↔ ForAllHomogeneousData Ψ y (φ ∘ y) ∧ ForAllHomogeneousData Ψ (φ ∘ y) y := by
  obtain ⟨i, hi⟩ := h1
  obtain ⟨a, b⟩ := coeff_monomial_sum_of_injective he c
  rw [← h.fixes_coeffs_iff_mutual_specialization ((a i).trans hi) φ hφ]
  refine ⟨fun H β => ?_, fun H j => by simpa [a] using H (e j)⟩
  by_cases hβ : β ∈ Set.range e
  · obtain ⟨j, rfl⟩ := hβ
    rw [a, H]
  · rw [b β hβ, map_zero]
end

theorem exists_quot_of_isChowFormOver [IsAlgClosed Ω] (S : Scheme2 k) {y : S.ι → Ω} (hy : IsGenericPoint3 S y) (τ : Ω ≃ₐ[k] Ω) {l : Ω} (hl : l ≠ 0)
    (hτ : τ ∘ y = l • S.map_mem2 y) {m : ℕ} {e : ν → (Fin (m + 1) × S.ι →₀ ℕ)} (he : e.Injective) (c : ν → Ω) (h1 : ∃ i, c i = 1)
    (hc : ∀ i, τ (c i) ∈ algebraicClosureOfAdjoin k (Set.range c)) (hm : translateWitt (algebraicClosureOfAdjoin k (Set.range c)) (embed2 y) = m)
    (hC : IsChowFormOver (algebraicClosureOfAdjoin k (Set.range c)) y m (sumMonomials e c)) :
    ∃ (Q : Quot S) (q : Q.T.ι → Ω), Q.b = 1 ∧ Q.m = m ∧ Q.D = bihomogeneousJoinIdeal k y q ∧ IsGenericPoint3 Q.T q ∧
      adjoin k (embed2 q) = adjoin k (Set.range c) ∧ ∀ i, q i ∈ adjoin k (Set.range c) := by
  have hClosure7 : algebraicClosureOfAdjoin k (τ '' Set.range c) = algebraicClosureOfAdjoin k (Set.range c) :=
    closure_eq_of_reverse_trdeg_le (Set.finite_range c) (by rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact hc i) (trdeg_image (τ : Ω →ₐ[k] Ω) _).ge
  have hC' : IsChowFormOver (algebraicClosureOfAdjoin k (Set.range c)) (S.map_mem2 y) m (sumMonomials e (τ ∘ c)) := by
    have := hC.map τ (algEquiv_mem_relClosure_iff τ hClosure7)
    rw [map_sum_monomials, hτ] at this
    exact this.congr (specializes_smul_both_ways _ _ hl).symm
  have hExistsOne : ∃ i, (τ ∘ c) i = 1 := h1.imp fun i hi => by simp [hi]
  have hmem : ∀ i, c i ∈ adjoin k (Set.range c) := fun i => subset_adjoin _ _ ⟨i, rfl⟩
  have a1 : ∀ i, τ (c i) ∈ adjoin k (Set.range c) := fun i => by
    refine mem_of_is_algebraic_of_fixed_by_aut _ (mem_relative_algebraic_closure_iff2.1 (hc i)) fun φ hφ => ?_
    have hs := algEquiv_mem_relClosure_iff φ (congrArg (algebraicClosureOfAdjoin k) (image_eq_of_fixes φ fun a (ha : a ∈ Set.range c) => hφ a (subset_adjoin _ _ ha)))
    obtain ⟨p, p'⟩ := (hC.chowForm_coeffs_fixed_iff he h1 φ hs).1 fun i => hφ _ (hmem i)
    have e1 : S.map_mem2 (φ ∘ y) = φ ∘ S.map_mem2 y := map_comp_alg_hom S (φ : Ω →ₐ[k] Ω) y
    exact (hC'.chowForm_coeffs_fixed_iff he hExistsOne φ hs).2 (e1 ▸ ⟨specializes_homogeneous_image _ S.mapFilt p, specializes_homogeneous_image _ S.mapFilt p'⟩) i
  have a2 : ∀ i, c i ∈ adjoin k (embed2 y ∪ τ '' Set.range c) := fun i => by
    refine mem_of_is_algebraic_of_fixed_by_aut _ (mem_relative_algebraic_closure_iff2.1 (relClosure_mono Set.subset_union_right (hClosure7 ▸ subset_relClosure ⟨i, rfl⟩))) fun φ hφ => ?_
    have hs := algEquiv_mem_relClosure_iff φ (congrArg (algebraicClosureOfAdjoin k)
      (image_eq_of_fixes φ fun a (ha : a ∈ τ '' Set.range c) => hφ a (subset_adjoin _ _ (.inr ha))))
    rw [hClosure7] at hs
    obtain ⟨t, ht, e1⟩ := exists_smul_of_fixed_ratios (φ : Ω →ₐ[k] Ω) y fun a ha => hφ a (subset_adjoin _ _ (.inl ha))
    have e2 : φ ∘ y = t • y := e1
    exact (hC.chowForm_coeffs_fixed_iff he h1 φ hs).2 (e2 ▸ specializes_smul_both_ways _ _ ht) i
  have hDegEq : (sumMonomials e (τ ∘ c)).totalDegree = (sumMonomials e c).totalDegree := by
    have := map_sum_monomials (τ : Ω →+* Ω) e c
    simp only [RingHom.coe_coe] at this
    rw [← this, totalDegree, totalDegree, support_map_of_injective _ τ.injective]
  obtain ⟨α, g, hα, hg, hg0, hp⟩ := chow_norm_power_of_equal_degree _ (normPreserving_of_generic S hy) hm hC hC' hDegEq
  simp only [gauss_norm_monomial_sum _ he] at hp
  obtain ⟨n, g', hn, hg', hgSpec, hWitness⟩ := exists_base_valuation_power _ (mem_relative_algebraic_closure_iff2.1 hg) hg0
  have hc0 : c ≠ 0 := by
    rintro rfl
    simpa using h1
  have hp' : ∀ O : ValuationSubring Ω, Over k O →
      maxValuation2 O ((τ : Ω →ₐ[k] Ω) ∘ c) ^ (α * n) = maxValuation2 O c ^ (α * n * S.d) * O.valuation g' := fun O hO => by
    rw [hWitness O fun φ hφ => ?_, pow_mul, mul_right_comm, pow_mul _ _ n, ← mul_pow, ← hp O hO]
    · rfl
    have h2 := (comap_norm_power_identity_iff (φ : Ω →+* Ω) O _ _ _ _ _).1 (hp _ fun a => by
      simpa [ValuationSubring.mem_comap] using hO a)
    have e1 : (φ : Ω →+* Ω) ∘ τ ∘ c = τ ∘ c := funext fun i => hφ _ (a1 i)
    have e2 : (φ : Ω →+* Ω) ∘ c = c := funext fun i => hφ _ (hmem i)
    rw [e1, e2, hp O hO] at h2
    obtain ⟨j, hj, hj'⟩ := exists_coordinate_attaining_sup_norm O hc0
    exact (mul_left_cancel₀ (pow_ne_zero _ (by rw [hj']; simpa using hj)) h2).symm
  obtain ⟨T, q, r, t, hd, hq, hqm, hqa, ht, hTSpec, hSeparable8, hFinal⟩ :=
    exists_scheme_of_norm_power_identity (τ : Ω →ₐ[k] Ω) c h1 a1 hg' hgSpec (Nat.mul_pos hα hn) S.two_le hp'
  obtain ⟨Q, q', b1, b2, first_index_card_le_two_pow_T, first_construction_cost_le_size, hNoInfinite, hBoundRest⟩ := exists_quotient_of_stable_join S T hd hy hq (m := m)
    (by rw [← bihom_ideal_smul _ _ hl ht, ← hτ, ← hTSpec]; exact bihom_ideal_map (τ : Ω →ₐ[k] Ω) y q)
    (by
      have e1 : adjoin k (embed2 (T.map_mem2 q)) = adjoin k (τ '' Set.range c) := by
        rw [← projective_ratios_smul _ ht, ← hTSpec, projective_ratios_map, ← adjoin_map, hqa, adjoin_map]
        rfl
      refine (subset_adjoin k _).trans ?_
      rw [hqa, adjoin_union, e1, ← adjoin_union, SetLike.coe_subset_coe, adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      exact a2 i)
    (by rw [hqa, ← trdeg_over_relative_closure, hm])
    fun K _ _ y' q' h h0 => specialized_relative_trdeg_bound he hC.transfer_coefficient_sum_vanishing hSeparable8 hFinal h h0
  refine ⟨Q, q', b1, b2, first_index_card_le_two_pow_T, first_construction_cost_le_size, by rw [hNoInfinite, hqa], fun i => ?_⟩
  obtain ⟨j, hj⟩ : q' i ∈ Set.range q := hBoundRest ▸ ⟨i, rfl⟩
  exact hj ▸ hqm j

omit [IsAlgClosed k] [CharZero k] in
theorem defect_ideal_invariant_under_map {K σ : Type} [Field K] [Algebra k K] (j : Ω →ₐ[k] K) (y : σ → Ω) : defectIdeal k (j ∘ y) = defectIdeal k y := by
  ext P
  have : aeval (j ∘ y) P = j (aeval y P) := (comp_aeval_apply y j P).symm
  simp [defectIdeal, this]
omit [IsAlgClosed k] [CharZero k] in
theorem adjoin_ratios_le_adjoin_range {σ : Type} (y : σ → Ω) : adjoin k (embed2 y) ≤ adjoin k (Set.range y) := by
  rw [adjoin_le_iff]
  rintro _ ⟨i, j, rfl⟩
  exact div_mem (subset_adjoin _ _ ⟨i, rfl⟩) (subset_adjoin _ _ ⟨j, rfl⟩)
theorem IsChowFormOver.coeff_mem_of_normalized [IsAlgClosed Ω] {ι : Type} [Fintype ι] {s : Set Ω} {y : ι → Ω} {m : ℕ}
    {C : MvPolynomial (Fin (m + 1) × ι) Ω} (h : IsChowFormOver (algebraicClosureOfAdjoin k s) y m C) {α} (h1 : C.coeff α = 1) (E : IntermediateField k Ω)
    (hs : s ⊆ E) (hy : embed2 y ⊆ E) (β) : C.coeff β ∈ E := by
  refine mem_of_is_algebraic_of_fixed_by_aut E ?_ fun φ hφ => ?_
  · have := mem_relative_algebraic_closure_iff2.1 (relClosure_mono hs (h.mem_hom_iff_intertwines β))
    rwa [adjoin_self] at this
  obtain ⟨t, ht, e1⟩ := exists_smul_of_fixed_ratios (φ : Ω →ₐ[k] Ω) y fun a ha => hφ a (hy ha)
  have e2 : φ ∘ y = t • y := e1
  exact (h.fixes_coeffs_iff_mutual_specialization h1 φ (algEquiv_mem_relClosure_iff φ (congrArg (algebraicClosureOfAdjoin k) (image_eq_of_fixes φ fun a ha => hφ a (hs ha))))).2 (e2 ▸ specializes_smul_both_ways _ _ ht) β

theorem exists_quotient_frame (S : Scheme2 k) {y : S.ι → Ω} (hy : S.GeneralPosition2 y) (φ : S.kerFixedField y →ₐ[k] Ω)
    (hφ : ∀ i, φ ⟨y i, subset_adjoin _ _ ⟨i, rfl⟩⟩ = S.map_mem2 y i) (s : Finset Ω) (hs : ↑s ⊆ (adjoin k (embed2 y) : Set Ω))
    (hst : ∀ a : S.kerFixedField y, (a : Ω) ∈ s → IsAlgebraic (adjoin k (s : Set Ω)) (φ a)) :
    ∃ (Q : Quot S) (q : Q.T.ι → Ω), Q.b = 1 ∧ q ≠ 0 ∧ Q.D ≤ defectIdeal k (Sum.elim y q) ∧ translateWitt k (s : Set Ω) + 1 = Q.T.n ∧
      translateWitt k (embed2 q) + 1 = Q.T.n ∧ ∀ a ∈ embed2 q, IsAlgebraic (adjoin k (s : Set Ω)) a := by
  obtain ⟨K, _, _, _, _, _, -⟩ := exists_graded_extension_with_bounds k Ω
  have j : Ω →ₐ[k] K := IsScalarTower.toAlgHom k Ω K
  have hY : S.GeneralPosition2 (j ∘ y) := (defect_ideal_invariant_under_map j y).trans hy
  have hGenericComp : IsGenericPoint3 S (j ∘ y) := fun m P _ => by rw [← hY]; rfl
  obtain ⟨τ, hτ⟩ := D.isAut_unipotent_real (hY.trans ((S.generalPosition_map hY.ge).2 hY).symm)
  have hTauCompEq : (τ : _ →ₐ[k] _).comp (j.comp (S.kerFixedField y).val) = j.comp φ := by
    refine adjoin_algHom_ext k ?_
    rintro _ ⟨i, rfl⟩
    have := congrFun hτ i
    rw [map_comp_alg_hom] at this
    exact this.trans (congrArg j (hφ i).symm)
  have hfin : (j '' s).Finite := s.finite_toSet.image _
  have hsy : j '' s ⊆ adjoin k (embed2 (j ∘ y)) := by
    rw [projective_ratios_map, ← adjoin_map]
    exact Set.image_mono hs
  have hImageInvariant : algebraicClosureOfAdjoin k (τ '' (j '' s)) = algebraicClosureOfAdjoin k (j '' s) := by
    refine closure_eq_of_reverse_trdeg_le hfin ?_ (trdeg_image (τ : K →ₐ[k] K) (j '' s)).ge
    rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    have e1 : τ (j a) = j (φ ⟨a, adjoin_ratios_le_adjoin_range y (hs ha)⟩) := AlgHom.congr_fun hTauCompEq ⟨a, adjoin_ratios_le_adjoin_range y (hs ha)⟩
    rw [e1]
    exact (map_mem_closure_image_iff j _ _).2 (mem_relative_algebraic_closure_iff2.2 (hst _ ha))
  obtain ⟨m, hm⟩ := exists_nat_trdeg_of_finite (k := algebraicClosureOfAdjoin k (j '' s)) (finite_projective_ratios (j ∘ y))
  obtain ⟨C, α, hC, h1, -⟩ := exists_normalized_chow_form_over (point_ne_zero_of_rel S hGenericComp) hm
  let c : C.support → K := fun β => C.coeff β
  have hCoeffMem : ∀ β, C.coeff β ∈ adjoin k (embed2 (j ∘ y)) :=
    hC.coeff_mem_of_normalized h1 _ hsy (subset_adjoin _ _)
  have hcc : ∀ β, C.coeff β ∈ adjoin k (Set.range c) := fun β => by
    by_cases hβ : β ∈ C.support
    · exact subset_adjoin _ _ ⟨⟨β, hβ⟩, rfl⟩
    · rw [notMem_support_iff.1 hβ]
      exact zero_mem _
  have hTransDegEq : translateWitt k (j '' s) ≤ translateWitt k (Set.range c) := by
    have h2 := trdeg_le_of_incidence_vanishing (by rintro rfl; simp at h1) hcc hC.transfer_coefficient_sum_vanishing
    have h3 : translateWitt k (j '' s ∪ embed2 (j ∘ y)) ≤ translateWitt k (Set.range c ∪ embed2 (j ∘ y)) :=
      trdeg_le_of_subset_closure ((Set.union_subset (fun a ha => mem_relative_algebraic_closure_iff2.2 (is_algebraic_of_mem (hsy ha))) subset_relClosure).trans
        (relClosure_mono Set.subset_union_right))
    rw [trdeg_union, trdeg_union, ← trdeg_over_relative_closure, hm] at h3
    exact (Cardinal.add_nat_le_add_nat_iff m).1 (h3.trans (add_le_add le_rfl h2))
  have hsub : Set.range c ⊆ algebraicClosureOfAdjoin k (j '' s) := by
    rintro _ ⟨β, rfl⟩
    exact hC.mem_hom_iff_intertwines _
  have hClosure7 := closure_eq_of_reverse_trdeg_le hfin hsub hTransDegEq
  obtain ⟨Q, q', b1, -, first_index_card_le_two_pow_T, first_construction_cost_le_size, hNoInfinite, hBoundRest⟩ := exists_quot_of_isChowFormOver S hGenericComp τ one_ne_zero (by rw [one_smul, hτ]) (m := m)
    (e := fun β : C.support => (β : _ →₀ ℕ)) Subtype.val_injective c ⟨⟨α, mem_support_iff.2 (by simp [h1])⟩, h1⟩
    (fun β => by rw [hClosure7]; exact (algEquiv_mem_relClosure_iff τ hImageInvariant _).2 (hC.mem_hom_iff_intertwines _)) (by rw [hClosure7, hm])
    (by rw [hClosure7, monomial_sum_eq_of_support_subset C _ subset_rfl]; exact hC)
  have hq : ∀ i, ∃ a, j a = q' i := fun i => by
    have : adjoin k (Set.range c) ≤ (adjoin k (embed2 y)).map j := by
      rw [adjoin_map, ← projective_ratios_map, adjoin_le_iff]
      rintro _ ⟨β, rfl⟩
      exact hCoeffMem _
    obtain ⟨a, -, ha⟩ := this (hBoundRest i)
    exact ⟨a, ha⟩
  choose q hq using hq
  obtain rfl : q' = j ∘ q := (funext hq).symm
  have hn := trdeg_ratios_add_one_eq_dim Q.T first_construction_cost_le_size
  have h0 := point_ne_zero_of_rel Q.T first_construction_cost_le_size
  refine ⟨Q, q, b1, ?_, ?_, ?_, ?_, fun a ha => ?_⟩
  · rintro rfl
    exact h0 (funext fun i => by simp)
  · rw [first_index_card_le_two_pow_T, bihom_ideal_map]
    exact join_ideal_le_vanishing_ideal y q
  · rw [← hn, ← trdeg_image j, le_antisymm hTransDegEq (trdeg_le_of_subset_closure hsub), translateWitt, translateWitt, hNoInfinite]
  · rw [← hn, projective_ratios_map, trdeg_image]
  · rw [← mem_relative_algebraic_closure_iff2, ← map_mem_closure_image_iff j, ← hClosure7, mem_relative_algebraic_closure_iff2, ← hNoInfinite]
    exact is_algebraic_of_mem (subset_adjoin _ _ (by rw [projective_ratios_map]; exact ⟨a, ha, rfl⟩))

theorem exists_bounded_chow_form [IsAlgClosed Ω] {ι : Type} [Fintype ι] (β m : ℕ) : ∃ B, ∀ (E : IntermediateField k Ω) (w : ι → Ω), w ≠ 0 →
    translateWitt E (embed2 w) = m → (∀ a ∈ E ⊔ adjoin k (embed2 w), IsAlgebraic E a → a ∈ E) →
    (∀ e, Module.rank E (Submodule.span E {a | ∃ P : MvPolynomial ι k, P.IsHomogeneous e ∧ a = aeval w P}) ≤
      ((β * e + m).choose m : ℕ)) → ∃ (C : MvPolynomial (Fin (m + 1) × ι) Ω) (α : _), C.totalDegree ≤ B ∧ C.coeff α = 1 ∧
        Irreducible C ∧ VanishesToOrder w C ∧ ∀ γ, C.coeff γ ∈ E := by
  obtain ⟨B, hB⟩ := exists_bounded_incidence_polynomial (k := k) (Ω := Ω) (ι := ι) β m
  refine ⟨B, fun E w hw hm hClosureEq2 hb => ?_⟩
  obtain ⟨P, p1, p2, hPProp, hPExtra⟩ := hB E w hw hb
  obtain ⟨C, α, hC, h1, hd⟩ := exists_normalized_chow_form_over (Ψ := algebraicClosureOfAdjoin k (E : Set Ω)) (m := m) hw (by rw [trdeg_over_relative_closure, adjoin_self, hm])
  refine ⟨C, α, (totalDegree_le_of_dvd_of_isDomain (hd P (fun γ => subset_relClosure (hPProp γ)) hPExtra) p1).trans p2, h1, ?_, hC.transfer_coefficient_sum_vanishing,
    fun γ => hClosureEq2 _ (hC.coeff_mem_of_normalized h1 _ (fun a ha => (le_sup_left : E ≤ _) ha)
      (fun a ha => (le_sup_right : _ ≤ E ⊔ _) (subset_adjoin k _ ha)) γ) ?_⟩
  · obtain ⟨C₀, h₀, rfl⟩ := hC
    exact irreducible_map_of_isAlgClosed h₀.1
  · have := mem_relative_algebraic_closure_iff2.1 (hC.mem_hom_iff_intertwines γ)
    rwa [adjoin_self] at this

omit [IsAlgClosed k] [CharZero k] in
theorem trdeg_range_eq_ratios_of_one {σ : Type} {y : σ → Ω} {i : σ} (h : y i = 1) : translateWitt k (Set.range y) = translateWitt k (embed2 y) := by
  rw [translateWitt, translateWitt, le_antisymm (adjoin_ratios_le_adjoin_range y) (adjoin.mono k _ _ ?_)]
  rintro _ ⟨j, rfl⟩
  exact ⟨j, i, by simp [h]⟩
omit [IsAlgClosed k] [CharZero k] in
theorem vanishing_ideal_comp_le {K σ σ' : Type} [Field K] [Algebra k K] {x : σ → Ω} {x' : σ → K} (h : defectIdeal k x ≤ defectIdeal k x')
    (f : σ' → MvPolynomial σ k) : defectIdeal k (fun i => aeval x (f i)) ≤ defectIdeal k fun i => aeval x' (f i) := fun P hP => by
  have := @h (bind₁ f P)
  simp only [defectIdeal, RingHom.mem_ker, aeval_bind₁] at this hP ⊢
  exact this hP
omit [IsAlgClosed k] [CharZero k] in
theorem coeff_sum_monomials_mem {A : Type} {e : ν → (A →₀ ℕ)} (he : e.Injective) {c : ν → Ω} {E : IntermediateField k Ω} (h : ∀ i, c i ∈ E)
    (α) : (sumMonomials e c).coeff α ∈ E := by
  by_cases hα : α ∈ Set.range e
  · obtain ⟨i, rfl⟩ := hα
    rw [(coeff_monomial_sum_of_injective he c).1]
    exact h i
  · rw [(coeff_monomial_sum_of_injective he c).2 α hα]
    exact zero_mem _

theorem total_degree_le_of_coeffs_ne_zero {A K : Type} [Field K] {e : ν → (A →₀ ℕ)} (he : e.Injective) {c : ν → K}
    {c' : ν → Ω} (h : ∀ γ, c' γ ≠ 0) : (sumMonomials e c).totalDegree ≤ (sumMonomials e c').totalDegree := by
  refine Finset.sup_mono fun α hα => ?_
  obtain ⟨γ, rfl⟩ : α ∈ Set.range e := by
    by_contra h0
    exact mem_support_iff.1 hα ((coeff_monomial_sum_of_injective he c).2 α h0)
  exact mem_support_iff.2 ((coeff_monomial_sum_of_injective he c').1 γ ▸ h γ)

theorem exists_quotient_of_chow_form [IsAlgClosed Ω] (S : Scheme2 k) {y : S.ι → Ω} (hy : IsGenericPoint3 S y) (τ : Ω ≃ₐ[k] Ω) {l : Ω} (hl : l ≠ 0)
    (hτ : τ ∘ y = l • S.map_mem2 y) {m : ℕ} {e : ν → (Fin (m + 1) × S.ι →₀ ℕ)} (he : e.Injective) (c : ν → Ω) (h1 : ∃ i, c i = 1)
    (hi : Irreducible (sumMonomials e c)) (hWitness : VanishesToOrder y (sumMonomials e c))
    (hm : (m : Cardinal) ≤ translateWitt (adjoin k (Set.range c ∪ Set.range (τ ∘ c))) (embed2 y)) :
    ∃ (Q : Quot S) (q : Q.T.ι → Ω), Q.b = 1 ∧ Q.m = m ∧ Q.D = bihomogeneousJoinIdeal k y q ∧ IsGenericPoint3 Q.T q ∧
      adjoin k (embed2 q) = adjoin k (Set.range c) ∧ ∀ i, q i ∈ adjoin k (Set.range c) := by
  have hy0 := point_ne_zero_of_rel S hy
  rw [← trdeg_over_relative_closure] at hm
  have hle : algebraicClosureOfAdjoin k (Set.range c) ≤ algebraicClosureOfAdjoin k (Set.range c ∪ Set.range (τ ∘ c)) := relClosure_mono Set.subset_union_left
  obtain ⟨hC, hm₁⟩ := chow_form_over_of_irreducible (Ψ := algebraicClosureOfAdjoin k (Set.range c)) hy0 hi (coeff_sum_monomials_mem he fun i => subset_relClosure ⟨i, rfl⟩) hWitness (hm.trans (trdeg_antitone_base hle _))
  have e1 : ∀ Ψ : IntermediateField k Ω, translateWitt Ψ (embed2 (τ ∘ y)) = translateWitt Ψ (embed2 y) := fun Ψ => by
    rw [hτ, projective_ratios_smul _ hl]
    exact (image_ne_zero_and_projective_trdeg Ψ (normPreserving_of_generic S hy) hy0).2
  have e2 : map (τ : Ω →+* Ω) (sumMonomials e c) = sumMonomials e (τ ∘ c) := map_sum_monomials _ _ _
  obtain ⟨hC', hm₂⟩ := chow_form_over_of_irreducible (Ψ := algebraicClosureOfAdjoin k (Set.range c ∪ Set.range (τ ∘ c))) (y := τ ∘ y) (C := sumMonomials e (τ ∘ c))
    (fun h => hy0 (funext fun i => by simpa using congrFun h i))
    (e2 ▸ (MulEquiv.irreducible_iff (mapEquiv _ τ.toRingEquiv)).2 hi) (coeff_sum_monomials_mem he fun i => subset_relClosure (.inr ⟨i, rfl⟩))
    (e2 ▸ (incidence_vanishing_map_iff (τ : Ω →+* Ω) y _).2 hWitness) (by rwa [e1])
  obtain ⟨i, hi1⟩ := h1
  refine exists_quot_of_isChowFormOver S hy τ hl hτ he c ⟨i, hi1⟩ (fun j => ?_) hm₁ hC
  have := normalized_chow_coeff_algebraic hle hC' (by rw [e1, hm₁]) hm₂ (α := e i) (by simp [(coeff_monomial_sum_of_injective he _).1, hi1]) (e j)
  rw [(coeff_monomial_sum_of_injective he _).1] at this
  exact closure_le_of_subset_closure (s := algebraicClosureOfAdjoin k (Set.range c)) subset_rfl (mem_relative_algebraic_closure_iff2.2 (by rwa [adjoin_self]))

theorem exists_quotient_of_twisted_iterate [IsAlgClosed Ω] (S : Scheme2 k) {b : ℕ} (hb : 0 < b) {y : S.ι → Ω} (hy : IsGenericPoint3 S y) (τ : Ω ≃ₐ[k] Ω) {l : Ω}
    (hl : l ≠ 0) (hτ : τ ∘ y = l • fun i => aeval y (iterateCoordinates S b i)) {m : ℕ} {e : ν → (Fin (m + 1) × S.ι →₀ ℕ)}
    (he : e.Injective) (c : ν → Ω) (h1 : ∃ i, c i = 1) (hi : Irreducible (sumMonomials e c)) (hWitness : VanishesToOrder y (sumMonomials e c))
    (hm : (m : Cardinal) ≤ translateWitt (adjoin k (Set.range c ∪ Set.range (τ ∘ c))) (embed2 y)) :
    ∃ (Q : Quot S) (P : Q.T.ι → MvPolynomial ν k) (i : Q.T.ι), Q.m = m ∧ aeval c (P i) ≠ 0 ∧
      Q.D ≤ defectIdeal k (Sum.elim y fun j => aeval c (P j)) := by
  obtain ⟨Q, q, -, b2, first_index_card_le_two_pow_T, first_construction_cost_le_size, -, hBoundRest⟩ := exists_quotient_of_chow_form (iterateScheme S b hb) hy τ hl hτ he c h1 hi hWitness hm
  obtain ⟨P, t, ht, hP⟩ := exists_smul_eq_aeval_of_mem_adjoin hBoundRest
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (point_ne_zero_of_rel _ first_construction_cost_le_size)
  have h2 := Q.scale _ _ _ 1 t (first_index_card_le_two_pow_T.trans_le (join_ideal_le_vanishing_ideal _ _))
  erw [one_smul, hP] at h2
  exact ⟨quotOfIterate S b hb Q, P, i, b2, fun h0 => mul_ne_zero ht hi ((congrFun hP i).trans h0), h2⟩

section SpecializationSetup
variable {K : Type} [Field K] [Algebra k K] {S : Scheme2 k} {v v' : ℕ → S.ι → Ω} {c c' : ℕ → ν → Ω} {s : Set ℕ}
  {y y' : S.ι → K} {a a' : ν → K}
  (imported_bound_spec : ∀ g : MvPolynomial ((S.ι ⊕ ν) ⊕ S.ι ⊕ ν) k, aeval (Sum.elim (Sum.elim y a) (Sum.elim y' a')) g = 0 ↔
    ∀ u ∈ s, aeval (Sum.elim (Sum.elim (v u) (c u)) (Sum.elim (v' u) (c' u))) g = 0)
include imported_bound_spec
omit [IsAlgClosed k] [CharZero k]

omit [Fintype ν] in
theorem aeval_eq_zero_iff_forall_mem (P : S.R) : aeval y P = 0 ↔ ∀ u ∈ s, aeval (v u) P = 0 := by
  simpa [aeval_rename, Function.comp_def] using imported_bound_spec (rename (Sum.inl ∘ Sum.inl) P)

omit [Fintype ν] in
theorem ratio_relation_transfer (G : S.ι → S.R) (i j : S.ι) (h : ∀ u ∈ s, v' u i * aeval (v u) (G j) = aeval (v u) (G i)) :
    y' i * aeval y (G j) = aeval y (G i) := by
  have := imported_bound_spec (X (.inr (.inl i)) * rename (Sum.inl ∘ Sum.inl) (G j) - rename (Sum.inl ∘ Sum.inl) (G i))
  simp only [map_sub, map_mul, aeval_X, aeval_rename, Function.comp_def, Sum.elim_inl, Sum.elim_inr, sub_eq_zero] at this
  exact this.2 h

omit [Fintype ν] in
theorem normalization_transfer {i : S.ι} {α : ν} (h : ∀ u ∈ s, v u i = 1 ∧ c u α = 1) : y i = 1 ∧ a α = 1 := by
  have h1 := imported_bound_spec (X (.inl (.inl i)) - 1)
  have h2 := imported_bound_spec (X (.inl (.inr α)) - 1)
  simp only [map_sub, map_one, aeval_X, Sum.elim_inl, Sum.elim_inr, sub_eq_zero] at h1 h2
  exact ⟨h1.2 fun u hu => (h u hu).1, h2.2 fun u hu => (h u hu).2⟩

theorem chowForm_vanishing_transfer {A : Type} (e : ν → (A × S.ι →₀ ℕ)) (h : ∀ u ∈ s, VanishesToOrder (v u) (sumMonomials e (c u))) : VanishesToOrder y (sumMonomials e a) := by
  have := (incidence_vanishing_iff_coeffs_zero _ (fun i => X (.inl (.inl i))) (sumMonomials e fun γ => X (.inl (.inr γ)))).2 fun γ =>
    (imported_bound_spec _).2 fun u hu => (incidence_vanishing_iff_coeffs_zero _ _ _).1 (by simpa [map_sum_monomials, Function.comp_def] using h u hu) γ
  simpa [map_sum_monomials, Function.comp_def] using this

theorem trdeg_bound_transfer {m : Cardinal} (h : ∀ u ∈ s, m ≤ translateWitt (adjoin k (Set.range (c u) ∪ Set.range (c' u))) (Set.range (v u))) :
    m ≤ translateWitt (adjoin k (Set.range a ∪ Set.range a')) (Set.range y) := by
  obtain ⟨g, hg, H⟩ := relative_trdeg_le_on_principal_open (k := k) (Ω := Ω) (Sum.elim (Sum.elim y a) (Sum.elim y' a')) (Set.range (Sum.inl ∘ Sum.inl))
    (Set.range (Sum.inl ∘ Sum.inr) ∪ Set.range (Sum.inr ∘ Sum.inr))
  have h0 := mt (imported_bound_spec g).2 hg
  push Not at h0
  obtain ⟨u, hu, hgu⟩ := h0
  have H' := H _ (fun P hP => (imported_bound_spec P).1 hP u hu) hgu
  rw [Set.image_union, Set.image_union, ← Set.range_comp, ← Set.range_comp, ← Set.range_comp, ← Set.range_comp,
    ← Set.range_comp, ← Set.range_comp] at H'
  exact (h u hu).trans H'

omit [Fintype ν] in
theorem vanishing_ideal_transfer_le {σ : Type} (P : σ → MvPolynomial ν k) {u} (hu : u ∈ s) :
    defectIdeal k (Sum.elim y fun j => aeval a (P j)) ≤ defectIdeal k (Sum.elim (v u) fun j => aeval (c u) (P j)) ∧ defectIdeal k a ≤ defectIdeal k (c u) := by
  have h0 : defectIdeal k _ ≤ defectIdeal k _ := fun P hP => (imported_bound_spec P).1 hP u hu
  refine ⟨?_, by simpa using vanishing_ideal_comp_le h0 fun γ => X (.inl (.inr γ))⟩
  convert vanishing_ideal_comp_le h0 (Sum.elim (fun i => X (.inl (.inl i))) fun j => rename (Sum.inl ∘ Sum.inr) (P j)) using 2 <;>
    ext (a | a) <;> simp [aeval_rename, Function.comp_def]
end SpecializationSetup

theorem exists_quotient_on_dense_set [IsAlgClosed Ω] (S : Scheme2 k) (w : ℕ → S.ι → Ω) (hw : ∀ u, S.On2 (w u) ∧ w u ≠ 0 ∧ S.map_mem2 (w (u + 1)) = w u)
    (hZeroSet4 : ∀ (e : ℕ) (P : S.R), P.IsHomogeneous e → P ∉ S.I → IsNegligible {u | aeval (w u) P = 0})
    {s : Set ℕ} (hs : ¬ IsNegligible s) (E : ℕ → IntermediateField k Ω) {m : ℕ} {e : ν → (Fin (m + 1) × S.ι →₀ ℕ)} (he : e.Injective)
    (c : ℕ → ν → Ω) (i₀ : S.ι) (α : ν) (h : ∀ u ∈ s, translateWitt (E u) (embed2 (w u)) = m ∧ w u i₀ ≠ 0 ∧ c u α = 1 ∧
      (∀ γ, c u γ ∈ E u ∧ c u γ ≠ 0) ∧ Irreducible (sumMonomials e (c u)) ∧ VanishesToOrder (w u) (sumMonomials e (c u)))
    (hle : ∀ b, IsNegligible {u | u ∈ s ∧ u + b ∈ s ∧ ¬ E u ≤ E (u + b)}) :
    ∃ (Q : Quot S) (s' : Set ℕ), Q.m = m ∧ s' ⊆ s ∧ ¬ IsNegligible s' ∧ ∀ u ∈ s', ∃ q : Q.T.ι → Ω, q ≠ 0 ∧
      Q.D ≤ defectIdeal k (Sum.elim (w u) q) ∧ embed2 q ⊆ E u := by
  obtain ⟨v, hWitness⟩ : ∃ v : ℕ → S.ι → Ω, ∀ u, v u = (w u i₀)⁻¹ • w u := ⟨_, fun _ => rfl⟩
  obtain ⟨b, s', K, _, _, _, z, z', hb, hs', hz, hSeparable8, hnl⟩ :=
    countable_reduction (k := k) (fun u => Sum.elim (v u) (c u)) hs _ hle
  obtain ⟨y, a, rfl⟩ : ∃ y a, z = Sum.elim y a := ⟨_, _, (Sum.elim_comp_inl_inr z).symm⟩
  obtain ⟨y', a', rfl⟩ : ∃ y a, z' = Sum.elim y a := ⟨_, _, (Sum.elim_comp_inl_inr z').symm⟩
  have imported_bound_spec : ∀ g : MvPolynomial ((S.ι ⊕ ν) ⊕ S.ι ⊕ ν) k, aeval (Sum.elim (Sum.elim y a) (Sum.elim y' a')) g = 0 ↔
      ∀ u ∈ s', aeval (Sum.elim (Sum.elim (v (u + b)) (c (u + b))) (Sum.elim (v u) (c u))) g = 0 := fun g =>
    ⟨fun hg u hu => (hSeparable8 u hu).2.2.2 hg, fun hg => by_contra fun h0 => hs' ((hnl g h0).mono fun u hu => ⟨hu, hg u hu⟩)⟩
  have hh := fun u hu => h (u + b) (hSeparable8 u hu).2.1
  have hh' := fun u hu => h u (hSeparable8 u hu).1
  have hwv : ∀ u ∈ s', w (u + b) i₀ • v (u + b) = w (u + b) := fun u hu => by
    rw [hWitness, smul_smul, mul_inv_cancel₀ (hh u hu).2.1, one_smul]
  have hv1 : ∀ u ∈ s', v (u + b) i₀ = 1 := fun u hu => by
    rw [hWitness]
    exact inv_mul_cancel₀ (hh u hu).2.1
  obtain ⟨u₀, hUZeroMem2⟩ : s'.Nonempty := Set.nonempty_iff_ne_empty.2 fun h => hs' (h ▸ IsNegligible.of_finite2 Set.finite_empty)
  obtain ⟨τ, hτ⟩ := D.isAut_unipotent_real hz
  have hTauY : τ ∘ y = y' := congrArg (· ∘ Sum.inl) hτ
  have hTauA : τ ∘ a = a' := congrArg (· ∘ Sum.inr) hτ
  have hy : IsGenericPoint3 S y := fun n P hP => by
    rw [aeval_eq_zero_iff_forall_mem imported_bound_spec]
    refine ⟨fun hI u _ => hWitness _ ▸ specializes_smul _ _ n P hP ((hw _).1 hI), fun h0 => by_contra fun hI => ?_⟩
    refine hs' (((zeroDensity_shift_iff _ b).2 (hZeroSet4 n P hP hI)).mono fun u hu => ?_)
    have h2 := specializes_smul (Ψ := k) _ (w (u + b) i₀) n P hP (h0 u hu)
    rwa [hwv u hu] at h2
  have hwb : ∀ n u, S.map_mem2^[n] (w (u + n)) = w u := fun n u => by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply, ← add_assoc, (hw _).2.2, ih]
  have hG : ∀ u i, aeval (v (u + b)) (iterateCoordinates S b i) = (w (u + b) i₀)⁻¹ ^ S.d ^ b * w u i := fun u i => by
    rw [hWitness, ← hwb b u, ← aeval_iterateCoordinates]
    exact aeval_smul_of_homogeneous11 (iterateCoordinates_isHomogeneous S b i) _ _
  have hl : aeval y (iterateCoordinates S b i₀) ≠ 0 := fun h0 =>
    mul_ne_zero (pow_ne_zero _ (inv_ne_zero (hh u₀ hUZeroMem2).2.1)) (hh' u₀ hUZeroMem2).2.1
      ((hG u₀ i₀).symm.trans ((aeval_eq_zero_iff_forall_mem imported_bound_spec _).1 h0 u₀ hUZeroMem2))
  obtain ⟨witness, a1⟩ := normalization_transfer imported_bound_spec fun u hu => ⟨hv1 u hu, (hh u hu).2.2.1⟩
  have h1 : τ ∘ y = (aeval y (iterateCoordinates S b i₀))⁻¹ • fun i => aeval y (iterateCoordinates S b i) := by
    rw [hTauY]
    funext i
    refine (eq_inv_mul_iff_mul_eq₀ hl).2 ((mul_comm _ _).trans (ratio_relation_transfer imported_bound_spec _ i i₀ fun u hu => ?_))
    have := (hh' u hu).2.1
    rw [hG, hG, hWitness, Pi.smul_apply, smul_eq_mul]
    field_simp
  have h2 : (m : Cardinal) ≤ translateWitt (adjoin k (Set.range a ∪ Set.range (τ ∘ a))) (embed2 y) := by
    rw [hTauA, ← trdeg_range_eq_ratios_of_one witness]
    refine trdeg_bound_transfer imported_bound_spec fun u hu => ?_
    rw [trdeg_range_eq_ratios_of_one (hv1 u hu), hWitness, projective_ratios_smul _ (inv_ne_zero (hh u hu).2.1), ← (hh u hu).1]
    refine trdeg_antitone_base (adjoin_le_iff.2 ?_) _
    rintro _ (⟨γ, rfl⟩ | ⟨γ, rfl⟩)
    · exact ((hh u hu).2.2.2.1 γ).1
    · exact not_not.1 (fun hn => (hSeparable8 u hu).2.2.1 ⟨(hSeparable8 u hu).1, (hSeparable8 u hu).2.1, hn⟩) ((hh' u hu).2.2.2.1 γ).1
  obtain ⟨Q, P, i, b2, hi, hD⟩ := exists_quotient_of_twisted_iterate S hb hy τ (inv_ne_zero hl) h1 he a ⟨α, a1⟩
    (irreducible_of_specialization he (vanishing_ideal_transfer_le imported_bound_spec X hUZeroMem2).2
      (total_degree_le_of_coeffs_ne_zero he fun γ => ((hh u₀ hUZeroMem2).2.2.2.1 γ).2) (hh u₀ hUZeroMem2).2.2.2.2.1)
    (chowForm_vanishing_transfer imported_bound_spec e fun u hu => hWitness _ ▸ incidence_vanishing_smul (hh u hu).2.2.2.2.2 _) h2
  refine ⟨Q, {n | ∃ u ∈ s', n = u + b ∧ aeval (c n) (P i) ≠ 0}, b2, ?_, fun h0 => ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl, -⟩
    exact (hSeparable8 u hu).2.1
  · refine hs' ((((zeroDensity_shift_iff _ b).2 h0).union2 (hnl (rename (Sum.inl ∘ Sum.inr) (P i)) fun h0 =>
      hi ((aeval_rename (Sum.inl ∘ Sum.inr) (Sum.elim (Sum.elim y a) (Sum.elim y' a')) _).symm.trans h0))).mono fun u hu => ?_)
    by_cases h1 : aeval (c (u + b)) (P i) = 0
    · exact .inr ⟨hu, (aeval_rename _ _ _).trans h1⟩
    · exact .inl ⟨u, hu, rfl, h1⟩
  rintro _ ⟨u, hu, rfl, h1⟩
  refine ⟨fun j => aeval (c (u + b)) (P j), fun h0 => h1 (congrFun h0 i), ?_, ?_⟩
  · have h4 := Q.scale Ω _ _ (w (u + b) i₀) 1 (hD.trans (vanishing_ideal_transfer_le imported_bound_spec P hu).1)
    rwa [hwv u hu, one_smul] at h4
  · have h2 : ∀ j, aeval (c (u + b)) (P j) ∈ E (u + b) := fun j => by
      rw [aeval_coe_intermediate_field (E (u + b)) (fun γ => ⟨_, ((hh u hu).2.2.2.1 γ).1⟩)]
      exact Subtype.prop _
    rintro _ ⟨j, j', rfl⟩
    exact div_mem (h2 j) (h2 j')

theorem exists_quotient_on_nonsparse_set [IsAlgClosed Ω] (S : Scheme2 k) (w : ℕ → S.ι → Ω)
    (hw : ∀ u, S.On2 (w u) ∧ w u ≠ 0 ∧ S.map_mem2 (w (u + 1)) = w u)
    (hZeroSet4 : ∀ (e : ℕ) (P : S.R), P.IsHomogeneous e → P ∉ S.I → IsNegligible {u | aeval (w u) P = 0})
    (s : Set ℕ) (hs : ¬ IsNegligible s) (E : ℕ → IntermediateField k Ω) (m β : ℕ)
    (hTransDegEq : ∀ u ∈ s, translateWitt (E u) (embed2 (w u)) = m)
    (hClosureEq2 : ∀ u ∈ s, ∀ a ∈ E u ⊔ adjoin k (embed2 (w u)), IsAlgebraic (E u) a → a ∈ E u)
    (hb : ∀ u ∈ s, ∀ e, Module.rank (E u) (Submodule.span (E u)
      {a | ∃ P : S.R, P.IsHomogeneous e ∧ a = aeval (w u) P}) ≤ ((β * e + m).choose m : ℕ))
    (hle : ∀ b, IsNegligible {u | u ∈ s ∧ u + b ∈ s ∧ ¬ E u ≤ E (u + b)}) :
    ∃ (Q : Quot S) (s' : Set ℕ), Q.m = m ∧ s' ⊆ s ∧ ¬ IsNegligible s' ∧ ∀ u ∈ s', ∃ q : Q.T.ι → Ω, q ≠ 0 ∧
      Q.D ≤ defectIdeal k (Sum.elim (w u) q) ∧ (∀ a ∈ embed2 q, IsAlgebraic (E u) a) ∧ (S.GeneralPosition2 (w u) → embed2 q ⊆ E u) := by
  classical
  obtain ⟨B, hB⟩ := exists_bounded_chow_form (k := k) (Ω := Ω) (ι := S.ι) β m
  let M := (Finsupp.finite_of_degree_le (σ := Fin (m + 1) × S.ι) B).toFinset
  obtain ⟨⟨t, α, i₀⟩, hs₁⟩ := exists_nonexceptional_fiber (F := M.powerset × M × S.ι) hs (fun u v => w u v.2.2 ≠ 0 ∧
      ∃ C : MvPolynomial (Fin (m + 1) × S.ι) Ω, C.support = v.1 ∧ C.coeff v.2.1 = 1 ∧ Irreducible C ∧ VanishesToOrder (w u) C ∧
        ∀ γ, C.coeff γ ∈ E u) fun u hu => by
    obtain ⟨C, α, a1, a2, a3, hCProp, hCExtra⟩ := hB (E u) (w u) (hw u).2.1 (hTransDegEq u hu) (hClosureEq2 u hu) (hb u hu)
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (hw u).2.1
    have hM : C.support ⊆ M := fun γ hγ => by
      simpa [M] using! (le_totalDegree hγ).trans a1
    exact ⟨(⟨C.support, Finset.mem_powerset.2 hM⟩, ⟨α, hM (mem_support_iff.2 (by simp [a2]))⟩, i), hi, C, rfl, a2, a3, hCProp, hCExtra⟩
  set s₁ := {u | u ∈ s ∧ _}
  have hC : ∀ u ∈ s₁, ∃ C : MvPolynomial (Fin (m + 1) × S.ι) Ω, C.support = t ∧ C.coeff α = 1 ∧ Irreducible C ∧
      VanishesToOrder (w u) C ∧ ∀ γ, C.coeff γ ∈ E u := fun u hu => hu.2.2
  choose! C c1 c2 finiteness_branch_of_auxiliary_results hAuxBound29 hCoeffBound44 using hC
  obtain ⟨u₀, hUZeroMem2⟩ : s₁.Nonempty := Set.nonempty_iff_ne_empty.2 fun h => hs₁ (h ▸ IsNegligible.of_finite2 Set.finite_empty)
  have hα : (α : _ →₀ ℕ) ∈ t.1 := c1 u₀ hUZeroMem2 ▸ mem_support_iff.2 (by simp [c2 u₀ hUZeroMem2])
  have hf : ∀ u ∈ s₁, sumMonomials (fun γ : t.1 => (γ : _ →₀ ℕ)) (fun γ => (C u).coeff γ) = C u := fun u hu =>
    monomial_sum_eq_of_support_subset _ _ (c1 u hu).subset
  obtain ⟨Q, s', b1, b2, first_index_card_le_two_pow_T, first_construction_cost_le_size⟩ := exists_quotient_on_dense_set S w hw hZeroSet4 hs₁ E (e := fun γ : t.1 => (γ : _ →₀ ℕ)) Subtype.val_injective
    (fun u γ => (C u).coeff γ) i₀ ⟨α, hα⟩ (fun u hu => ⟨hTransDegEq u hu.1, hu.2.1, c2 u hu, fun γ => ⟨hCoeffBound44 u hu _,
      mem_support_iff.1 ((c1 u hu).superset γ.2)⟩, (hf u hu).symm ▸ finiteness_branch_of_auxiliary_results u hu, (hf u hu).symm ▸ hAuxBound29 u hu⟩)
    fun b => (hle b).mono fun u hu => ⟨hu.1.1, hu.2.1.1, hu.2.2⟩
  refine ⟨Q, s', b1, fun u hu => (b2 hu).1, first_index_card_le_two_pow_T, fun u hu => ?_⟩
  obtain ⟨q, hBoundedPreds, hScalarsFormula, hMemOfMem⟩ := first_construction_cost_le_size u hu
  exact ⟨q, hBoundedPreds, hScalarsFormula, fun a ha => is_algebraic_of_mem (hMemOfMem ha), fun _ => hMemOfMem⟩

end
end BoundContext.ProjectiveIncidence
