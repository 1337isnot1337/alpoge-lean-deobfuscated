/- Reading edition
Studies vanishing ideals under field extensions and automorphisms, proves finiteness over
relative algebraic closures and constructs conjugacies between tuples with identical
polynomial relations.
-/

import P.AdditionalResults.C.CoordinateFieldsAndTranscendenceDegree

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace BoundContext.TranscDegree
open MvPolynomial IntermediateField pairs
noncomputable section
variable {k Ω ι : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem exists_rigid_finite_generating_set [Fintype ι] (J : Ideal (MvPolynomial ι Ω)) : ∃ G : Finset (MvPolynomial ι Ω), (∀ g ∈ G, g ∈ J) ∧
    (∀ τ : Ω →+* Ω, ∀ g ∈ G, MvPolynomial.map τ g ∈ J → MvPolynomial.map τ g = g) ∧ GeneratesOverCoefficientSubrings G J := by
  classical
  letI : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Equiv.injective _)
  let m : MonomialOrder ι := MonomialOrder.lex
  let L : (ι →₀ ℕ) → Prop := fun d => ∃ P ∈ J, P ≠ 0 ∧ m.degree P = d
  have hz : ∀ P ∈ J, (∀ c, L c → P.coeff c = 0) → P = 0 := fun P hP h => by
    by_contra h0
    exact m.coeff_degree_ne_zero_iff.2 h0 (h _ ⟨P, hP, h0, rfl⟩)
  have H : ∀ d, ∃ g ∈ J, ∀ c, L c → g.coeff c = if d = c then 1 else 0 := fun d => by
    obtain ⟨q, r, h1, -, h2⟩ := m.div (b := fun P : {P // P ∈ J ∧ P ≠ 0} => P.1)
      (fun P => (m.leadingCoeff_ne_zero_iff.2 P.2.2).isUnit) (monomial d 1)
    refine ⟨monomial d 1 - r, ?_, ?_⟩
    · rw [sub_eq_of_eq_add h1, Finsupp.linearCombination_apply]
      exact J.sum_mem fun P _ => J.smul_mem _ P.2.1
    · rintro _ ⟨P, a1, a2, rfl⟩
      rw [coeff_sub, coeff_monomial, notMem_support_iff.1 fun h => h2 _ h ⟨P, a1, a2⟩ le_rfl, sub_zero]
  choose g hg hg' using H
  have hd : ∀ d, L d → m.degree (g d) = d := fun d h => by
    have h0 : g d ≠ 0 := fun e => by have := hg' d d h; rw [e] at this; simp at this
    by_contra hNonzero
    exact m.coeff_degree_ne_zero_iff.2 h0 ((hg' d _ ⟨_, hg d, h0, rfl⟩).trans (if_neg (Ne.symm hNonzero)))
  have hM := WellQuasiOrderedLE.finite_of_isAntichain (setOfPred_minimal_antichain L)
  have hG : ∀ p ∈ hM.toFinset.image g, ∃ d, L d ∧ g d = p := fun p hp => by
    obtain ⟨d, h1, h2⟩ := Finset.mem_image.1 hp
    exact ⟨d, (hM.mem_toFinset.1 h1).prop, h2⟩
  have hG' : ∀ p ∈ hM.toFinset.image g, p ∈ J := fun p hp => by obtain ⟨d, -, rfl⟩ := hG p hp; exact hg d
  refine ⟨hM.toFinset.image g, hG', fun τ p hp h => ?_, fun A hA P hP hP' => ?_⟩
  · obtain ⟨d, -, rfl⟩ := hG p hp
    refine sub_eq_zero.1 (hz _ (J.sub_mem h (hg d)) fun c hc => ?_)
    rw [coeff_sub, coeff_map, hg' d c hc]; split_ifs <;> simp
  have hDegLe : ∀ c, L c → ∃ p ∈ hM.toFinset.image g, m.degree p ≤ c := fun c hc => by
    obtain ⟨d, h1, h2⟩ := exists_minimal_le_of_wellFoundedLT L c hc
    exact ⟨g d, Finset.mem_image_of_mem _ (hM.mem_toFinset.2 h2), (hd d h2.prop).symm ▸ h1⟩
  generalize hM.toFinset.image g = G at *
  choose b hb using fun p : G => exists_map_eq_of_coeff_mem_range7 A.subtype p.1 fun α => ⟨⟨_, hA ⟨p.1, p.2, α, rfl⟩⟩, rfl⟩
  obtain ⟨P₀, rfl⟩ := exists_map_eq_of_coeff_mem_range7 A.subtype P fun α => ⟨⟨_, hP' α⟩, rfl⟩
  have hb' : ∀ p, m.degree (b p) = m.degree p.1 := fun p => by
    rw [← hb p, MonomialOrder.degree, MonomialOrder.degree, support_map_of_injective _ A.subtype_injective]
  obtain ⟨q, r, h1, -, h2⟩ := m.div (b := b) (fun p => by
    obtain ⟨d, a1, a2⟩ := hG p.1 p.2
    have : m.leadingCoeff (b p) = 1 := A.subtype_injective (by
      rw [MonomialOrder.leadingCoeff, ← coeff_map, hb, hb', ← a2, hd d a1, hg' d d a1, if_pos rfl, map_one])
    rw [this]; exact isUnit_one) P₀
  rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)] at h1
  have h3 := congrArg (MvPolynomial.map A.subtype) h1
  simp only [map_add, map_sum, smul_eq_mul, map_mul, hb] at h3
  have h4 : MvPolynomial.map A.subtype r = 0 := hz _ (by
    rw [← sub_eq_of_eq_add' h3]
    exact J.sub_mem hP (J.sum_mem fun p _ => J.mul_mem_left _ (hG' _ p.2))) fun c hc => by
      obtain ⟨p, a1, a2⟩ := hDegLe c hc
      rw [coeff_map, notMem_support_iff.1 fun h => h2 c h ⟨p, a1⟩ (hb' _ ▸ a2), map_zero]
  refine ⟨fun p => if h : p ∈ G then MvPolynomial.map A.subtype (q ⟨p, h⟩) else 0, fun p α => ?_, ?_⟩
  · dsimp only
    split_ifs
    · rw [coeff_map]; exact Subtype.property _
    · exact A.zero_mem
  · rw [h3, h4, add_zero, ← Finset.sum_coe_sort G]
    exact Finset.sum_congr rfl fun p _ => by simp only [dif_pos p.2]
theorem algebraic_over_relation_coeff_field (K E : IntermediateField k Ω) (hle : K ≤ E) (y : ι → Ω) (hy : Algebra.IsAlgebraic (coordinateField2 k y) Ω)
    (G : Finset (MvPolynomial ι Ω)) (hG : coefficientSet2 G ⊆ K) (h0 : ∀ g ∈ G, eval y g = 0)
    (hd : GeneratesOverCoefficientSubrings G {P | HasCoeffsIn P E ∧ eval y P = 0}) {a : Ω} (ha : a ∈ E) : IsAlgebraic K a := by
  by_contra hn
  obtain ⟨l, hl⟩ := LinearMap.exists_leftInverse_of_injective (Polynomial.aeval a : Polynomial K →ₐ[K] Ω).toLinearMap
    (LinearMap.ker_eq_bot.2 (transcendental_iff_injective.1 hn))
  obtain ⟨p, p0, hp⟩ := (algebraic_over_coordinate_algebra hy).1 a
  choose b hb using fun i => mem_adjoin_range_iff_exists_aeval.1 (p.coeff i).2
  choose! g hg using fun g (h : g ∈ G) => coeffs_mem_iff_exists_map.1 fun α => hG ⟨g, h, α, rfl⟩
  have e : ∀ i, aeval y (MvPolynomial.map (algebraMap k K) (b i)) = p.coeff i := fun i => by
    rw [aeval_map_algebraMap, hb]
  let P : MvPolynomial ι Ω := ∑ i ∈ Finset.range (p.natDegree + 1),
    C (a ^ i) * MvPolynomial.map (algebraMap K Ω) (MvPolynomial.map (algebraMap k K) (b i))
  have hP : HasCoeffsIn P E := fun α => by
    rw [coeff_sum]
    refine sum_mem fun i _ => ?_
    rw [coeff_C_mul, coeff_map]
    exact mul_mem (pow_mem ha i) (hle (Subtype.property _))
  obtain ⟨c, -, hc⟩ := hd E.toSubring (fun x hx => hle (hG hx)) P ⟨hP, by
    rw [← hp, Polynomial.aeval_eq_sum_range, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, eval_C, eval_map_algebra_map_eq_aeval3, e, mul_comm]; rfl⟩ hP
  obtain ⟨Λ, h1, h2⟩ := exists_coeffwise_linear_projection (ι := ι) ((Polynomial.lcoeff K p.natDegree).comp l)
  have h3 := congrArg (fun Q => aeval y (Λ Q)) hc
  simp only [P, map_sum, h2, h1, map_mul, e] at h3
  rw [Finset.sum_eq_zero (s := G) fun q hq => by
    rw [← hg q hq, h2, map_mul, ← eval_map_algebra_map_eq_aeval3 y (g q), hg q hq, h0 q hq, mul_zero]] at h3
  have h4 : ∀ i, l (a ^ i) = Polynomial.X ^ i := fun i => by
    simpa using LinearMap.congr_fun hl (Polynomial.X ^ i)
  rw [Finset.sum_eq_single p.natDegree (fun i _ hi => by simp [h4, Polynomial.coeff_X_pow, hi.symm]) (by simp)] at h3
  simp [h4, p0] at h3
attribute [local instance] MvPolynomial.algebraMvPolynomial in
theorem finite_ideals_over_algebraic_closure [Fintype ι] (E : IntermediateField k Ω) (y : ι → Ω) :
    {J | ∃ y' : ι → Ω, defectIdeal E y' = defectIdeal E y ∧ J = defectIdeal (relativeAlgebraicClosure E) y'}.Finite := by
  show {J : Ideal (MvPolynomial ι (algebraicClosure E Ω)) |
    ∃ y' : ι → Ω, defectIdeal E y' = defectIdeal E y ∧ J = defectIdeal (algebraicClosure E Ω) y'}.Finite
  refine (Ideal.finite_minimalPrimes_of_isNoetherianRing _ ((defectIdeal E y).map (algebraMap _ _))).subset ?_
  rintro _ ⟨y', h, rfl⟩
  haveI : (defectIdeal (algebraicClosure E Ω) y').IsPrime := RingHom.ker_isPrime _
  have := Ideal.IsIntegral.mem_minimalPrimes_map_under (R := MvPolynomial ι E) (defectIdeal (algebraicClosure E Ω) y')
  convert this
  rw [← h]
  ext P
  simp only [defectIdeal, Ideal.under, Ideal.mem_comap, RingHom.mem_ker, algebraMap_def, aeval_map_algebraMap]
theorem purely_inseparable_of_fixed_by_aut [IsAlgClosed Ω] (E : IntermediateField k Ω) (hE : Algebra.IsAlgebraic E Ω) {a : Ω}
    (h : ∀ τ : Ω ≃ₐ[k] Ω, (∀ x ∈ E, τ x = x) → τ a = a) : IsPurelyInseparableOver E a := by
  classical
  haveI : ExpChar E (ringExpChar k) := expChar_of_injective_algebraMap (algebraMap k E).injective _
  have hi := (hE.1 a).isIntegral
  obtain ⟨n, x, hx⟩ := (minpoly.natSepDegree_eq_one_iff_pow_mem (ringExpChar k) (F := E) (x := a)).1 (by
    rw [Polynomial.natSepDegree_eq_of_isAlgClosed Ω, Finset.card_eq_one]
    refine ⟨a, Finset.eq_singleton_iff_unique_mem.2 ⟨?_, fun b hb => ?_⟩⟩
    · rw [Multiset.mem_toFinset, Polynomial.mem_aroots]; exact ⟨minpoly.ne_zero hi, minpoly.aeval _ _⟩
    · rw [Multiset.mem_toFinset, Polynomial.mem_aroots] at hb
      obtain ⟨τ, h1, h2⟩ := exists_alg_equiv_fix_and_map_root E hE hb.2
      rw [← h2, h τ h1])
  exact ⟨n, hx ▸ x.2⟩
theorem aut_fixes_purely_inseparable {E : IntermediateField k Ω} {a : Ω} (h : IsPurelyInseparableOver E a) (τ : Ω ≃ₐ[k] Ω) (hτ : ∀ x ∈ E, τ x = x) :
    τ a = a := by
  haveI : ExpChar Ω (ringExpChar k) := expChar_of_injective_algebraMap (algebraMap k Ω).injective _
  obtain ⟨r, hr⟩ := h
  have := sub_pow_expChar_pow (τ a) a (p := ringExpChar k) r
  rw [← map_pow, hτ _ hr, sub_self] at this
  exact sub_eq_zero.1 (pow_eq_zero_iff (pow_pos (expChar_pos k _) r).ne' |>.1 this)
theorem vanishing_ideal_eq_iff_eval_zero (E : IntermediateField k Ω) (y y' : ι → Ω) :
    defectIdeal E y = defectIdeal E y' ↔ ∀ P : MvPolynomial ι Ω, HasCoeffsIn P E → (eval y P = 0 ↔ eval y' P = 0) := by
  constructor
  · intro h P hP
    obtain ⟨P, rfl⟩ := coeffs_mem_iff_exists_map.1 hP
    rw [eval_map_algebra_map_eq_aeval3, eval_map_algebra_map_eq_aeval3]
    exact SetLike.ext_iff.1 h P
  · intro h
    ext P
    have := h _ (coeffs_mem_iff_exists_map.2 ⟨P, rfl⟩)
    rwa [eval_map_algebra_map_eq_aeval3, eval_map_algebra_map_eq_aeval3] at this
theorem defect_ideal_invariant_under_map {E : IntermediateField k Ω} {τ : Ω ≃ₐ[k] Ω} (h : IsStableUnder τ E) (y y' : ι → Ω) :
    defectIdeal E (τ ∘ y) = defectIdeal E (τ ∘ y') ↔ defectIdeal E y = defectIdeal E y' := by
  have H : ∀ (τ : Ω ≃ₐ[k] Ω) (y y' : ι → Ω), (∀ a ∈ E, τ a ∈ E) → defectIdeal E (τ ∘ y) = defectIdeal E (τ ∘ y') → defectIdeal E y = defectIdeal E y' :=
    fun τ y y' h1 h2 => (vanishing_ideal_eq_iff_eval_zero _ _ _).2 fun P hP => by
      have := (vanishing_ideal_eq_iff_eval_zero _ _ _).1 h2 (MvPolynomial.map (τ : Ω →+* Ω) P) fun α => by rw [coeff_map]; exact h1 _ (hP α)
      rwa [eval_map_aut_comp, eval_map_aut_comp, map_eq_zero τ, map_eq_zero τ] at this
  refine ⟨H τ y y' fun a ha => (h a).2 ha, fun e => H τ.symm _ _ (fun a ha => (h _).1 (by simpa using ha)) ?_⟩
  have e' : ∀ y : ι → Ω, ⇑τ.symm ∘ ⇑τ ∘ y = y := fun y => by funext i; simp
  rw [e', e', e]
theorem vanishing_ideal_eq_of_fixes_base {E : IntermediateField k Ω} {τ : Ω ≃ₐ[k] Ω} (h : ∀ a ∈ E, τ a = a) (y : ι → Ω) :
    defectIdeal E (τ ∘ y) = defectIdeal E y := (vanishing_ideal_eq_iff_eval_zero _ _ _).2 fun P hP => by
  have e : MvPolynomial.map (τ : Ω →+* Ω) P = P := by ext α; rw [coeff_map]; exact h _ (hP α)
  have := eval_map_aut_comp τ y P
  rw [e] at this
  rw [this, map_eq_zero]
theorem vanishing_ideal_to_adjoin {E E' : IntermediateField k Ω} (h : E ≤ E') {y y' : ι → Ω} (h' : defectIdeal E' y = defectIdeal E' y') :
    defectIdeal E y = defectIdeal E y' ∧ defectIdeal k y = defectIdeal k y' := by
  refine ⟨(vanishing_ideal_eq_iff_eval_zero _ _ _).2 fun P hP => (vanishing_ideal_eq_iff_eval_zero _ _ _).1 h' P fun α => h (hP α), Ideal.ext fun P => ?_⟩
  have := (vanishing_ideal_eq_iff_eval_zero _ _ _).1 h' (MvPolynomial.map (algebraMap k Ω) P) fun α => by
    rw [coeff_map]; exact E'.algebraMap_mem _
  rwa [eval_map_algebra_map_eq_aeval3, eval_map_algebra_map_eq_aeval3] at this
theorem vanishing_ideal_comp_le {ι' : Type} (E : IntermediateField k Ω) (F : ι' → MvPolynomial ι k) {y y' : ι → Ω}
    (h : defectIdeal E y = defectIdeal E y') : defectIdeal E (fun i => aeval y (F i)) = defectIdeal E fun i => aeval y' (F i) := by
  ext P
  have := SetLike.ext_iff.1 h (bind₁ (fun i => MvPolynomial.map (algebraMap k E) (F i)) P)
  simpa only [defectIdeal, RingHom.mem_ker, aeval_bind₁, aeval_map_algebraMap] using this
theorem stable_algebraic_closure {E : IntermediateField k Ω} {τ : Ω ≃ₐ[k] Ω} (h : IsStableUnder τ E) : IsStableUnder τ (relativeAlgebraicClosure E) := by
  have H : ∀ (τ : Ω ≃ₐ[k] Ω), (∀ a ∈ E, τ a ∈ E) → ∀ a ∈ relativeAlgebraicClosure E, τ a ∈ relativeAlgebraicClosure E := fun τ h1 a ha => mem_relative_algebraic_closure_iff3.2
    (IsAlgebraic.ringHom_of_comp_eq (f := ((τ : Ω →+* Ω).comp (algebraMap E Ω)).codRestrict E fun x => h1 _ x.2)
      (g := (τ : Ω →+* Ω)) (mem_relative_algebraic_closure_iff3.1 ha) (RingHom.injective _) (by ext; rfl))
  refine fun a => ⟨fun ha => ?_, H τ (fun a ha => (h a).2 ha) a⟩
  simpa using H τ.symm (fun a ha => (h _).1 (by simpa using ha)) _ ha
theorem algebraic_closure_eq_of_algebraic {K E : IntermediateField k Ω} (hle : K ≤ E) (h : ∀ a ∈ E, IsAlgebraic K a) : relativeAlgebraicClosure K = relativeAlgebraicClosure E := by
  ext a
  rw [mem_relative_algebraic_closure_iff3, mem_relative_algebraic_closure_iff3]
  exact ⟨is_algebraic_of_field_subset hle, is_algebraic_trans_of_forall_mem h⟩
theorem alg_closed_and_le_algebraic_closure [IsAlgClosed Ω] (E : IntermediateField k Ω) : IsAlgClosed (relativeAlgebraicClosure E) ∧ E ≤ relativeAlgebraicClosure E :=
  ⟨(IsAlgClosure.isAlgClosed E : IsAlgClosed (algebraicClosure E Ω)), fun _ h => mem_relative_algebraic_closure_iff3.2 (of_mem_subring h)⟩
theorem exists_common_trdeg_over_closure [Fintype ι] (E : IntermediateField k Ω) (y : ι → Ω) :
    ∃ m : ℕ, translateWitt E (Set.range y) = m ∧ translateWitt (relativeAlgebraicClosure E) (Set.range y) = m := by
  obtain ⟨t, h1, h2, h3, h4⟩ := exists_pair_det_eq_vanishingProduct E (Set.range y)
  obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.1 (((Set.finite_range y).subset h1).lt_aleph0)
  refine ⟨m, h4.trans hm, ?_⟩
  show translateWitt (algebraicClosure E Ω) (Set.range y) = m
  rw [← hm, ← trdeg_range_of_algebraic_independent (h2.extendScalars (algebraicClosure E Ω)), Subtype.range_coe]
  exact le_antisymm (trdeg_le_of_algebraic_extension fun a ha => is_algebraic_of_field_subset (mem_adjoin_of_base_extension _ t) (h3 a ha))
    (trdeg_le_of_algebraic_extension fun a ha => of_mem_subring (subset_adjoin _ _ (h1 ha)))
theorem trdeg_eq_of_mutually_integral {ι' : Type} (E : IntermediateField k Ω) {y : ι → Ω} {y' : ι' → Ω} (h : ∀ i, IsIntegral (hFlatRep k y') (y i))
    (h' : ∀ i, IsIntegral (hFlatRep k y) (y' i)) : translateWitt E (Set.range y) = translateWitt E (Set.range y') :=
  le_antisymm (trdeg_le_of_algebraic_extension (by rintro _ ⟨i, rfl⟩; exact is_algebraic_of_field_subset (mem_adjoin_of_base_extension E _) (algebraic_of_integral_over_coords (h i))))
    (trdeg_le_of_algebraic_extension (by rintro _ ⟨i, rfl⟩; exact is_algebraic_of_field_subset (mem_adjoin_of_base_extension E _) (algebraic_of_integral_over_coords (h' i))))
theorem exists_aut_of_vanishing_ideal_eq [IsAlgClosed Ω] (E : IntermediateField k Ω) {y y' : ι → Ω} (h : defectIdeal E y = defectIdeal E y')
    (hy : Algebra.IsAlgebraic (coordinateField2 k y) Ω) (hy' : Algebra.IsAlgebraic (coordinateField2 k y') Ω) :
    ∃ τ : Ω ≃ₐ[k] Ω, (∀ a ∈ E, τ a = a) ∧ τ ∘ y = y' := by
  obtain ⟨τ, hτ⟩ := exists_alg_equiv_of_defect_ideal_eq (k := E) h ⟨fun a => is_algebraic_of_field_subset (mem_adjoin_of_base_extension E _) (hy.1 a)⟩
    ⟨fun a => is_algebraic_of_field_subset (mem_adjoin_of_base_extension E _) (hy'.1 a)⟩
  exact ⟨τ.restrictScalars k, fun a ha => τ.commutes ⟨a, ha⟩, hτ⟩
theorem exists_perfect_field_intersection (Θ E : IntermediateField k Ω) [IsAlgClosed Θ] :
    ∃ P : IntermediateField k Ω, PerfectField P ∧ ∀ a, a ∈ P ↔ a ∈ Θ ∧ IsPurelyInseparableOver E a := by
  haveI : ExpChar E (ringExpChar k) := expChar_of_injective_algebraMap (algebraMap k E).injective _
  have H : ∀ a, a ∈ Θ ⊓ (perfectClosure E Ω).restrictScalars k ↔ a ∈ Θ ∧ IsPurelyInseparableOver E a := fun a => by
    rw [mem_inf, mem_restrictScalars, mem_perfectClosure_iff_pow_mem (ringExpChar k)]
    exact and_congr_right fun _ => exists_congr fun n => ⟨fun ⟨x, hx⟩ => hx ▸ x.2, fun h => ⟨⟨_, h⟩, rfl⟩⟩
  refine ⟨_, ?_, H⟩
  generalize Θ ⊓ (perfectClosure E Ω).restrictScalars k = P at H
  haveI : ExpChar P (ringExpChar k) := expChar_of_injective_algebraMap (algebraMap k P).injective _
  haveI := PerfectRing.ofSurjective P (ringExpChar k) fun a => by
    obtain ⟨h1, r, h2⟩ := (H a).1 a.2
    obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (⟨a, h1⟩ : Θ) (expChar_pos k (ringExpChar k))
    have hb' : (b : Ω) ^ ringExpChar k = a := congrArg Subtype.val hb
    exact ⟨⟨b, (H b).2 ⟨b.2, r + 1, by rw [pow_succ', pow_mul, hb']; exact h2⟩⟩, Subtype.ext hb'⟩
  exact PerfectRing.toPerfectField P (ringExpChar k)
theorem eq_of_finite_image_shift_equiv {α β : Type} (s : Set α) (f g : α → β) (sh : α → α) (hb : Set.BijOn sh s s) (hf : (f '' s).Finite)
    (h₁ : ∀ a ∈ s, ∀ a' ∈ s, g a = g a' → f a = f a') (h₂ : ∀ a ∈ s, ∀ a' ∈ s, g (sh a) = g (sh a') ↔ f a = f a') :
    ∀ a ∈ s, ∀ a' ∈ s, f a = f a' → g a = g a' := by
  haveI := hf.to_subtype
  choose r hr hr' using fun b : f '' s => b.2
  let φ : f '' s → f '' s := fun b => ⟨f (sh (r b)), _, hb.1 (hr b), rfl⟩
  have e : ∀ a (ha : a ∈ s), (φ ⟨f a, a, ha, rfl⟩).1 = f (sh a) := fun a ha =>
    h₁ _ (hb.1 (hr _)) _ (hb.1 ha) ((h₂ _ (hr _) _ ha).2 (hr' _))
  have hi : Function.Injective φ := Finite.injective_iff_surjective.2 (by
    rintro ⟨_, a, ha, rfl⟩
    obtain ⟨c, hc, rfl⟩ := hb.2.2 ha
    exact ⟨_, Subtype.ext (e c hc)⟩)
  intro a ha a' ha' h
  obtain ⟨c, hc, rfl⟩ := hb.2.2 ha
  obtain ⟨c', hc', rfl⟩ := hb.2.2 ha'
  exact (h₂ c hc c' hc').2 (congrArg Subtype.val (hi (Subtype.ext ((e c hc).trans (h.trans (e c' hc').symm)))))
theorem finite_orbit_of_is_algebraic [Fintype ι] (E : IntermediateField k Ω) (x : ι → Ω) (hx : ∀ i, IsAlgebraic E (x i)) :
    {x' | ∃ τ : Ω ≃ₐ[k] Ω, (∀ a ∈ E, τ a = a) ∧ x' = τ ∘ x}.Finite := by
  refine (Set.Finite.pi' fun i => (minpoly E (x i)).rootSet_finite Ω).subset ?_
  rintro _ ⟨τ, h, rfl⟩ i
  let τ' : Ω →ₐ[E] Ω := { (τ : Ω →+* Ω) with commutes' := fun a => h a a.2 }
  refine (Polynomial.mem_rootSet).2 ⟨minpoly.ne_zero (hx i).isIntegral, ?_⟩
  exact (Polynomial.aeval_algHom_apply τ' (x i) _).trans (by rw [minpoly.aeval, map_zero])

end
end BoundContext.TranscDegree
