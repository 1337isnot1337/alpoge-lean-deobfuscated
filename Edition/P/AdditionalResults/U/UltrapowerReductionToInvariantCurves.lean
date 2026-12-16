/- Reading edition
Builds an algebraically closed ultrapower-type extension with unbounded transcendence and
uses homogeneous-component vanishing to reduce the invariant curve criteria to
generic-point data.
-/

import P.AdditionalResults.G.GenericPointInvariantCurveData
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace SupplementaryConditions.W
open MvPolynomial IntermediateField ArithmeticBackground SupplementaryConditions.TraceForms
open BoundContext (embed2 translateWitt defectIdeal)
noncomputable section
variable {κ Ω : Type} [Field κ] [Field Ω] [Algebra κ Ω]
variable {x : Fin 3 → Ω} {f : HomogeneousSelfMap κ 2} {q : ArithmeticCompatibleForms Ω 2} {u : Ω} {φ : Ω →ₐ[κ] Ω}

theorem homogeneousComponent_map2 {M : Type} [Field M] (j : M →+* Ω) (n : ℕ) (P : ArithmeticCompatibleForms M 2) :
    homogeneousComponent n (MvPolynomial.map j P) = MvPolynomial.map j (homogeneousComponent n P) :=
  MvPolynomial.ext _ _ fun α => by simp [coeff_homogeneousComponent, coeff_map, apply_ite j]
theorem homogeneousComponent_eval_eq_zero2 {s : Set Ω} {t : Ω} (ht : t ∉ algClosureSet κ s) {y : Fin 3 → Ω} (hy : ∀ i, y i ∈ s) (P : ArithmeticCompatibleForms (adjoin κ s) 2)
    (h : aeval (t • y) P = 0) (n : ℕ) : eval y (homogeneousComponent n (MvPolynomial.map (algebraMap _ Ω) P)) = 0 := by
  rw [homogeneousComponent_map2]
  exact (map_eval (algebraMap (adjoin κ s) Ω) (fun i => ⟨y i, subset_adjoin _ _ (hy i)⟩) _).symm.trans
    ((congrArg _ (rounding_balance_identity (mt mem_closure_iff_is_algebraic_adjoin.2 ht) (fun i => ⟨y i, subset_adjoin _ _ (hy i)⟩) P h n)).trans (map_zero _))
theorem IsGenericPoint6.algebraicIndependent_smul_of_not_mem_closure (h : IsGenericPoint6 κ x) {t : Ω} (ht : t ∉ algClosureSet κ (Set.range x)) : AlgebraicIndependent κ (t • x) :=
  algebraicIndependent_iff.2 fun P e => P.sum_homogeneousComponent.symm.trans (Finset.sum_eq_zero fun n _ => by_contra fun c =>
    h _ (CoordDual.of_homogeneous_ne_zero (homogeneousComponent_isHomogeneous n P) c).1 (by
      have := homogeneousComponent_eval_eq_zero2 ht (fun i => ⟨i, rfl⟩) (MvPolynomial.map (algebraMap κ _) P) ((aeval_map_algebraMap _ _ _).trans e) n
      rwa [MvPolynomial.map_map, ← IsScalarTower.algebraMap_eq, homogeneousComponent_map2, eval_map] at this))
variable [IsAlgClosed κ] [CharZero κ] [IsAlgClosed Ω]
theorem exists_invariant_form_data (h : TranscendentalLift f x φ u) : ∃ q, InvariantCurveSetup f x φ q u := by
  have hInd7 := IsGenericPoint6.of_algebraicIndependent h.lift.ind
  obtain ⟨A, a1, a2⟩ : ∃ A : ArithmeticCompatibleForms κ⟮u⟯ 2, CoordDual A ∧ aeval x A = 0 := by
    by_contra! c
    have n := hInd7.ne_zero11 0
    have up : ∀ a b : Ω, a ∈ algClosureSet κ {b, u} → a ∈ algClosureSet κ⟮u⟯ {b} := fun a b e => by
      rw [mem_closure_iff_is_algebraic_adjoin, Set.pair_comm, ← adjoin_simple_adjoin_simple] at e
      exact mem_closure_iff_is_algebraic_adjoin.2 e
    have m := closure_subset_closure_of_subset2 (coords_subset_closure_ratios n) (mem_closure_iff_is_algebraic_adjoin.2 h.alg)
    by_cases k : x 1 / x 0 ∈ algClosureSet κ {u}
    · exact IsGenericPoint6.not_coords_subset_closure_singleton c (x 2 / x 0) ((coords_subset_closure_ratios n).trans (closure_subset_closure_of_subset2 (Set.pair_subset
        (up _ _ (closure_subset_closure_of_subset2 (Set.singleton_subset_iff.2 (subset_closure3 _ (.inr rfl))) k)) (subset_closure3 _ rfl))))
    · exact IsGenericPoint6.not_coords_subset_closure_singleton c (x 1 / x 0) ((coords_subset_closure_ratios n).trans (closure_subset_closure_of_subset2 (Set.pair_subset (subset_closure3 _ rfl) (up _ _ (eq_zero_of_zsmul_eq_zero (mt mem_closure_empty_iff.1 h.transcendental_ratio) k
        (Set.insert_subset (subset_closure3 _ (.inr rfl)) (Set.pair_subset (subset_closure3 _ (.inl rfl)) m)))))))
  have hFormMap := (map_form_and_totalDegree (algebraMap _ Ω) a1).1
  obtain ⟨q, quotOfSize_one, hDvd28, hqVanish⟩ := exists_prime_factor_vanishing x _ hFormMap.1 ((aeval_map_algebraMap Ω x A).trans a2)
  have hqDvd := hFormMap.of_dvd3 hDvd28
  have one : conjugationEndomorphism q ⊆ algClosureSet κ {u} := (coeffs_subset_closure_of_conjugates_dvd hFormMap.1 fun σ _ k => (_root_.map_dvd (coeffMap5 σ) hDvd28).trans (dvd_of_eq (by
    rw [MvPolynomial.map_map]
    exact congrArg (MvPolynomial.map · A) (RingHom.ext fun a => k _ (mem_closure_of_mem_adjoin6 a.2))))).trans (closure_subset_closure_of_subset2 subset_rfl)
  have hPhiForm := (map_form_and_totalDegree (φ : Ω →+* Ω) hqDvd).1
  have ap : φ ∘ x = f.map_mem2 x := funext h.lift.app
  exact ⟨q, h.lift.ind, ap, bijective_of_lift h.lift, quotOfSize_one, hqDvd, hqVanish, one, fun c _ => mem_closure_iff_is_algebraic_adjoin.2 (h.lift.alg c),
    dvd_of_common_generic_zero quotOfSize_one hqDvd ((baseChange11 Ω f).pull_form_and_total_degree hPhiForm).1 (scalar_invariant_of_coeffs_subset hqDvd.1 one) ((scalar_invariant_of_coeffs_subset hPhiForm.1 (by
      rintro _ ⟨α, β, rfl⟩
      exact coeff_ratio_map φ q α β ▸ closure_subset_closure_of_subset2 (Set.singleton_subset_iff.2 (mem_closure_iff_is_algebraic_adjoin.2 h.keep)) (map_mem_closure_singleton φ (one ⟨α, β, rfl⟩)))).up f) hqVanish
      ((eval_pullback f x _).trans (by rw [← ap, eval_comp_mapAut, show eval x q = 0 from hqVanish, map_zero])) fun k => hInd7.not_coords_subset_closure_singleton u (k.trans (closure_subset_closure_of_subset2 subset_rfl))⟩

omit [IsAlgClosed κ] in
theorem base_iff_eval_eq_zero (w : InvariantCurveSetup f x φ q u) (hu : u ∈ algClosureSet κ (embed2 x)) (huTransc : Transcendental κ u) (y : Fin 3 → κ) :
    Base x u y ↔ eval (algebraMap κ Ω ∘ y) q = 0 := by
  have hInd7 := IsGenericPoint6.of_algebraicIndependent w.ind
  refine ⟨fun h => by_contra fun n => ?_, fun h P e => ?_⟩
  · obtain ⟨O, hOContains, hONontriv, hOMax⟩ := BoundContext.D.center2 (k := κ) (fun o : Option (Fin 3) => o.elim u x)
      (P := defectIdeal κ fun o : Option (Fin 3) => o.elim u fun i => algebraMap κ Ω (y i)) (RingHom.ker_isPrime _) h
    have ev : ∀ (z : Option (Fin 3) → Ω) (p : Polynomial κ), aeval z (Polynomial.aeval (X none) p) = Polynomial.aeval (z none) p :=
      fun z p => by rw [← Polynomial.aeval_algHom_apply, aeval_X]
    have m1 : ∀ a ∈ κ⟮u⟯, a ∈ O := fun a ha => by
      obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff κ a).1 ha
      have i : Polynomial.aeval u r ∈ O := by
        rw [Polynomial.aeval_eq_sum_range]
        exact sum_mem fun i _ => Algebra.smul_def (r.coeff i) (u ^ i) ▸ mul_mem (hOContains _) (pow_mem (hONontriv none) i)
      by_cases z : Polynomial.aeval u s = 0
      · rw [z, div_zero]; exact zero_mem _
      have := not_lt.1 (mt (hOMax (Polynomial.aeval (X none) s)).2 fun c => z ((ev _ s).symm.trans c))
      rw [ev] at this
      exact div_eq_mul_inv (Polynomial.aeval u r) _ ▸ mul_mem i ((O.valuation_le_one_iff _).1 (by
        rw [map_inv₀]; exact inv_le_one_of_one_le₀ this))
    have hAlgMemO : ∀ a, IsAlgebraic κ⟮u⟯ a → a ∈ O := fun a ha =>
      (BoundContext.D.is_integral_iff_mem_all_valuation_rings κ⟮u⟯.toSubalgebra a).1 ha.isIntegral O m1
    obtain ⟨β, hβ⟩ := MvPolynomial.ne_zero_iff.1 w.form.1
    have e : ∀ z, eval z q / q.coeff β = ∑ α ∈ q.support, q.coeff α / q.coeff β * ∏ i, z i ^ α i := fun z => by
      rw [eval_eq', Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => mul_div_right_comm _ _ _
    have a1 : IsAlgebraic κ⟮u⟯ (eval (algebraMap κ Ω ∘ y) q / q.coeff β) := by
      rw [e]
      exact (algebraicClosure κ⟮u⟯ Ω).sum_mem (fun α _ => mul_mem (mem_closure_iff_is_algebraic_adjoin.1 (w.one ⟨α, β, rfl⟩)).isIntegral (prod_mem fun i _ =>
        pow_mem (isIntegral_algebraMap (x := algebraMap κ κ⟮u⟯ (y i))) _)) |>.isAlgebraic
    have a2 : O.valuation (eval (algebraMap κ Ω ∘ y) q / q.coeff β - eval x q / q.coeff β) < 1 := by
      rw [e, e, ← Finset.sum_sub_distrib]
      refine O.valuation.map_sum_lt one_ne_zero fun α _ => ?_
      rw [← mul_sub, map_mul]
      refine (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (hAlgMemO _ (mem_closure_iff_is_algebraic_adjoin.1 (w.one ⟨α, β, rfl⟩))))).trans_lt ?_
      have k := (hOMax (C (∏ i, y i ^ α i) - ∏ i, X (some i) ^ α i)).1 (by simp [defectIdeal, RingHom.mem_ker])
      simp only [map_sub, map_prod, map_pow, aeval_C, aeval_X] at k
      exact k
    rw [w.on, zero_div, sub_zero] at a2
    have a3 := (O.valuation_le_one_iff _).2 (hAlgMemO _ a1.inv)
    rw [map_inv₀] at a3
    exact a2.not_ge ((inv_le_one₀ (zero_lt_iff.2 ((_root_.map_ne_zero _).2 (div_ne_zero n hβ)))).1 a3)
  obtain ⟨S, hS⟩ : ∃ S : ∀ (M : Type) [Field M] [Algebra κ M], M → ArithmeticCompatibleForms M 2, ∀ (M : Type) [Field M] [Algebra κ M] (a : M),
    S M a = aeval (fun o : Option (Fin 3) => o.elim (C a) X) P := ⟨_, fun _ _ _ _ => rfl⟩
  have s1 : ∀ (M : Type) [Field M] [Algebra κ M] (j : M →ₐ[κ] Ω) a, MvPolynomial.map (j : M →+* Ω) (S M a) = S Ω (j a) :=
    fun M _ _ j a => by
      rw [hS, hS]
      exact (comp_aeval_apply _ (mapAlgHom j) P).trans (congrArg (aeval · P) (funext fun o => by cases o <;> simp))
  have s2 : ∀ z, eval z (S Ω u) = aeval (fun o : Option (Fin 3) => o.elim u z) P := fun z => by
    rw [hS]
    exact (comp_aeval_apply _ ((aeval z).restrictScalars κ) P).trans (congrArg (aeval · P) (funext fun o => by cases o <;> simp))
  have hsApply := s1 _ (adjoin κ (insert u (embed2 x))).val ⟨u, subset_adjoin _ _ (.inl rfl)⟩
  have n := hInd7.ne_zero11 0
  have hScaled := homogeneousComponent_eval_eq_zero2 (s := insert u (embed2 x)) (fun k => first_coord_not_in_closure_ratios w.ind (closure_subset_closure_of_subset2 (Set.insert_subset hu (subset_closure3 _)) k)) (y := (x 0)⁻¹ • x)
    (fun i => .inr ⟨i, 0, (div_eq_inv_mul _ _).symm⟩) (S _ ⟨u, subset_adjoin _ _ (.inl rfl)⟩) (by
      rw [smul_inv_smul₀ n, aeval_def, ← eval_map]; exact (congrArg _ hsApply).trans ((s2 x).trans e))
  refine (s2 _).symm.trans ?_
  rw [← (S Ω u).sum_homogeneousComponent, map_sum]
  refine Finset.sum_eq_zero fun m _ => by_contra fun c => c (eval_eq_zero_of_dvd2 (dvd_of_common_generic_zero (s := algClosureSet κ {u}) w.prime w.form (CoordDual.of_homogeneous_ne_zero
    (homogeneousComponent_isHomogeneous m _) fun z => c (by rw [z, map_zero])).1 (scalar_invariant_of_coeffs_subset w.form.1 w.one)
    (fun σ k => ⟨1, one_ne_zero, by rw [← homogeneousComponent_map2, s1, k u (subset_closure3 _ rfl), map_one, one_mul]⟩)
    ((aeval_smul_of_is_homogeneous w.form.2 _ _).trans (mul_eq_zero_of_right _ w.on)) ((congrArg (fun G => eval _ (homogeneousComponent m G)) hsApply).symm.trans (hScaled m))
    fun k => (hInd7.smul (inv_ne_zero n)).not_coords_subset_closure_singleton u (k.trans (closure_subset_closure_of_subset2 subset_rfl))) h)

theorem invariant_curve_criterion : LiftConjugacyImpliesDescent := fun computability2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ h y e => (exists_invariant_form_data h).elim fun _ w =>
  (base_iff_eval_eq_zero w (mem_closure_iff_is_algebraic_adjoin.2 h.alg) h.transcendental_ratio y).2 (w.eq_of_comp_equiv_symm_eq computability2 y ((base_iff_eval_eq_zero w (mem_closure_iff_is_algebraic_adjoin.2 h.alg) h.transcendental_ratio _).1 e))
theorem hits_locally_closed_of_lift : ManyBasicFromBase := fun computability2 den _ _ _ _ _ _ _ _ _ _ d _ _ _ _ l h => (exists_invariant_form_data h).elim fun _ w => w.alg_closed_points_very_dense computability2 den d l

theorem manyInvariantPrimes_of_transcendental (computability2 : PullbackPrimeFacts) (den : ThetaHeights.PeriodicPointsDense) (d2 : 2 ≤ f.d) {b : ℕ} (hundred_le_lam : ∀ s : Set Ω, s.Finite → ∃ t, t ∉ algClosureSet κ s) (m : IsMember2 f b q)
    (c : ¬ conjugationEndomorphism q ⊆ algClosureSet κ ∅) : ManyInvariantPrimes f := by
  obtain ⟨t, ht⟩ := hundred_le_lam _ (coeffSet_finite q)
  obtain ⟨y, hyMem, y2⟩ := joinedRays m.1 m.2.1 ht
  obtain ⟨s, hs⟩ := hundred_le_lam _ (Set.finite_range y)
  have ind := (isGeneric_of_eval_eq_zero m.1 m.2.1 c hyMem y2).algebraicIndependent_smul_of_not_mem_closure hs
  have e : eval (s • y) q = 0 := (aeval_smul_of_is_homogeneous m.2.1.2 _ _).trans (mul_eq_zero_of_right _ hyMem)
  generalize s • y = x at ind e
  obtain ⟨σ, hσ⟩ := BoundContext.D.isAut_unipotent_real (k := κ) (y := x) (y' := f.map_mem2 x) (Ideal.ext fun P => by
    simp only [defectIdeal, RingHom.mem_ker, ← f.aeval_pull, map_eq_zero_iff _ ind, map_eq_zero_iff _ f.pull_injective])
  obtain ⟨l, hlMem, hl⟩ := exists_iterate_divides_pull computability2 d2 b ind (φ := σ.toAlgHom) hσ σ.bijective
  obtain ⟨u, -, -, hu⟩ := exists_transcendental_coeff_generator d2 ind m e
  refine InvariantCurveSetup.alg_closed_points_very_dense computability2 den d2 hlMem ⟨ind, ?_, bijective_pow σ.bijective l, m.1, m.2.1, e, hu, (coeffs_subset_closure_coords d2 (.of_algebraicIndependent ind) m e).trans (closure_subset_closure_of_subset2 ?_), hl q m e⟩
  · rw [HomogeneousSelfMap.pow_eval_eq_iterate]
    clear hl hlMem
    induction l with
    | zero => rfl
    | succ l ih => rw [Function.iterate_succ_apply', ← ih, ← comp_map_eq_map_comp, ← hσ, pow_succ]; rfl
  · rintro _ ⟨i, j, rfl⟩
    exact mem_closure_of_mem_adjoin6 (div_mem (subset_adjoin _ _ ⟨i, rfl⟩) (subset_adjoin _ _ ⟨j, rfl⟩))

omit [IsAlgClosed κ] [CharZero κ] in
theorem exists_ultrapower_alg_closed_extension : ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra κ Ω) (j : (ℕ → κ) →ₐ[κ] Ω),
    (∀ a, j a = 0 → ∀ᶠ k in (Filter.hyperfilter ℕ : Filter ℕ), a k = 0) ∧ ∀ s : Set Ω, s.Finite → ∃ t, t ∉ algClosureSet κ s := by
  let F := Filter.Germ (Filter.hyperfilter ℕ : Filter ℕ) κ
  let Ω := AlgebraicClosure (FractionRing (MvPolynomial ℕ F))
  let j := (algebraMap F Ω).comp (Filter.Germ.coeRingHom (Filter.hyperfilter ℕ : Filter ℕ))
  letI : Algebra κ Ω := (j.comp (algebraMap κ (ℕ → κ))).toAlgebra
  refine ⟨Ω, _, inferInstance, _, ⟨j, fun _ => rfl⟩, fun a h => Filter.Germ.coe_eq.1 ((map_eq_zero (algebraMap F Ω)).1 h),
    fun s hs => by_contra fun c => ?_⟩
  have inj : Function.Injective (algebraMap (MvPolynomial ℕ F) Ω) := by
    rw [IsScalarTower.algebraMap_eq (MvPolynomial ℕ F) (FractionRing (MvPolynomial ℕ F)) Ω]
    exact (algebraMap (FractionRing (MvPolynomial ℕ F)) Ω).injective.comp (IsFractionRing.injective (MvPolynomial ℕ F) _)
  have ind : AlgebraicIndependent κ fun n : ℕ => algebraMap (MvPolynomial ℕ F) Ω (X n) := algebraicIndependent_iff.2 fun P e =>
    MvPolynomial.map_injective ((Filter.Germ.coeRingHom (Filter.hyperfilter ℕ : Filter ℕ)).comp (algebraMap κ (ℕ → κ))) (RingHom.injective _)
      (inj (by
        rw [map_zero, map_zero, ← e]
        clear e
        induction P using MvPolynomial.induction_on with
        | C a => rw [map_C, aeval_C]; exact (IsScalarTower.algebraMap_apply F (MvPolynomial ℕ F) Ω _).symm
        | add p q hp hq => simp only [map_add, hp, hq]
        | mul_X p i hp => simp only [map_mul, hp, map_X, aeval_X]))
  exact Set.infinite_range_of_injective ind.injective (hs.finite_of_encard_le ((Matroid.Indep.encard_le_eRk_of_subset
    (M := AlgebraicIndependent.matroid κ Ω) ind.to_subtype_range fun t _ => not_not.1 (not_exists.1 c t)).trans
    ((Matroid.eRk_closure_eq _ _).trans_le (Matroid.eRk_le_encard _ _))))
omit [IsAlgClosed κ] [CharZero κ] in
theorem exists_universal_homogeneous {m : ℕ} (p : ℕ → ArithmeticCompatibleForms κ 2) (h : ∀ k, (p k).IsHomogeneous m) :
    ∃ P : ArithmeticCompatibleForms (ℕ → κ) 2, P.IsHomogeneous m ∧ ∀ α k, P.coeff α k = (p k).coeff α := by
  classical
  have d : ∀ α : Fin 3 →₀ ℕ, α ∈ Finset.finsuppAntidiag Finset.univ m ↔ α.degree = m := fun α => by simp [Finsupp.degree_eq_sum]
  refine ⟨∑ α ∈ Finset.finsuppAntidiag Finset.univ m, monomial α fun k => (p k).coeff α,
    .sum _ _ _ fun α a => isHomogeneous_monomial _ ((d α).1 a), fun α k => ?_⟩
  simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq', d]
  split_ifs with e
  exacts [rfl, ((h k).coeff_eq_zero e).symm]

theorem mem_hom_iff_intertwines (computability2 : PullbackPrimeFacts) (den : ThetaHeights.PeriodicPointsDense) : BoundedOrbitPrimeBasic := by
  intro κ _ _ _ f d2 b E m
  obtain ⟨Ω, _, _, _, j, hjProp, hundred_le_lam⟩ := exists_ultrapower_alg_closed_extension (κ := κ)
  have us : ∀ (g : HomogeneousSelfMap κ 2) r, up κ g r = g.pull r := fun g r => congrArg (bind₁ · r) (funext fun i => MvPolynomial.map_id _)
  choose P p1 p2 dyadic_theta_dependence_of_components using fun n => (computability2.1 κ 2 (f.pow n)).1 E m.1
  have dg : ∀ n, (P n).totalDegree ≤ b := fun n => (m.2.2 n).elim fun r h =>
    (totalDegree_le_of_dvd_of_isDomain ((dyadic_theta_dependence_of_components n r).1 (us _ r ▸ h.2.2)) h.1.1).trans h.2.1
  obtain ⟨e, he⟩ := Finite.exists_infinite_fiber fun n => (⟨_, Nat.lt_succ_of_le (dg n)⟩ : Fin (b + 1))
  obtain ⟨i, hiInj, hiDegree⟩ : ∃ i : ℕ → ℕ, i.Injective ∧ ∀ k, (P (i k)).totalDegree = e := ⟨fun k => (@Infinite.natEmbedding _ he k).1,
    Subtype.val_injective.comp (@Infinite.natEmbedding _ he).injective, fun k => congrArg Fin.val (@Infinite.natEmbedding _ he k).2⟩
  have nz : ∀ {n : ℕ} {p : ℕ → ArithmeticCompatibleForms κ 2} {Q : ArithmeticCompatibleForms (ℕ → κ) 2}, (∀ k, p k ≠ 0) → Q.IsHomogeneous n → (∀ α k, Q.coeff α k = (p k).coeff α) →
      CoordDual (MvPolynomial.map (j : _ →+* Ω) Q) ∧ (MvPolynomial.map (j : _ →+* Ω) Q).totalDegree = n := fun {n p Q} a c d =>
    CoordDual.of_homogeneous_ne_zero (c.map _) fun z => by
      obtain ⟨k, hk⟩ := ((Filter.eventually_all_finset Q.support).2 fun α _ =>
        hjProp (Q.coeff α) ((coeff_map _ _ _).symm.trans (congrArg (·.coeff α) z))).exists
      exact a k (MvPolynomial.ext _ _ fun α => (d α k).symm.trans ((em _).elim (hk α) fun c => congrFun (notMem_support_iff.1 c) k))
  obtain ⟨Q, quotOfSize_one, hDvd28⟩ := exists_universal_homogeneous (fun k => P (i k)) fun k => hiDegree k ▸ (p2 _ m.2.1).2
  have hNeZero := (nz (fun k => (p1 _).ne_zero) quotOfSize_one hDvd28).1
  have hExistsDvd : ∀ s, ∃ r, CoordDual r ∧ r.totalDegree ≤ b ∧ MvPolynomial.map (j : _ →+* Ω) Q ∣ up Ω (f.pow s) r := fun s => by
    have h1 : ∀ k, (P (i k + s) * X 0 ^ (b - (P (i k + s)).totalDegree)).IsHomogeneous b := fun k => by
      simpa only [Nat.add_sub_cancel' (dg _)] using (p2 (i k + s) m.2.1).2.mul (isHomogeneous_X_pow 0 (b - (P (i k + s)).totalDegree))
    have h2 := fun k => mul_ne_zero (p1 (i k + s)).ne_zero (pow_ne_zero (b - (P (i k + s)).totalDegree) (X_ne_zero 0))
    choose c hc using fun k => (dyadic_theta_dependence_of_components (i k) ((f.pow s).pull (P (i k + s) * X 0 ^ (b - (P (i k + s)).totalDegree)))).1 (by
      rw [← HomogeneousSelfMap.comp_pull, ← HomogeneousSelfMap.pow_add2]; exact (dyadic_theta_dependence_of_components _ _).2 (dvd_mul_right _ _))
    obtain ⟨R, r1, r2⟩ := exists_universal_homogeneous _ h1
    obtain ⟨D, -, d1⟩ := exists_universal_homogeneous (m := (f.pow s).d * b - e) c fun k => by
      obtain ⟨a, a'⟩ := CoordDual.of_homogeneous_ne_zero (h1 k) (h2 k)
      obtain ⟨g, g'⟩ := (f.pow s).pull_form_and_total_degree a
      have g1 := g.of_dvd3 (Dvd.intro_left _ (hc k).symm)
      rw [hc, a', totalDegree_mul_of_isDomain (p1 _).ne_zero g1.1, hiDegree] at g'
      exact (Nat.eq_sub_of_add_eq' g') ▸ g1.2
    refine ⟨_, (nz h2 r1 r2).1, (nz h2 r1 r2).2.le, MvPolynomial.map (j : _ →+* Ω) D, ?_⟩
    have k : ∀ {p : ℕ → ArithmeticCompatibleForms κ 2} {Q : ArithmeticCompatibleForms (ℕ → κ) 2}, (∀ α k, Q.coeff α k = (p k).coeff α) → ∀ k,
        MvPolynomial.map (Pi.evalRingHom (fun _ => κ) k) Q = p k := fun h k => MvPolynomial.ext _ _ fun α => (coeff_map _ _ _).trans (h α k)
    rw [← map_mul, show Q * D = bind₁ (fun l => MvPolynomial.map (algebraMap κ _) ((f.pow s).F l)) R from
      MvPolynomial.ext _ _ fun α => funext fun n => (coeff_map (Pi.evalRingHom (fun _ => κ) n) _ α).symm.trans (.trans (by
        rw [map_mul, k hDvd28, k d1, ← hc, map_bind₁, k r2, ← us]
        simp only [MvPolynomial.map_map]; rfl) (coeff_map (Pi.evalRingHom (fun _ => κ) n) _ α)), map_bind₁]
    simp only [up, MvPolynomial.map_map, AlgHom.comp_algebraMap]
  refine or_iff_not_imp_right.2 fun nm => ?_
  have ind : ∀ G : ArithmeticCompatibleForms Ω 2, G ∣ MvPolynomial.map (j : _ →+* Ω) Q → ∃ A : ArithmeticCompatibleForms κ 2,
      Associated (MvPolynomial.map (algebraMap κ Ω) A) G := fun G => by
    induction G using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => exact fun _ => ⟨0, by rw [map_zero]⟩
    | h₂ G h => exact fun _ => ⟨1, map_one (MvPolynomial.map (algebraMap κ Ω)) ▸ (associated_one_iff_isUnit.2 h).symm⟩
    | h₃ G p _ hp ih =>
      intro d
      have d' := (dvd_mul_right p G).trans d
      obtain ⟨A, -, a⟩ := const (κ := κ) (hNeZero.of_dvd3 d') (not_not.1 (mt (manyInvariantPrimes_of_transcendental computability2 den d2 hundred_le_lam ⟨hp, hNeZero.of_dvd3 d', fun s =>
        (hExistsDvd s).imp fun _ h => ⟨h.1, h.2.1, d'.trans h.2.2⟩⟩) nm))
      obtain ⟨A', a'⟩ := ih ((dvd_mul_left G p).trans d)
      exact ⟨A * A', map_mul (MvPolynomial.map (algebraMap κ Ω)) A A' ▸ a.mul_mul a'⟩
  obtain ⟨A, v, hADvd⟩ := ind _ dvd_rfl
  obtain ⟨c, -, hc⟩ := isUnit_iff_eq_C_of_isReduced.1 v.isUnit
  have hANeZero : A ≠ 0 := fun z => hNeZero.1 (by rw [← hADvd, z, map_zero, zero_mul])
  obtain ⟨β, hβ⟩ := MvPolynomial.ne_zero_iff.1 hANeZero
  have co : ∀ α, j (Q.coeff α) = c * algebraMap κ Ω (A.coeff α) := fun α => by
    rw [← coeff_map, ← coeff_C_mul, ← hc, mul_comm, hADvd, coeff_map]; rfl
  have ev : ∀ᶠ k in (Filter.hyperfilter ℕ : Filter ℕ), ∀ α, A.coeff β * Q.coeff α k = Q.coeff β k * A.coeff α := by
    classical
    refine ((Filter.eventually_all_finset (Q.support ∪ A.support)).2 fun α _ => hjProp (A.coeff β • Q.coeff α - A.coeff α • Q.coeff β)
      (by rw [map_sub, map_smul, map_smul, co, co, Algebra.smul_def, Algebra.smul_def]; ring)).mono fun k h α => ?_
    by_cases e : α ∈ Q.support ∪ A.support
    · exact (sub_eq_zero.1 (h α e)).trans (mul_comm _ _)
    · simp only [Finset.mem_union, not_or, notMem_support_iff] at e
      simp [e.1, e.2]
  refine hasBasicBound_of_infinite_dvd_pull computability2 m.1 m.2.1 hANeZero (Set.Infinite.image hiInj.injOn fun c => Filter.notMem_hyperfilter_of_finite c ev) ?_
  rintro _ ⟨k, hk, rfl⟩
  have e1 : P (i k) * C (A.coeff β) = C ((P (i k)).coeff β) * A := MvPolynomial.ext _ _ fun α => by
    rw [mul_comm, coeff_C_mul, coeff_C_mul, ← hDvd28, ← hDvd28]; exact hk α
  exact (dyadic_theta_dependence_of_components _ _).2 (((p1 _).dvd_or_dvd (Dvd.intro _ e1)).resolve_left fun d => (p1 _).not_unit (isUnit_of_dvd_unit d (IsUnit.map C
    (Ne.isUnit fun z => mul_ne_zero (p1 _).ne_zero (C_ne_zero.2 hβ) (by rw [e1, z, map_zero, zero_mul])))))

end
end SupplementaryConditions.W
