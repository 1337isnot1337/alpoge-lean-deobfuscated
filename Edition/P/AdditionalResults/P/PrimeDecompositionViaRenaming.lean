/- Reading edition
Transfers bounded polynomials across injective variable renamings and subfield
coefficients, realizes prime ideals as kernels of generic points, and combines kernel
generators with lifts to obtain a bounded prime decomposition.
-/

import Mathlib
import P.AdditionalResults.E.EffectiveModularRelationAssembly

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EffectiveModularRelations

open MvPolynomial Finset

noncomputable section

namespace R

variable {k ι σ : Type} [Field k]

theorem totalDegree_map_rename (K : Subfield k) {f : σ → ι} (hf : Function.Injective f) (G : MvPolynomial σ K) :
    (map K.subtype (rename f G)).totalDegree = G.totalDegree := by
  classical
  rw [totalDegree, support_map_of_injective _ Subtype.val_injective, support_rename_of_injective hf, sup_image]
  exact sup_congr rfl fun m _ => Finsupp.sum_mapDomain_index_inj (h := fun _ e => e) hf

theorem on_map_rename (K : Subfield k) {δ : ℕ} {S : Finset ι} {f : σ → ι} (hf : Function.Injective f) (hS : ∀ s, f s ∈ S)
    {G : MvPolynomial σ K} (h0 : G ≠ 0) (h : G.totalDegree ≤ δ) : On2 K δ S (map K.subtype (rename f G)) :=
  ⟨(map_ne_zero_iff _ (map_injective _ Subtype.val_injective)).2 ((map_ne_zero_iff _ (rename_injective f hf)).2 h0),
    (totalDegree_map_rename K hf G).trans_le h, fun i hi => (mem_vars_rename f G (vars_map _ _ hi)).elim fun s e => e.2 ▸ hS s,
    fun m => by rw [coeff_map]; exact Subtype.prop _⟩

theorem exists_preimage_of_on (K : Subfield k) {δ : ℕ} {S : Finset ι} {f : σ → ι} (hf : Function.Injective f)
    (hS : (S : Set ι) ⊆ Set.range f) {G : MvPolynomial ι k} (h : On2 K δ S G) :
    ∃ G' : MvPolynomial σ K, G' ≠ 0 ∧ G'.totalDegree ≤ δ ∧ map K.subtype (rename f G') = G := by
  obtain ⟨subG, rfl⟩ : ∃ subG, map K.subtype subG = G :=
    ⟨∑ m ∈ G.support, monomial m ⟨_, h.2.2.2 m⟩, by simp [map_monomial]⟩
  obtain ⟨G', rfl⟩ := exists_rename_eq_of_vars_subset_range subG f hf fun i hi =>
    hS (h.2.2.1 (by rwa [vars_map_of_injective _ Subtype.val_injective]))
  exact ⟨G', fun e => h.1 (by simp [e]), (totalDegree_map_rename K hf G').ge.trans h.2.1, rfl⟩

theorem aeval_map_rename (K : Subfield k) {F : Type} [Field F] [Algebra k F] (f : σ → ι) (y : ι → F) (G : MvPolynomial σ K) :
    aeval y (map K.subtype (rename f G)) = aeval (y ∘ f) G :=
  (aeval_map_algebraMap k y _).trans (aeval_rename _ _ _)

theorem aeval_rename_option_elim {F : Type} [Field F] [Algebra k F] (z : σ → F) (u : F) (G : MvPolynomial (Option σ) k) :
    evalTwoAeval z u (optionEquivLeft k σ G) = aeval (fun o => o.elim u z) G := by
  unfold evalTwoAeval
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, Polynomial.eval₂_mul, hp]; cases i <;> simp

theorem split [DecidableEq ι] (K : Subfield k) {δ : ℕ} {I : Finset ι} {j : ι} (h : j ∉ I) {G : MvPolynomial ι k}
    (hG : On2 K δ (insert j I) G) : ∃ m : Polynomial (MvPolynomial I K), m ≠ 0 ∧ m.natDegree ≤ δ ∧
      (∀ i, (m.coeff i).totalDegree ≤ δ) ∧
      ∀ (F : Type) [Field F] [Algebra k F] (y : ι → F), evalTwoAeval (fun i : I => y i) (y j) m = aeval y G := by
  obtain ⟨G', a, b, c⟩ := exists_preimage_of_on K (f := fun o : Option I => o.elim j Subtype.val) (by
    rintro (_ | a) (_ | b) e
    exacts [rfl, (h ((show j = b from e) ▸ b.2)).elim, (h ((show j = a from e.symm) ▸ a.2)).elim, congrArg _ (Subtype.ext e)])
    (fun i hi => (mem_insert.1 hi).elim (fun e => ⟨none, e.symm⟩) fun e => ⟨some ⟨i, e⟩, rfl⟩) hG
  refine ⟨optionEquivLeft K I G', by simpa using a, (natDegree_optionEquivLeft _ _).trans_le
    ((degreeOf_le_totalDegree _ _).trans b), fun i => (totalDegree_coeff_optionEquivLeft_le _ _ _ _).trans b,
    fun F _ _ y => ?_⟩
  rw [aeval_rename_option_elim, ← c, aeval_map_rename]
  exact congrArg (aeval · G') (funext (by rintro (_ | i) <;> rfl))

theorem eq_zero_of_aeval_algebraicIndependent2 {F : Type} [Field F] [Algebra k F] {y : ι → F} {I : Finset ι} (h : AlgebraicIndependent k fun i : I => y i)
    {G : MvPolynomial ι k} (hWitness : G.vars ⊆ I) (z : aeval y G = 0) : G = 0 := by
  obtain ⟨G', rfl⟩ := exists_rename_eq_of_vars_subset_range G (Subtype.val : I → ι) Subtype.val_injective
    fun i hi => ⟨⟨i, hWitness hi⟩, rfl⟩
  rw [h.eq_zero_of_aeval_eq_zero _ ((aeval_rename _ _ _).symm.trans z), map_zero]

theorem algebraicIndependent_of_no_relations {F : Type} [Field F] [Algebra k F] {y : ι → F} {I : Finset ι}
    (h : ∀ G : MvPolynomial ι k, G.vars ⊆ I → aeval y G = 0 → G = 0) : AlgebraicIndependent k fun i : I => y i :=
  algebraicIndependent_iff.2 fun G z => (map_eq_zero_iff _ (rename_injective _ Subtype.val_injective)).1
    (h _ (fun _ hi => (mem_vars_rename _ G hi).elim fun s e => e.2 ▸ s.2) ((aeval_rename _ _ _).trans z))

theorem nonempty_algHom_complex_of_countable2 (K : IntermediateField ℚ ℂ) (E : Type) [Field E] [Algebra K E] [Countable K] [Countable E] :
    Nonempty (E →ₐ[K] ℂ) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K E
  obtain ⟨b, hb⟩ := exists_isTranscendenceBasis K ℂ
  have c0 : Cardinal.aleph0 < Cardinal.mk ℂ := by simp [Cardinal.aleph0_lt_continuum]
  obtain ⟨e⟩ : Nonempty (s ↪ b) := (Cardinal.le_def _ _).1 (Cardinal.mk_le_aleph0.trans (c0.le.trans_eq
    (IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hb Cardinal.mk_le_aleph0 c0)))
  let φ := (aeval (Subtype.val ∘ e)).comp hs.1.aevalEquiv.symm.toAlgHom
  let _ := φ.toAlgebra
  have := hs.isAlgebraic
  have : Module.IsTorsionFree (Algebra.adjoin K (Set.range (Subtype.val : s → E))) ℂ :=
    Module.isTorsionFree_iff_algebraMap_injective.2
      fun _ _ h => hs.1.aevalEquiv.symm.injective (hb.1.comp e e.injective h)
  have : IsScalarTower K (Algebra.adjoin K (Set.range (Subtype.val : s → E))) ℂ := .of_algHom φ
  exact ⟨(IsAlgClosed.lift : E →ₐ[Algebra.adjoin K (Set.range (Subtype.val : s → E))] ℂ).restrictScalars K⟩

theorem exists_generic_point_of_prime3 (q : Ideal (MvPolynomial ι k)) [q.IsPrime] :
    ∃ (F : Type) (_ : Field F) (_ : Algebra k F) (y : ι → F), ∀ G, aeval y G = 0 ↔ G ∈ q := by
  let φ := (IsScalarTower.toAlgHom k _ (FractionRing (MvPolynomial ι k ⧸ q))).comp (Ideal.Quotient.mkₐ k q)
  refine ⟨_, inferInstance, inferInstance, φ ∘ X, fun G => ?_⟩
  rw [← aeval_unique φ]
  exact (map_eq_zero_iff _ (IsFractionRing.injective (MvPolynomial ι k ⧸ q) _)).trans Ideal.Quotient.eq_zero_iff_mem

end R

open R

theorem boundedPrimeDecomposition_of_lifts : BoundedSeminormKernelGenerators → AnalyticLiftStatement → BoundedPrimeDecomposition := by
  classical
  intro rel lift k ι _ _ _ n δ K I G hn hδ h2 hG
  have ex : ∀ j, ∃ m : Polynomial (MvPolynomial I K), m ≠ 0 ∧ m.natDegree ≤ δ ∧ (∀ i, (m.coeff i).totalDegree ≤ δ) ∧
      (∀ (h : j ∈ I) (F : Type) [Field F] [Algebra K F] (z : I → F) (u : F), evalTwoAeval z u m = u - z ⟨j, h⟩) ∧
      (j ∉ I → ∀ (F : Type) [Field F] [Algebra k F] (y : ι → F),
        evalTwoAeval (fun i : I => y i) (y j) m = aeval y (G j)) := fun j => by
    by_cases h : j ∈ I
    · refine ⟨Polynomial.X - Polynomial.C (X ⟨j, h⟩), Polynomial.X_sub_C_ne_zero _, by simp; omega, fun i => ?_,
        fun _ F _ _ z u => by simp [evalTwoAeval], fun h' => absurd h h'⟩
      rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
      refine (totalDegree_sub _ _).trans (max_le ?_ ?_) <;> split_ifs <;> simp
      omega
    · obtain ⟨m, a, b, c, d⟩ := split K h (hG j h)
      exact ⟨m, a, b, c, fun h' => absurd h' h, fun _ => d⟩
  choose m m0 m1 rho_inv_mul_rho base_ad_cube_mul_vec hPullData using ex
  obtain ⟨Ω, _, _, _, t, ht⟩ : ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra k Ω) (t : I → Ω),
      AlgebraicIndependent k t := by
    obtain ⟨F, _, _, y, hy⟩ := exists_generic_point_of_prime3 (⊥ : Ideal (MvPolynomial I k))
    exact ⟨AlgebraicClosure F, inferInstance, inferInstance, inferInstance, _, (algebraicIndependent_iff.2
      fun G => (hy G).1).map' (f := IsScalarTower.toAlgHom k F _) (RingHom.injective _)⟩
  have hInj : Function.Injective (aeval t : _ →ₐ[K] Ω).toRingHom := ht.restrictScalars (R := K) Subtype.val_injective
  have lc := fun j => Polynomial.leadingCoeff_ne_zero.2 (m0 j)
  let rootTuples := Fintype.piFinset fun j => ((m j).map (aeval t : _ →ₐ[K] Ω).toRingHom).roots.toFinset
  have hH : ∀ η, η ∈ rootTuples ↔ ∀ j, evalTwoAeval t (η j) (m j) = 0 := fun η => Fintype.mem_piFinset.trans (forall_congr' fun j => by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots ((Polynomial.map_ne_zero_iff hInj).2 (m0 j)), Polynomial.IsRoot,
      Polynomial.eval_map, evalTwoAeval])
  have hI : ∀ (F : Type) [Field F] [Algebra K F] (z : I → F) (u : F) (i : I), evalTwoAeval z u (m i) = u - z i :=
    fun F _ _ z u i => base_ad_cube_mul_vec i i.2 F z u
  refine ⟨fun j => map K.subtype (rename Subtype.val (m j).leadingCoeff), rootTuples.image fun η => RingHom.ker (aeval η),
    card_image_le.trans ?_, fun j => ⟨on_map_rename K Subtype.val_injective (·.2) (lc j) (rho_inv_mul_rho j _), fun h x hx => ?_⟩,
    forall_mem_image.2 fun η hη => ?_, fun q _ hq => ?_⟩
  · rw [Fintype.card_piFinset]
    exact (prod_le_pow_card _ _ δ fun j _ => (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
      (Polynomial.natDegree_map_le.trans (m1 j)))).trans (Nat.pow_le_pow_right (by omega) hn)
  · refine (Polynomial.finite_setOfPred_isRoot (p := (m j).map (aeval fun i : I => x i : _ →ₐ[K] k).toRingHom) fun z => hx
      ((aeval_map_rename K _ x _).trans ((Polynomial.coeff_map _ _).symm.trans (congrArg (·.coeff (m j).natDegree) z)))).subset
      fun u hu => ?_
    have := (hPullData j h k (Function.update x j u)).trans hu
    rwa [Function.update_self, funext fun i : I => Function.update_of_ne (fun e : i.1 = j => h (e ▸ i.2)) u x, evalTwoAeval,
      ← Polynomial.eval_map] at this
  · replace hη := (hH η).1 hη
    have e : η ∘ Subtype.val = t := funext fun i => sub_eq_zero.1 ((hI _ _ _ i).symm.trans (hη i))
    refine ⟨RingHom.ker_isPrime _, fun j h => (hPullData j h Ω η).symm.trans ((congrArg (evalTwoAeval · _ _) e).trans (hη j)),
      fun F hF hWitness => eq_zero_of_aeval_algebraicIndependent2 (y := η) (e.symm.subst (motive := fun t => AlgebraicIndependent k t) ht) hWitness hF, fun d F hd hF hIndep => ?_⟩
    obtain ⟨F', -, b, rfl⟩ := exists_preimage_of_on K Function.injective_id (by simp) hF
    obtain ⟨R, hRSpec, r1, r2⟩ := rel K Ω I ι n d t η m F' ((Fintype.card_subtype_le _).trans hn) hn (hδ.trans hd) (h2.trans hd)
      (fun j => ⟨(m1 j).trans hd, fun i => (rho_inv_mul_rho j i).trans hd, (map_ne_zero_iff _ hInj).2 (lc j), hη j⟩) b
      fun z => hIndep ((aeval_map_rename K id η F').trans z)
    refine ⟨_, ?_, on_map_rename K Subtype.val_injective (·.2) hRSpec r1⟩
    let φ : MvPolynomial I K →+* MvPolynomial ι k := (map K.subtype).comp (rename Subtype.val : _ →ₐ[K] _).toRingHom
    have z : R.eval₂ φ (map K.subtype (rename id F')) ∈ RingHom.ker (aeval η : _ →ₐ[k] Ω) := by
      refine (Polynomial.hom_eval₂ R φ (aeval η : _ →ₐ[k] Ω).toRingHom _).trans (Eq.trans ?_ r2)
      exact congrArg₂ (Polynomial.eval₂ · · R) (RingHom.ext fun a => (aeval_map_rename K _ η a).trans (e ▸ rfl)) (aeval_map_rename K id η F')
    rw [← R.divX_mul_X_add, Polynomial.eval₂_add, Polynomial.eval₂_mul_X, Polynomial.eval₂_C] at z
    generalize map K.subtype (rename id F') = F at z ⊢
    have := Ideal.sub_mem _ (Ideal.mem_sup_left z) (Ideal.mem_sup_right
      (Ideal.mul_mem_left _ (R.divX.eval₂ φ F) (Ideal.mem_span_singleton_self F)))
    rwa [add_sub_cancel_left] at this
  · obtain ⟨F₀, _, _, y, hy⟩ := exists_generic_point_of_prime3 q
    refine or_iff_not_imp_left.2 fun nR => ?_
    have up : ∀ (F : Type) [Field F] [Algebra k F] (z : I → F) (u : F) (j : ι),
        evalTwoAeval z u ((m j).map (map K.subtype)) = evalTwoAeval z u (m j) := fun F _ _ z u j => (Polynomial.eval₂_map _ _ _).trans
      (congrArg (Polynomial.eval₂ · u (m j)) (RingHom.ext fun a => aeval_map_algebraMap k z a))
    obtain ⟨η, a, b⟩ := lift k Ω _ I ι t (fun i => y i) y (fun j => (m j).map (map K.subtype)) ht fun j => ⟨fun z => nR ⟨j,
      (hy _).1 ((aeval_map_rename K _ y _).trans ((aeval_map_algebraMap k _ _).symm.trans (by
        rwa [Polynomial.leadingCoeff_map_of_injective (map_injective _ Subtype.val_injective)] at z)))⟩, (up _ _ _ j).trans (by
      by_cases h : j ∈ I
      exacts [(hI _ _ _ ⟨j, h⟩).trans (sub_self _), (hPullData j h _ y).trans ((hy _).2 (hq j h))])⟩
    exact ⟨_, mem_image_of_mem _ ((hH η).2 fun j => (up _ _ _ j).symm.trans (a j)), fun F hF => (hy F).1
      ((aeval_rename Sum.inr (Sum.elim _ y) F).symm.trans (b (rename Sum.inr F) ((aeval_rename _ _ _).trans hF)))⟩

end

end EffectiveModularRelations
