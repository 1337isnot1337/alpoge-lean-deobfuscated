/- Reading edition
Defines first-occurring simple preimage roots, proves eventual exclusion of forward orbit
points, and extracts a coprime polynomial factor of prescribed minimum degree from
sufficiently many such roots.
-/

module
public import P.Consequences.B.BinaryFormChainRuleAndIteration

@[expose] public section

noncomputable section

namespace ArithmeticResults

open MvPolynomial ComputableLemmas

namespace ProjectiveDynamics

variable {F : Type} [Field F] {d : ℕ} (f : ProjectiveDynamics F d) (β : F)

def IsFreshPreimageRoot (i : ℕ) (a : AlgebraicClosure F) : Prop :=
  aeval ![a, 1] (f.preimageForm β i) = 0 ∧ ∀ s < i, aeval ![a, 1] (f.preimageForm β s) ≠ 0

def IsSimpleFreshPreimageRoot (i : ℕ) (a : AlgebraicClosure F) : Prop :=
  f.IsFreshPreimageRoot β i a ∧ aeval ![a, 1] (pderiv 0 (f.preimageForm β i)) ≠ 0

theorem fresh_preimage_root_index_unique {i j : ℕ} {a : AlgebraicClosure F} (hi : f.IsFreshPreimageRoot β i a)
    (hj : f.IsFreshPreimageRoot β j a) : i = j := by
  by_contra h
  rcases Nat.lt_or_gt_of_ne h with h | h
  · exact hj.2 i h hi.1
  · exact hi.2 j h hj.1

theorem eventually_no_fresh_root_in_finite_set {E : Set (AlgebraicClosure F)} (hE : E.Finite) :
    ∃ L, ∀ i ≥ L, ∀ a ∈ E, ¬ f.IsFreshPreimageRoot β i a := by
  have hfin : {i | ∃ a ∈ E, f.IsFreshPreimageRoot β i a}.Finite := by
    refine (hE.biUnion fun a _ => Set.Subsingleton.finite (s := {i | f.IsFreshPreimageRoot β i a})
      fun i hi j hj => f.fresh_preimage_root_index_unique β hi hj).subset ?_
    rintro i ⟨a, ha, h⟩
    exact Set.mem_biUnion ha h
  obtain ⟨L, hL⟩ := hfin.bddAbove
  exact ⟨L + 1, fun i hi a ha h => by have := hL ⟨a, ha, h⟩; omega⟩


theorem algebra_map_iterate_apply (k : ℕ) (x : Fin 2 → F) :
    algebraMap F (AlgebraicClosure F) ∘ (f.apply^[k] x) = f.applyOverClosure^[k] (algebraMap F _ ∘ x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    funext e
    simp only [Function.comp_apply, apply, applyOverClosure]
    rw [MvPolynomial.aeval_algebraMap_apply]
    rfl

theorem aeval_preimage_form_iterate (s k : ℕ) (x : Fin 2 → AlgebraicClosure F) :
    aeval (f.applyOverClosure^[k] x) (f.preimageForm β s) = aeval x (f.preimageForm β (s + k)) := by
  rw [preimage_form_add, aeval_bind₁, aeval_iterate_forms]

theorem eventually_no_fresh_root_in_orbit : ∃ L, ∀ i ≥ L, ∀ k, (f.apply^[k] ![β, 1]) 1 ≠ 0 →
    ¬ f.IsFreshPreimageRoot β i (algebraMap F _ (affineRatio (f.apply^[k] ![β, 1]))) := by
  set b : Fin 2 → AlgebraicClosure F := ![algebraMap F _ β, 1] with hb
  have key : ∀ i k, (f.apply^[k] ![β, 1]) 1 ≠ 0 →
      f.IsFreshPreimageRoot β i (algebraMap F _ (affineRatio (f.apply^[k] ![β, 1]))) →
      aeval b (f.preimageForm β (i + k)) = 0 ∧ ∀ s < i, aeval b (f.preimageForm β (s + k)) ≠ 0 := by
    intro i k hk h
    have hz : f.applyOverClosure^[k] b = algebraMap F _ ∘ (f.apply^[k] ![β, 1]) := by
      rw [algebra_map_iterate_apply]
      congr 1
      funext e
      fin_cases e <;> simp [hb]
    have hIterNeZero : (f.applyOverClosure^[k] b) 1 ≠ 0 := by simpa [hz] using hk
    have hIterSpec2 : f.applyOverClosure^[k] b = (f.applyOverClosure^[k] b) 1 •
        ![algebraMap F _ (affineRatio (f.apply^[k] ![β, 1])), 1] := by
      rw [hz]
      funext e
      fin_cases e
      · simp only [Function.comp_apply, affineRatio, map_div₀, Pi.smul_apply, smul_eq_mul]
        simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
        field_simp [by simpa using hk]
      · simp
    have hEvalIter : ∀ s, aeval b (f.preimageForm β (s + k)) = (f.applyOverClosure^[k] b) 1 ^ d ^ s *
        aeval ![algebraMap F _ (affineRatio (f.apply^[k] ![β, 1])), 1] (f.preimageForm β s) := by
      intro s
      rw [← aeval_preimage_form_iterate, ← aeval_smul_of_homogeneous
        (f.preimage_form_isHomogeneous β s), ← hIterSpec2]
    exact ⟨by rw [hEvalIter, h.1, mul_zero], fun s hs => by
      rw [hEvalIter]
      exact mul_ne_zero (pow_ne_zero _ hIterNeZero) (h.2 s hs)⟩
  by_cases hper : ∃ m, 1 ≤ m ∧ aeval b (f.preimageForm β m) = 0
  · obtain ⟨m, hm1, hm⟩ := hper
    have hy : f.applyOverClosure^[m] b = (f.applyOverClosure^[m] b) 1 • b := by
      have hT := hm
      rw [show m = 0 + m by simp, ← aeval_preimage_form_iterate] at hT
      simp only [preimageForm, iterateForms, map_sub, map_mul, aeval_X, aeval_C] at hT
      funext e
      fin_cases e
      · simp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, smul_eq_mul, hb,
          Matrix.cons_val_zero]
        linear_combination hT
      · simp [hb]
    have hmul : ∀ q, aeval b (f.preimageForm β (q * m)) = 0 := by
      intro q
      induction q with
      | zero => simp [hb, preimageForm, iterateForms]
      | succ q ih =>
        rw [Nat.succ_mul, ← aeval_preimage_form_iterate, hy,
          aeval_smul_of_homogeneous (f.preimage_form_isHomogeneous β _), ih, mul_zero]
    refine ⟨m + 1, fun i hi k hk h => ?_⟩
    obtain ⟨-, hKey⟩ := key i k hk h
    have h1 : k < k / m * m + m := Nat.lt_div_mul_add (by omega)
    have h2 : k / m * m ≤ k := Nat.div_mul_le_self k m
    refine hKey ((k / m + 1) * m - k) (by rw [Nat.succ_mul]; omega) ?_
    rw [show (k / m + 1) * m - k + k = (k / m + 1) * m by rw [Nat.succ_mul]; omega]
    exact hmul _
  · push Not at hper
    exact ⟨1, fun i hi k hk h => hper (i + k) (by omega) (key i k hk h).1⟩

theorem exists_coprime_fresh_preimage_factor {i D : ℕ} {s : Finset (AlgebraicClosure F)}
    (hs : ∀ a ∈ s, f.IsSimpleFreshPreimageRoot β i a) (hD : D ≤ s.card) (hNonzero : s.Nonempty)
    (hNotRoot4 : ∀ k, (f.apply^[k] ![β, 1]) 1 ≠ 0 →
      ¬ f.IsFreshPreimageRoot β i (algebraMap F _ (affineRatio (f.apply^[k] ![β, 1])))) :
    ∃ g h : Polynomial F, D ≤ g.natDegree ∧ f.IsFreshPreimageFactor β i g ∧
      dehomogenize4 (f.preimageForm β i) = g * h ∧ IsCoprime g h := by
  classical
  set P := dehomogenize4 (f.preimageForm β i) with hPEq
  set Q := Polynomial.derivative P * ∏ s ∈ Finset.range i, dehomogenize4 (f.preimageForm β s) with hQDef
  have hQ : ∀ a : AlgebraicClosure F, Polynomial.aeval a Q ≠ 0 ↔
      Polynomial.aeval a (Polynomial.derivative P) ≠ 0 ∧
        ∀ s < i, Polynomial.aeval a (dehomogenize4 (f.preimageForm β s)) ≠ 0 := fun a => by
    simp [hQDef, Finset.prod_ne_zero_iff]
  obtain ⟨a₀, ha₀⟩ := hNonzero
  have hP0 : P ≠ 0 := fun h => (hs a₀ ha₀).2 (by
    rw [← aeval_dehomogenize_one2, ← derivative_dehomogenize_one, ← hPEq, h]; simp)
  set g := ((UniqueFactorizationMonoid.normalizedFactors P).filter fun q => IsCoprime q Q).prod
    with hgDef
  have hRootIff : ∀ a : AlgebraicClosure F, Polynomial.aeval a g = 0 ↔
      Polynomial.aeval a P = 0 ∧ Polynomial.aeval a Q ≠ 0 := fun a => by
    rw [hgDef, map_multiset_prod, Multiset.prod_eq_zero_iff]
    constructor
    · rintro hmem
      obtain ⟨q, hq, hqa⟩ := Multiset.mem_map.1 hmem
      obtain ⟨hq, hcop⟩ := Multiset.mem_filter.1 hq
      refine ⟨Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero
        (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hq) hqa, ?_⟩
      exact ((Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed F (AlgebraicClosure F) q
        Q).1 hcop a).resolve_left (not_not.mpr hqa)
    · rintro ⟨hPa, hQa⟩
      have hProdEval : Polynomial.aeval a (UniqueFactorizationMonoid.normalizedFactors P).prod = 0 :=
        Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero
          (UniqueFactorizationMonoid.prod_normalizedFactors hP0).symm.dvd hPa
      rw [map_multiset_prod, Multiset.prod_eq_zero_iff] at hProdEval
      obtain ⟨q, hq, hqa⟩ := Multiset.mem_map.1 hProdEval
      have hirr := UniqueFactorizationMonoid.irreducible_of_normalized_factor q hq
      have hcop : IsCoprime q Q := (Irreducible.coprime_iff_not_dvd hirr).2 fun hdvd =>
        hQa (Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero hdvd hqa)
      exact Multiset.mem_map.2 ⟨q, Multiset.mem_filter.2 ⟨hq, hcop⟩, hqa⟩
  have hmonic : g.Monic := by
    rw [hgDef, ← Multiset.map_id' (Multiset.filter _ _)]
    refine Polynomial.monic_multiset_prod_of_monic _ _ fun q hq => ?_
    have hq := (Multiset.mem_filter.1 hq).1
    rw [← UniqueFactorizationMonoid.normalize_normalized_factor q hq]
    exact Polynomial.monic_normalize
      (UniqueFactorizationMonoid.irreducible_of_normalized_factor q hq).ne_zero
  obtain ⟨h, hgh⟩ : g ∣ P := (Multiset.prod_dvd_prod_of_le (Multiset.filter_le _ _)).trans
    (UniqueFactorizationMonoid.prod_normalizedFactors hP0).dvd
  have hderiv : ∀ a : AlgebraicClosure F, Polynomial.aeval a g = 0 →
      Polynomial.aeval a (Polynomial.derivative g) * Polynomial.aeval a h ≠ 0 := fun a ha => by
    have := ((hQ a).1 ((hRootIff a).1 ha).2).1
    rwa [hgh, Polynomial.derivative_mul, map_add, map_mul, map_mul, ha, zero_mul,
      add_zero] at this
  have hcop : ∀ p : Polynomial F, (∀ a : AlgebraicClosure F, Polynomial.aeval a g = 0 →
      Polynomial.aeval a p ≠ 0) → IsCoprime g p := fun p hp =>
    (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed F (AlgebraicClosure F) g p).2 fun a =>
      (em (Polynomial.aeval a g = 0)).elim (fun ha => Or.inr (hp a ha)) Or.inl
  refine ⟨g, h, ?_, ⟨hmonic, ?_, ⟨h, hgh⟩, fun t ht => ?_, fun k hk hc => ?_⟩, hgh, ?_⟩
  · refine hD.trans ((Finset.card_le_card
      (t := (g.map (algebraMap F (AlgebraicClosure F))).roots.toFinset) fun a ha => ?_).trans
      ((Multiset.toFinset_card_le _).trans ?_))
    · rw [Multiset.mem_toFinset, Polynomial.mem_roots', Polynomial.IsRoot.def,
        Polynomial.eval_map_algebraMap]
      refine ⟨Polynomial.map_ne_zero hmonic.ne_zero, (hRootIff a).2 ⟨?_, (hQ a).2 ⟨?_, ?_⟩⟩⟩
      · rw [hPEq, aeval_dehomogenize_one2]
        exact (hs a ha).1.1
      · rw [hPEq, derivative_dehomogenize_one, aeval_dehomogenize_one2]
        exact (hs a ha).2
      · intro t ht
        rw [aeval_dehomogenize_one2]
        exact (hs a ha).1.2 t ht
    · exact (Polynomial.card_roots' _).trans (Polynomial.natDegree_map _).le
  · exact hcop _ fun a ha => left_ne_zero_of_mul (hderiv a ha)
  · exact hcop _ fun a ha => ((hQ a).1 ((hRootIff a).1 ha).2).2 t ht
  · apply hNotRoot4 k hk
    have hz : Polynomial.aeval (algebraMap F (AlgebraicClosure F)
        (affineRatio (f.apply^[k] ![β, 1]))) g = 0 := by
      rw [Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, hc, map_zero]
    obtain ⟨hPa, hQa⟩ := (hRootIff _).1 hz
    refine ⟨by rwa [hPEq, aeval_dehomogenize_one2] at hPa, fun t ht => ?_⟩
    rw [← aeval_dehomogenize_one2]
    exact ((hQ _).1 hQa).2 t ht
  · exact hcop _ fun a ha => right_ne_zero_of_mul (hderiv a ha)

end ProjectiveDynamics

end ArithmeticResults
