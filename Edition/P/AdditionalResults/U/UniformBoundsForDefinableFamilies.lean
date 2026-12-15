/- Reading edition
Uses definability of families over algebraic closures to derive uniform fiber-size bounds
and semicomputable witnesses for primitive elements, coefficient lists, and bounded-height
memberships of algebraic numbers.
-/

import P.AdditionalResults.C.ConstructibleDecisionViaRelationGuards
import P.AdditionalResults.C.CodedPolynomialsAndComputableEvaluation
import P.AdditionalResults.D.DecidableGaloisConjugacyOfLists

namespace Computable2

open Computable2.K MvPolynomial

theorem exists_primitive_generator (M : ComplexSubfield) [NumberField M] : ∃ α, M = gen α := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ M
  refine ⟨α, ?_⟩
  exact (IntermediateField.lift_top ℚ M).symm.trans
    ((congrArg IntermediateField.lift hα.symm).trans (IntermediateField.lift_adjoin_simple ℚ M α))

variable [Primcodable AlgNumbers] [tailComplementSum.ComputableArith] {R : Type} [CommRing R] [Algebra R AlgNumbers] [ComputablyEnumerable R]
  {I : Type 1} {Ω : I → Type} [∀ i, Field (Ω i)] {e : ∀ i, R →+* Ω i} {A B ι κ : Type}
  [Primcodable A] [Primcodable B]

variable {K : Type} [Field K] [IsAlgClosed K] {ε : AlgNumbers →+* K}

theorem IsComputablyDefinable2.exists_computable_defining_system {J : Type} [Fintype J] {d : J → Type} [∀ j, Fintype (d j)]
    {Z : (∀ j, d j → K) → Prop} (h : IsComputablyDefinable2 ε fun x : (Σ j, d j) → K => Z fun j k => x ⟨j, k⟩)
    (k : ∃ S : Finset (MvPolynomial (Σ j, d j) R), ∀ P, (∀ j, P j ≠ 0) →
      (IsScaledCommonZero (ε.comp (algebraMap R AlgNumbers)) S P ↔ Z P)) :
    HasREWitness (decodePolys R _) fun S => ∀ P, (∀ j, P j ≠ 0) → (IsScaledCommonZero (ε.comp (algebraMap R AlgNumbers)) S P ↔ Z P) := by
  refine .withTensor (ComputablePred.to_re ((IsUniformlyDefinable.decide (ε := ε)
    (P := fun (L : List PolyCode) (x : (Σ j, d j) → K) =>
    (∀ j, (fun k => x ⟨j, k⟩) ≠ 0) → (IsScaledCommonZero (ε.comp (algebraMap R AlgNumbers)) (decodePolys R _ L)
      (fun j k => x ⟨j, k⟩) ↔ Z fun j k => x ⟨j, k⟩))
    (.imp_of_const (.forall_finite fun j => (IsUniformlyDefinable.eq_zero4 fun k => (⟨j, k⟩ : Σ j, d j)).negation)
      (.iff (.hZRange .refl5 fun j k => .coord3 _) (IsUniformlyDefinable.comp h (.const ()))))).of_eq fun L =>
    ⟨fun h P => h fun s => P s.1 s.2, fun h x => h _⟩)) ?_
  obtain ⟨S, k⟩ := k
  obtain ⟨L, rfl⟩ := polysOfCodes_surjective S
  exact ⟨L, k⟩

theorem IsComputablyDefinable2.exists_polynomial_of_finite_fibers [Fintype κ] {P : (κ → K) → K → Prop}
    (h : IsComputablyDefinable2 ε fun x : Option κ → K => P (fun k => x (some k)) (x none))
    (hf : ∀ x, {y | P x y}.Finite) : HasREWitness (decodePolys AlgNumbers (Option κ)) fun S => ∀ x y, P x y →
      ∃ s ∈ S, eval₂ ε (fun o : Option κ => o.elim y x) s = 0 ∧
        ∃ z, eval₂ ε (fun o : Option κ => o.elim z x) s ≠ 0 := by
  classical
  refine .withTensor ((IsUniformlyDefinable.decide (ε := ε) (P := fun (L : List PolyCode) (v : Option κ → K) =>
    P (fun k => v (some k)) (v none) → ∃ m ∈ L,
      eval₂ ε (fun o : Option κ => o.elim (v none) fun k => v (some k)) (polyOfList AlgNumbers _ m) = 0 ∧
      ∃ z, eval₂ ε (fun o : Option κ => o.elim z fun k => v (some k)) (polyOfList AlgNumbers _ m) ≠ 0)
    (.imp_of_const (IsUniformlyDefinable.comp h (.const ())) (IsUniformlyDefinable.exists_mem_list2 (P := fun (a : List PolyCode × PolyCode) _ (v : Option κ → K) =>
      eval₂ ε (fun o : Option κ => o.elim (v none) fun k => v (some k)) (polyOfList AlgNumbers _ a.2) = 0 ∧
      ∃ z, eval₂ ε (fun o : Option κ => o.elim z fun k => v (some k)) (polyOfList AlgNumbers _ a.2) ≠ 0)
      (.conj2 (IsUniformlyComputable2.eq (.polyOfList .snd fun o => by cases o <;> exact .coord3 _) .zero28)
        (.exists_option (IsUniformlyComputable2.eq (.polyOfList .snd fun o => by cases o <;> exact .coord3 _) .zero28).negation)) .id))).of_eq
    fun L => ?_).to_re ?_
  · simp only [decodePolys, List.mem_toFinset, List.mem_map, exists_exists_and_eq_and]
    exact ⟨fun h x y => h fun o => o.elim y x, fun h v => h _ _⟩
  obtain ⟨Q, -, hQ, hLift47⟩ := IsUniformlyDefinable.lift h
  obtain ⟨C, hC, k⟩ := hQ ()
  obtain ⟨T, rfl⟩ := PrimeSpectrum.exists_constructibleSetData_iff.2 hC
  have k' : ∀ x y, P x y ↔ ∃ c ∈ T,
      (∀ i, eval₂Hom ε (fun o : Option κ => o.elim y x) (c.g i) = 0) ∧
        eval₂Hom ε (fun o : Option κ => o.elim y x) c.f ≠ 0 := fun x y =>
    ((hLift47 () ⟨⟩ fun o => o.elim y x).trans (k K ε fun o => o.elim y x)).trans (ker_mem_toSet_iff _ T)
  obtain ⟨L, hL⟩ := polysOfCodes_surjective (T.biUnion fun c => Finset.univ.image c.g)
  refine ⟨L, fun x y hy => ?_⟩
  rw [hL]
  obtain ⟨c, hc, h1, h2⟩ := (k' x y).1 hy
  by_contra hn
  push Not at hn
  have h3 : ∀ i z, eval₂ ε (fun o : Option κ => o.elim z x) (c.g i) = 0 := fun i =>
    hn _ (Finset.mem_biUnion.2 ⟨c, hc, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩) (h1 i)
  let g := (optionEquivLeft AlgNumbers κ c.f).map (eval₂Hom ε x)
  have h4 : ∀ z, eval₂Hom ε (fun o : Option κ => o.elim z x) c.f = g.eval z := fun z =>
    eval2_option_eq_eval_optionEquiv ε x z c.f
  have hgNe : g ≠ 0 := fun e => h2 (by rw [h4, e, Polynomial.eval_zero])
  refine Set.infinite_univ (((hf x).union (Polynomial.finite_setOfPred_isRoot hgNe)).subset
    fun z _ => ?_)
  by_cases e : g.eval z = 0
  · exact Or.inr e
  · exact Or.inl ((k' x z).2 ⟨c, hc, fun i => h3 i z, by rwa [h4]⟩)

theorem computable_fiber_witness [Finite ι] {P : A → (ι → K) → K → Prop}
    (h : IsUniformlyDefinable (Ω := fun _ => K) (FieldInequalityAt ε) fun a _ (x : Option ι → K) => P a (fun k => x (some k)) (x none))
    {n : A → ℕ} (hn : Computable n) :
    IsUniformlyDefinable (Ω := fun _ => K) (FieldInequalityAt ε) fun a _ x => {y | P a x y}.encard ≤ n a := by
  refine (IsUniformlyDefinable.card (P := fun a _ x (y : Unit → K) => P a x (y ()))
    (h.comp_reindex3 fun o => (o.elim (.inr ()) .inl : ι ⊕ Unit)) hn).congr fun a _ x =>
    iff_of_eq (congrArg (· ≤ _) ?_)
  exact Set.encard_congr ((Equiv.funUnique Unit K).subtypeEquiv fun _ => Iff.rfl)

omit [Primcodable AlgNumbers] [tailComplementSum.ComputableArith] in
theorem fiber_or_cofiber_card_bounded {Q : Computable2.K.FieldPredicate AlgNumbers (Option ι)} (h : IsConstructiblePredicate2 Q) (ε : AlgNumbers →+* K) : ∃ n : ℕ, ∀ x : ι → K,
    {y | Q K ε fun o => o.elim y x}.encard ≤ n ∨ {y | ¬ Q K ε fun o => o.elim y x}.encard ≤ n := by
  classical
  refine h.induction ε (T := fun X => ∃ n : ℕ, ∀ x : ι → K,
    {y | (fun o : Option ι => o.elim y x) ∈ X}.encard ≤ n ∨
      {y | (fun o : Option ι => o.elim y x) ∉ X}.encard ≤ n) (fun s => ?_)
    (fun X ⟨n, hn⟩ => ⟨n, fun x => by simpa using (hn x).symm⟩) fun X Y ⟨n, hn⟩ ⟨m, hm⟩ => ?_
  · refine ⟨(optionEquivLeft AlgNumbers ι s).natDegree, fun x => ?_⟩
    have e := fun y => eval2_option_eq_eval_optionEquiv ε x y s
    simp only [coe_eval₂Hom] at e
    simp only [Set.mem_ofPred_eq, e]
    by_cases z : (optionEquivLeft AlgNumbers ι s).map (eval₂Hom ε x) = 0
    · simp [z]
    · left
      refine (Set.encard_le_encard (t := ((optionEquivLeft AlgNumbers ι s).map
        (eval₂Hom ε x)).roots.toFinset) fun y hy => Finset.mem_coe.2 (Multiset.mem_toFinset.2
          ((Polynomial.mem_roots z).2 hy))).trans ?_
      rw [Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]
      exact (Multiset.toFinset_card_le _).trans
        ((Polynomial.card_roots' _).trans Polynomial.natDegree_map_le)
  · refine ⟨n + m, fun x => ?_⟩
    rw [Nat.cast_add]
    rcases hn x with a | a
    · rcases hm x with b | b
      · exact .inl ((Set.encard_union_le _ _).trans (add_le_add a b))
      · exact .inr (le_trans (Set.encard_le_encard fun y hy c => hy (.inr c)) (b.trans le_add_self))
    · exact .inr (le_trans (Set.encard_le_encard fun y hy c => hy (.inl c)) (a.trans le_self_add))

theorem IsUniformlyDefinable.exists_var [Finite ι] {P : A → (ι → K) → K → Prop}
    (h : IsUniformlyDefinable (Ω := fun _ => K) (FieldInequalityAt ε) fun a _ (x : Option ι → K) => P a (fun k => x (some k)) (x none)) :
    IsUniformlyDefinable (Ω := fun _ => K) (FieldInequalityAt ε) fun a _ x => {y | P a x y}.Finite := by
  obtain ⟨n, n1, hExp⟩ := tailComplementSum.exists_computable_choice (r := fun a (n : ℕ) =>
      ∀ x, {y | P a x y}.encard ≤ n ∨ {y | ¬ P a x y}.encard ≤ n)
    (IsUniformlyDefinable.decide (ε := ε) (.disjunction (computable_fiber_witness (P := fun a : A × ℕ => P a.1) (h.comp .fst) .snd)
      (computable_fiber_witness (P := fun (a : A × ℕ) x y => ¬ P a.1 x y) (h.comp .fst).negation .snd))) fun a => by
    obtain ⟨Q, -, hQ, hLift47⟩ := IsUniformlyDefinable.lift h
    obtain ⟨n, hn⟩ := fiber_or_cofiber_card_bounded (hQ a) ε
    refine ⟨n, fun x => ?_⟩
    have : ∀ y, P a x y ↔ Q a K ε fun o => o.elim y x := fun y => hLift47 a ⟨⟩ fun o => o.elim y x
    simpa only [this] using hn x
  refine (computable_fiber_witness h n1).congr fun a _ x => ⟨Set.finite_of_encard_le_coe, fun f => ?_⟩
  exact (hExp a x).resolve_right fun c => Set.infinite_univ
    ((f.union (Set.finite_of_encard_le_coe c)).subset fun y _ => em _)

theorem uniformlyBounded_list_height (l : List AlgNumbers) : HasREWitness id fun b : ℕ => ∀ z ∈ l, z ∈ boundedAlgebraics2 b := by
  obtain ⟨S, -, h⟩ := GaloisConjugacy.exists_computable_conjugate_closure
  exact .val (S l).2 fun z hz => ((h l).2 z).1 ((h l).1 z hz)

theorem IsComputablyDefinable2.exists_bound_of_finite {P : AlgNumbers → Prop} (h : IsComputablyDefinable2 (RingHom.id AlgNumbers) fun x : Unit → AlgNumbers => P (x ()))
    (hf : {y | P y}.Finite) : HasREWitness id fun b : ℕ => ∀ y, P y → y ∈ boundedAlgebraics2 b := by
  obtain ⟨S, h1, h2⟩ := GaloisConjugacy.exists_computable_bounded_root_enum
  refine .withTensor ((IsUniformlyDefinable.decide (ε := RingHom.id AlgNumbers) (P := fun b (x : Unit → AlgNumbers) =>
    P (x ()) → ∃ z ∈ S b, x () = z) (.imp_of_const (IsUniformlyDefinable.comp h (.const ()))
      (IsUniformlyDefinable.exists_mem_list2 (P := fun (a : ℕ × AlgNumbers) _ (x : Unit → AlgNumbers) => x () = a.2)
        (IsUniformlyComputable2.eq (.coord3 ()) (IsUniformlyComputable2.algebraMap_const (c := fun a : ℕ × AlgNumbers => a.2) .snd)) h1))).of_eq fun b => ?_).to_re ?_
  · simp only [exists_eq_right', h2, id]
    exact ⟨fun h y => h fun _ => y, fun h x => h _⟩
  · obtain ⟨b, hb⟩ := ComputableAlg.exists_bounded_alg_for_list hf.toFinset.toList
    exact ⟨b, fun y hy => hb y (by simpa using hy)⟩

theorem uniformlyBounded_primitive_element (l : List AlgNumbers) : HasREWitness id fun θ : AlgNumbers =>
    gen θ = IntermediateField.adjoin ℚ {x | x ∈ l} := by
  obtain ⟨J, h1, h2⟩ := GaloisConjugacy.exists_computable_fixing_conjugates listConjugacy_decidable
  have : Finite {q | q ∈ l} := l.finite_toSet
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {q | q ∈ l}) :=
    IntermediateField.finiteDimensional_adjoin fun q _ =>
      ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic q).isIntegral
  have : NumberField (IntermediateField.adjoin ℚ {q | q ∈ l}) := ⟨⟩
  refine .withTensor ((tailComplementSum.pred_and (tailComplementSum.pred_forall_mem_list (r := fun (θ : AlgNumbers) z => z ∈ gen θ)
      (tailComplementSum.pred_comp (GaloisConjugacy.computable_mem_gen listConjugacy_decidable) .id) (.const l))
    (tailComplementSum.pred_forall_mem_list (r := fun (θ : AlgNumbers) target7 => target7 = [θ]) (tailComplementSum.pred_eq (by fun_prop) (by fun_prop))
      (l := fun θ => J (l, [θ])) (by fun_prop))).of_eq fun θ => ?_).to_re
    ((exists_primitive_generator _).imp fun _ => Eq.symm)
  obtain ⟨α, hα⟩ := exists_primitive_generator (IntermediateField.adjoin ℚ {q | q ∈ l})
  have m : ∀ z ∈ l, z ∈ gen α := fun z hz => hα ▸ IntermediateField.subset_adjoin _ _ hz
  refine ⟨fun ⟨a, b⟩ => le_antisymm (IntermediateField.adjoin_simple_le_iff.2 ?_)
    (IntermediateField.adjoin_le_iff.2 a), fun e => ⟨fun z hz => ?_, fun target7 hy => ?_⟩⟩
  · rw [hα, ComputableAlg.mem_gen_iff_fixed_by_aut]
    exact fun g hg => by
      simpa using b _ ((h2 _ _ _).2 ⟨g, fun z hz => ComputableAlg.mem_gen_iff_fixed_by_aut.1 (m z hz) g hg, rfl⟩)
  · exact (show gen θ = _ from e) ▸ IntermediateField.subset_adjoin _ _ hz
  · obtain ⟨g, hg, rfl⟩ := (h2 _ _ _).1 hy
    have t : θ ∈ IntermediateField.adjoin ℚ {q | q ∈ l} :=
      (show gen θ = _ from e).le (IntermediateField.mem_adjoin_simple_self ℚ θ)
    have : ∀ z ∈ IntermediateField.adjoin ℚ {q | q ∈ l}, g z = z := fun z hz => by
      induction hz using IntermediateField.adjoin_induction with
      | mem x hx => exact hg x hx
      | algebraMap x => simp
      | add x y _ _ a b => rw [map_add, a, b]
      | inv x _ a => rw [map_inv₀, a]
      | mul x y _ _ a b => rw [map_mul, a, b]
    simp [this θ t]

theorem uniformlyBounded_coeff_list {σ : Type} [Fintype σ] (S : Finset (MvPolynomial σ R)) :
    HasREWitness id fun l : List AlgNumbers => ∀ m ∈ S, ∀ d, algebraMap R AlgNumbers (m.coeff d) ∈ l := by
  refine .val (0 :: S.toList.flatMap fun m => m.support.toList.map fun d =>
    algebraMap R AlgNumbers (m.coeff d)) fun m hm d => ?_
  by_cases c : d ∈ m.support
  · exact List.mem_cons_of_mem _ (List.mem_flatMap.2
      ⟨m, Finset.mem_toList.2 hm, List.mem_map.2 ⟨d, Finset.mem_toList.2 c, rfl⟩⟩)
  · rw [notMem_support_iff.1 c, map_zero]
    exact List.mem_cons_self

theorem exists_computable_witness [Fintype ι] {P : A → (ι → AlgNumbers) → Prop}
    (h : IsUniformlyDefinable (Ω := fun _ => AlgNumbers) (FieldInequalityAt (RingHom.id AlgNumbers)) fun a _ x => P a x) (k : ∀ a, ∃ x, P a x) :
    ∃ x : A → ι → AlgNumbers, (∀ j, Computable (x · j)) ∧ ∀ a, P a (x a) := by
  obtain ⟨l, l1, hList⟩ := tailComplementSum.exists_computable_choice
    (r := fun a (l : List AlgNumbers) => P a fun j => l.getD (Fintype.equivFin ι j) 0)
    (IsUniformlyDefinable.decide_prop (ε := RingHom.id AlgNumbers) ((h.comp (g := fun a : A × List AlgNumbers => a.1) .fst).subst
      fun j => IsUniformlyComputable2.algebraMap_const (c := fun a : A × List AlgNumbers => a.2.getD (Fintype.equivFin ι j) 0)
        (by simp only [Algebra.algebraMap_self, RingHom.id_apply]; fun_prop))) fun a => by
    obtain ⟨x, hx⟩ := k a
    exact ⟨List.ofFn fun i => x ((Fintype.equivFin ι).symm i), by simpa using hx⟩
  exact ⟨fun a j => (l a).getD (Fintype.equivFin ι j) 0, fun j => by fun_prop, hList⟩

end Computable2
