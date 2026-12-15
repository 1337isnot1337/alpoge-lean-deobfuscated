/- Reading edition
Encodes multivariate polynomials by lists of exponent lists and coefficient indices,
proves the decoding is surjective with degree bounds, and shows evaluation, partial
derivatives and vanishing conditions remain admissible or definable.
-/

import P.AdditionalResults.C.ClosurePropertiesOfDefinability

set_option linter.unusedSectionVars false

namespace Computable2

open Computable2.K MvPolynomial

variable [Primcodable AlgNumbers] [tailComplementSum.ComputableArith] {R : Type} [CommRing R] [Algebra R AlgNumbers] [ComputablyEnumerable R]
  {I : Type 1} {Ω : I → Type} [∀ i, Field (Ω i)] {e : ∀ i, R →+* Ω i} {A B ι κ : Type}
  [Primcodable A] [Primcodable B]

variable {σ : Type} [Fintype σ] {S : A → Finset (MvPolynomial σ R)}
  {t : σ → A → ∀ i, (ι → Ω i) → Ω i}

section
omit [Primcodable AlgNumbers] [tailComplementSum.ComputableArith]

variable (σ) in
noncomputable def countFinsupp (l : List ℕ) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun k => l.count (Fintype.equivFin σ k).1

theorem countFinsupp_apply (l : List ℕ) (k : σ) : countFinsupp σ l k = l.count (Fintype.equivFin σ k).1 := rfl

end

omit [tailComplementSum.ComputableArith] [Algebra R AlgNumbers] [ComputablyEnumerable R] [Primcodable AlgNumbers] in
theorem variableLabel_equivFin (k : σ) : varOrOne R σ (Fintype.equivFin σ k) = X k := by simp [varOrOne]

omit [tailComplementSum.ComputableArith] [Algebra R AlgNumbers] [ComputablyEnumerable R] [Primcodable AlgNumbers] in
theorem prod_variableLabel_eq_monomial (l : List ℕ) : (l.map (varOrOne R σ)).prod = monomial (countFinsupp σ l) 1 := by
  induction l with
  | nil => rw [show countFinsupp σ [] = 0 from Finsupp.ext fun _ => rfl]; rfl
  | cons n l ih =>
    rw [List.map_cons, List.prod_cons, ih]
    by_cases h : n < Fintype.card σ
    · obtain ⟨k, rfl⟩ : ∃ k, (Fintype.equivFin σ k).1 = n :=
        ⟨(Fintype.equivFin σ).symm ⟨n, h⟩, by simp⟩
      rw [variableLabel_equivFin, X, monomial_mul_monomial, one_mul]
      congr 2
      ext j
      classical
      simp [countFinsupp_apply, List.count_cons, Finsupp.single_apply, Fin.val_inj, add_comm]
    · rw [varOrOne, dif_neg h, one_mul]
      congr 2
      ext j
      rw [countFinsupp_apply, countFinsupp_apply, List.count_cons_of_ne]
      rintro rfl
      exact h (Fin.isLt _)

omit [tailComplementSum.ComputableArith] in
theorem polyOfCode_eq_sum_monomial (m : PolyCode) :
    polyOfList R σ m = (m.map fun t => monomial (countFinsupp σ t.1) (genSeq t.2 : R)).sum := by
  simp only [polyOfList, prod_variableLabel_eq_monomial, C_mul_monomial, mul_one]

omit [Primcodable AlgNumbers] [tailComplementSum.ComputableArith] in
theorem computable_list_count2 {l : A → List ℕ} (hl : Computable l) (n : ℕ) :
    Computable fun a => (l a).count n :=
  (tailComplementSum.list_length2 (tailComplementSum.list_filter hl (h := fun _ b => decide (b = n))
    (tailComplementSum.pred_eq Computable.snd (Computable.const n)).decide)).of_eq fun a => by
    rw [List.count_eq_countP, List.countP_eq_length_filter]
    congr 2

omit [Primcodable AlgNumbers] [tailComplementSum.ComputableArith] in
theorem computable_fintype_sum {f : σ → A → ℕ} (h : ∀ k, Computable (f k)) : Computable fun a => ∑ k, f k a := by
  classical
  induction (Finset.univ : Finset σ) using Finset.induction_on with
  | empty => exact Computable.const 0
  | insert k s hk ih => exact (tailComplementSum.add (h k) ih).of_eq fun a => by rw [Finset.sum_insert hk]

attribute [local irreducible] IsUniformlyComputable2 IsUniformlyDefinable

section
variable {R' : Type} [CommRing R'] [Algebra R' AlgNumbers] [ComputablyEnumerable R'] {f : ∀ i, R' →+* Ω i}

theorem admissible_eval_polyOfCode_of_map (hf : IsUniformlyComputable2 e fun (n : ℕ) i (_ : ι → Ω i) => f i (genSeq n)) {m : A → PolyCode}
    (hm : Computable m) (ht : ∀ k, IsUniformlyComputable2 e (t k)) :
    IsUniformlyComputable2 e fun a i x => eval₂ (f i) (fun k => t k a i x) (polyOfList R' σ (m a)) :=
  (IsUniformlyComputable2.list_sum (F := fun y : A × List ℕ × ℕ => fun i x => f i (genSeq y.2.2) *
      ∏ k, t k y.1 i x ^ y.2.1.count (Fintype.equivFin σ k).1)
    ((hf.comp (tailComplementSum.snd .snd)).mul (.fintype_prod2 fun k => ((ht k).comp .fst).pow
      (computable_list_count2 (tailComplementSum.toPaired .snd) _))) hm).congr7 fun a i x => by
    rw [polyOfCode_eq_sum_monomial, ← coe_eval₂Hom, map_list_sum, List.map_map]
    refine congrArg _ (List.map_congr_left fun s _ => ?_)
    simp [eval₂_monomial, Finsupp.prod_fintype, countFinsupp_apply]

theorem definable_vanishing_of_map (hf : IsUniformlyComputable2 e fun (n : ℕ) i (_ : ι → Ω i) => f i (genSeq n))
    {S : A → Finset (MvPolynomial σ R')} (h : IsComputableFamily S) (ht : ∀ k, IsUniformlyComputable2 e (t k)) :
    IsUniformlyDefinable e fun a i x => ∀ m ∈ S a, eval₂ (f i) (fun k => t k a i x) m = 0 := by
  obtain ⟨L, hL, k⟩ := h
  have h0 := admissible_eval_polyOfCode_of_map (t := fun k (y : A × PolyCode) => t k y.1) (m := fun y => y.2) hf .snd
    fun k => (ht k).comp (g := fun y : A × PolyCode => y.1) .fst
  have h1 := (h0.eq IsUniformlyComputable2.zero28).forall_mem_list2 hL
  exact h1.congr fun a i x => by simp [k, decodePolys]

theorem definable_vanishesOnScalings_of_map {J : Type} [Fintype J] {d : J → Type} [∀ j, Fintype (d j)]
    (hf : IsUniformlyComputable2 e fun (n : ℕ) i (_ : ι ⊕ J → Ω i) => f i (genSeq n))
    {S : A → Finset (MvPolynomial (Σ j, d j) R')} {t : A → ∀ i, (ι → Ω i) → ∀ j, d j → Ω i}
    (h : IsComputableFamily S) (ht : ∀ j k, IsUniformlyComputable2 e fun a i x => t a i x j k) :
    IsUniformlyDefinable e fun a i x => IsScaledCommonZero (f i) (S a) (t a i x) := by
  have h0 := definable_vanishing_of_map hf h fun y : Σ j, d j =>
    (IsUniformlyComputable2.coord3 (Sum.inr y.1)).mul ((ht y.1 y.2).comp_reindex3 Sum.inl)
  exact IsUniformlyDefinable.all (P := fun a i x (c : J → Ω i) =>
    ∀ m ∈ S a, eval₂ (f i) (fun y => c y.1 * t a i x y.1 y.2) m = 0) h0

end

theorem admissible_coeff_embedding : IsUniformlyComputable2 e fun (n : ℕ) i (_ : ι → Ω i) => e i (genSeq n) := .algebraMap_const ComputablyEnumerable.comp

theorem admissible_coeff_algebraMap {e : ∀ i, AlgNumbers →+* Ω i} :
    IsUniformlyComputable2 e fun (n : ℕ) i (_ : ι → Ω i) => ((e i).comp (algebraMap R AlgNumbers)) (genSeq n) :=
  IsUniformlyComputable2.algebraMap_const (c := fun n => algebraMap R AlgNumbers (genSeq n)) ComputablyEnumerable.comp

theorem admissible_list_getD {σ : Type} {t : σ → A → ∀ i, (ι → Ω i) → Ω i} (ht : ∀ k, IsUniformlyComputable2 e (t k)) (l : List σ)
    {n : A → ℕ} (hn : Computable n) :
    IsUniformlyComputable2 e fun a i x => (l.map fun k => t k a i x).getD (n a) 0 := by
  induction l generalizing n with
  | nil => exact IsUniformlyComputable2.zero28.congr7 fun _ _ _ => by simp
  | cons k l ih =>
    refine (IsUniformlyComputable2.ite_guard (tailComplementSum.pred_eq hn (.const 0)) (ht k) (ih (tailComplementSum.sub2 hn (.const 1)))).congr7 fun a i x => ?_
    cases n a <;> simp

theorem polyOfCode_surjective : Function.Surjective (polyOfList R σ) := fun p => by
  induction p using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨n, rfl⟩ := ComputablyEnumerable.surj a
    exact ⟨[([], n)], by simp [polyOfList]⟩
  | add p q h k =>
    obtain ⟨m, rfl⟩ := h
    obtain ⟨m', rfl⟩ := k
    exact ⟨m ++ m', by simp [polyOfList]⟩
  | mul_X p k h =>
    obtain ⟨m, rfl⟩ := h
    refine ⟨m.map fun t => ((Fintype.equivFin σ k).1 :: t.1, t.2), ?_⟩
    rw [polyOfList, polyOfList, ← List.sum_map_mul_right, List.map_map]
    refine congrArg _ (List.map_congr_left fun s _ => ?_)
    simp only [Function.comp_apply, List.map_cons, List.prod_cons, variableLabel_equivFin]
    ring

theorem polysOfCodes_surjective : Function.Surjective (decodePolys R σ) := fun S => by
  obtain ⟨L, hL⟩ := (polyOfCode_surjective (R := R) (σ := σ)).list_map S.toList
  exact ⟨L, by ext; simp [decodePolys, hL]⟩

theorem totalDegree_polyOfCode_le (m : PolyCode) : (polyOfList R σ m).totalDegree ≤ (m.map fun t => t.1.length).sum := by
  have := (algebraMap R AlgNumbers).domain_nontrivial
  have h : ∀ l : List ℕ, (l.map (varOrOne R σ)).prod.totalDegree ≤ l.length := fun l => by
    induction l with
    | nil => simp
    | cons n l ih =>
      rw [List.map_cons, List.prod_cons, List.length_cons, add_comm]
      refine (totalDegree_mul _ _).trans (add_le_add ?_ ih)
      unfold varOrOne
      split_ifs <;> simp
  induction m with
  | nil => simp [polyOfList]
  | cons s m ih =>
    rw [polyOfList, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    refine (totalDegree_add _ _).trans (max_le (le_add_right ((totalDegree_mul _ _).trans ?_))
      (le_add_left ih))
    rw [totalDegree_C, zero_add]
    exact h _

theorem IsComputableFamily.refl5 : IsComputableFamily (decodePolys R σ) := ⟨_, Computable.id, fun _ => rfl⟩

theorem IsComputableFamily.const (S : Finset (MvPolynomial σ R)) : IsComputableFamily fun _ : A => S :=
  let ⟨L, h⟩ := polysOfCodes_surjective S
  ⟨_, Computable.const L, fun _ => h.symm⟩

theorem IsComputableFamily.comp (h : IsComputableFamily S) {g : B → A} (hg : Computable g) : IsComputableFamily fun b => S (g b) :=
  let ⟨_, hL, k⟩ := h
  ⟨_, hL.comp hg, fun _ => k _⟩

theorem IsUniformlyComputable2.polyOfList {m : A → PolyCode} (hm : Computable m) (ht : ∀ k, IsUniformlyComputable2 e (t k)) :
    IsUniformlyComputable2 e fun a i x => eval₂ (e i) (fun k => t k a i x) (Computable2.polyOfList R σ (m a)) :=
  admissible_eval_polyOfCode_of_map admissible_coeff_embedding hm ht

theorem IsUniformlyComputable2.eval_pderiv {m : A → PolyCode} (hm : Computable m) (ht : ∀ k, IsUniformlyComputable2 e (t k)) (j : σ) :
    IsUniformlyComputable2 e fun a i x => eval₂ (e i) (fun k => t k a i x) (MvPolynomial.pderiv j (Computable2.polyOfList R σ (m a))) := by
  classical
  refine (IsUniformlyComputable2.list_sum (F := fun y : A × List ℕ × ℕ => fun i x => e i (genSeq y.2.2) *
      (y.2.1.count (Fintype.equivFin σ j).1 : ℕ) *
      ∏ k, t k y.1 i x ^ (y.2.1.count (Fintype.equivFin σ k).1 - Finsupp.single j 1 k))
    (((admissible_coeff_embedding.comp (tailComplementSum.snd .snd)).mul (.exists_aux_bound_of_ack_estimates (computable_list_count2 (tailComplementSum.toPaired .snd) _))).mul
      (.fintype_prod2 fun k => ((ht k).comp .fst).pow
      (tailComplementSum.sub2 (computable_list_count2 (tailComplementSum.toPaired .snd) _) (.const _)))) hm).congr7 fun a i x => ?_
  rw [polyOfCode_eq_sum_monomial, map_list_sum, ← coe_eval₂Hom, map_list_sum, List.map_map, List.map_map]
  refine congrArg _ (List.map_congr_left fun s _ => ?_)
  simp [pderiv_monomial, eval₂_monomial, Finsupp.prod_fintype, countFinsupp_apply]

theorem IsUniformlyComputable2.eval_polynomial2 {σ : Type} (p : MvPolynomial σ R) {t : σ → A → ∀ i, (ι → Ω i) → Ω i}
    (ht : ∀ k, IsUniformlyComputable2 e (t k)) : IsUniformlyComputable2 e fun a i x => eval₂ (e i) (fun k => t k a i x) p := by
  induction p using MvPolynomial.induction_on with
  | C c => exact (IsUniformlyComputable2.algebraMap_const (c := fun _ => c) (.const _)).congr7 fun _ _ _ => by simp
  | add p q h k => exact (h.add k).congr7 fun _ _ _ => by simp
  | mul_X p n h => exact (h.mul (ht n)).congr7 fun _ _ _ => by simp

theorem IsUniformlyComputable2.admissible_eval {e : ∀ i, AlgNumbers →+* Ω i} {m : A → PolyCode} (hm : Computable m) (ht : ∀ k, IsUniformlyComputable2 e (t k)) :
    IsUniformlyComputable2 e fun a i x => eval₂ ((e i).comp (algebraMap R AlgNumbers)) (fun k => t k a i x) (Computable2.polyOfList R σ (m a)) :=
  admissible_eval_polyOfCode_of_map admissible_coeff_algebraMap hm ht

theorem IsUniformlyDefinable.commonZeros2 (h : IsComputableFamily S) (ht : ∀ k, IsUniformlyComputable2 e (t k)) :
    IsUniformlyDefinable e fun a i x => ∀ m ∈ S a, eval₂ (e i) (fun k => t k a i x) m = 0 :=
  definable_vanishing_of_map admissible_coeff_embedding h ht

section
variable {J : Type} [Fintype J] {d : J → Type} [∀ j, Fintype (d j)]
  {S : A → Finset (MvPolynomial (Σ j, d j) R)} {t : A → ∀ i, (ι → Ω i) → ∀ j, d j → Ω i}

theorem IsUniformlyDefinable.commonZero (h : IsComputableFamily S) (ht : ∀ j k, IsUniformlyComputable2 e fun a i x => t a i x j k) :
    IsUniformlyDefinable e fun a i x => IsScaledCommonZero (e i) (S a) (t a i x) :=
  definable_vanishesOnScalings_of_map admissible_coeff_embedding h ht

theorem IsUniformlyDefinable.hZRange {e : ∀ i, AlgNumbers →+* Ω i} (h : IsComputableFamily S) (ht : ∀ j k, IsUniformlyComputable2 e fun a i x => t a i x j k) :
    IsUniformlyDefinable e fun a i x => IsScaledCommonZero ((e i).comp (algebraMap R AlgNumbers)) (S a) (t a i x) :=
  definable_vanishesOnScalings_of_map admissible_coeff_algebraMap h ht

end

theorem computable_isWeightedHomogeneous {M : Type} [Fintype M] (w : σ → M → ℕ) : ComputablePred fun x : PolyCode × List ℕ =>
    IsWeightedHomogeneous w (polyOfList R σ x.1) fun j => x.2.getD (Fintype.equivFin M j) 0 := by
  have h1 : Computable fun y : (PolyCode × List ℕ) × List ℕ × ℕ => (y.1.1.map fun s =>
      if ∀ k, s.1.count (Fintype.equivFin σ k).1 = y.2.1.count (Fintype.equivFin σ k).1 then
        algebraMap R AlgNumbers (genSeq s.2) else 0).sum :=
    tailComplementSum.computable_list_sum2 (tailComplementSum.map (tailComplementSum.toPaired .fst) (tailComplementSum.ite_guard (tailComplementSum.computablePred_forall_finite fun k => tailComplementSum.pred_eq (computable_list_count2 (tailComplementSum.toPaired .snd) _)
      (computable_list_count2 (tailComplementSum.toPaired (tailComplementSum.snd .fst)) _)) (ComputablyEnumerable.comp.comp (tailComplementSum.snd .snd)) (.const 0)))
  refine (tailComplementSum.pred_forall_mem_list (r := fun (x : PolyCode × List ℕ) (y : List ℕ × ℕ) => ¬ (x.1.map fun s =>
      if ∀ k, s.1.count (Fintype.equivFin σ k).1 = y.1.count (Fintype.equivFin σ k).1 then
        algebraMap R AlgNumbers (genSeq s.2) else 0).sum = 0 →
      ∀ j, ∑ k, y.1.count (Fintype.equivFin σ k).1 * w k j = x.2.getD (Fintype.equivFin M j) 0)
    (tailComplementSum.pred_imp (tailComplementSum.pred_eq h1 (.const 0)).not (tailComplementSum.computablePred_forall_finite fun j => tailComplementSum.pred_eq
    (computable_fintype_sum fun k => tailComplementSum.mul (computable_list_count2 (tailComplementSum.toPaired .snd) (Fintype.equivFin σ k).1) (.const (w k j)))
    (tailComplementSum.list_get_default (tailComplementSum.snd .fst) (.const (Fintype.equivFin M j).1) (.const 0)))) .fst).of_eq
    fun ⟨m, v⟩ => ?_
  classical
  have c : ∀ d, (polyOfList R σ m).coeff d =
      (m.map fun s => if countFinsupp σ s.1 = d then (genSeq s.2 : R) else 0).sum := fun d => by
    rw [polyOfCode_eq_sum_monomial, ← lcoeff_apply (R := R), map_list_sum, List.map_map]
    exact congrArg _ (List.map_congr_left fun s _ => coeff_monomial _ _ _)
  have c' : ∀ l : List ℕ, (m.map fun s =>
      if ∀ k, s.1.count (Fintype.equivFin σ k).1 = l.count (Fintype.equivFin σ k).1 then
        algebraMap R AlgNumbers (genSeq s.2) else 0).sum = 0 ↔ (polyOfList R σ m).coeff (countFinsupp σ l) = 0 := fun l => by
    rw [← map_eq_zero_iff _ (ComputablyEnumerable.inj (R := R)), c, map_list_sum, List.map_map]
    refine Eq.congr_left (congrArg _ (List.map_congr_left fun s _ => ?_))
    simp only [Function.comp_apply, Finsupp.ext_iff, countFinsupp_apply]
    split_ifs <;> simp
  have wt : ∀ l : List ℕ, (∀ j, ∑ k, l.count (Fintype.equivFin σ k).1 * w k j =
      v.getD (Fintype.equivFin M j) 0) ↔
      Finsupp.weight w (countFinsupp σ l) = fun j => v.getD (Fintype.equivFin M j) 0 := fun l => by
    simp [_root_.funext_iff, Finsupp.weight_apply, Finsupp.sum_fintype, countFinsupp_apply]
  simp only [c', wt]
  refine ⟨fun h d hd => ?_, fun h s _ k => h k⟩
  obtain ⟨s, hs, rfl⟩ : ∃ s ∈ m, countFinsupp σ s.1 = d := by
    by_contra k
    refine hd ((c d).trans (List.sum_eq_zero fun x hx => ?_))
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
    exact if_neg fun e => k ⟨s, hs, e⟩
  exact h s hs hd

end Computable2
