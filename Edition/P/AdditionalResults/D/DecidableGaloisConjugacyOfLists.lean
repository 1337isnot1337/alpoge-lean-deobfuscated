/- Reading edition
Characterizes rational algebraic numbers as Galois-fixed, detects conjugacy through
Galois-stable sublists with rational characteristic values, and proves computability of
rationality, stability and conjugacy of lists.
-/

import P.AdditionalResults.C.ComputableGaloisOrbitEnumeration

namespace Computable2.GaloisConjugacy

open tailComplementSum Polynomial
open ComputableAlg

theorem exists_num_den_of_rat_mem_bounded {b : ℕ} {q : ℚ} (h : (q : AlgNumbers) ∈ boundedAlgebraics2 b) :
    ∃ n ∈ ThetaCompatible.symmetricIntRange b, ∃ d ∈ ThetaCompatible.symmetricIntRange b, (q : AlgNumbers) = (n : AlgNumbers) / d := by
  obtain ⟨g, h0, -, h2, h3⟩ := h
  by_cases hq : q = 0
  · exact ⟨0, ThetaCompatible.mem_symmetric_int_range_iff.2 (by simp), 0, ThetaCompatible.mem_symmetric_int_range_iff.2 (by simp), by simp [hq]⟩
  have h4 : aeval q g = 0 := by
    apply (algebraMap ℚ AlgNumbers).injective
    rw [← aeval_algebraMap_apply, map_zero]
    exact h3
  obtain ⟨f, hf, hn⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd g h0 0
  generalize rootMultiplicity 0 g = k at hf
  simp only [map_zero, sub_zero, X_dvd_iff] at hf hn
  have h5 : aeval q f = 0 := by simpa [hf, hq] using h4
  have e1 : f.coeff 0 = g.coeff k := by simpa [hf] using (coeff_X_pow_mul f k 0).symm
  refine ⟨IsFractionRing.num ℤ q, ThetaCompatible.mem_symmetric_int_range_iff.2 ?_, IsFractionRing.den ℤ q, ThetaCompatible.mem_symmetric_int_range_iff.2 ?_, ?_⟩
  · exact (Int.natAbs_le_of_dvd_ne_zero (num_dvd_of_is_root h5) hn).trans (e1 ▸ h2 k)
  · exact (Int.natAbs_le_of_dvd_ne_zero (den_dvd_of_is_root h4)
      (leadingCoeff_ne_zero.2 h0)).trans (h2 _)
  · have := congrArg (Rat.cast : ℚ → AlgNumbers) (IsFractionRing.mk'_num_den' ℤ q)
    simpa using this.symm

theorem exists_rat_iff_galois_fixed (z : AlgNumbers) : (∃ q : ℚ, (q : AlgNumbers) = z) ↔ ∀ g : RingAut AlgNumbers, g z = z := by
  have : IsAlgClosure ℚ AlgNumbers := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ AlgNumbers := IsAlgClosure.isGalois ℚ AlgNumbers
  refine ⟨?_, fun h => (InfiniteGalois.mem_range_algebraMap_iff_fixed z).2
    fun g => h g.toRingEquiv⟩
  rintro ⟨q, rfl⟩ g
  simp

def IsRationalProducts (S : List AlgNumbers) : Prop :=
  ∀ i ∈ List.range S.length.succ, ∃ q : ℚ, (q : AlgNumbers) = (S.map fun w => (i : AlgNumbers) - w).prod

theorem ringAut_prod_sub_eq (g : RingAut AlgNumbers) (S : List AlgNumbers) (i : ℕ) :
    g (S.map fun w => (i : AlgNumbers) - w).prod = ((S.map g).map fun w => (i : AlgNumbers) - w).prod := by
  simp [map_list_prod, Function.comp_def]

theorem IsRationalProducts.mem_hom_iff_intertwines {S : List AlgNumbers} (h : IsRationalProducts S) (g : RingAut AlgNumbers) {z : AlgNumbers} (hz : z ∈ S) :
    g z ∈ S := by
  have d : ∀ L : List AlgNumbers, (C 1 * (L.map fun w => X - C w).prod).natDegree ≤ L.length := fun L => by
    refine (natDegree_C_mul_le _ _).trans ((natDegree_list_prod_le _).trans ?_)
    simp [Function.comp_def]
  have : C 1 * (S.map fun w => X - C w).prod = C 1 * ((S.map g).map fun w => X - C w).prod := by
    refine eq_of_degree_sub_lt_of_eval_index_eq (Finset.range (S.length + 1))
      (v := fun i : ℕ => (i : AlgNumbers)) Nat.cast_injective.injOn ?_ fun i hi => ?_
    · refine lt_of_le_of_lt degree_le_natDegree ?_
      have := natDegree_sub_le (C 1 * (S.map fun w => X - C w).prod)
        (C 1 * ((S.map g).map fun w => X - C w).prod)
      have := d S
      have := d (S.map g)
      rw [List.length_map] at this
      rw [Finset.card_range, Nat.cast_lt]
      omega
    · rw [eval_mul_prod_linear_factors, eval_mul_prod_linear_factors, ← ringAut_prod_sub_eq,
        (exists_rat_iff_galois_fixed _).1 (h i (by simpa using hi))]
  have e := congrArg (eval (g z)) this
  rw [eval_mul_prod_linear_factors, eval_mul_prod_linear_factors, one_mul, one_mul,
    List.prod_eq_zero (l := (S.map g).map fun w => g z - w)
      (List.mem_map.2 ⟨g z, List.mem_map_of_mem hz, sub_self _⟩), List.prod_eq_zero_iff] at e
  obtain ⟨w, hw, e⟩ := List.mem_map.1 e
  rwa [sub_eq_zero.1 e]

theorem isGaloisStable_of_nodup_closed {S : List AlgNumbers} (hn : S.Nodup) (h : ∀ (g : RingAut AlgNumbers), ∀ z ∈ S, g z ∈ S) :
    IsRationalProducts S := fun i _ => (exists_rat_iff_galois_fixed _).2 fun g => by
  rw [ringAut_prod_sub_eq]
  refine (List.Perm.map _ ((List.perm_ext_iff_of_nodup (hn.map g.injective) hn).2
    fun z => ⟨fun hz => ?_, fun hz => ?_⟩)).prod_eq
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
    exact h g w hw
  · exact List.mem_map.2 ⟨g.symm z, h g.symm z hz, g.apply_symm_apply z⟩

theorem conjugate_iff_mem_stable_sublists {L : List AlgNumbers} (h : ∀ (g : RingAut AlgNumbers), ∀ z ∈ L, g z ∈ L) {x : AlgNumbers} (hx : x ∈ L)
    (y : AlgNumbers) : (∀ S ∈ L.sublists', IsRationalProducts S → x ∈ S → y ∈ S) ↔ ∃ g : RingAut AlgNumbers, g x = y := by
  classical
  constructor
  · intro H
    have m : ∀ z, z ∈ L.dedup.filter (fun z => decide (∃ g : RingAut AlgNumbers, g x = z)) ↔
        ∃ g : RingAut AlgNumbers, g x = z := fun z => by
      simp only [List.mem_filter, List.mem_dedup, decide_eq_true_eq]
      exact and_iff_right_of_imp fun ⟨g, hg⟩ => hg ▸ h g x hx
    refine (m y).1 (H _ (List.mem_sublists'.2 (List.filter_sublist.trans L.dedup_sublist))
      (isGaloisStable_of_nodup_closed (L.nodup_dedup.filter _) fun g z hz => ?_) ((m x).2 ⟨1, rfl⟩))
    obtain ⟨g', rfl⟩ := (m z).1 hz
    exact (m _).2 ⟨g * g', rfl⟩
  · rintro ⟨g, rfl⟩ S - hS hx
    exact hS.mem_hom_iff_intertwines g hx

theorem eval_map_ringAut (g : RingAut AlgNumbers) (f : List AlgNumbers) (N : ℕ) : ev (f.map g) N = g (ev f N) := by
  simp only [ev, list_sum_range_eq_finset_sum, map_sum, List.length_map, map_mul, map_pow, map_natCast]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp [Finset.mem_range.1 hi]

theorem exists_separating_point (T : List (List AlgNumbers)) (target7 : List AlgNumbers) :
    ∃ N : ℕ, ∀ t ∈ T, t.length = target7.length → ev t N = ev target7 N → t = target7 := by
  have : ∀ t : List AlgNumbers, {N : ℕ | t.length = target7.length ∧ ev t N = ev target7 N ∧ t ≠ target7}.Finite := by
    intro t
    by_cases h : polyOfList t - polyOfList target7 = 0
    · refine Set.finite_empty.subset fun N ⟨h1, _, h3⟩ => h3 ?_
      refine List.ext_getElem h1 fun i a b => ?_
      rw [← List.getD_eq_getElem _ 0 a, ← List.getD_eq_getElem _ 0 b, ← coeff_polyOfList, ← coeff_polyOfList,
        sub_eq_zero.1 h]
    · refine ((finite_setOfPred_isRoot h).preimage
        (f := fun N : ℕ => (N : AlgNumbers)) Nat.cast_injective.injOn).subset fun N ⟨_, h2, _⟩ => ?_
      simp [eval_polyOfList, h2]
  obtain ⟨N, hN⟩ := ((List.finite_toSet T).biUnion fun t _ => this t).exists_notMem
  refine ⟨N, fun t ht h1 h2 => by_contra fun h3 => hN (Set.mem_biUnion ht ⟨h1, h2, h3⟩)⟩

variable [Primcodable AlgNumbers] [ComputableArith] {A : Type} [Primcodable A]

theorem computable_isRational {z : A → AlgNumbers} (hz : Computable z) : ComputablePred fun a => ∃ q : ℚ, (q : AlgNumbers) = z a := by
  obtain ⟨S, h1, h2⟩ := exists_computable_conjugate_closure
  refine pred_comp (p := fun z : AlgNumbers => ∃ q : ℚ, (q : AlgNumbers) = z) (ComputablePred.of_eq
    (p := fun z : AlgNumbers => ∃ n ∈ ThetaCompatible.symmetricIntRange (S [z]).2, ∃ d ∈ ThetaCompatible.symmetricIntRange (S [z]).2, z = (n : AlgNumbers) / d)
    (by show_map_computable) fun z => ⟨?_, ?_⟩) hz
  · rintro ⟨n, -, d, -, rfl⟩
    exact ⟨n / d, by simp⟩
  · rintro ⟨q, rfl⟩
    exact exists_num_den_of_rat_mem_bounded (((h2 _).2 _).1 ((h2 _).1 _ (by simp)))

theorem computable_isGaloisStable {S : A → List AlgNumbers} (hS : Computable S) : ComputablePred fun a => IsRationalProducts (S a) := by
  refine pred_forall_mem_list ?_ (computable_list_range4 (computable_succ (list_length2 hS)))
  refine computable_isRational ?_
  fun_prop

theorem computable_isConjugate {x y : A → AlgNumbers} (hx : Computable x) (hy : Computable y) :
    ComputablePred fun a => ∃ g : RingAut AlgNumbers, g (x a) = y a := by
  obtain ⟨S, h1, h2⟩ := exists_computable_conjugate_closure
  refine ComputablePred.of_eq
    (p := fun a => ∀ T ∈ (S [x a]).1.sublists', IsRationalProducts T → x a ∈ T → y a ∈ T) ?_ fun a =>
    conjugate_iff_mem_stable_sublists (fun g z hz => ((h2 _).2 _).2 (shortAlgebraic_galois_stable g (((h2 _).2 _).1 hz)))
      ((h2 _).1 _ (by simp)) _
  refine pred_forall_mem_list ?_ (by fun_prop)
  refine pred_imp (computable_isGaloisStable ?_) ?_
  all_goals show_map_computable

theorem listConjugacy_decidable : ConjugacyDecidable := by
  obtain ⟨S, h1, h2⟩ := exists_computable_conjugate_closure
  obtain ⟨N, hNSpec, hNCond⟩ := exists_computable_choice (r := fun (x : List AlgNumbers × List AlgNumbers) (N : ℕ) =>
    ∀ t ∈ listsOfLength (S x.1).1 x.1.length, t.length = x.2.length → ev t N = ev x.2 N → t = x.2)
    (by show_map_computable) fun x => exists_separating_point _ _
  refine ComputablePred.of_eq (p := fun x : List AlgNumbers × List AlgNumbers => x.1.length = x.2.length ∧
    ∃ g : RingAut AlgNumbers, g (ev x.1 (N x)) = ev x.2 (N x))
    (pred_and (by show_map_computable) (computable_isConjugate (by fun_prop) (by fun_prop))) fun x => ⟨?_, ?_⟩
  · rintro ⟨h, g, hg⟩
    refine ⟨g, hNCond x _ (mem_listsOfLength_iff.2 ⟨by simp, fun a ha => ?_⟩) (by simpa using h)
      ((eval_map_ringAut _ _ _).trans hg)⟩
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 ha
    exact ((h2 _).2 _).2 (shortAlgebraic_galois_stable g (((h2 _).2 _).1 ((h2 _).1 z hz)))
  · rintro ⟨g, hg⟩
    exact ⟨by simp [← hg], g, by rw [← eval_map_ringAut, hg]⟩

end Computable2.GaloisConjugacy

namespace Computable2

theorem listConjugacy_decidable [Primcodable AlgNumbers] [tailComplementSum.ComputableArith] : ConjugacyDecidable :=
  GaloisConjugacy.listConjugacy_decidable

end Computable2
