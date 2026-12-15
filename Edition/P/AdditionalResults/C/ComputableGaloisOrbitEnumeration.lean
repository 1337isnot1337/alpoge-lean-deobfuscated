/- Reading edition
Enumerates algebraic numbers of bounded height computably, closes lists under conjugation,
and, given decidable list conjugacy, computes orbits fixing chosen elements and membership
in generated fields.
-/

import P.AdditionalResults.C.ComputableRootsAndAutFixInAlgClosure

namespace Computable2.GaloisConjugacy

open tailComplementSum Polynomial
open ComputableAlg

variable [Primcodable AlgNumbers]

theorem exists_computable_bounded_root_enum [ComputableArith] :
    ∃ R : ℕ → List AlgNumbers, Computable R ∧ ∀ b z, z ∈ R b ↔ z ∈ boundedAlgebraics2 b := by
  classical
  obtain ⟨R, h1, h2⟩ := exists_computable_roots
  have hq : Computable fun f : List ℤ => decide (∃ a ∈ f, a ≠ 0) :=
    (pred_exists_mem_list (r := fun _ (a : ℤ) => a ≠ 0) (pred_eq (by fun_prop) (by fun_prop)).not (by fun_prop)).decide
  refine ⟨fun b => ((listsOfLength (ThetaCompatible.symmetricIntRange b) (b + 1)).filter fun f => decide (∃ a ∈ f, a ≠ 0)).flatMap
    fun f => R (f.map fun a : ℤ => (a : AlgNumbers)),
    list_flat_map (list_filter (by fun_prop) (hq.comp Computable.snd)) (by fun_prop), fun b z => ?_⟩
  rw [mem_bounded_alg_iff_exists_coeffs]
  simp only [List.mem_flatMap, List.mem_filter, decide_eq_true_eq, and_assoc]
  refine exists_congr fun f => and_congr_right fun _ => and_congr_right fun ⟨a, ha, h0⟩ => ?_
  exact h2 _ ⟨a, List.mem_map.2 ⟨a, ha, rfl⟩, by simpa using h0⟩ z

theorem exists_computable_conjugate_closure [ComputableArith] : ∃ S : List AlgNumbers → List AlgNumbers × ℕ, Computable S ∧ ∀ xs,
    (∀ z ∈ xs, z ∈ (S xs).1) ∧ ∀ z, z ∈ (S xs).1 ↔ z ∈ boundedAlgebraics2 (S xs).2 := by
  obtain ⟨R, h1, h2⟩ := exists_computable_bounded_root_enum
  obtain ⟨b, encode_nat3, encode_add⟩ := exists_computable_choice (r := fun (xs : List AlgNumbers) (b : ℕ) => ∀ z ∈ xs, z ∈ R b)
    (by show_map_computable) fun xs => by simpa [h2] using exists_bounded_alg_for_list xs
  exact ⟨fun xs => (R (b xs), b xs), by fun_prop, fun xs => ⟨encode_add xs, h2 _⟩⟩

theorem computable_list_conjugacy (hc : ConjugacyDecidable) {A : Type} [Primcodable A] {l l' : A → List AlgNumbers} (hl : Computable l)
    (hl' : Computable l') : ComputablePred fun a => ∃ g : RingAut AlgNumbers, (l a).map g = l' a :=
  pred_comp hc (hl.pair hl')

theorem exists_computable_fixing_conjugates [ComputableArith] (hc : ConjugacyDecidable) :
    ∃ I : List AlgNumbers × List AlgNumbers → List (List AlgNumbers), Computable I ∧ ∀ fixed xs target7,
      target7 ∈ I (fixed, xs) ↔ ∃ g : RingAut AlgNumbers, (∀ z ∈ fixed, g z = z) ∧ xs.map g = target7 := by
  classical
  obtain ⟨R, h1, h2⟩ := exists_computable_bounded_root_enum
  obtain ⟨b, encode_nat3, encode_add⟩ := exists_computable_choice (r := fun (xs : List AlgNumbers) (b : ℕ) => ∀ z ∈ xs, z ∈ R b)
    (pred_forall_mem_list (r := fun (y : List AlgNumbers × ℕ) z => z ∈ R y.2) (pred_list_mem (by fun_prop) (by fun_prop))
      (by fun_prop)) fun xs => by simpa [h2] using exists_bounded_alg_for_list xs
  refine ⟨fun x => (listsOfLength (R (b x.2)) x.2.length).filter fun target7 =>
      decide (∃ g : RingAut AlgNumbers, (x.1 ++ x.2).map g = x.1 ++ target7),
    list_filter (by fun_prop) (pred_comp hc
      (g := fun y : (List AlgNumbers × List AlgNumbers) × List AlgNumbers => (y.1.1 ++ y.1.2, y.1.1 ++ y.2))
      (by fun_prop)).decide, fun fixed xs target7 => ?_⟩
  simp only [List.mem_filter, decide_eq_true_eq, map_append_eq_append_iff, mem_listsOfLength_iff]
  refine and_iff_right_of_imp ?_
  rintro ⟨g, -, rfl⟩
  refine ⟨by simp, fun a ha => ?_⟩
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 ha
  exact (h2 _ _).2 (shortAlgebraic_galois_stable g ((h2 _ _).1 (encode_add xs z hz)))

theorem computable_mem_gen [ComputableArith] (hc : ConjugacyDecidable) :
    ComputablePred fun x : AlgNumbers × AlgNumbers => x.2 ∈ gen x.1 := by
  obtain ⟨I, h1, h2⟩ := exists_computable_fixing_conjugates hc
  refine (pred_forall_mem_list (r := fun (x : AlgNumbers × AlgNumbers) target7 => target7 = [x.2]) (pred_eq (by fun_prop) (by fun_prop))
    (l := fun x => I ([x.1], [x.2])) (by fun_prop)).of_eq fun x => ?_
  simp only [mem_gen_iff_fixed_by_aut, h2]
  constructor
  · intro h g hg
    simpa using h _ ⟨g, by simpa using hg, rfl⟩
  · rintro h _ ⟨g, hg, rfl⟩
    simpa using h g (by simpa using hg)

theorem exists_computable_images_over_gen [ComputableArith] (hc : ConjugacyDecidable) :
    ∃ I : AlgNumbers × List AlgNumbers → List (List AlgNumbers), Computable I ∧ ∀ α xs target7,
      target7 ∈ I (α, xs) ↔ ∃ g : absoluteGaloisGroup (gen α), xs.map g.1 = target7 := by
  obtain ⟨I, h1, h2⟩ := exists_computable_fixing_conjugates hc
  refine ⟨fun x => I ([x.1], x.2), by fun_prop, fun α xs target7 => (h2 _ _ _).trans ?_⟩
  exact ⟨fun ⟨g, a, b⟩ => ⟨⟨g, mem_fixingGroup_gen_iff.2 (a α (by simp))⟩, b⟩,
    fun ⟨g, b⟩ => ⟨g.1, by simpa using mem_fixingGroup_gen_iff.1 g.2, b⟩⟩

end Computable2.GaloisConjugacy
