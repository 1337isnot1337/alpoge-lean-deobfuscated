import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Data.Fintype.Pigeonhole

open scoped List

namespace CosetWalk

variable {G : Type*} [CommGroup G] (H : Subgroup G)

/-- Starting at `g` and multiplying by the letters of `word`, every position, including the
first and the last, lies in one of the cosets in `C`. -/
def StaysIn (C : Finset (G ⧸ H)) (g : G) (word : List G) : Prop :=
  ∀ before, before <+: word → ((g * before.prod : G) : G ⧸ H) ∈ C

variable {H} {C : Finset (G ⧸ H)} {g : G}

-- Project 01 · P.M55537 · lines 100–111 · adapted
-- Among the first `|C| + 1` positions two lie in the same coset.
theorem exists_loop {word : List G} (stays : StaysIn H C g word) (long : C.card ≤ word.length) :
    ∃ before loop after, word = before ++ loop ++ after ∧ loop ≠ [] ∧
      loop.length ≤ C.card ∧ loop.prod ∈ H := by
  obtain ⟨i, j, less, hj, same⟩ : ∃ i j, i < j ∧ j ≤ C.card ∧
      ((g * (word.take i).prod : G) : G ⧸ H) = (g * (word.take j).prod : G) := by
    obtain ⟨i, hi, j, hj, ne, same⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := Finset.range (C.card + 1)) (t := C)
      (f := fun k => ((g * (word.take k).prod : G) : G ⧸ H)) (by simp)
      (fun k _ => stays _ (List.take_prefix k word))
    rw [Finset.mem_range] at hi hj
    rcases lt_or_gt_of_ne ne with less | less
    · exact ⟨i, j, less, by omega, same⟩
    · exact ⟨j, i, less, by omega, same.symm⟩
  have split : word.take j = word.take i ++ (word.take j).drop i := by
    conv_lhs => rw [← List.take_append_drop i (word.take j)]
    rw [List.take_take, min_eq_left less.le]
  refine ⟨word.take i, (word.take j).drop i, word.drop j, ?_, ?_, ?_, ?_⟩
  · rw [← split, List.take_append_drop]
  · rw [← List.length_pos_iff, List.length_drop, List.length_take]
    omega
  · rw [List.length_drop, List.length_take]
    omega
  · rw [split, List.prod_append, QuotientGroup.eq] at same
    simpa [mul_assoc] using same

-- Project 01 · P.M55537 · lines 112–123 · adapted
-- Cutting out a loop leaves every later position in the same coset as before.
theorem StaysIn.cut {before loop after : List G}
    (stays : StaysIn H C g (before ++ loop ++ after)) (closed : loop.prod ∈ H) :
    StaysIn H C g (before ++ after) := by
  intro p hp
  rcases List.prefix_or_prefix_of_prefix hp (List.prefix_append before after) with early | ⟨q, rfl⟩
  · exact stays p (early.trans (by simp [List.append_assoc]))
  · have hq : q <+: after := (List.prefix_append_right_inj before).mp hp
    have position := stays (before ++ loop ++ q) ((List.prefix_append_right_inj _).mpr hq)
    convert position using 1
    rw [QuotientGroup.eq]
    simpa [List.prod_append, mul_assoc, mul_comm, mul_left_comm] using closed

-- Project 01 · P.M55537 · lines 91–127 · adapted
-- Remove one loop at a time. The letters are rearranged and none is lost.
theorem decompose (word : List G) (stays : StaysIn H C g word) :
    ∃ (loops : List (List G)) (rest : List G), word ~ (loops.flatten ++ rest) ∧
      (∀ loop ∈ loops, loop ≠ [] ∧ loop.length ≤ C.card ∧ loop.prod ∈ H) ∧
      rest.length < C.card := by
  induction size : word.length using Nat.strong_induction_on generalizing word with
  | _ n ih =>
    by_cases long : C.card ≤ word.length
    · obtain ⟨before, loop, after, rfl, nonempty, short, closed⟩ := exists_loop stays long
      have less : (before ++ after).length < n := by
        have := List.length_pos_iff.mpr nonempty
        simp only [List.length_append] at size ⊢
        omega
      obtain ⟨loops, rest, perm, small, bound⟩ := ih _ less _ (stays.cut closed) rfl
      refine ⟨loop :: loops, rest, ?_, ?_, bound⟩
      · calc before ++ loop ++ after
            _ ~ loop ++ before ++ after := List.perm_append_comm.append_right after
            _ = loop ++ (before ++ after) := List.append_assoc ..
            _ ~ loop ++ (loops.flatten ++ rest) := perm.append_left loop
            _ = (loop :: loops).flatten ++ rest := by simp
      · simpa [nonempty, short, closed] using small
    · exact ⟨[], word, by simp, by simp, by omega⟩

-- Project 01 · P.M55537 · lines 91–94 · adapted
-- Commutativity lets the product be read off from the rearranged word.
theorem product (T : Set G) (word : List G) (letters : ∀ t ∈ word, t ∈ T)
    (stays : StaysIn H C g word) :
    ∃ u ∈ Subgroup.closure {u | u ∈ H ∧ ∃ loop : List G, loop ≠ [] ∧ loop.length ≤ C.card ∧
        (∀ t ∈ loop, t ∈ T) ∧ loop.prod = u},
      ∃ rest : List G, rest.length < C.card ∧ (∀ t ∈ rest, t ∈ T) ∧
        word.prod = u * rest.prod := by
  obtain ⟨loops, rest, perm, small, bound⟩ := decompose word stays
  have source : ∀ t ∈ loops.flatten ++ rest, t ∈ T := fun t ht => letters t (perm.mem_iff.mpr ht)
  refine ⟨loops.flatten.prod, ?_, rest, bound,
    fun t ht => source t (List.mem_append_right _ ht), ?_⟩
  · rw [List.prod_flatten]
    refine Subgroup.list_prod_mem _ fun u hu => ?_
    obtain ⟨loop, mem, rfl⟩ := List.mem_map.mp hu
    obtain ⟨nonempty, short, closed⟩ := small loop mem
    exact Subgroup.subset_closure ⟨closed, loop, nonempty, short,
      fun t ht => source t (List.mem_append_left _ (List.mem_flatten.mpr ⟨loop, mem, ht⟩)), rfl⟩
  · rw [perm.prod_eq, List.prod_append]

end CosetWalk
