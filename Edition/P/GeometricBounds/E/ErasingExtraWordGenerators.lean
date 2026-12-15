/- Reading edition
Constructs projection and inclusion homomorphisms for an ordered embedding of generators
and proves that word actions commute with erasing or inserting labels.
-/

import P.GeometricBounds.W.WordMonodromyStepAssembly

namespace ArithmeticCore.MilnorWood2.StepBounds.WordMonodromy
open ArithmeticCore.MilnorWood2.Order ArithmeticCore.MilnorWood2.Monodromy Function

variable {d D : ℕ} {V : Type} [DecidableEq V]

private theorem gen_mul_self {n : ℕ} (i : Fin n) : gen i * gen i = (1 : Order.InvolutionGroup n) := by
  have h := PresentedGroup.one_of_mem
    (rels := Set.range fun i : Fin n => FreeGroup.of i * FreeGroup.of i) (Set.mem_range_self i)
  rwa [map_mul] at h

private theorem word_cons {n : ℕ} (i : Fin n) (l : List (Fin n)) : wordProduct2 (i :: l) = gen i * wordProduct2 l := by
  simp [wordProduct2]

private def liftInvolutions2 {m n : ℕ} (f : Fin m → Order.InvolutionGroup n) (hf : ∀ i, f i * f i = 1) :
    Order.InvolutionGroup m →* Order.InvolutionGroup n :=
  PresentedGroup.toGroup (f := f) (by rintro _ ⟨i, rfl⟩; simpa using hf i)

private theorem liftInvolutions_gen {m n : ℕ} (f : Fin m → Order.InvolutionGroup n) (hf : ∀ i, f i * f i = 1)
    (i : Fin m) : liftInvolutions2 f hf (gen i) = f i :=
  PresentedGroup.toGroup.of _

private theorem map_evalWord {m n : ℕ} (φ : Order.InvolutionGroup m →* Order.InvolutionGroup n) (l : List (Fin m)) :
    φ (wordProduct2 l) = (l.map fun p => φ (gen p)).prod := by
  induction l with
  | nil => simp [wordProduct2]
  | cons p l ih => rw [word_cons, map_mul, ih]; simp

private theorem exists_list_word_eq {n : ℕ} (hSurj37 : UniqueNormalization) (g : Order.InvolutionGroup n) : ∃ l, wordProduct2 l = g :=
  ((hSurj37 n g).exists).imp fun _ h => h.2

private theorem reflect_eq_one_of_diag2 {e : Sym2 V} (he : e.IsDiag) : Monodromy.edgeSwap e = 1 := by
  induction e using Sym2.ind with
  | h a b =>
    rw [Sym2.mk_isDiag_iff] at he
    subst he
    ext v
    simp [Monodromy.edgeSwap]

private noncomputable def eraseGenerator (j : Fin d ↪o Fin D) (p : Fin D) : Order.InvolutionGroup d :=
  ((partialInv j p).map gen).getD 1

private theorem eraseGenerator_mul_self (j : Fin d ↪o Fin D) (p : Fin D) : eraseGenerator j p * eraseGenerator j p = 1 := by
  unfold eraseGenerator
  cases partialInv j p <;> simp [gen_mul_self]

private theorem prod_eraseGenerator_eq_evalWord (j : Fin d ↪o Fin D) (l : List (Fin D)) :
    (l.map (eraseGenerator j)).prod = wordProduct2 (l.filterMap (partialInv j)) := by
  induction l with
  | nil => simp [wordProduct2]
  | cons p l ih =>
    rw [List.map_cons, List.prod_cons, ih]
    unfold eraseGenerator
    rcases hp : partialInv j p with _ | i
    · rw [List.filterMap_cons_none hp]; simp
    · rw [List.filterMap_cons_some hp, word_cons]; simp

private theorem wordAction_filterMap_partialInv (j : Fin d ↪o Fin D) (ε : Fin d → Sym2 V) (ε' : Fin D → Sym2 V)
    (h : IsDiagonalExtension j ε ε') (l : List (Fin D)) (v : V) :
    walkTrace ε v (l.filterMap (partialInv j)) =
      ((walkTrace ε' v l).1, (walkTrace ε' v l).2.filterMap (partialInv j)) := by
  induction l generalizing v with
  | nil => simp [walkTrace]
  | cons p l ih =>
    rcases hp : partialInv j p with _ | i
    · have hpr : p ∉ Set.range j := by
        rintro ⟨i, rfl⟩
        rw [partialInv_left j.injective] at hp
        exact absurd hp (by simp)
      have hpNone := reflect_eq_one_of_diag2 (h.2 p hpr)
      rw [List.filterMap_cons_none hp, ih]
      by_cases hWitness : v ∈ ε' p <;> simp [walkTrace, hWitness, hpNone, hp]
    · have hji : j i = p := (j.injective.isPartialInv i p).1 hp
      subst hji
      rw [List.filterMap_cons_some hp]
      have he := (h.1 i).1
      by_cases hWitness : v ∈ ε i
      · have hv' : v ∈ ε' (j i) := he ▸ hWitness
        simp [walkTrace, hWitness, he, ih, hp]
      · have hv' : v ∉ ε' (j i) := he ▸ hWitness
        simp [walkTrace, hWitness, hv', ih]

private theorem wordAction_map_embedding (j : Fin d ↪o Fin D) (ε : Fin d → Sym2 V) (ε' : Fin D → Sym2 V)
    (h : IsDiagonalExtension j ε ε') (l : List (Fin d)) (v : V) :
    walkTrace ε' v (l.map j) = ((walkTrace ε v l).1, (walkTrace ε v l).2.map j) := by
  induction l generalizing v with
  | nil => simp [walkTrace]
  | cons i l ih =>
    have he := (h.1 i).1
    by_cases hWitness : v ∈ ε i
    · have hv' : v ∈ ε' (j i) := he ▸ hWitness
      simp [walkTrace, hWitness, he, ih]
    · have hv' : v ∉ ε' (j i) := he ▸ hWitness
      simp [walkTrace, hWitness, hv', ih]

private theorem filterMap_partialInv_finRange (j : Fin d ↪o Fin D) (S : Finset (Fin D)) :
    ((List.finRange D).filter (· ∈ S)).filterMap (partialInv j) =
      (List.finRange d).filter (· ∈ ({i | j i ∈ S} : Finset (Fin d))) := by
  apply List.Pairwise.eq_of_mem_iff (r := (· < ·))
  · refine List.Pairwise.filterMap _ ?_ ((List.pairwise_lt_finRange D).filter _)
    intro p q hpq i hi i' hi'
    rw [← (j.injective.isPartialInv _ _).1 hi, ← (j.injective.isPartialInv _ _).1 hi'] at hpq
    exact j.lt_iff_lt.1 hpq
  · exact (List.pairwise_lt_finRange d).filter _
  · intro i
    simp only [List.mem_filterMap, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq, Finset.mem_filter, Finset.mem_univ]
    constructor
    · rintro ⟨p, hp, hpi⟩
      exact (j.injective.isPartialInv _ _).1 hpi ▸ hp
    · intro hi
      exact ⟨j i, hi, partialInv_left j.injective i⟩

theorem generator_erasure_properties : ProjectionStep := by
  intro hSetup d D V _ _ j ε ε' h
  let π := liftInvolutions2 (eraseGenerator j) (eraseGenerator_mul_self j)
  let σ := liftInvolutions2 (fun i => gen (j i)) fun i => gen_mul_self (j i)
  have hπ : ∀ l, π (wordProduct2 l) = wordProduct2 (l.filterMap (partialInv j)) := by
    intro l
    rw [map_evalWord, ← prod_eraseGenerator_eq_evalWord]
    simp only [π, liftInvolutions_gen]
  have hσ : ∀ l, σ (wordProduct2 l) = wordProduct2 (l.map j) := by
    intro l
    rw [map_evalWord]
    simp only [σ, liftInvolutions_gen, wordProduct2, List.map_map]
    rfl
  have hw := hSetup.hNormal2 (d := d) V ε
  have hw' := hSetup.hNormal2 (d := D) V ε'
  refine ⟨π, σ, fun i => ⟨?_, ?_⟩, fun p hp => ?_, fun S => ?_, fun v => ⟨fun g => ?_, fun g => ?_⟩⟩
  · simp only [π, liftInvolutions_gen, eraseGenerator, partialInv_left j.injective, Option.map_some, Option.getD_some]
  · simp only [σ, liftInvolutions_gen]
  · have hn : partialInv j p = none := by
      rcases hq : partialInv j p with _ | i
      · rfl
      · exact absurd ⟨i, (j.injective.isPartialInv i p).1 hq⟩ hp
    simp only [π, liftInvolutions_gen, eraseGenerator, hn, Option.map_none, Option.getD_none]
  · rw [subsetWord, subsetWord, hπ, filterMap_partialInv_finRange]
  · obtain ⟨l, rfl⟩ := exists_list_word_eq hSetup.normalForm g
    rw [hπ, ((hw v).1 _).1, ((hw v).1 _).2, ((hw' v).1 l).1, ((hw' v).1 l).2, hπ,
      wordAction_filterMap_partialInv j ε ε' h]
    exact ⟨rfl, rfl⟩
  · obtain ⟨l, rfl⟩ := exists_list_word_eq hSetup.normalForm g
    rw [hσ, ((hw' v).1 _).1, ((hw' v).1 _).2, ((hw v).1 l).1, ((hw v).1 l).2, hσ,
      wordAction_map_embedding j ε ε' h]
    exact ⟨rfl, rfl⟩

end ArithmeticCore.MilnorWood2.StepBounds.WordMonodromy
