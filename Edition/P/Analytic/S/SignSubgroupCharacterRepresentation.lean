/- Reading edition
Encodes sign vectors over the field of two elements to express every complex character of
a finite sign subgroup as a product of coordinate signs.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses

namespace Deduction2

namespace RayNormReciprocity

namespace ResidueRing

open NumberField NumberField.InfinitePlace Filter Topology

private def signVector (ι : Type*) (v : ι → ZMod 2) : ι → ℤˣ := fun i => if v i = 0 then 1 else -1

private def paritySign (a : ZMod 2) : ℂ := if a = 0 then 1 else -1

private noncomputable def hVal2 (z : ℂ) : ZMod 2 := if z = 1 then 0 else 1

private theorem zmod_two_eq_zero_or_one2 (c : ZMod 2) : c = 0 ∨ c = 1 := by
  revert c
  decide

private theorem parity_sign_add (a b : ZMod 2) : paritySign (a + b) = paritySign a * paritySign b := by
  rcases zmod_two_eq_zero_or_one2 a with rfl | rfl <;> rcases zmod_two_eq_zero_or_one2 b with rfl | rfl <;>
    simp [paritySign]
  all_goals decide

private theorem complex_sign_sum (ι : Type*) (s : Finset ι) (t : ι → ZMod 2) :
    paritySign (∑ i ∈ s, t i) = ∏ i ∈ s, paritySign (t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [paritySign]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, parity_sign_add, ih]

private theorem signVector_add (ι : Type*) (v w : ι → ZMod 2) :
    signVector ι (v + w) = signVector ι v * signVector ι w := by
  funext i
  simp only [signVector, Pi.add_apply, Pi.mul_apply]
  have key : ∀ a b : ZMod 2, (if a + b = 0 then (1 : ℤˣ) else -1) =
      (if a = 0 then 1 else -1) * (if b = 0 then 1 else -1) := by decide
  exact key _ _

private theorem signVector_zero (ι : Type*) : signVector ι 0 = 1 := by
  funext i
  simp [signVector]

private theorem complex_sign_signBit (z : ℂ) (hz : z = 1 ∨ z = -1) : paritySign (hVal2 z) = z := by
  rcases hz with rfl | rfl
  · simp [paritySign, hVal2]
  · have : (-1 : ℂ) ≠ 1 := by norm_num
    simp [paritySign, hVal2, this]

private theorem signBit_mul (a b : ℂ) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    hVal2 (a * b) = hVal2 a + hVal2 b := by
  have h1 : (-1 : ℂ) ≠ 1 := by norm_num
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [hVal2, h1]
  all_goals decide

private theorem sign_character_eq_one_or_neg_one (ι : Type*) (S : Subgroup (ι → ℤˣ)) (f : S →* ℂˣ) (x : S) :
    (f x : ℂ) = 1 ∨ (f x : ℂ) = -1 := by
  have hx : x * x = 1 := Subtype.ext (funext fun i => Int.units_mul_self _)
  have h2 : (f x : ℂ) * (f x : ℂ) = 1 := by
    rw [← Units.val_mul, ← map_mul, hx, map_one, Units.val_one]
  exact mul_self_eq_one_iff.mp h2

private def W (ι : Type*) (S : Subgroup (ι → ℤˣ)) : Submodule (ZMod 2) (ι → ZMod 2) where
  carrier := {v | signVector ι v ∈ S}
  add_mem' := by
    intro v w hWitness hw
    simp only [Set.mem_ofPred_eq] at *
    rw [signVector_add]
    exact S.mul_mem hWitness hw
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, signVector_zero]
    exact S.one_mem
  smul_mem' := by
    intro c v hWitness
    rcases zmod_two_eq_zero_or_one2 c with rfl | rfl
    · simp only [zero_smul, Set.mem_ofPred_eq, signVector_zero]
      exact S.one_mem
    · simpa using hWitness

private noncomputable def characterParity (ι : Type*) (S : Subgroup (ι → ℤˣ)) (f : S →* ℂˣ) (x : S) : ZMod 2 :=
  hVal2 (f x : ℂ)

private theorem character_parity_mul (ι : Type*) (S : Subgroup (ι → ℤˣ)) (f : S →* ℂˣ) (x y : S) :
    characterParity ι S f (x * y) = characterParity ι S f x + characterParity ι S f y := by
  simp only [characterParity, map_mul, Units.val_mul]
  exact signBit_mul _ _ (sign_character_eq_one_or_neg_one ι S f x) (sign_character_eq_one_or_neg_one ι S f y)

private theorem character_bit_one (ι : Type*) (S : Subgroup (ι → ℤˣ)) (f : S →* ℂˣ) :
    characterParity ι S f 1 = 0 := by
  simp [characterParity, hVal2]

private noncomputable def L (ι : Type*) (S : Subgroup (ι → ℤˣ)) (f : S →* ℂˣ) : W ι S →ₗ[ZMod 2] ZMod 2 where
  toFun w := characterParity ι S f ⟨signVector ι w, w.2⟩
  map_add' v w := by
    have e : (⟨signVector ι ((v + w : W ι S) : ι → ZMod 2), (v + w).2⟩ : S) =
        ⟨signVector ι v, v.2⟩ * ⟨signVector ι w, w.2⟩ := Subtype.ext (by
          simp only [Submodule.coe_add, signVector_add, Subgroup.coe_mul])
    rw [e, character_parity_mul]
  map_smul' c w := by
    rcases zmod_two_eq_zero_or_one2 c with rfl | rfl
    · have e : (⟨signVector ι (((0 : ZMod 2) • w : W ι S) : ι → ZMod 2), ((0 : ZMod 2) • w).2⟩ : S)
          = 1 := Subtype.ext (by simp [signVector_zero])
      rw [e, character_bit_one, RingHom.id_apply, zero_smul]
    · simp only [one_smul, RingHom.id_apply]

theorem exists_sign_character_product {ι : Type*} [Fintype ι] (S : Subgroup (ι → ℤˣ)) (f : S →* ℂˣ) :
    ∃ A : Finset ι, ∀ x : S, (f x : ℂ) = ∏ i ∈ A, ((((x : ι → ℤˣ) i : ℤˣ) : ℤ) : ℂ) := by
  classical
  obtain ⟨g, hg⟩ := LinearMap.exists_extend (L ι S f)
  refine ⟨Finset.univ.filter (fun i => g (fun j => if i = j then 1 else 0) = 1), ?_⟩
  intro x
  set v : ι → ZMod 2 := fun i => if (x : ι → ℤˣ) i = 1 then 0 else 1 with hvDef
  have hWitness : signVector ι v = (x : ι → ℤˣ) := by
    funext i
    rcases Int.units_eq_one_or ((x : ι → ℤˣ) i) with h | h
    · simp [signVector, v, h]
    · simp [signVector, v, h]
  have hvMem : v ∈ W ι S := by
    show signVector ι v ∈ S
    rw [hWitness]
    exact x.2
  have hSubtypeEq : (⟨signVector ι v, hvMem⟩ : S) = x := Subtype.ext hWitness
  have key : g v = characterParity ι S f x := by
    have h := congrArg (fun F => F ⟨v, hvMem⟩) hg
    simp only [LinearMap.comp_apply, Submodule.subtype_apply] at h
    rw [h]
    show characterParity ι S f ⟨signVector ι v, hvMem⟩ = characterParity ι S f x
    rw [hSubtypeEq]
  have hCoordEq : ∀ i, paritySign (v i) = ((((x : ι → ℤˣ) i : ℤˣ) : ℤ) : ℂ) := by
    intro i
    rcases Int.units_eq_one_or ((x : ι → ℤˣ) i) with h | h
    · simp [paritySign, v, h]
    · simp [paritySign, v, h]
  calc (f x : ℂ) = paritySign (characterParity ι S f x) := (complex_sign_signBit _ (sign_character_eq_one_or_neg_one ι S f x)).symm
    _ = paritySign (g v) := by rw [key]
    _ = paritySign (∑ i, v i * g (fun j => if i = j then 1 else 0)) := by
        rw [LinearMap.pi_apply_eq_sum_univ g v]
        simp only [smul_eq_mul]
    _ = ∏ i, paritySign (v i * g (fun j => if i = j then 1 else 0)) := complex_sign_sum ι _ _
    _ = ∏ i ∈ Finset.univ.filter (fun i => g (fun j => if i = j then 1 else 0) = 1), paritySign (v i) := by
        rw [Finset.prod_filter]
        refine Finset.prod_congr rfl (fun i _ => ?_)
        rcases zmod_two_eq_zero_or_one2 (g (fun j => if i = j then 1 else 0)) with h | h
        · rw [h]
          simp [paritySign]
        · rw [h]
          simp
    _ = _ := Finset.prod_congr rfl (fun i _ => hCoordEq i)

end ResidueRing

end RayNormReciprocity

end Deduction2
