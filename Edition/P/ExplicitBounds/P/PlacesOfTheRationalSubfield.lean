/- Reading edition
Parametrizes places of the rational subfield by constants and infinity, identifying the
unique pole of the generator and the unique zero of each constant translate.
Warning: `Place2`, `ord2` and the suffix in `adjoin_gen_eq_top2` are archive spellings kept for recovery. They name the place type, its order function, and the adjoin equality stated below.
-/

import P.ExplicitBounds.R.RationalSubfieldOrdersAndFiberSums

section

noncomputable section

open coordinateData.V IntermediateField
open scoped WithZero

namespace ArithBounds.FunctionFields2

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [hasGraphSizeBound k F]

omit [IsAlgClosed k] [hasGraphSizeBound k F] in
private theorem adjoin_gen_eq_top2 (x : F) : k⟮AdjoinSimple.gen k x⟯ = ⊤ :=
  lift_injective _ (by rw [lift_adjoin_simple, lift_top]; rfl)

open Classical in
private theorem exists_simple_place_equiv {x : F} (hx : isSeparatingParameter k x) :
    have := simple_subfield_is_function_field (k := k) hx
    ∃ e : Option k ≃ Place2 k k⟮x⟯, ∀ (c : k) (b : Place2 k k⟮x⟯),
      b.ord2 (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) =
        (if e (some c) = b then 1 else 0) - (if e none = b then 1 else 0) := by
  have := simple_subfield_is_function_field (k := k) hx
  obtain ⟨e, -, he⟩ := exists_equiv_places_of_generator (adjoin_gen_eq_top2 (k := k) x)
  refine ⟨e, fun c b => ?_⟩
  rw [← principal_divisor_apply, he c, Finsupp.sub_apply, Finsupp.single_apply, Finsupp.single_apply]

private theorem exists_simple_place_equiv_with_orders {x : F} (hx : isSeparatingParameter k x) :
    have := simple_subfield_is_function_field (k := k) hx
    ∃ e : Option k ≃ Place2 k k⟮x⟯, ∀ (c : k) (b : Place2 k k⟮x⟯),
      (b.ord2 (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) < 0 ↔ b = e none) ∧
      (0 < b.ord2 (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) ↔ b = e (some c)) ∧
      (b = e none → b.ord2 (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) = -1) ∧
      (b = e (some c) → b.ord2 (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) = 1) := by
  have := simple_subfield_is_function_field (k := k) hx
  obtain ⟨e, he⟩ := exists_simple_place_equiv hx
  refine ⟨e, fun c b => ?_⟩
  have ne : e (some c) ≠ e none := fun h => by simpa using e.injective h
  rw [he c b]
  by_cases h1 : e none = b
  · subst h1
    simp [ne]
  · by_cases h2 : e (some c) = b
    · subst h2
      simp [ne.symm]
    · simp [h1, h2, Ne.symm h1, Ne.symm h2]

variable {x : F} (hx : isSeparatingParameter k x)
include hx

theorem exists_unique_generator_pole :
    have := simple_subfield_is_function_field (k := k) hx
    ∃! b : Place2 k k⟮x⟯, b.ord2 (AdjoinSimple.gen k x) < 0 ∧ b.ord2 (AdjoinSimple.gen k x) = -1 := by
  have := simple_subfield_is_function_field (k := k) hx
  obtain ⟨e, he⟩ := exists_simple_place_equiv_with_orders hx
  have h := he 0
  simp only [map_zero, sub_zero] at h
  refine ⟨e none, ⟨(h _).1.2 rfl, (h _).2.2.1 rfl⟩, fun b hb => (h b).1.1 hb.1⟩

theorem generator_pole_fiber_order (Q : Place2 k F) :
    have := simple_subfield_is_function_field (k := k) hx
    haveI : Nonempty (Place2 k k⟮x⟯) := inferInstance
    ∀ b : Place2 k k⟮x⟯, b.ord2 (AdjoinSimple.gen k x) < 0 →
      ((simpleSubfieldInclusion x).upper_companion Q = b ↔ Q.ord2 x < 0) := by
  intro _ b hb
  obtain ⟨e, he⟩ := exists_simple_place_equiv_with_orders hx
  have h := he 0
  simp only [map_zero, sub_zero] at h
  have hm := (simpleSubfieldInclusion x).order_map Q (AdjoinSimple.gen k x)
  have hp := (simpleSubfieldInclusion x).ramification_index_pos Q
  change Q.ord2 x = _ at hm
  rw [(h b).1.1 hb]
  constructor
  · intro hQ
    rw [hm, hQ, (h _).2.2.1 rfl]
    omega
  · intro hQ
    refine (h _).1.1 ?_
    rw [hm] at hQ
    nlinarith

theorem exists_unique_generator_sub_const_zero (c : k) :
    have := simple_subfield_is_function_field (k := k) hx
    ∃! b : Place2 k k⟮x⟯, 0 < b.ord2 (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) ∧
      b.ord2 (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) = 1 := by
  have := simple_subfield_is_function_field (k := k) hx
  obtain ⟨e, he⟩ := exists_simple_place_equiv_with_orders hx
  have h := he c
  refine ⟨e (some c), ⟨(h _).2.1.2 rfl, (h _).2.2.2 rfl⟩, fun b hb => (h b).2.1.1 hb.1⟩

theorem generator_sub_const_zero_fiber_order (c : k) (Q : Place2 k F) :
    have := simple_subfield_is_function_field (k := k) hx
    haveI : Nonempty (Place2 k k⟮x⟯) := inferInstance
    ∀ b : Place2 k k⟮x⟯, 0 < b.ord2 (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) →
      ((simpleSubfieldInclusion x).upper_companion Q = b ↔ 0 < Q.ord2 (x - algebraMap k F c)) := by
  intro _ b hb
  obtain ⟨e, he⟩ := exists_simple_place_equiv_with_orders hx
  have h := he c
  have hm := (simpleSubfieldInclusion x).order_map Q (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c)
  have hp := (simpleSubfieldInclusion x).ramification_index_pos Q
  have hφ : (simpleSubfieldInclusion x).φ (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) =
      x - algebraMap k F c := by
    rw [map_sub]
    rfl
  rw [hφ] at hm
  rw [(h b).2.1.1 hb]
  constructor
  · intro hQ
    rw [hm, hQ, (h _).2.2.2 rfl]
    omega
  · intro hQ
    refine (h _).2.1.1 ?_
    rw [hm] at hQ
    nlinarith

end ArithBounds.FunctionFields2
