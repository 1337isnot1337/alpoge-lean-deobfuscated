/- Reading edition
Constructs a character on attainable sign vectors to represent principal ideal character
values for generators congruent to one as products of real signs.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.R.RayNormClassQuotientMonoid
import P.Analytic.S.SignSubgroupCharacterRepresentation

namespace Deduction2

namespace RayNormReciprocity

namespace ResidueRing

open NumberField NumberField.InfinitePlace Filter Topology

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {m : Ideal (𝓞 K)}

private theorem ideal_class_eq_of_eq {I J : Ideal (𝓞 K)} (h : I = J) (hI : I ≠ ⊥ ∧ IsCoprime I m)
    (hIndexJ : J ≠ ⊥ ∧ IsCoprime J m) : rayClassMk (M := M) hI = rayClassMk hIndexJ := by
  subst h; rfl

private theorem real_embedding_ne_zero (v : {v : InfinitePlace K // v.IsReal}) {a : 𝓞 K} (ha : a ≠ 0) :
    embedding_of_isReal v.2 (a : K) ≠ 0 := by
  rw [map_ne_zero]
  exact_mod_cast ha

private theorem coe_integer_mul (a b : 𝓞 K) : ((a * b : 𝓞 K) : K) = (a : K) * (b : K) := by
  push_cast; ring

private theorem mul_sub_one_mem {a b : 𝓞 K} (h1 : a - 1 ∈ m) (hBMem7 : b - 1 ∈ m) :
    a * b - 1 ∈ m := by
  have e : a * b - 1 = (a - 1) * b + (b - 1) := by ring
  rw [e]; exact m.add_mem (m.mul_mem_right b h1) hBMem7

private theorem principal_class_eq_of_same_signs {a b : 𝓞 K} (ha : a ≠ 0) (h1 : a - 1 ∈ m) (hb : b ≠ 0)
    (hBMem7 : b - 1 ∈ m)
    (hs : ∀ v ∈ complexifiedRealPlaces K M,
      (0 < embedding_of_isReal v.2 (a : K) ↔ 0 < embedding_of_isReal v.2 (b : K))) :
    rayClassMk (M := M) (span_nonzero_coprime_of_sub_one_mem ha h1) = rayClassMk (span_nonzero_coprime_of_sub_one_mem hb hBMem7) := by
  rw [rayClassMk_mul]
  have hIdealOneNeBot : (1 : Ideal (𝓞 M)) ≠ ⊥ := by rw [Ideal.one_eq_top]; exact top_ne_bot
  refine ⟨b * b, a * b, 1, 1, ⟨mul_ne_zero hb hb, mul_sub_one_mem hBMem7 hBMem7, ?_⟩,
    ⟨mul_ne_zero ha hb, mul_sub_one_mem h1 hBMem7, ?_⟩, hIdealOneNeBot, hIdealOneNeBot,
    isCoprime_one_left, isCoprime_one_left, ?_⟩
  · intro v _
    rw [coe_integer_mul, map_mul]
    exact mul_self_pos.mpr (real_embedding_ne_zero v hb)
  · intro v hWitness
    rw [coe_integer_mul, map_mul]
    rcases lt_or_gt_of_ne (real_embedding_ne_zero v ha) with hneg | hpos
    · have hEmbeddingNeg : embedding_of_isReal v.2 (b : K) < 0 := by
        rcases lt_or_gt_of_ne (real_embedding_ne_zero v hb) with h | h
        · exact h
        · exact absurd ((hs v hWitness).mpr h) (not_lt.mpr hneg.le)
      exact mul_pos_of_neg_of_neg hneg hEmbeddingNeg
    · exact mul_pos hpos ((hs v hWitness).mp hpos)
  · rw [map_one, mul_one, mul_one, Ideal.span_singleton_mul_span_singleton,
      Ideal.span_singleton_mul_span_singleton, show b * b * a = a * b * b by ring]

private noncomputable def signsAtComplexifiedRealPlaces (a : 𝓞 K) : {v // v ∈ complexifiedRealPlaces K M} → ℤˣ :=
  fun v => if 0 < embedding_of_isReal v.1.2 (a : K) then 1 else -1

private theorem real_signs_one : signsAtComplexifiedRealPlaces (M := M) (1 : 𝓞 K) = 1 := by
  funext v
  simp [signsAtComplexifiedRealPlaces]

private theorem real_signs_mul {a b : 𝓞 K} (ha : a ≠ 0) (hb : b ≠ 0) :
    signsAtComplexifiedRealPlaces (M := M) (a * b) = signsAtComplexifiedRealPlaces (M := M) a * signsAtComplexifiedRealPlaces (M := M) b := by
  funext v
  simp only [signsAtComplexifiedRealPlaces, Pi.mul_apply, coe_integer_mul, map_mul]
  rcases lt_or_gt_of_ne (real_embedding_ne_zero v.1 ha) with h | h <;>
  rcases lt_or_gt_of_ne (real_embedding_ne_zero v.1 hb) with h' | h'
  · rw [if_pos (mul_pos_of_neg_of_neg h h'), if_neg (not_lt.mpr h.le), if_neg (not_lt.mpr h'.le)]
    simp
  · rw [if_neg (not_lt.mpr (mul_neg_of_neg_of_pos h h').le), if_neg (not_lt.mpr h.le), if_pos h']
    simp
  · rw [if_neg (not_lt.mpr (mul_neg_of_pos_of_neg h h').le), if_pos h, if_neg (not_lt.mpr h'.le)]
    simp
  · rw [if_pos (mul_pos h h'), if_pos h, if_pos h']
    simp

private theorem positive_iff_of_signs_eq {a b : 𝓞 K} (h : signsAtComplexifiedRealPlaces (M := M) a = signsAtComplexifiedRealPlaces (M := M) b) :
    ∀ v ∈ complexifiedRealPlaces K M,
      (0 < embedding_of_isReal v.2 (a : K) ↔ 0 < embedding_of_isReal v.2 (b : K)) := by
  intro v hWitness
  have e := congrFun h ⟨v, hWitness⟩
  simp only [signsAtComplexifiedRealPlaces] at e
  by_cases ha : 0 < embedding_of_isReal v.2 (a : K) <;>
    by_cases hb : 0 < embedding_of_isReal v.2 (b : K)
  · exact iff_of_true ha hb
  · rw [if_pos ha, if_neg hb] at e
    exact absurd e (by decide)
  · rw [if_neg ha, if_pos hb] at e
    exact absurd e (by decide)
  · exact iff_of_false ha hb

private def attainableSignSubgroup : Subgroup ({v // v ∈ complexifiedRealPlaces K M} → ℤˣ) where
  carrier := {u | ∃ a : 𝓞 K, a ≠ 0 ∧ a - 1 ∈ m ∧ signsAtComplexifiedRealPlaces (M := M) a = u}
  one_mem' := ⟨1, one_ne_zero, by simp, real_signs_one⟩
  mul_mem' := by
    rintro _ _ ⟨a, ha, h1, rfl⟩ ⟨b, hb, hBMem7, rfl⟩
    exact ⟨a * b, mul_ne_zero ha hb, mul_sub_one_mem h1 hBMem7, real_signs_mul ha hb⟩
  inv_mem' := by
    rintro _ ⟨a, ha, h1, rfl⟩
    refine ⟨a, ha, h1, ?_⟩
    funext v
    simp [Int.units_inv_eq_self]

private theorem mem_attainableSignSubgroup {u : {v // v ∈ complexifiedRealPlaces K M} → ℤˣ} :
    u ∈ attainableSignSubgroup (M := M) (m := m) ↔ ∃ a : 𝓞 K, a ≠ 0 ∧ a - 1 ∈ m ∧ signsAtComplexifiedRealPlaces (M := M) a = u := Iff.rfl

private noncomputable def signCharacterValue (χ : RayNormQuotient K M m →* ℂˣ) (x : attainableSignSubgroup (M := M) (m := m)) : ℂˣ :=
  χ (rayClassMk (span_nonzero_coprime_of_sub_one_mem (mem_attainableSignSubgroup.mp x.2).choose_spec.1 (mem_attainableSignSubgroup.mp x.2).choose_spec.2.1))

private theorem signCharacterValue_eq_of_rep (χ : RayNormQuotient K M m →* ℂˣ) (x : attainableSignSubgroup (M := M) (m := m)) {a : 𝓞 K} (ha : a ≠ 0)
    (h1 : a - 1 ∈ m) (hs : signsAtComplexifiedRealPlaces (M := M) a = x) : signCharacterValue χ x = χ (rayClassMk (span_nonzero_coprime_of_sub_one_mem ha h1)) := by
  unfold signCharacterValue
  congr 1
  exact principal_class_eq_of_same_signs (mem_attainableSignSubgroup.mp x.2).choose_spec.1 (mem_attainableSignSubgroup.mp x.2).choose_spec.2.1 ha h1
    (positive_iff_of_signs_eq ((mem_attainableSignSubgroup.mp x.2).choose_spec.2.2.trans hs.symm))

private noncomputable def inducedSignCharacter (χ : RayNormQuotient K M m →* ℂˣ) : attainableSignSubgroup (M := M) (m := m) →* ℂˣ where
  toFun := signCharacterValue χ
  map_one' := by
    rw [signCharacterValue_eq_of_rep χ 1 one_ne_zero (by simp) real_signs_one,
      ideal_class_eq_of_eq Ideal.span_singleton_one _ (top_nonzero_coprime m), rayClassMk_one, map_one]
  map_mul' x y := by
    obtain ⟨a, ha, h1, hx⟩ := mem_attainableSignSubgroup.mp x.2
    obtain ⟨b, hb, hBMem7, hy⟩ := mem_attainableSignSubgroup.mp y.2
    rw [signCharacterValue_eq_of_rep χ x ha h1 hx, signCharacterValue_eq_of_rep χ y hb hBMem7 hy,
      signCharacterValue_eq_of_rep χ (x * y) (mul_ne_zero ha hb) (mul_sub_one_mem h1 hBMem7)
        (by rw [real_signs_mul ha hb, hx, hy]; rfl),
      ideal_class_eq_of_eq (Ideal.span_singleton_mul_span_singleton a b).symm _
        (coprime_nonzero_mul (span_nonzero_coprime_of_sub_one_mem ha h1) (span_nonzero_coprime_of_sub_one_mem hb hBMem7)), rayClassMk_eq_of_rel, map_mul]

private theorem inducedSignCharacter_apply (χ : RayNormQuotient K M m →* ℂˣ) (x : attainableSignSubgroup (M := M) (m := m)) : inducedSignCharacter χ x = signCharacterValue χ x := rfl

theorem exists_principal_character_signs (χ : RayNormQuotient K M m →* ℂˣ) :
    ∃ A : Finset {v : InfinitePlace K // v.IsReal}, ∀ (a : 𝓞 K) (ha : a ≠ 0) (h1 : a - 1 ∈ m),
      (χ (rayClassMk (M := M) (span_nonzero_coprime_of_sub_one_mem ha h1)) : ℂ) =
        ∏ v ∈ A, complexSign (embedding_of_isReal v.2 (a : K)) := by
  obtain ⟨A₀, hA₀⟩ := exists_sign_character_product (attainableSignSubgroup (M := M) (m := m)) (inducedSignCharacter χ)
  refine ⟨A₀.map (Function.Embedding.subtype _), fun a ha h1 => ?_⟩
  have hx : signsAtComplexifiedRealPlaces (M := M) a ∈ attainableSignSubgroup (M := M) (m := m) := ⟨a, ha, h1, rfl⟩
  have e := hA₀ ⟨signsAtComplexifiedRealPlaces (M := M) a, hx⟩
  rw [inducedSignCharacter_apply, signCharacterValue_eq_of_rep χ _ ha h1 rfl] at e
  rw [e, Finset.prod_map]
  refine Finset.prod_congr rfl fun v _ => ?_
  simp only [signsAtComplexifiedRealPlaces, Function.Embedding.coe_subtype, complexSign]
  by_cases h : 0 < embedding_of_isReal v.1.2 (a : K)
  · simp [h]
  · simp [h]

end ResidueRing

end RayNormReciprocity

end Deduction2
