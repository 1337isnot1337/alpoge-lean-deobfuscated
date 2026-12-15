/- Reading edition
Combines Hecke analytic continuation with lower and upper bounds for ray norm quotient
sizes to establish principal ideal reciprocity for injective Galois characters.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.R.RayNormQuotientsAndReciprocity
import P.Analytic.F.FrobeniusCharacterProductMultiplicative
import P.Analytic.A.ArtinReciprocityConductorExistence
import P.Analytic.S.SignElementsWithNegativeCharacterValue

namespace Deduction2

namespace RayNormReciprocity

open NumberField NumberField.InfinitePlace

private lemma prod_sub_one_mem_ideal {R ι : Type} [CommRing R] (I : Ideal R) (s : Finset ι) (f : ι → R)
    (h : ∀ i ∈ s, f i - 1 ∈ I) : (∏ i ∈ s, f i) - 1 ∈ I := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx]
    have h1 : f x - 1 ∈ I := h x (Finset.mem_insert_self x s)
    have h2 : (∏ i ∈ s, f i) - 1 ∈ I := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have : f x * ∏ i ∈ s, f i - 1 = f x * ((∏ i ∈ s, f i) - 1) + (f x - 1) := by ring
    rw [this]
    exact I.add_mem (I.mul_mem_left _ h2) h1

private lemma frobenius_product_span_mul_prod (K M : Type) [Field K] [NumberField K] [Field M]
    [NumberField M] [Algebra K M] [IsGalois K M] (ψ : Gal(M/K) →* ℂˣ) {ι : Type} (s : Finset ι)
    (a : 𝓞 K) (b : ι → 𝓞 K) (ha : a ≠ 0) (hb : ∀ i ∈ s, b i ≠ 0) :
    frobeniusCharacterProduct K M ψ (Ideal.span {a * ∏ i ∈ s, b i}) =
      frobeniusCharacterProduct K M ψ (Ideal.span {a}) * ∏ i ∈ s, frobeniusCharacterProduct K M ψ (Ideal.span {b i}) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    have hb' : ∀ i ∈ s, b i ≠ 0 := fun i hi => hb i (Finset.mem_insert_of_mem hi)
    have hbx : b x ≠ 0 := hb x (Finset.mem_insert_self x s)
    have hP : a * ∏ i ∈ s, b i ≠ 0 := mul_ne_zero ha (Finset.prod_ne_zero_iff.mpr hb')
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    have e : a * (b x * ∏ i ∈ s, b i) = (a * ∏ i ∈ s, b i) * b x := by ring
    rw [e, ← Ideal.span_singleton_mul_span_singleton,
      frobeniusCharProd_mul (K := K) (M := M) ψ (by rwa [ne_eq, Ideal.span_singleton_eq_bot])
        (by rwa [ne_eq, Ideal.span_singleton_eq_bot]), ih hb']
    ring

theorem principal_reciprocity_of_injective (hH : heckeAnalyticContinuation) (h₁ : cyclicRayNormLowerBound) (h₂ : rayNormUpperBound) (K M : Type) [Field K]
    [NumberField K] [Field M] [NumberField M] [Algebra K M] [IsGalois K M] (ψ : Gal(M/K) →* ℂˣ)
    (hψ : Function.Injective ψ) : principalIdealReciprocity K M ψ := by
  classical
  obtain ⟨m₁, hm₁, hs₁, hk⟩ := frobChar_eq_one_iff_rayTrivial hH h₁ h₂ ψ hψ
  obtain ⟨m₂, hm₂, hs₂, hn⟩ := exists_sign_element_character_neg_one hH h₁ h₂ ψ hψ
  have hm : m₁ * m₂ ≠ ⊥ := mul_ne_zero hm₁ hm₂
  have hle₁ : m₁ * m₂ ≤ m₁ := Ideal.mul_le_left
  have hle₂ : m₁ * m₂ ≤ m₂ := Ideal.mul_le_right
  refine ⟨m₁ * m₂, hm, ?_, ?_⟩
  · intro p hp
    rw [Ideal.IsPrime.mul_le hp.isPrime, hs₁ p hp, hs₂ p hp, or_self]
  intro a ha0 ha2
  set m := m₁ * m₂ with hmDef
  let E : {v : InfinitePlace K // v.IsReal} → 𝓞 K → ℝ := fun v x => embedding_of_isReal v.2 (x : K)
  have hEMul : ∀ v x y, E v (x * y) = E v x * E v y := fun v x y => by
    simp only [E]
    push_cast
    exact map_mul _ _ _
  have hRealPlaceProd : ∀ v (s : Finset {v : InfinitePlace K // v.IsReal}) (f : _ → 𝓞 K),
      E v (∏ i ∈ s, f i) = ∏ i ∈ s, E v (f i) := fun v s f => by
    induction s using Finset.induction_on with
    | empty => simp [E]
    | insert x s hx ih => rw [Finset.prod_insert hx, Finset.prod_insert hx, hEMul, ih]
  have Ene : ∀ v x, x ≠ 0 → E v x ≠ 0 := fun v x hx => by
    simp only [E, ne_eq, map_eq_zero, RingOfIntegers.coe_eq_zero_iff]
    exact hx
  let realWitness : {v : InfinitePlace K // v.IsReal} → 𝓞 K := fun v =>
    if hWitness : v ∈ complexifiedRealPlaces K M then (hn m hm hle₂ v hWitness).choose else 1
  have hb : ∀ v ∈ complexifiedRealPlaces K M, realWitness v ≠ 0 ∧ realWitness v - 1 ∈ m ∧ E v (realWitness v) < 0 ∧
      (∀ w ∈ complexifiedRealPlaces K M, w ≠ v → 0 < E w (realWitness v)) ∧
      frobeniusCharacterProduct K M ψ (Ideal.span {realWitness v}) = -1 := fun v hWitness => by
    simp only [realWitness, dite_eq_left, hWitness]
    exact (hn m hm hle₂ v hWitness).choose_spec
  let N := (complexifiedRealPlaces K M).filter fun v => ¬ 0 < E v a
  have hNSub : ∀ v ∈ N, v ∈ complexifiedRealPlaces K M := fun v hWitness => (Finset.mem_filter.mp hWitness).1
  let c := a * ∏ v ∈ N, realWitness v
  have hc0 : c ≠ 0 := mul_ne_zero ha0 (Finset.prod_ne_zero_iff.mpr fun v hWitness => (hb v (hNSub v hWitness)).1)
  have hc1 : c - 1 ∈ m := by
    have hP := prod_sub_one_mem_ideal m N realWitness fun v hWitness => (hb v (hNSub v hWitness)).2.1
    have : c - 1 = a * ((∏ v ∈ N, realWitness v) - 1) + (a - 1) := by simp only [c]; ring
    rw [this]
    exact m.add_mem (m.mul_mem_left _ hP) ha2
  have hcpos : ∀ w ∈ complexifiedRealPlaces K M, 0 < E w c := by
    intro w hw
    simp only [c, hEMul, hRealPlaceProd]
    by_cases hNotMem27 : w ∈ N
    · have haw : E w a < 0 := by
        have h1 : ¬ 0 < E w a := (Finset.mem_filter.mp hNotMem27).2
        exact lt_of_le_of_ne (not_lt.mp h1) (Ene w a ha0)
      rw [← Finset.mul_prod_erase N _ hNotMem27, ← mul_assoc]
      refine mul_pos (mul_pos_of_neg_of_neg haw (hb w hw).2.2.1) (Finset.prod_pos fun v hWitness => ?_)
      have hvw : v ≠ w := Finset.ne_of_mem_erase hWitness
      exact (hb v (hNSub v (Finset.mem_of_mem_erase hWitness))).2.2.2.1 w hw (Ne.symm hvw)
    · have haw : 0 < E w a := by
        by_contra h
        exact hNotMem27 (Finset.mem_filter.mpr ⟨hw, h⟩)
      refine mul_pos haw (Finset.prod_pos fun v hWitness => ?_)
      have hvw : w ≠ v := fun h => hNotMem27 (h ▸ hWitness)
      exact (hb v (hNSub v hWitness)).2.2.2.1 w hw hvw
  have hOneAdmissible : satisfiesRayCondition K M m 1 := ⟨one_ne_zero, by simp, fun v _ => by simp⟩
  have hcAdmissible : satisfiesRayCondition K M m c := ⟨hc0, hc1, fun v hWitness => hcpos v hWitness⟩
  have htop : (⊤ : Ideal (𝓞 M)) ≠ ⊥ := top_ne_bot
  have hTopCoprime : IsCoprime (⊤ : Ideal (𝓞 M)) (m.map (algebraMap (𝓞 K) (𝓞 M))) := by
    rw [← Ideal.one_eq_top]
    exact isCoprime_one_left
  have hrel : rayNormRelation K M m (Ideal.span {c}) ⊤ := by
    refine ⟨1, c, ⊤, ⊤, hOneAdmissible, hcAdmissible, htop, htop, hTopCoprime, hTopCoprime, ?_⟩
    rw [Ideal.span_singleton_one, ← Ideal.one_eq_top, one_mul, mul_one, mul_comm]
  have hSpanNeBot : Ideal.span {c} ≠ ⊥ := by rwa [ne_eq, Ideal.span_singleton_eq_bot]
  have hcop : IsCoprime (Ideal.span {c}) m := by
    rw [Ideal.isCoprime_iff_sup_eq, Ideal.eq_top_iff_one]
    have : (1 : 𝓞 K) = c - (c - 1) := by ring
    rw [this]
    exact Submodule.sub_mem _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self c))
      (Ideal.mem_sup_right hc1)
  have hCharOne : frobeniusCharacterProduct K M ψ (Ideal.span {c}) = 1 := (hk m hm hle₁ _ hSpanNeBot hcop).mpr hrel
  have hsplit : frobeniusCharacterProduct K M ψ (Ideal.span {c}) =
      frobeniusCharacterProduct K M ψ (Ideal.span {a}) * (-1) ^ N.card := by
    rw [frobenius_product_span_mul_prod K M ψ N a realWitness ha0 fun v hWitness => (hb v (hNSub v hWitness)).1,
      Finset.prod_congr rfl fun v hWitness => (hb v (hNSub v hWitness)).2.2.2.2, Finset.prod_const]
  have hrhs : ∏ v ∈ complexifiedRealPlaces K M, complexSign (embedding_of_isReal v.2 (a : K)) = (-1) ^ N.card := by
    simp only [complexSign]
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  have hss : ((-1 : ℂ) ^ N.card) * (-1) ^ N.card = 1 := by
    rw [← mul_pow]; norm_num
  rw [hrhs]
  calc frobeniusCharacterProduct K M ψ (Ideal.span {a})
      = frobeniusCharacterProduct K M ψ (Ideal.span {a}) * ((-1) ^ N.card * (-1) ^ N.card) := by rw [hss, mul_one]
    _ = (frobeniusCharacterProduct K M ψ (Ideal.span {a}) * (-1) ^ N.card) * (-1) ^ N.card := by ring
    _ = (-1) ^ N.card := by rw [← hsplit, hCharOne, one_mul]

end RayNormReciprocity

end Deduction2
