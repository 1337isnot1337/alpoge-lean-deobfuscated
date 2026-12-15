/- Reading edition
Builds from a specialisation of generators a subring of fractions with nonvanishing
specialised denominators and a ring map evaluating them, producing a point whose field
closure is everything.
-/

import P.Arithmetic.E.ExplicitGrowthAndCutoffReductions

noncomputable section
namespace ArithmeticCore.EffectiveTranscendence
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta

namespace SpecialisationPointExists

variable {K F ι : Type} [Field K] [CharZero K] [Field F] [CharZero F] (x : ι → K) (y : ι → F)

theorem aeval_ne_zero_of_specialises2 {x : ι → K} {y : ι → F} (hxy : Specialises2 x y) {q : MvPolynomial ι ℤ}
    (hq : aeval y q ≠ 0) : aeval x q ≠ 0 := fun h => hq (hxy q h)

def specializationSubring (hxy : Specialises2 x y) : Subring K where
  carrier := {f | ∃ p q : MvPolynomial ι ℤ, aeval y q ≠ 0 ∧ f = aeval x p / aeval x q}
  one_mem' := ⟨1, 1, by simp, by simp⟩
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨p, q, hq, rfl⟩ ⟨p', q', hq', rfl⟩
    exact ⟨p * p', q * q', by rw [map_mul]; exact mul_ne_zero hq hq',
      by rw [map_mul, map_mul, mul_div_mul_comm]⟩
  add_mem' := by
    rintro _ _ ⟨p, q, hq, rfl⟩ ⟨p', q', hq', rfl⟩
    refine ⟨p * q' + q * p', q * q', by rw [map_mul]; exact mul_ne_zero hq hq', ?_⟩
    rw [div_add_div _ _ (aeval_ne_zero_of_specialises2 hxy hq) (aeval_ne_zero_of_specialises2 hxy hq')]
    simp only [map_add, map_mul]
  neg_mem' := by
    rintro _ ⟨p, q, hq, rfl⟩
    exact ⟨-p, q, hq, by rw [map_neg, neg_div]⟩

open Classical in
def value2 (f : K) : F :=
  if h : ∃ p q : MvPolynomial ι ℤ, aeval y q ≠ 0 ∧ f = aeval x p / aeval x q then
    aeval y h.choose / aeval y h.choose_spec.choose else 0

theorem value_div_aeval {x : ι → K} {y : ι → F} (hxy : Specialises2 x y) {p q : MvPolynomial ι ℤ}
    (hq : aeval y q ≠ 0) : value2 x y (aeval x p / aeval x q) = aeval y p / aeval y q := by
  have h : ∃ p' q' : MvPolynomial ι ℤ, aeval y q' ≠ 0 ∧ aeval x p / aeval x q = aeval x p' / aeval x q' :=
    ⟨p, q, hq, rfl⟩
  unfold value2
  rw [dif_pos h]
  obtain ⟨hq', he⟩ := h.choose_spec.choose_spec
  set p' := h.choose
  set q' := h.choose_spec.choose
  rw [div_eq_div_iff (aeval_ne_zero_of_specialises2 hxy hq) (aeval_ne_zero_of_specialises2 hxy hq')] at he
  have h0 : aeval y (p * q' - p' * q) = 0 := hxy _ (by rw [map_sub, map_mul, map_mul, he, sub_self])
  rw [map_sub, map_mul, map_mul, sub_eq_zero] at h0
  rw [div_eq_div_iff hq' hq]
  exact h0.symm

def specializationHom2 (hxy : Specialises2 x y) : specializationSubring x y hxy →+* F where
  toFun f := value2 x y f
  map_one' := by
    have h := value_div_aeval (p := 1) (q := 1) hxy (by simp)
    simpa using h
  map_zero' := by
    have h := value_div_aeval (p := 0) (q := 1) hxy (by simp)
    simpa using h
  map_mul' := by
    rintro ⟨_, p, q, hq, rfl⟩ ⟨_, p', q', hq', rfl⟩
    have hqScale : aeval y (q * q') ≠ 0 := by rw [map_mul]; exact mul_ne_zero hq hq'
    change value2 x y (aeval x p / aeval x q * (aeval x p' / aeval x q')) =
      value2 x y (aeval x p / aeval x q) * value2 x y (aeval x p' / aeval x q')
    rw [← mul_div_mul_comm, ← map_mul, ← map_mul, value_div_aeval hxy hqScale, value_div_aeval hxy hq, value_div_aeval hxy hq',
      map_mul, map_mul, mul_div_mul_comm]
  map_add' := by
    rintro ⟨_, p, q, hq, rfl⟩ ⟨_, p', q', hq', rfl⟩
    have hqScale : aeval y (q * q') ≠ 0 := by rw [map_mul]; exact mul_ne_zero hq hq'
    change value2 x y (aeval x p / aeval x q + aeval x p' / aeval x q') =
      value2 x y (aeval x p / aeval x q) + value2 x y (aeval x p' / aeval x q')
    rw [div_add_div _ _ (aeval_ne_zero_of_specialises2 hxy hq) (aeval_ne_zero_of_specialises2 hxy hq'), ← map_mul, ← map_mul, ← map_mul,
      ← map_add, value_div_aeval hxy hqScale, value_div_aeval hxy hq, value_div_aeval hxy hq', div_add_div _ _ hq hq', map_add,
      map_mul, map_mul, map_mul]

def trivialAbelianVariety (hxy : Specialises2 x y) : RationalPoint2 K F := ⟨specializationSubring x y hxy, specializationHom2 x y hxy⟩

theorem val_aeval_div_eq {x : ι → K} {y : ι → F} (hxy : Specialises2 x y) {p q : MvPolynomial ι ℤ}
    (hq : aeval y q ≠ 0) : (trivialAbelianVariety x y hxy).val (aeval x p / aeval x q) = aeval y p / aeval y q := by
  have hmem : aeval x p / aeval x q ∈ (trivialAbelianVariety x y hxy).A := ⟨p, q, hq, rfl⟩
  rw [RationalPoint2.val, dif_pos hmem]
  exact value_div_aeval hxy hq

theorem closure_representable_eq_top {x : ι → K} {y : ι → F} (hx : gen x = ⊤) (hxy : Specialises2 x y) :
    Subfield.closure ((trivialAbelianVariety x y hxy).A : Set K) = ⊤ := by
  set S := Subfield.closure ((trivialAbelianVariety x y hxy).A : Set K)
  let L : IntermediateField ℚ K := S.toIntermediateField fun q => by
    rw [eq_ratCast]
    exact SubfieldClass.ratCast_mem S q
  have hL : gen x ≤ L := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨b, rfl⟩
    refine Subfield.subset_closure ⟨X b, 1, by simp, by simp⟩
  rw [hx] at hL
  exact eq_top_iff.2 fun f _ => hL (IntermediateField.mem_top (x := f))

end SpecialisationPointExists

open SpecialisationPointExists in
theorem specialisation_point_exists : SpecialisationPointExists := by
  intro K F ι _ _ _ _ x y hx hxy
  refine ⟨trivialAbelianVariety x y hxy, fun b => ⟨X b, 1, by simp, by simp⟩, ?_, ?_, closure_representable_eq_top hx hxy⟩
  · funext b
    have h := val_aeval_div_eq (p := X b) (q := 1) hxy (by simp)
    simpa using h
  · rintro _ ⟨p, q, hq, rfl⟩ hWitness
    rw [val_aeval_div_eq hxy hq] at hWitness
    have hp : aeval y p ≠ 0 := fun h => hWitness (by rw [h, zero_div])
    exact ⟨q, p, hp, by rw [inv_div]⟩

end ArithmeticCore.EffectiveTranscendence
