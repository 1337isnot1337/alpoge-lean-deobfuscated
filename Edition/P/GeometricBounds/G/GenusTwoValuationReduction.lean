/- Reading edition
Analyzes Laurent-series valuations on a function field of y² equal to a sextic in x,
computing orders of an explicit function at specific places and assembling the main
reduction theorem.
-/

import P.GeometricBounds.C.CurveArithmeticStatementsAndAssembly

noncomputable section

namespace ArithmeticCore.MilnorWood2.Algebra3

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open ArithmeticCore.MilnorWood2.Field ArithmeticCore.MilnorWood2.Genus2

namespace SexticReduction

variable {κ K : Type} [Field κ] [Field K] [Algebra κ K]


lemma order_map_inv3 (j : K →ₐ[κ] κ⸨X⸩) {z : K} (hz : z ≠ 0) : (j z⁻¹).order = -(j z).order := by
  have h1 : j z ≠ 0 := (map_ne_zero j).mpr hz
  have h2 : j z⁻¹ ≠ 0 := (map_ne_zero j).mpr (inv_ne_zero hz)
  have := HahnSeries.order_mul h1 h2
  rw [← map_mul, mul_inv_cancel₀ hz, map_one, HahnSeries.order_one] at this
  omega

def ring (j : K →ₐ[κ] κ⸨X⸩) : ValuationSubring K where
  carrier := {z | 0 ≤ (j z).order}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_mul] at *
    rcases eq_or_ne (j a) 0 with h1 | h1
    · simp [h1]
    rcases eq_or_ne (j b) 0 with h2 | h2
    · simp [h2]
    rw [HahnSeries.order_mul h1 h2]; omega
  one_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_add] at *
    rcases eq_or_ne (j a + j b) 0 with h | h
    · simp [h]
    exact le_trans (le_min ha hb) (HahnSeries.min_order_le_order_add h)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa [HahnSeries.order_neg] using ha
  mem_or_inv_mem' z := by
    rcases eq_or_ne z 0 with rfl | hz
    · left; simp
    show 0 ≤ (j z).order ∨ 0 ≤ (j z⁻¹).order
    rw [order_map_inv3 j hz]; omega

lemma mem_ring_iff_order_nonneg {j : K →ₐ[κ] κ⸨X⸩} {z : K} : z ∈ ring j ↔ 0 ≤ (j z).order := Iff.rfl

lemma algebraMap_laurent_eq_C4 (c : κ) : algebraMap κ κ⸨X⸩ c = HahnSeries.C c := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply, HahnSeries.ofPowerSeries_C]

lemma algebraMap_mem_ring (j : K →ₐ[κ] κ⸨X⸩) (c : κ) : algebraMap κ K c ∈ ring j := by
  rw [mem_ring_iff_order_nonneg, AlgHom.commutes, algebraMap_laurent_eq_C4]
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  rw [HahnSeries.order_C]

lemma valuation_lt_one_iff_inv_not_mem4 (P : ValuationSubring K) {z : K} (hz : z ≠ 0) : P.valuation z < 1 ↔ z⁻¹ ∉ P := by
  rw [← P.valuation_le_one_iff, map_inv₀, not_le,
    one_lt_inv₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hz))]

lemma valuation_lt_one_iff_order_pos3 {j : K →ₐ[κ] κ⸨X⸩} {z : K} (hz : z ≠ 0) :
    (ring j).valuation z < 1 ↔ 0 < (j z).order := by
  rw [valuation_lt_one_iff_inv_not_mem4 _ hz, mem_ring_iff_order_nonneg, order_map_inv3 j hz]; omega

lemma order_eq_zero_of_valuation_eq_one3 {j : K →ₐ[κ] κ⸨X⸩} {z : K} (h : (ring j).valuation z = 1) : (j z).order = 0 := by
  have hz : z ≠ 0 := by rintro rfl; simp at h
  have h1 : z ∈ ring j := (ring j).mem_of_valuation_le_one _ h.le
  have h2 : z⁻¹ ∈ ring j := (ring j).mem_of_valuation_le_one _ (by rw [map_inv₀, h, inv_one])
  rw [mem_ring_iff_order_nonneg] at h1 h2; rw [order_map_inv3 j hz] at h2; omega

lemma coeff_zero_eq_zero_of_valuation_lt_one {j : K →ₐ[κ] κ⸨X⸩} {z : K} (h : (ring j).valuation z < 1) : (j z).coeff 0 = 0 := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  exact HahnSeries.coeff_eq_zero_of_lt_order ((valuation_lt_one_iff_order_pos3 hz).mp h)

lemma valuation_x_sub_lt_one {j : K →ₐ[κ] κ⸨X⸩} {x y : K} {a b : κ} (hj : IsLocalExpansionAt j x y a b) :
    (ring j).valuation (x - algebraMap κ K a) < 1 := by
  have : j (x - algebraMap κ K a) = HahnSeries.single 1 1 := by
    rw [map_sub, hj.1, AlgHom.commutes]; ring
  have hz : x - algebraMap κ K a ≠ 0 := by
    intro h; rw [h, map_zero] at this
    exact one_ne_zero (HahnSeries.single_eq_zero_iff.mp this.symm)
  rw [valuation_lt_one_iff_order_pos3 hz, this, HahnSeries.order_single one_ne_zero]; norm_num

lemma valuation_y_sub_lt_one {j : K →ₐ[κ] κ⸨X⸩} {x y : K} {a b : κ} (hj : IsLocalExpansionAt j x y a b) :
    (ring j).valuation (y - algebraMap κ K b) < 1 := by
  rcases eq_or_ne (y - algebraMap κ K b) 0 with h | hz
  · rw [h, map_zero]; exact zero_lt_one
  rw [valuation_lt_one_iff_order_pos3 hz]
  have hm : 0 ≤ (j (y - algebraMap κ K b)).order :=
    sub_mem (mem_ring_iff_order_nonneg.mpr hj.2.1.ge) (algebraMap_mem_ring j b)
  have hc : (j (y - algebraMap κ K b)).coeff 0 = 0 := by
    rw [map_sub, AlgHom.commutes, algebraMap_laurent_eq_C4, HahnSeries.coeff_sub, hj.2.2.1, HahnSeries.C_apply,
      HahnSeries.coeff_single_same, sub_self]
  have hNonzero : j (y - algebraMap κ K b) ≠ 0 := (map_ne_zero j).mpr hz
  rcases hm.lt_or_eq with h | h
  · exact h
  · exfalso; apply hNonzero; rw [← HahnSeries.coeff_order_eq_zero, ← h]; exact hc


section
variable {P : ValuationSubring K}

lemma valuation_le_one_of_mem2 {z : K} (h : z ∈ P) : P.valuation z ≤ 1 := (P.valuation_le_one_iff _).mpr h

lemma valuation_algebraMap_eq_one (hκ : ∀ a, algebraMap κ K a ∈ P) {c : κ} (hc : c ≠ 0) :
    P.valuation (algebraMap κ K c) = 1 := by
  apply le_antisymm (valuation_le_one_of_mem2 (hκ c))
  have h := valuation_le_one_of_mem2 (hκ c⁻¹)
  rw [map_inv₀, map_inv₀] at h
  have hNonzero : P.valuation (algebraMap κ K c) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr hc)
  exact (inv_le_one₀ (zero_lt_iff.mpr hNonzero)).mp h

lemma valuation_eq_one_of_near_unit (hκ : ∀ a, algebraMap κ K a ∈ P) {z : K} {c : κ} (hc : c ≠ 0)
    (h : P.valuation (z - algebraMap κ K c) < 1) : P.valuation z = 1 := by
  rw [Valuation.map_eq_of_sub_lt _ (h.trans_eq (valuation_algebraMap_eq_one hκ hc).symm), valuation_algebraMap_eq_one hκ hc]

lemma valuation_mul_lt_one2 {a A : K} (ha : P.valuation a < 1) (hA : A ∈ P) : P.valuation (a * A) < 1 := by
  rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' (valuation_le_one_of_mem2 hA)) ha

lemma mem_of_sq_mem2 {s : K} (h : s ^ 2 ∈ P) : s ∈ P := by
  rcases P.mem_or_inv_mem s with hs | hs
  · exact hs
  rcases eq_or_ne s 0 with rfl | h0
  · exact P.zero_mem
  have : s = s ^ 2 * s⁻¹ := by field_simp
  rw [this]; exact mul_mem h hs

lemma valuation_sub_or_add_lt_one {s b : K} (h : P.valuation (s ^ 2 - b ^ 2) < 1) (hs : s ∈ P) (hb : b ∈ P) :
    P.valuation (s - b) < 1 ∨ P.valuation (s + b) < 1 := by
  rw [show s ^ 2 - b ^ 2 = (s - b) * (s + b) by ring, map_mul] at h
  by_contra hc
  simp only [not_or, not_lt] at hc
  have h1 : P.valuation (s - b) = 1 := le_antisymm (valuation_le_one_of_mem2 (sub_mem hs hb)) hc.1
  have h2 : P.valuation (s + b) = 1 := le_antisymm (valuation_le_one_of_mem2 (add_mem hs hb)) hc.2
  rw [h1, h2, one_mul] at h; exact lt_irrefl _ h

lemma aeval_mem_of_mem5 (hκ : ∀ a, algebraMap κ K a ∈ P) {z : K} (hz : z ∈ P) (p : κ[X]) :
    aeval z p ∈ P := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n c => rw [aeval_monomial]; exact mul_mem (hκ c) (pow_mem hz n)

lemma valuation_aeval_sub_lt_one2 (hκ : ∀ a, algebraMap κ K a ∈ P) {z : K} {a : κ} (hzMem29 : z ∈ P)
    (hz : P.valuation (z - algebraMap κ K a) < 1) (p : κ[X]) :
    P.valuation (aeval z p - algebraMap κ K (p.eval a)) < 1 := by
  obtain ⟨r, hr⟩ := Polynomial.X_sub_C_dvd_sub_C_eval (a := a) (p := p)
  have h := congrArg (aeval z) hr
  simp only [map_sub, map_mul, aeval_C, aeval_X] at h
  rw [h]; exact valuation_mul_lt_one2 hz (aeval_mem_of_mem5 hκ hzMem29 r)

lemma sqrt_mem_and_near_root (hκ : ∀ a, algebraMap κ K a ∈ P) {z s : K} {a b : κ} {p : κ[X]} (hzMem29 : z ∈ P)
    (hz : P.valuation (z - algebraMap κ K a) < 1) (hs : s ^ 2 = aeval z p) (hb : b ^ 2 = p.eval a) :
    s ∈ P ∧ (P.valuation (s - algebraMap κ K b) < 1 ∨ P.valuation (s + algebraMap κ K b) < 1) := by
  have hsP : s ∈ P := mem_of_sq_mem2 (hs ▸ aeval_mem_of_mem5 hκ hzMem29 p)
  refine ⟨hsP, valuation_sub_or_add_lt_one ?_ hsP (hκ b)⟩
  rw [← map_pow, hb, hs]; exact valuation_aeval_sub_lt_one2 hκ hzMem29 hz p

lemma valuation_aeval_sub_lt_one (hκ : ∀ a, algebraMap κ K a ∈ P) {z s : K} {a b : κ} (hzMem29 : z ∈ P) (hsP : s ∈ P)
    (hz : P.valuation (z - algebraMap κ K a) < 1) (hs : P.valuation (s - algebraMap κ K b) < 1)
    (p q : κ[X]) :
    P.valuation (aeval z p + aeval z q * s - algebraMap κ K (p.eval a + q.eval a * b)) < 1 := by
  have : aeval z p + aeval z q * s - algebraMap κ K (p.eval a + q.eval a * b) =
      (aeval z p - algebraMap κ K (p.eval a)) + ((aeval z q - algebraMap κ K (q.eval a)) * s +
        (s - algebraMap κ K b) * algebraMap κ K (q.eval a)) := by
    simp only [map_add, map_mul]; ring
  rw [this]
  exact Valuation.map_add_lt _ (valuation_aeval_sub_lt_one2 hκ hzMem29 hz p)
    (Valuation.map_add_lt _ (valuation_mul_lt_one2 (valuation_aeval_sub_lt_one2 hκ hzMem29 hz q) hsP) (valuation_mul_lt_one2 hs (hκ _)))

end


def numeratorPoly (t : κ) : κ[X] := C (5 * t ^ 2 - 6 * t + 5) * X ^ 4 - C (18 * t ^ 2 - 12 * t + 2) * X ^ 3 +
  C (27 * t ^ 2 - 18 * t + 3) * X ^ 2 - C (20 * t ^ 2 - 12 * t) * X + C (6 * t ^ 2)

def linearTerm (t : κ) : κ[X] := C (2 * t - 2) * X - C (2 * t)

def reversedNumeratorPoly (t : κ) : κ[X] := C (5 * t ^ 2 - 6 * t + 5) - C (18 * t ^ 2 - 12 * t + 2) * X +
  C (27 * t ^ 2 - 18 * t + 3) * X ^ 2 - C (20 * t ^ 2 - 12 * t) * X ^ 3 + C (6 * t ^ 2) * X ^ 4

def pairedTerm2 (t : κ) : κ[X] := C (2 * t - 2) - C (2 * t) * X

abbrev embedNumerator2 (t : κ) (x y : K) : K := aeval x (numeratorPoly t) + aeval x (-linearTerm t) * y

abbrev conjNumerator (t : κ) (x y : K) : K := aeval x (numeratorPoly t) + aeval x (linearTerm t) * y

lemma aeval_sextic_factor (t : κ) (x : K) : aeval x (sexticFamily t) = (4 * x ^ 2 - 4 * x + 3) *
    (algebraMap κ K t * (x - 1) ^ 2 + x * (x + 2)) *
      (algebraMap κ K t * ((x - 1) * (x - 3)) + x ^ 2) := by
  simp only [sexticFamily, map_mul, map_add, map_sub, map_pow, aeval_X, aeval_C, map_ofNat, map_one]

lemma sextic_expand (t : κ) : sexticFamily t = C (4 * t ^ 2 + 8 * t + 4) * X ^ 6 +
    C (-28 * t ^ 2 - 24 * t + 4) * X ^ 5 + C (75 * t ^ 2 + 6 * t - 5) * X ^ 4 +
    C (-106 * t ^ 2 + 28 * t + 6) * X ^ 3 + C (88 * t ^ 2 - 36 * t) * X ^ 2 +
    C (-42 * t ^ 2 + 18 * t) * X + C (9 * t ^ 2) := by
  simp only [sexticFamily, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]; ring

lemma sextic_leading_coeff (t : κ) : (sexticFamily t).coeff 6 = 4 * (t + 1) ^ 2 := by
  rw [sextic_expand]
  simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
  norm_num; ring

lemma embed_eq_numerator_div (t : κ) (x y : K) :
    quarticRationalFunction (algebraMap κ K t) x y = embedNumerator2 t x y / ((algebraMap κ K t - 3) ^ 2 * x ^ 4) := by
  simp only [quarticRationalFunction, embedNumerator2, numeratorPoly, linearTerm, map_add, map_sub, map_mul, map_neg, map_pow, aeval_C, aeval_X,
    map_ofNat]
  ring

lemma numerator_mul_conj_eq (t : κ) (x y : K) (hy : y ^ 2 = aeval x (sexticFamily t)) :
    embedNumerator2 t x y * conjNumerator t x y = (algebraMap κ K t - 3) ^ 2 * (3 * algebraMap κ K t - 1) ^ 2 * x ^ 4 *
      (x - 1) ^ 4 := by
  rw [aeval_sextic_factor] at hy
  simp only [embedNumerator2, conjNumerator, numeratorPoly, linearTerm, map_add, map_sub, map_mul, map_neg, map_pow, aeval_C, aeval_X,
    map_ofNat]
  linear_combination (-((2 * algebraMap κ K t - 2) * x - 2 * algebraMap κ K t) ^ 2) * hy

lemma embed_mul_sq_eq_inverted_aeval (t : κ) (x y : K) (hx : x ≠ 0) (ht : algebraMap κ K t - 3 ≠ 0) :
    quarticRationalFunction (algebraMap κ K t) x y * (algebraMap κ K t - 3) ^ 2 =
      aeval x⁻¹ (reversedNumeratorPoly t) + aeval x⁻¹ (-pairedTerm2 t) * (y / x ^ 3) := by
  rw [embed_eq_numerator_div]
  simp only [embedNumerator2, numeratorPoly, linearTerm, reversedNumeratorPoly, pairedTerm2, map_add, map_sub, map_mul, map_neg, map_pow, aeval_C, aeval_X,
    map_ofNat]
  field_simp
  try ring

lemma twelve_ne_zero (hSixNeZero : (6 : κ) ≠ 0) (h2 : (2 : κ) ≠ 0) : (12 : κ) ≠ 0 := by
  have : (12 : κ) = 2 * 6 := by norm_num
  rw [this]; exact mul_ne_zero h2 hSixNeZero

lemma eval_zero_combination_eq (t : κ) : (numeratorPoly t).eval 0 + (-linearTerm t).eval 0 * (3 * t) = 12 * t ^ 2 := by
  simp [numeratorPoly, linearTerm]; ring
lemma e2 (t : κ) : (numeratorPoly t).eval 0 + (linearTerm t).eval 0 * -(3 * t) = 12 * t ^ 2 := by
  simp [numeratorPoly, linearTerm]; ring
lemma eval_one_combination_three (t : κ) : (numeratorPoly t).eval 1 + (-linearTerm t).eval 1 * 3 = 12 := by
  simp [numeratorPoly, linearTerm]; ring
lemma eval_one_combination_neg_three (t : κ) : (numeratorPoly t).eval 1 + (linearTerm t).eval 1 * -3 = 12 := by
  simp [numeratorPoly, linearTerm]; ring
lemma reversed_eval_zero_plus_eq (t : κ) : (reversedNumeratorPoly t).eval 0 + (-pairedTerm2 t).eval 0 * (2 * (t + 1)) = (t - 3) ^ 2 := by
  simp [reversedNumeratorPoly, pairedTerm2]; ring
lemma reversed_eval_zero_minus_eq (t : κ) : (reversedNumeratorPoly t).eval 0 + (-pairedTerm2 t).eval 0 * -(2 * (t + 1)) = (3 * t - 1) ^ 2 := by
  simp [reversedNumeratorPoly, pairedTerm2]; ring


lemma order_map_mul3 (j : K →ₐ[κ] κ⸨X⸩) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    (j (a * b)).order = (j a).order + (j b).order := by
  rw [map_mul]; exact HahnSeries.order_mul ((map_ne_zero j).mpr ha) ((map_ne_zero j).mpr hb)

lemma order_map_pow3 (j : K →ₐ[κ] κ⸨X⸩) (a : K) (n : ℕ) : (j (a ^ n)).order = n • (j a).order := by
  rw [map_pow, HahnSeries.order_pow]

lemma order_map_algebraMap2 (j : K →ₐ[κ] κ⸨X⸩) (c : κ) : (j (algebraMap κ K c)).order = 0 := by
  rw [AlgHom.commutes, algebraMap_laurent_eq_C4, HahnSeries.order_C]

lemma order_x_sub_eq_one {j : K →ₐ[κ] κ⸨X⸩} {x y : K} {a b : κ} (hj : IsLocalExpansionAt j x y a b) :
    (j (x - algebraMap κ K a)).order = 1 := by
  rw [map_sub, hj.1, AlgHom.commutes, add_sub_cancel_left, HahnSeries.order_single one_ne_zero]

lemma valuation_lt_one_of_coeff_zero {j : K →ₐ[κ] κ⸨X⸩} {z : K} (h0 : 0 ≤ (j z).order) (hc : (j z).coeff 0 = 0) :
    (ring j).valuation z < 1 := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [map_zero]; exact zero_lt_one
  rw [valuation_lt_one_iff_order_pos3 hz]
  rcases h0.lt_or_eq with h | h
  · exact h
  · exfalso; apply (map_ne_zero j).mpr hz; rw [← HahnSeries.coeff_order_eq_zero, ← h]; exact hc

lemma mem_of_order_nonneg (j : K →ₐ[κ] κ⸨X⸩) (V : ValuationSubring K) (hκ : ∀ a, algebraMap κ K a ∈ V)
    (hV : ∀ z ∈ V, 0 ≤ (j z).order) {z : K} (hz : 0 ≤ (j z).order) : z ∈ V := by
  by_contra hzV
  have hzNeZero : z ≠ 0 := fun h => hzV (h ▸ V.zero_mem)
  have hw : z⁻¹ ∈ V := (V.mem_or_inv_mem z).resolve_left hzV
  have hw1 : V.valuation z⁻¹ < 1 := by rw [valuation_lt_one_iff_inv_not_mem4 V (inv_ne_zero hzNeZero), inv_inv]; exact hzV
  have hOrderInvZero : (j z⁻¹).order = 0 := by
    have := hV _ hw; rw [order_map_inv3 j hzNeZero] at this ⊢; omega
  have hc0 : (j z⁻¹).coeff 0 ≠ 0 := by
    rw [← hOrderInvZero]; exact fun h =>
      ((map_ne_zero j).mpr (inv_ne_zero hzNeZero)) (HahnSeries.coeff_order_eq_zero.mp h)
  set c := (j z⁻¹).coeff 0 with hc
  have he1 : V.valuation (z⁻¹ - algebraMap κ K c) = 1 :=
    valuation_eq_one_of_near_unit hκ (neg_ne_zero.mpr hc0) (by rwa [map_neg, sub_neg_eq_add, sub_add_cancel])
  have he0 : z⁻¹ - algebraMap κ K c ≠ 0 := by
    intro h; rw [h, map_zero] at he1; exact zero_ne_one he1
  have hinv : (z⁻¹ - algebraMap κ K c)⁻¹ ∈ V :=
    V.mem_of_valuation_le_one _ (by rw [map_inv₀, he1, inv_one])
  have h1 := hV _ hinv
  rw [order_map_inv3 j he0] at h1
  have hm : 0 ≤ (j (z⁻¹ - algebraMap κ K c)).order :=
    sub_mem (show z⁻¹ ∈ ring j from hOrderInvZero.ge) (algebraMap_mem_ring j c)
  have hcc : (j (z⁻¹ - algebraMap κ K c)).coeff 0 = 0 := by
    rw [map_sub, AlgHom.commutes, algebraMap_laurent_eq_C4, HahnSeries.coeff_sub, ← hc, HahnSeries.C_apply,
      HahnSeries.coeff_single_same, sub_self]
  have h2 := (valuation_lt_one_iff_order_pos3 he0).mp (valuation_lt_one_of_coeff_zero hm hcc)
  omega


lemma function_eq_conjugate_div (t : κ) (x y : K) (hy : y ^ 2 = aeval x (sexticFamily t))
    (hT : algebraMap κ K t - 3 ≠ 0) (hx : x ≠ 0) (hc : conjNumerator t x y ≠ 0) :
    quarticRationalFunction (algebraMap κ K t) x y = (3 * algebraMap κ K t - 1) ^ 2 * (x - 1) ^ 4 / conjNumerator t x y := by
  rw [embed_eq_numerator_div, div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 hT) (pow_ne_zero 4 hx)) hc]
  linear_combination numerator_mul_conj_eq t x y hy

lemma embed_mem_and_inv_mem (t : κ) (x y : K) (P : ValuationSubring K) (hκ : ∀ a, algebraMap κ K a ∈ P)
    (hSixNeZero : (6 : κ) ≠ 0) (h2 : (2 : κ) ≠ 0) (htNeZero5 : t ≠ 0) (hThreeTSubOneNe : 3 * t - 1 ≠ 0)
    (htSubThreeNe : t - 3 ≠ 0) (hx0 : x ≠ 0) (hx1 : x - 1 ≠ 0) (hy : y ^ 2 = aeval x (sexticFamily t))
    (hw : (y / x ^ 3) ^ 2 = aeval x⁻¹ (reflect 6 (sexticFamily t)))
    (hi : P.valuation (x - algebraMap κ K 1) < 1 → P.valuation (y - algebraMap κ K (-3)) < 1 →
      False)
    (hj : P.valuation (x - algebraMap κ K 0) < 1 → P.valuation (y - algebraMap κ K (3 * t)) < 1 →
      False) :
    quarticRationalFunction (algebraMap κ K t) x y ∈ P ∧ (quarticRationalFunction (algebraMap κ K t) x y)⁻¹ ∈ P := by
  have eT : algebraMap κ K t - 3 = algebraMap κ K (t - 3) := by rw [map_sub, map_ofNat]
  have hCastEq : 3 * algebraMap κ K t - 1 = algebraMap κ K (3 * t - 1) := by
    rw [map_sub, map_mul, map_ofNat, map_one]
  have hT : algebraMap κ K t - 3 ≠ 0 := by rw [eT]; exact (_root_.map_ne_zero _).mpr htSubThreeNe
  have hT' : 3 * algebraMap κ K t - 1 ≠ 0 := by rw [hCastEq]; exact (_root_.map_ne_zero _).mpr hThreeTSubOneNe
  have hValTSubThree : P.valuation (algebraMap κ K t - 3) = 1 := by rw [eT]; exact valuation_algebraMap_eq_one hκ htSubThreeNe
  have hValOne16 : P.valuation (3 * algebraMap κ K t - 1) = 1 := by rw [hCastEq]; exact valuation_algebraMap_eq_one hκ hThreeTSubOneNe
  have hN := numerator_mul_conj_eq t x y hy
  have hProdNeZero9 : embedNumerator2 t x y * conjNumerator t x y ≠ 0 := by
    rw [hN]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hT) (pow_ne_zero 2 hT'))
      (pow_ne_zero 4 hx0)) (pow_ne_zero 4 hx1)
  have hcon : conjNumerator t x y ≠ 0 := right_ne_zero_of_mul hProdNeZero9
  have hc1 := function_eq_conjugate_div t x y hy hT hx0 hcon
  have hInvEq : (quarticRationalFunction (algebraMap κ K t) x y)⁻¹ =
      (algebraMap κ K t - 3) ^ 2 * x ^ 4 / embedNumerator2 t x y := by rw [embed_eq_numerator_div, inv_div]
  have hc3 : (quarticRationalFunction (algebraMap κ K t) x y)⁻¹ =
      conjNumerator t x y / ((3 * algebraMap κ K t - 1) ^ 2 * (x - 1) ^ 4) := by rw [hc1, inv_div]
  have htMem : algebraMap κ K t ∈ P := hκ t
  by_cases hxP : x ∈ P
  · have hyMem : y ∈ P := mem_of_sq_mem2 (hy ▸ aeval_mem_of_mem5 hκ hxP _)
    have mobiusNumPoly : embedNumerator2 t x y ∈ P := add_mem (aeval_mem_of_mem5 hκ hxP _) (mul_mem (aeval_mem_of_mem5 hκ hxP _) hyMem)
    have hPolyMem3 : conjNumerator t x y ∈ P := add_mem (aeval_mem_of_mem5 hκ hxP _) (mul_mem (aeval_mem_of_mem5 hκ hxP _) hyMem)
    have hSubOneMem2 : x - 1 ∈ P := sub_mem hxP P.one_mem
    constructor
    · rcases (valuation_le_one_of_mem2 hxP).lt_or_eq with hlt | heq
      · have hValLtOne : P.valuation (x - algebraMap κ K 0) < 1 := by simpa using hlt
        obtain ⟨-, hb⟩ := sqrt_mem_and_near_root hκ hxP hValLtOne hy (b := 3 * t) (by simp [sexticFamily]; ring)
        rcases hb with hb | hb
        · exact (hj hValLtOne hb).elim
        · have hb' : P.valuation (y - algebraMap κ K (-(3 * t))) <   1 := by
            rwa [map_neg, sub_neg_eq_add]
          have := valuation_aeval_sub_lt_one hκ hxP hyMem hValLtOne hb' (numeratorPoly t) (linearTerm t)
          rw [e2] at this
          have hWitness := valuation_eq_one_of_near_unit hκ (mul_ne_zero (twelve_ne_zero hSixNeZero h2) (pow_ne_zero 2 htNeZero5)) this
          rw [hc1]; apply P.mem_of_valuation_le_one; rw [map_div₀,   hWitness, div_one]
          exact valuation_le_one_of_mem2 (mul_mem (pow_mem (sub_mem (mul_mem (ofNat_mem P 3) htMem) P.one_mem) 2)
            (pow_mem hSubOneMem2 4))
      · rw [embed_eq_numerator_div]; apply P.mem_of_valuation_le_one
        rw [map_div₀, map_mul, map_pow, map_pow, hValTSubThree, heq]; simpa using valuation_le_one_of_mem2 mobiusNumPoly
    · rcases (valuation_le_one_of_mem2 hSubOneMem2).lt_or_eq with hlt | heq
      · have hxLower : P.valuation (x - algebraMap κ K 1) < 1 := by simpa using hlt
        obtain ⟨-, hb⟩ := sqrt_mem_and_near_root hκ hxP hxLower hy (b := 3) (by simp [sexticFamily]; norm_num)
        rcases hb with hb | hb
        · have := valuation_aeval_sub_lt_one hκ hxP hyMem hxLower hb (numeratorPoly t) (-linearTerm t)
          rw [eval_one_combination_three] at this
          have hWitness := valuation_eq_one_of_near_unit hκ (twelve_ne_zero hSixNeZero h2) this
          rw [hInvEq]; apply P.mem_of_valuation_le_one; rw [map_div₀, hWitness, div_one]
          exact valuation_le_one_of_mem2 (mul_mem (pow_mem (sub_mem htMem (ofNat_mem P 3)) 2) (pow_mem hxP 4))
        · exact (hi hxLower (by rwa [map_neg, sub_neg_eq_add])).elim
      · rw [hc3]; apply P.mem_of_valuation_le_one
        rw [map_div₀, map_mul, map_pow, map_pow, hValOne16, heq]; simpa using valuation_le_one_of_mem2 hPolyMem3
  · have hu : x⁻¹ ∈ P := (P.mem_or_inv_mem x).resolve_left hxP
    have hu1 : P.valuation (x⁻¹ - algebraMap κ K 0) < 1 := by
      rw [map_zero, sub_zero, valuation_lt_one_iff_inv_not_mem4 P (inv_ne_zero hx0), inv_inv]; exact hxP
    have hSqConstCoeff : (2 * (t + 1)) ^ 2 = (reflect 6 (sexticFamily t)).eval 0 := by
      rw [← coeff_zero_eq_eval_zero, coeff_reflect, revAt_le (Nat.zero_le _), sextic_leading_coeff]; ring
    obtain ⟨hwP, hb⟩ := sqrt_mem_and_near_root hκ hu hu1 hw hSqConstCoeff
    have hinf := embed_mul_sq_eq_inverted_aeval t x y hx0 hT
    have key : P.valuation (quarticRationalFunction (algebraMap κ K t) x y) = 1 := by
      have hValSqOne : P.valuation ((algebraMap κ K t - 3) ^ 2) = 1 := by rw [map_pow, hValTSubThree, one_pow]
      rcases hb with hb | hb
      · have := valuation_aeval_sub_lt_one hκ hu hwP hu1 hb (reversedNumeratorPoly t) (-pairedTerm2 t)
        rw [reversed_eval_zero_plus_eq, ← hinf] at this
        have h := valuation_eq_one_of_near_unit hκ (pow_ne_zero 2 htSubThreeNe) this
        rwa [map_mul, hValSqOne, mul_one] at h
      · have hb' : P.valuation (y / x ^ 3 - algebraMap κ K (-(2 * (t + 1)))) < 1 := by
          rwa [map_neg, sub_neg_eq_add]
        have := valuation_aeval_sub_lt_one hκ hu hwP hu1 hb' (reversedNumeratorPoly t) (-pairedTerm2 t)
        rw [reversed_eval_zero_minus_eq, ← hinf] at this
        have h := valuation_eq_one_of_near_unit hκ (pow_ne_zero 2 hThreeTSubOneNe) this
        rwa [map_mul, hValSqOne, mul_one] at h
    exact ⟨P.mem_of_valuation_le_one _ key.le,
      P.mem_of_valuation_le_one _ (by rw [map_inv₀, key, inv_one])⟩


lemma fst_mem_ring {j : K →ₐ[κ] κ⸨X⸩} {x y : K} {a b : κ} (hj : IsLocalExpansionAt j x y a b) : x ∈ ring j := by
  have : x = (x - algebraMap κ K a) + algebraMap κ K a := by ring
  rw [this]; exact add_mem ((ring j).mem_of_valuation_le_one _ (valuation_x_sub_lt_one hj).le) (algebraMap_mem_ring j a)

lemma snd_mem_ring {j : K →ₐ[κ] κ⸨X⸩} {x y : K} {a b : κ} (hj : IsLocalExpansionAt j x y a b) : y ∈ ring j := by
  have : y = (y - algebraMap κ K b) + algebraMap κ K b := by ring
  rw [this]; exact add_mem ((ring j).mem_of_valuation_le_one _ (valuation_y_sub_lt_one hj).le) (algebraMap_mem_ring j b)

lemma numerator_ne_zero_and_conj_ne_zero (t : κ) (x y : K) (hy : y ^ 2 = aeval x (sexticFamily t)) (hThreeTSubOneNe : 3 * t - 1 ≠ 0)
    (htSubThreeNe : t - 3 ≠ 0) (hx0 : x ≠ 0) (hx1 : x - 1 ≠ 0) : embedNumerator2 t x y ≠ 0 ∧ conjNumerator t x y ≠ 0 := by
  have hT : algebraMap κ K t - 3 ≠ 0 := by
    rw [show algebraMap κ K t - 3 = algebraMap κ K (t - 3) by rw [map_sub, map_ofNat]]
    exact (_root_.map_ne_zero _).mpr htSubThreeNe
  have hT' : 3 * algebraMap κ K t - 1 ≠ 0 := by
    rw [show 3 * algebraMap κ K t - 1 = algebraMap κ K (3 * t - 1) by
      rw [map_sub, map_mul, map_ofNat, map_one]]
    exact (_root_.map_ne_zero _).mpr hThreeTSubOneNe
  have hProdNeZero9 : embedNumerator2 t x y * conjNumerator t x y ≠ 0 := by
    rw [numerator_mul_conj_eq t x y hy]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hT) (pow_ne_zero 2 hT'))
      (pow_ne_zero 4 hx0)) (pow_ne_zero 4 hx1)
  exact ⟨left_ne_zero_of_mul hProdNeZero9, right_ne_zero_of_mul hProdNeZero9⟩

lemma order_at_first_place_eq_four (t : κ) (x y : K) (i : K →ₐ[κ] κ⸨X⸩) (hi : IsLocalExpansionAt i x y 1 (-3)) (hSixNeZero : (6 : κ) ≠ 0)
    (h2 : (2 : κ) ≠ 0) (hThreeTSubOneNe : 3 * t - 1 ≠ 0) (htSubThreeNe : t - 3 ≠ 0) (hx0 : x ≠ 0) (hx1 : x - 1 ≠ 0)
    (hy : y ^ 2 = aeval x (sexticFamily t)) : (i (quarticRationalFunction (algebraMap κ K t) x y)).order = 4 := by
  have hcon := (numerator_ne_zero_and_conj_ne_zero t x y hy hThreeTSubOneNe htSubThreeNe hx0 hx1).2
  have hT : algebraMap κ K t - 3 ≠ 0 := by
    rw [show algebraMap κ K t - 3 = algebraMap κ K (t - 3) by rw [map_sub, map_ofNat]]
    exact (_root_.map_ne_zero _).mpr htSubThreeNe
  have := valuation_aeval_sub_lt_one (algebraMap_mem_ring i) (fst_mem_ring hi) (snd_mem_ring hi) (valuation_x_sub_lt_one hi) (valuation_y_sub_lt_one hi) (numeratorPoly t) (linearTerm t)
  rw [eval_one_combination_neg_three] at this
  have hWitness := order_eq_zero_of_valuation_eq_one3 (valuation_eq_one_of_near_unit (algebraMap_mem_ring i) (twelve_ne_zero hSixNeZero h2) this)
  have hc : quarticRationalFunction (algebraMap κ K t) x y =
      algebraMap κ K ((3 * t - 1) ^ 2) * (x - algebraMap κ K 1) ^ 4 * (conjNumerator t x y)⁻¹ := by
    rw [function_eq_conjugate_div t x y hy hT hx0 hcon]
    simp only [map_pow, map_sub, map_mul, map_ofNat, map_one]
    ring
  have hxLower : x - algebraMap κ K 1 ≠ 0 := by rwa [map_one]
  rw [hc, order_map_mul3 i (mul_ne_zero ((_root_.map_ne_zero _).mpr (pow_ne_zero 2 hThreeTSubOneNe))
    (pow_ne_zero 4 hxLower)) (inv_ne_zero hcon), order_map_mul3 i ((_root_.map_ne_zero _).mpr
    (pow_ne_zero 2 hThreeTSubOneNe)) (pow_ne_zero 4 hxLower), order_map_inv3 i hcon, order_map_pow3, order_map_algebraMap2, order_x_sub_eq_one hi, hWitness]
  norm_num

lemma order_at_second_place_eq_neg_four (t : κ) (x y : K) (j : K →ₐ[κ] κ⸨X⸩) (hj : IsLocalExpansionAt j x y 0 (3 * t)) (hSixNeZero : (6 : κ) ≠ 0)
    (h2 : (2 : κ) ≠ 0) (htNeZero5 : t ≠ 0) (htSubThreeNe : t - 3 ≠ 0) (hx0 : x ≠ 0) :
    (j (quarticRationalFunction (algebraMap κ K t) x y)).order = -4 := by
  have := valuation_aeval_sub_lt_one (algebraMap_mem_ring j) (fst_mem_ring hj) (snd_mem_ring hj) (valuation_x_sub_lt_one hj) (valuation_y_sub_lt_one hj) (numeratorPoly t) (-linearTerm t)
  rw [eval_zero_combination_eq] at this
  have hValDiscOne : (ring j).valuation (embedNumerator2 t x y) = 1 :=
    valuation_eq_one_of_near_unit (algebraMap_mem_ring j) (mul_ne_zero (twelve_ne_zero hSixNeZero h2) (pow_ne_zero 2 htNeZero5)) this
  have hnum : embedNumerator2 t x y ≠ 0 := fun h => by rw [h, map_zero] at hValDiscOne; exact zero_ne_one hValDiscOne
  have hWitness := order_eq_zero_of_valuation_eq_one3 hValDiscOne
  have hc0 : algebraMap κ K ((t - 3) ^ 2) ≠ 0 := (_root_.map_ne_zero _).mpr (pow_ne_zero 2 htSubThreeNe)
  have hx' : x - algebraMap κ K 0 ≠ 0 := by rwa [map_zero, sub_zero]
  have hD : algebraMap κ K ((t - 3) ^ 2) * (x - algebraMap κ K 0) ^ 4 ≠ 0 :=
    mul_ne_zero hc0 (pow_ne_zero 4 hx')
  have hc : quarticRationalFunction (algebraMap κ K t) x y =
      embedNumerator2 t x y * (algebraMap κ K ((t - 3) ^ 2) * (x - algebraMap κ K 0) ^ 4)⁻¹ := by
    rw [embed_eq_numerator_div, div_eq_mul_inv]
    simp only [map_pow, map_sub, map_ofNat, map_zero, sub_zero]
  rw [hc, order_map_mul3 j hnum (inv_ne_zero hD), order_map_inv3 j hD, order_map_mul3 j hc0 (pow_ne_zero 4 hx'),
    order_map_algebraMap2, order_map_pow3, order_x_sub_eq_one hj, hWitness]
  norm_num


lemma order_and_value_at_infinity (t : κ) (x y : K) (q : K →ₐ[κ] κ⸨X⸩) (hq : IsLocalExpansionAt q x⁻¹ (y / x ^ 3) 0 (2 * (t + 1)))
    (htSubThreeNe : t - 3 ≠ 0) (hx0 : x ≠ 0) : (q (quarticRationalFunction (algebraMap κ K t) x y)).order = 0 ∧
      (q (quarticRationalFunction (algebraMap κ K t) x y)).coeff 0 = 1 := by
  have hT : algebraMap κ K t - 3 ≠ 0 := by
    rw [show algebraMap κ K t - 3 = algebraMap κ K (t - 3) by rw [map_sub, map_ofNat]]
    exact (_root_.map_ne_zero _).mpr htSubThreeNe
  have hinf := embed_mul_sq_eq_inverted_aeval t x y hx0 hT
  have := valuation_aeval_sub_lt_one (algebraMap_mem_ring q) (fst_mem_ring hq) (snd_mem_ring hq) (valuation_x_sub_lt_one hq) (valuation_y_sub_lt_one hq) (reversedNumeratorPoly t) (-pairedTerm2 t)
  rw [reversed_eval_zero_plus_eq, ← hinf] at this
  have h1 : (ring q).valuation (quarticRationalFunction (algebraMap κ K t) x y - algebraMap κ K 1) < 1 := by
    have e : quarticRationalFunction (algebraMap κ K t) x y - algebraMap κ K 1 = (quarticRationalFunction (algebraMap κ K t) x y *
        (algebraMap κ K t - 3) ^ 2 - algebraMap κ K ((t - 3) ^ 2)) *
          algebraMap κ K ((t - 3) ^ 2)⁻¹ := by
      rw [map_inv₀]; simp only [map_pow, map_sub, map_ofNat, map_one]; field_simp
    rw [e]; exact valuation_mul_lt_one2 this (algebraMap_mem_ring q _)
  have hWitness := valuation_eq_one_of_near_unit (algebraMap_mem_ring q) one_ne_zero h1
  refine ⟨order_eq_zero_of_valuation_eq_one3 hWitness, ?_⟩
  have := coeff_zero_eq_zero_of_valuation_lt_one h1
  rw [map_sub, AlgHom.commutes, algebraMap_laurent_eq_C4, HahnSeries.coeff_sub, HahnSeries.C_apply,
    HahnSeries.coeff_single_same, sub_eq_zero] at this
  exact this

lemma isIntegral_adjoin_of_forall_valuationSubring (x g : K)
    (hg : ∀ V : ValuationSubring K, (∀ a, algebraMap κ K a ∈ V) → x ∈ V → g ∈ V) :
    IsIntegral (Algebra.adjoin κ {x}) g := by
  have hmem :
      g ∈ (integralClosure (Subring.closure (Set.range (algebraMap κ K) ∪ {x})) K).toSubring := by
    rw [← iInf_valuationSubring_superset, Subring.mem_iInf]
    rintro ⟨V, hV⟩
    exact hg V (fun a => hV (Or.inl ⟨a, rfl⟩)) (hV (Or.inr rfl))
  rw [← Algebra.adjoin_eq_ring_closure] at hmem
  exact hmem

lemma aeval_inv_reflect {x : K} (hx : x ≠ 0) (f : κ[X]) {N : ℕ} (hf : f.natDegree ≤ N) :
    aeval x⁻¹ (reflect N f) = aeval x f * x⁻¹ ^ N := by
  let _ := invertibleOfNonzero hx
  have := eval₂_reflect_mul_pow (algebraMap κ K) x N f hf
  rw [invOf_eq_inv] at this
  simp only [aeval_def]
  rw [← this, mul_assoc, ← mul_pow, mul_inv_cancel₀ hx, one_pow, mul_one]

lemma eq_zero_of_valuation_algebraMap_lt_one (P : ValuationSubring K) (hκ : ∀ a, algebraMap κ K a ∈ P) {c : κ}
    (h : P.valuation (algebraMap κ K c) < 1) : c = 0 := by
  by_contra hc; rw [valuation_algebraMap_eq_one hκ hc] at h; exact lt_irrefl _ h

lemma leading_coeff_relation_of_mem (x y h : K) (Q : K →ₐ[κ] κ⸨X⸩) (b : κ) (hQ : IsLocalExpansionAt Q x⁻¹ (y / x ^ 3) 0 b)
    (hx0 : x ≠ 0) (hMemRing : h ∈ ring Q) (p qq : κ[X]) (hpq : h * x ^ 2 = aeval x p + aeval x qq * y)
    (k : ℕ) (hp : p.natDegree ≤ k + 3) (hq : qq.natDegree ≤ k) :
    p.coeff (k + 3) + qq.coeff k * b = 0 := by
  have hκ := algebraMap_mem_ring Q
  have e : h * x⁻¹ ^ (k + 1) =
      aeval x⁻¹ (reflect (k + 3) p) + aeval x⁻¹ (reflect k qq) * (y / x ^ 3) := by
    rw [aeval_inv_reflect hx0 p hp, aeval_inv_reflect hx0 qq hq, div_eq_mul_inv, ← inv_pow]
    have hMulInv : x * x⁻¹ = 1 := mul_inv_cancel₀ hx0
    linear_combination x⁻¹ ^ (k + 3) * hpq - h * x⁻¹ ^ (k + 1) * (1 + x * x⁻¹) * hMulInv
  have h1 : (ring Q).valuation (h * x⁻¹ ^ (k + 1)) < 1 := by
    rw [show h * x⁻¹ ^ (k + 1) = (x⁻¹ - algebraMap κ K 0) * (x⁻¹ ^ k * h) by
      rw [map_zero, sub_zero]; ring]
    exact valuation_mul_lt_one2 (valuation_x_sub_lt_one hQ) (mul_mem (pow_mem (fst_mem_ring hQ) k) hMemRing)
  have h2 := valuation_aeval_sub_lt_one hκ (fst_mem_ring hQ) (snd_mem_ring hQ) (valuation_x_sub_lt_one hQ) (valuation_y_sub_lt_one hQ) (reflect (k + 3) p) (reflect k qq)
  rw [← e] at h2
  have h3 := Valuation.map_sub_lt _ h1 h2
  rw [sub_sub_cancel] at h3
  have h4 := eq_zero_of_valuation_algebraMap_lt_one _ hκ h3
  simpa [← coeff_zero_eq_eval_zero, coeff_reflect] using h4


lemma order_ne_neg_one_and_neg_two (t : κ) (x y : K) (j j' q q' : K →ₐ[κ] κ⸨X⸩) (hj : IsLocalExpansionAt j x y 0 (3 * t))
    (hj' : IsLocalExpansionAt j' x y 0 (-(3 * t))) (hq : IsLocalExpansionAt q x⁻¹ (y / x ^ 3) 0 (2 * (t + 1)))
    (hq' : IsLocalExpansionAt q' x⁻¹ (y / x ^ 3) 0 (-(2 * (t + 1)))) (hSixNeZero : (6 : κ) ≠ 0) (h2 : (2 : κ) ≠ 0)
    (htNeZero5 : t ≠ 0) (hTPlusOneNeZero : t + 1 ≠ 0) (hx0 : x ≠ 0)
    (hnorm : ∀ f : K, IsIntegral (Algebra.adjoin κ {x}) f →
      ∃ p q : κ[X], f = aeval x p + aeval x q * y)
    (h : K) (hoff : IsRegularAwayFromCenter j h) : (j h).order ≠ -1 ∧ (j h).order ≠ -2 := by
  suffices H : -2 ≤ (j h).order → (j h).order < 0 → False by
    constructor <;> intro e <;> exact H (by omega) (by omega)
  intro hlo hhi
  have hOrderOne : (j x).order = 1 := by simpa using order_x_sub_eq_one hj
  have hOrderNegOne : (j x⁻¹).order = -1 := by rw [order_map_inv3 j hx0, hOrderOne]
  have hNeZero : h ≠ 0 := by rintro rfl; simp at hhi
  have hint : IsIntegral (Algebra.adjoin κ {x}) (h * x ^ 2) := by
    apply isIntegral_adjoin_of_forall_valuationSubring
    intro V hVRing hxV
    by_cases hex : ∃ z ∈ V, (j z).order < 0
    · exact mul_mem (hoff V hVRing hex) (pow_mem hxV 2)
    · simp only [not_exists, not_and, not_lt] at hex
      apply mem_of_order_nonneg j V hVRing hex
      rw [order_map_mul3 j hNeZero (pow_ne_zero 2 hx0), order_map_pow3, hOrderOne]; simp; omega
  obtain ⟨p, qq, hpq⟩ := hnorm _ hint
  have hRingMem3 : ∀ Q : K →ₐ[κ] κ⸨X⸩, ∀ b, IsLocalExpansionAt Q x⁻¹ (y / x ^ 3) 0 b → h ∈ ring Q := fun Q b hQ =>
    hoff (ring Q) (algebraMap_mem_ring Q) ⟨x⁻¹, fst_mem_ring hQ, by rw [hOrderNegOne]; norm_num⟩
  set k := max (p.natDegree - 3) qq.natDegree with hk
  have hp : p.natDegree ≤ k + 3 := by omega
  have hDegLe : qq.natDegree ≤ k := le_max_right _ _
  have c1 := leading_coeff_relation_of_mem x y h q _ hq hx0 (hRingMem3 q _ hq) p qq hpq k hp hDegLe
  have c2 := leading_coeff_relation_of_mem x y h q' _ hq' hx0 (hRingMem3 q' _ hq') p qq hpq k hp hDegLe
  have hCoeffZero : qq.coeff k = 0 := by
    have : qq.coeff k * (2 * (2 * (t + 1))) = 0 := by linear_combination c1 - c2
    rcases mul_eq_zero.mp this with e | e
    · exact e
    · exact absurd e (mul_ne_zero h2 (mul_ne_zero h2 hTPlusOneNeZero))
  have hpk : p.coeff (k + 3) = 0 := by rw [hCoeffZero, zero_mul, add_zero] at c1; exact c1
  have hqqZero : qq = 0 := by
    by_contra hContra14
    rcases le_or_gt (p.natDegree - 3) qq.natDegree with hle | hlt
    · have : k = qq.natDegree := max_eq_right hle
      rw [this] at hCoeffZero; exact hContra14 (leadingCoeff_eq_zero.mp hCoeffZero)
    · have hDegEq26 : k + 3 = p.natDegree := by have := max_eq_left hlt.le; omega
      rw [hDegEq26] at hpk
      have hp0 := leadingCoeff_eq_zero.mp hpk
      rw [hp0, natDegree_zero] at hlt; omega
  have hp2 : p.natDegree ≤ 2 := by
    by_contra hgt
    have hDegEq26 : k + 3 = p.natDegree := by rw [hqqZero, natDegree_zero] at hk; omega
    rw [hDegEq26] at hpk
    have hp0 := leadingCoeff_eq_zero.mp hpk
    rw [hp0, natDegree_zero] at hgt; omega
  rw [hqqZero, map_zero, zero_mul, add_zero] at hpq
  have hpe : aeval x p = algebraMap κ K (p.coeff 0) +
      x * (algebraMap κ K (p.coeff 1) + x * algebraMap κ K (p.coeff 2)) := by
    conv_lhs => rw [as_sum_range' p 3 (by omega)]
    simp [Finset.sum_range_succ, aeval_monomial]; ring
  have hpq' := hpq.trans hpe
  have hyv : (ring j').valuation (y - algebraMap κ K (3 * t)) = 1 := by
    apply valuation_eq_one_of_near_unit (algebraMap_mem_ring j') (c := -(6 * t)) (neg_ne_zero.mpr (mul_ne_zero hSixNeZero htNeZero5))
    have := valuation_y_sub_lt_one hj'
    convert this using 2
    simp only [map_neg, map_mul, map_ofNat]; ring
  have hYSubNeZero : y - algebraMap κ K (3 * t) ≠ 0 := fun e => by
    rw [e, map_zero] at hyv; exact zero_ne_one hyv
  have hjm : h ∈ ring j' := hoff (ring j') (algebraMap_mem_ring j') ⟨(y - algebraMap κ K (3 * t))⁻¹,
    (ring j').mem_of_valuation_le_one _ (by rw [map_inv₀, hyv, inv_one]),
    by rw [order_map_inv3 j hYSubNeZero]; have := (valuation_lt_one_iff_order_pos3 hYSubNeZero).mp (valuation_y_sub_lt_one hj); omega⟩
  have hxs : (ring j').valuation (x - algebraMap κ K 0) < 1 := valuation_x_sub_lt_one hj'
  have hxP := fst_mem_ring hj'
  have hκ := algebraMap_mem_ring j'
  have hxz : x - algebraMap κ K 0 = x := by rw [map_zero, sub_zero]
  have hc0 : p.coeff 0 = 0 := by
    apply eq_zero_of_valuation_algebraMap_lt_one (ring j') hκ
    have e : algebraMap κ K (p.coeff 0) = (x - algebraMap κ K 0) *
        (x * h - (algebraMap κ K (p.coeff 1) + x * algebraMap κ K (p.coeff 2))) := by
      rw [hxz]; linear_combination -hpq'
    rw [e]
    exact valuation_mul_lt_one2 hxs (sub_mem (mul_mem hxP hjm) (add_mem (hκ _) (mul_mem hxP (hκ _))))
  rw [hc0, map_zero, zero_add] at hpq'
  have hc1 : p.coeff 1 = 0 := by
    apply eq_zero_of_valuation_algebraMap_lt_one (ring j') hκ
    have h' : x * (h * x - (algebraMap κ K (p.coeff 1) + x * algebraMap κ K (p.coeff 2))) = 0 := by
      linear_combination hpq'
    have h'' := (mul_eq_zero.mp h').resolve_left hx0
    have e : algebraMap κ K (p.coeff 1) =
        (x - algebraMap κ K 0) * (h - algebraMap κ K (p.coeff 2)) := by
      rw [hxz]; linear_combination -h''
    rw [e]; exact valuation_mul_lt_one2 hxs (sub_mem hjm (hκ _))
  rw [hc1, map_zero, zero_add] at hpq'
  have hEqCoeff : h = algebraMap κ K (p.coeff 2) := by
    have : x ^ 2 * (h - algebraMap κ K (p.coeff 2)) = 0 := by linear_combination hpq'
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hx0))
  rw [hEqCoeff, order_map_algebraMap2] at hhi; exact lt_irrefl _ hhi


theorem exists_laurent_places_for_embed (hPrereq2 : CurveArithmeticPrerequisites) (pop : OrderNonnegAtMatchingValuation) (t : κ) (x y : K)
    (ht : 6 * (t * (t + 1) * (3 * t - 1) * (t - 3)) ≠ 0) (hH : IsHyperellipticPresentation (sexticFamily t) x y) :
    (∃ i j : K →ₐ[κ] κ⸨X⸩, IsZeroPolePair i j 4 (quarticRationalFunction (algebraMap κ K t) x y) ∧
      ∀ h, IsRegularAwayFromCenter j h → (j h).order ≠ -1 ∧ (j h).order ≠ -2) ∧
      ∃ q : K →ₐ[κ] κ⸨X⸩, (∃ s, (q s).order = 1) ∧ (q (quarticRationalFunction (algebraMap κ K t) x y)).order = 0 ∧
        (q (quarticRationalFunction (algebraMap κ K t) x y)).coeff 0 = 1 := by
  have hSixNeZero : (6 : κ) ≠ 0 := left_ne_zero_of_mul ht
  have hc := right_ne_zero_of_mul ht
  have htSubThreeNe : t - 3 ≠ 0 := right_ne_zero_of_mul hc
  have hc' := left_ne_zero_of_mul hc
  have hThreeTSubOneNe : 3 * t - 1 ≠ 0 := right_ne_zero_of_mul hc'
  have hLeftNeZero := left_ne_zero_of_mul hc'
  have hTPlusOneNeZero : t + 1 ≠ 0 := right_ne_zero_of_mul hLeftNeZero
  have htNeZero5 : t ≠ 0 := left_ne_zero_of_mul hLeftNeZero
  have h2 : (2 : κ) ≠ 0 := by
    intro e; apply hSixNeZero; rw [show (6 : κ) = 2 * 3 by norm_num, e, zero_mul]
  have h3 : (3 : κ) ≠ 0 := by
    intro e; apply hSixNeZero; rw [show (6 : κ) = 2 * 3 by norm_num, e, mul_zero]
  have good := (hPrereq2.extensionData κ t hSixNeZero).1 hc
  have hsep := good.2.1
  have hDegPos : 0 < (sexticFamily t).natDegree := by rw [good.2.2.1]; norm_num
  have hForward := hPrereq2.forward2 κ K (sexticFamily t) x y h2 hsep hDegPos hH
  have rev := hPrereq2.reverse κ K 2 (sexticFamily t) good
  have hRevSpec := rev.2.2 x y hH
  have hReduced9 := hPrereq2.forward2 κ K _ _ _ h2 rev.1 rev.2.1 hRevSpec
  have hNormal := hPrereq2.normal κ K (sexticFamily t) x y h2 hsep hDegPos hH
  have hx0 : x ≠ 0 := by rintro rfl; exact hH.1 isAlgebraic_zero
  have hx1 : x - 1 ≠ 0 := by
    intro e; apply hH.1; rw [sub_eq_zero.mp e]; exact isAlgebraic_one
  have hy := hH.2.1
  have hw : (y / x ^ 3) ^ 2 = aeval x⁻¹ (reflect 6 (sexticFamily t)) := hRevSpec.2.1
  have hSqConstCoeff : ∀ s : κ, s ^ 2 = (2 * (t + 1)) ^ 2 →
      s ^ 2 = (reflect (2 * 2 + 2) (sexticFamily t)).eval 0 := by
    intro s hs
    show _ = (reflect 6 (sexticFamily t)).eval 0
    rw [hs, ← coeff_zero_eq_eval_zero, coeff_reflect, revAt_le (Nat.zero_le _), sextic_leading_coeff]; ring
  obtain ⟨i, hi⟩ := hForward 1 (-3) (neg_ne_zero.mpr h3) (by simp [sexticFamily]; norm_num)
  obtain ⟨j, hj⟩ := hForward 0 (3 * t) (mul_ne_zero h3 htNeZero5) (by simp [sexticFamily]; ring)
  obtain ⟨j', hj'⟩ :=
    hForward 0 (-(3 * t)) (neg_ne_zero.mpr (mul_ne_zero h3 htNeZero5)) (by simp [sexticFamily]; ring)
  obtain ⟨q, hq⟩ := hReduced9 0 (2 * (t + 1)) (mul_ne_zero h2 hTPlusOneNeZero) (hSqConstCoeff _ rfl)
  obtain ⟨q', hq'⟩ :=
    hReduced9 0 (-(2 * (t + 1))) (neg_ne_zero.mpr (mul_ne_zero h2 hTPlusOneNeZero)) (hSqConstCoeff _ (by ring))
  have hq3 : IsLocalExpansionAt q x⁻¹ (y / x ^ 3) 0 (2 * (t + 1)) := hq
  have hQPrime : IsLocalExpansionAt q' x⁻¹ (y / x ^ 3) 0 (-(2 * (t + 1))) := hq'
  have poincareSeries := pop κ K (sexticFamily t) x y h2 hsep hDegPos hH
  have hoff := fun (P : ValuationSubring K) (hκ : ∀ a, algebraMap κ K a ∈ P)
      (hPi : ∃ z ∈ P, (i z).order < 0) (hNegOrderJ : ∃ z ∈ P, (j z).order < 0) =>
    embed_mem_and_inv_mem t x y P hκ hSixNeZero h2 htNeZero5 hThreeTSubOneNe htSubThreeNe hx0 hx1 hy hw
      (fun h1 hOther4 => by
        obtain ⟨z, hz, hlt⟩ := hPi
        exact absurd (poincareSeries i 1 (-3) hi P hκ h1 hOther4 z hz) (not_le.mpr hlt))
      (fun h1 hOther4 => by
        obtain ⟨z, hz, hlt⟩ := hNegOrderJ
        exact absurd (poincareSeries j 0 (3 * t) hj P hκ h1 hOther4 z hz) (not_le.mpr hlt))
  refine ⟨⟨i, j, ⟨⟨_, order_x_sub_eq_one hi⟩, ⟨_, order_x_sub_eq_one hj⟩, by norm_num, ?_, ?_,
    fun P hκ hPi hNegOrderJ => (hoff P hκ hPi hNegOrderJ).1, fun P hκ hPi hNegOrderJ => (hoff P hκ hPi hNegOrderJ).2⟩,
    fun h hh => order_ne_neg_one_and_neg_two t x y j j' q q' hj hj' hq3 hQPrime hSixNeZero h2 htNeZero5 hTPlusOneNeZero hx0
      (fun f hf => (hNormal.2.2 f).2.mp hf) h hh⟩, q, ⟨_, order_x_sub_eq_one hq⟩,
    (order_and_value_at_infinity t x y q hq3 htSubThreeNe hx0).1, (order_and_value_at_infinity t x y q hq3 htSubThreeNe hx0).2⟩
  · rw [order_at_first_place_eq_four t x y i hi hSixNeZero h2 hThreeTSubOneNe htSubThreeNe hx0 hx1 hy]; norm_num
  · rw [order_at_second_place_eq_neg_four t x y j hj hSixNeZero h2 htNeZero5 htSubThreeNe hx0]; norm_num

end SexticReduction

theorem main_reduction_holds2 : SexticReductionFromLift := by
  intro hPrereq2 pop κ K _ _ _ t x y ht hH
  exact SexticReduction.exists_laurent_places_for_embed hPrereq2 pop t x y ht hH

end ArithmeticCore.MilnorWood2.Algebra3
