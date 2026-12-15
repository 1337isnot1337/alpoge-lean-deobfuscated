/- Reading edition
Basic integrality lemmas for a valuation subring, relating v x ≤ 1 to nonnegative order,
showing scalars and inverse naturals are integral, and bounding powers of affine
expressions in the block vector.
-/

import P.Arithmetic.D.DirectionalValuationMaximumPrinciple

noncomputable section
namespace ArithmeticCore.QuadrilateralBound
open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth ArithmeticCore.DiophantineExamples

macro "vr" : tactic => `(tactic| (repeat' with_reducible first | assumption | exact one_mem _ | apply add_mem | apply sub_mem | apply neg_mem | apply mul_mem | apply pow_mem | exact ofNat_mem _ _ | exact natCast_mem _ _))

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D E : Derivation K F F} {v : Valuation F Γ}
theorem exists_mul_of_valuation_le {x y : F} (h : v x ≤ v y) : ∃ r ∈ v.valuationSubring, x = y * r := by
  rcases eq_or_ne y 0 with rfl | n
  · exact ⟨0, zero_mem _, by simpa using h⟩
  · refine ⟨x / y, ?_, (mul_div_cancel₀ _ n).symm⟩
    show v _ ≤ 1
    rwa [map_div₀, div_le_one₀ (zero_lt_iff.2 (v.ne_zero_iff.2 n))]
theorem valuation_le_of_eq_mul_mem {x y r : F} (hr : r ∈ v.valuationSubring) (h : x = y * r) : v x ≤ v y := by
  rw [h, map_mul]; exact mul_le_of_le_one_right' hr
theorem inv_mem_valuation_subring_of_eq_one {x : F} (h : v x = 1) : x⁻¹ ∈ v.valuationSubring := by
  show v _ ≤ 1
  rw [map_inv₀, h, inv_one]
variable (hWitness : IsGeometricValuation K v)
include hWitness
theorem valuation_le_iff_order_ge3 {g h : F} (normalized_ratio_properties : g ≠ 0) (h0 : h ≠ 0) : v g ≤ v h ↔ secondaryOrder (v h) ≤ secondaryOrder (v g) := by
  rw [le_iff_dim_lt_or_eq_and_order_ge2 (by simpa) (by simpa), hWitness.1, hWitness.1]; simp
theorem valuation_le_one_iff_order_nonneg2 {g : F} : v g ≤ 1 ↔ 0 ≤ secondaryOrder (v g) := by
  rcases eq_or_ne g 0 with rfl | n
  · simp [valuation_order_zero3]
  · simpa [valuation_order_one5] using valuation_le_iff_order_ge3 hWitness n one_ne_zero
theorem valuation_eq_one_of_order_eq_zero {g : F} (normalized_ratio_properties : g ≠ 0) (h : secondaryOrder (v g) = 0) : v g = 1 :=
  eq_of_dim_eq_of_valuation_order_eq4 (by simpa) one_ne_zero (by rw [hWitness.1, dim_one17]) (by rw [h, valuation_order_one5])
theorem algebra_map_mem_valuation_subring2 (c : K) : algebraMap K F c ∈ v.valuationSubring := (valuation_le_one_iff_order_nonneg2 hWitness).2 (hWitness.2 c).ge
theorem natCast_inv_mem_valuationSubring (n : ℕ) : (n : F)⁻¹ ∈ v.valuationSubring := by simpa using algebra_map_mem_valuation_subring2 hWitness (n : K)⁻¹
theorem smul_derivation_mem_valuationSubring (h : ∀ g, D g ≠ 0 → (0 ≤ secondaryOrder (v g) → 0 ≤ secondaryOrder (v (D g))) ∧ -1 ≤ secondaryOrder (v (D g)) - secondaryOrder (v g)) (c : K) (g : F)
    (hg : g ∈ v.valuationSubring) : (c • D) g ∈ v.valuationSubring := by
  rw [Derivation.smul_apply, Algebra.smul_def]
  refine mul_mem (algebra_map_mem_valuation_subring2 hWitness c) ?_
  rcases eq_or_ne (D g) 0 with z | z
  · rw [z]; exact zero_mem _
  · exact (valuation_le_one_iff_order_nonneg2 hWitness).2 ((h g z).1 ((valuation_le_one_iff_order_nonneg2 hWitness).1 hg))
variable [CharZero F] {t g : F} (ht : secondaryOrder (v t) = 1) (hE : ∀ g ∈ v.valuationSubring, E g ∈ v.valuationSubring) (normalized_ratio_properties : g ≠ 0)
  {m : ℕ} (hm : secondaryOrder (v g) = m)
include ht hE normalized_ratio_properties hm
omit [CharZero F] in
theorem uniformizer_and_log_deriv_bounds : v t < 1 ∧ v g = v t ^ m ∧ (m = 0 → logDeriv2 E g ∈ v.valuationSubring) ∧ t * logDeriv2 E g ∈ v.valuationSubring ∧
    t * (m * E (logDeriv2 E g) + logDeriv2 E g ^ 2) ∈ v.valuationSubring := by
  have t0 : t ≠ 0 := fun z => by simp [z, valuation_order_zero3] at ht
  have t1 : v t < 1 := lt_of_not_ge fun z => by
    have := (valuation_le_iff_order_ge3 hWitness one_ne_zero t0).1 (by rwa [map_one])
    rw [ht, map_one, valuation_order_one5] at this; omega
  have hOAux3 : t ∈ v.valuationSubring := t1.le
  have e : v g = v t ^ m := eq_of_dim_eq_of_valuation_order_eq4 (by simpa) (by simp [t0]) (by rw [← map_pow, hWitness.1, hWitness.1])
    (by rw [valuation_order_pow16 (by simpa), hm, ht, mul_one])
  obtain ⟨f, hf⟩ : ∃ f, g = t ^ m * f := ⟨g / t ^ m, (mul_div_cancel₀ _ (pow_ne_zero m t0)).symm⟩
  have hAtZero3 : f ≠ 0 := right_ne_zero_of_mul (hf ▸ normalized_ratio_properties)
  have f1 : v f = 1 := by
    rw [hf, map_mul, map_pow] at e
    exact mul_left_cancel₀ (pow_ne_zero m (v.ne_zero_iff.2 t0)) (e.trans (mul_one _).symm)
  have r1 : logDeriv2 E f ∈ v.valuationSubring := by rw [logDeriv2, div_eq_mul_inv]; exact mul_mem (hE f f1.le) (inv_mem_valuation_subring_of_eq_one f1)
  have e1 : t * logDeriv2 E g = m * E t + t * logDeriv2 E f := by
    rw [hf, logDeriv2, logDeriv2, Derivation.leibniz, Derivation.leibniz_pow]
    rcases m with _ | m
    · simp
    · simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, pow_succ]; field_simp; ring
  have e2 := congrArg E e1
  simp only [map_add, Derivation.leibniz, smul_eq_mul, Derivation.map_natCast, mul_zero, add_zero] at e2
  have r2 := hE _ r1
  have hImageEq2 := hE _ hOAux3
  have evalFour := hE _ hImageEq2
  refine ⟨t1, e, fun z => ?_, by rw [e1]; vr, ?_⟩
  · rw [hf, z, pow_zero, one_mul]; exact r1
  · rw [show t * (m * E (logDeriv2 E g) + logDeriv2 E g ^ 2) = m * (m * E (E t) + t * E (logDeriv2 E f) + 2 * logDeriv2 E f * E t) + t * logDeriv2 E f ^ 2 by
      linear_combination m * e2 + (logDeriv2 E g + logDeriv2 E f) * e1]
    vr
omit [CharZero F] in
theorem valuation_mul_affine_pow_le_one {β β' : F} (h1 : β ∈ v.valuationSubring) (h2 : β' ∈ v.valuationSubring) {n : ℕ} (hn : m = 0 ∨ n ≤ m) :
    v (g * (β * logDeriv2 E g + β') ^ n) ≤ 1 := by
  obtain ⟨t1, e, a0, a1, -⟩ := uniformizer_and_log_deriv_bounds hWitness ht hE normalized_ratio_properties hm
  have hOAux3 : t ∈ v.valuationSubring := t1.le
  rw [map_mul, e]
  rcases hn with rfl | hn
  · have := a0 rfl
    rw [pow_zero, one_mul]; exact (show _ ∈ v.valuationSubring by vr)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [← map_pow, ← map_mul, show t ^ (n + k) * (β * logDeriv2 E g + β') ^ n = t ^ k * (β * (t * logDeriv2 E g) + t * β') ^ n by
      rw [show β * (t * logDeriv2 E g) + t * β' = t * (β * logDeriv2 E g + β') by ring, mul_pow]; ring]
    exact (show _ ∈ v.valuationSubring by vr)
theorem lead {X α β β' : F} (h0 : α ∈ v.valuationSubring) (h1 : β ∈ v.valuationSubring) (h2 : β' ∈ v.valuationSubring)
    (hX : X = α * (E (logDeriv2 E g) + logDeriv2 E g ^ 2 / 7) + β * logDeriv2 E g + β') (hn : m = 0 ∨ 7 ≤ m) :
    v (g * X ^ 4) ≤ 1 ∧ (m ≠ 0 → v (g * X ^ 4) = 1 → m = 8) ∧ (m = 8 → v (g * (α * logDeriv2 E g ^ 2 / 56) ^ 4) = 1 ∨
      v (g * X ^ 4) = 1 → v (X - α * logDeriv2 E g ^ 2 / 56) < v (α * logDeriv2 E g ^ 2 / 56) ∧ v α = 1 ∧ 1 < v (logDeriv2 E g)) := by
  obtain ⟨t1, e, a0, a1, a2⟩ := uniformizer_and_log_deriv_bounds hWitness ht hE normalized_ratio_properties hm
  have hOAux3 : t ∈ v.valuationSubring := t1.le
  have inv_seven_mem_valuation_subring : (7 : F)⁻¹ ∈ v.valuationSubring := by simpa using natCast_inv_mem_valuationSubring hWitness 7
  rcases hn with rfl | hn
  · have valuation_second_log_deriv_diff_eq_one := a0 rfl
    have b2 := hE _ valuation_second_log_deriv_diff_eq_one
    refine ⟨?_, fun z => (z rfl).elim, fun z => by omega⟩
    rw [map_mul, e, pow_zero, one_mul, hX, div_eq_mul_inv]; exact (show _ ∈ v.valuationSubring by vr)
  have scaleChain := natCast_inv_mem_valuationSubring hWitness m
  have m0 : (m : F) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have valuation_second_log_deriv_diff_eq_one : t * (X - α * logDeriv2 E g ^ 2 * (7⁻¹ - (m : F)⁻¹)) ∈ v.valuationSubring := by
    rw [show t * (X - α * logDeriv2 E g ^ 2 * (7⁻¹ - (m : F)⁻¹)) = α * (m : F)⁻¹ * (t * (m * E (logDeriv2 E g) + logDeriv2 E g ^ 2)) +
      β * (t * logDeriv2 E g) + t * β' by rw [hX]; field_simp; ring]
    vr
  have sh : ∀ {k : ℕ} {Y : F}, Y ∈ v.valuationSubring → v (g * X ^ 4) = v (t ^ k * Y ^ 4) →
      v (g * X ^ 4) ≤ 1 ∧ (v (g * X ^ 4) = 1 → k = 0) := fun {k Y} hY z => by
    rw [z]
    refine ⟨show _ ∈ v.valuationSubring by vr, fun z' => by_contra fun hK6 => ?_⟩
    rw [map_mul, map_pow] at z'
    exact (mul_lt_one_of_lt_of_le (pow_lt_one₀ zero_le' t1 hK6) (pow_mem hY 4)).ne z'
  rcases hn.eq_or_lt with rfl | hn
  · rw [Nat.cast_ofNat, sub_self, mul_zero, sub_zero] at valuation_second_log_deriv_diff_eq_one
    obtain ⟨c1, c2⟩ := sh (k := 3) valuation_second_log_deriv_diff_eq_one (by rw [map_mul, e, ← map_pow, ← map_mul]; congr 1; ring)
    exact ⟨c1, fun _ z => by have := c2 z; omega, fun z => by omega⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have b2 : t ^ 2 * X ∈ v.valuationSubring := by
    have := add_mem (mul_mem hOAux3 valuation_second_log_deriv_diff_eq_one) (mul_mem (mul_mem h0 (pow_mem a1 2)) (sub_mem inv_seven_mem_valuation_subring scaleChain))
    convert this using 1; ring
  obtain ⟨c1, c2⟩ := sh (k := k) b2 (by rw [map_mul, e, ← map_pow, ← map_mul]; congr 1; rw [pow_add]; ring)
  refine ⟨c1, fun _ z => by rw [c2 z], fun z h => ?_⟩
  rw [z] at e valuation_second_log_deriv_diff_eq_one
  rw [show α * logDeriv2 E g ^ 2 * (7⁻¹ - ((8 : ℕ) : F)⁻¹) = α * logDeriv2 E g ^ 2 / 56 by push_cast; ring] at valuation_second_log_deriv_diff_eq_one
  have t0 : 0 < v (t ^ 2) := zero_lt_iff.2 fun z => by
    rw [map_pow] at z
    rw [pow_eq_zero_iff two_ne_zero |>.1 z, valuation_order_zero3] at ht; omega
  have un : ∀ Y, v (g * Y ^ 4) = 1 → v (t ^ 2 * Y) = 1 := fun Y z =>
    (pow_eq_one_iff_of_nonneg zero_le' four_ne_zero).1 (by
      rw [← z, map_mul v g, e, ← map_pow, ← map_pow, ← map_mul]; congr 1; ring)
  have d1 : v (t ^ 2 * X - t ^ 2 * (α * logDeriv2 E g ^ 2 / 56)) < 1 := by
    have := mul_lt_one_of_lt_of_le t1 valuation_second_log_deriv_diff_eq_one
    rw [← map_mul] at this
    exact (congrArg v (by ring)).trans_lt this
  have d2 : v (t ^ 2 * (α * logDeriv2 E g ^ 2 / 56)) = 1 := h.elim (un _) fun z =>
    (v.map_eq_of_sub_lt (by rw [Valuation.map_sub_swap, un _ z]; exact d1)).trans (un _ z)
  have hInv56Mem : (56 : F)⁻¹ ∈ v.valuationSubring := by simpa using natCast_inv_mem_valuationSubring hWitness 56
  refine ⟨?_, le_antisymm h0 (d2.ge.trans (valuation_le_of_eq_mul_mem (r := (t * logDeriv2 E g) ^ 2 * 56⁻¹) (by vr) (by ring))),
    lt_of_not_ge fun z => ?_⟩
  · rw [← d2, ← mul_sub, map_mul, map_mul v (t ^ 2)] at d1
    exact lt_of_mul_lt_mul_left d1 zero_le'
  · have z' : logDeriv2 E g ∈ v.valuationSubring := z
    exact t1.not_ge (d2.ge.trans (valuation_le_of_eq_mul_mem (r := t * α * logDeriv2 E g ^ 2 * 56⁻¹) (by vr) (by ring)))

end ArithmeticCore.QuadrilateralBound
