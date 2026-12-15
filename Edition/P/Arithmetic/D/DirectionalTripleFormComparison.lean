/- Reading edition
Transfers valuation bounds from directions to the base and estimates correction
differences to bound the change in the triple form by the value of two times the squared
size.
-/

import P.Arithmetic.F.FourPolynomialDegreeAndPlaceReductions

noncomputable section

namespace ArithmeticCore.DiophantineExamples

open ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth Polynomial Equiv
open Classical

namespace directional_triple_form_bound

theorem dim_le_of_le21 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a ≤ b) : size2 a ≤ size2 b := by
  obtain ⟨m, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨n, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff] at h
  simp only [size2, ha, hb, dite_false, WithZero.unzero_coe]
  rcases h with h | h
  · exact h.le
  · exact h.1.le

theorem le_of_dim_le_of_order_zero2 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (ha' : secondaryOrder a = 0) (hb' : secondaryOrder b = 0)
    (h : size2 a ≤ size2 b) : a ≤ b := by
  obtain ⟨m, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨n, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  simp only [size2, ha, hb, dite_false, WithZero.unzero_coe] at h
  simp only [secondaryOrder, ha, dite_false, WithZero.unzero_coe,
    neg_eq_zero] at ha'
  simp only [secondaryOrder, hb, dite_false, WithZero.unzero_coe,
    neg_eq_zero] at hb'
  rcases h.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, by omega⟩

section Dir
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
  (S : DirectionalValuationSystem 2 K F D) (d : S.Dir)

theorem base_le_of_direction_le2 {x y : F} (h : S.w d x ≤ S.w d y) : S.projectedUnitValuation x ≤ S.projectedUnitValuation y := by
  by_cases hx : x = 0
  · simp [hx]
  have hy : y ≠ 0 := by
    rintro rfl
    exact hx (by simpa using h)
  have h1 := dim_le_of_le21 ((S.w d).ne_zero_iff.mpr hx) ((S.w d).ne_zero_iff.mpr hy) h
  rw [S.size, S.size] at h1
  exact le_of_dim_le_of_order_zero2 ((S.projectedUnitValuation).ne_zero_iff.mpr hx) ((S.projectedUnitValuation).ne_zero_iff.mpr hy) (S.real2 x) (S.real2 y) h1

theorem base_mul_max_pow_bound {x c a b : F} {n : ℕ}
    (h : S.w d x ≤ S.w d c * max (S.w d a) (S.w d b) ^ n) :
    S.projectedUnitValuation x ≤ S.projectedUnitValuation c * max (S.projectedUnitValuation a) (S.projectedUnitValuation b) ^ n := by
  rcases le_total (S.w d a) (S.w d b) with hab | hab
  · rw [max_eq_right hab] at h
    have e : S.w d c * S.w d b ^ n = S.w d (c * b ^ n) := by rw [map_mul, map_pow]
    rw [e] at h
    have h' := base_le_of_direction_le2 S d h
    rw [map_mul, map_pow] at h'
    exact h'.trans (mul_le_mul' le_rfl (pow_le_pow_left' (le_max_right _ _) n))
  · rw [max_eq_left hab] at h
    have e : S.w d c * S.w d a ^ n = S.w d (c * a ^ n) := by rw [map_mul, map_pow]
    rw [e] at h
    have h' := base_le_of_direction_le2 S d h
    rw [map_mul, map_pow] at h'
    exact h'.trans (mul_le_mul' le_rfl (pow_le_pow_left' (le_max_left _ _) n))

theorem quadratic_bounds_at_base {δ q : F → F} (h : QuadraticCorrectionBounds (S.w d) δ q) : QuadraticCorrectionBounds S.projectedUnitValuation δ q where
  bound g := by
    have h1 := h.bound g
    rw [← map_pow] at h1
    rw [← map_pow]
    exact base_le_of_direction_le2 S d h1
  add g g' := base_mul_max_pow_bound S d (h.add g g')
  mul g g' := by
    have h1 := h.mul g g'
    have e : S.w d 2 * (S.w d g * S.w d g') ^ 2 = S.w d (2 * (g * g') ^ 2) := by
      rw [map_mul, map_pow, map_mul]
    rw [e] at h1
    have h2 := base_le_of_direction_le2 S d h1
    rwa [map_mul, map_pow, map_mul] at h2

end Dir

end directional_triple_form_bound

namespace directional_triple_form_bound

section Core
variable {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F] (D : Derivation K F F)
  (v : Valuation F Γ) (δ0 fullDeriv q0 quadForm6 : F → F) (φ : F)

omit [CharZero F] in
theorem valuation_two_le_one2 : v (2 : F) ≤ 1 := by
  rw [← one_add_one_eq_two]
  exact v.map_add_le (by simp) (by simp)

theorem valuation_two_pos : 0 < v (2 : F) := zero_lt_iff.mpr ((v.ne_zero_iff).mpr two_ne_zero)

def r (g : F) : F := (fullDeriv g - δ0 g - φ * D g) / 2

def quadraticCorrectionDefect (g : F) : F := quadForm6 g - q0 g - r D δ0 fullDeriv φ g ^ 2

theorem delta_eq_base_add_deriv_add_remainder (g : F) : fullDeriv g = δ0 g + φ * D g + 2 * r D δ0 fullDeriv φ g := by
  unfold r; ring

variable {D v δ0 fullDeriv q0 quadForm6 φ}
variable (hc : ∀ g, v (fullDeriv g - δ0 g - φ * D g) ≤ v 2 * v g) (hQuadBounds : QuadraticCorrectionBounds v δ0 q0)
  (f1 : QuadraticCorrectionBounds v fullDeriv quadForm6) (a0 : IsApproximateDerivation2 2 v δ0)
include hc

theorem valuation_remainder_le (g : F) : v (r D δ0 fullDeriv φ g) ≤ v g := by
  have e : fullDeriv g - δ0 g - φ * D g = 2 * r D δ0 fullDeriv φ g := by unfold r; ring
  have h := hc g
  rw [e, map_mul] at h
  exact (mul_le_mul_iff_right₀ (valuation_two_pos v)).mp h

include hQuadBounds f1

theorem valuation_correction_defect_le_sq (x : F) : v (quadraticCorrectionDefect D δ0 fullDeriv q0 quadForm6 φ x) ≤ v x ^ 2 := by
  unfold quadraticCorrectionDefect
  refine v.map_sub_le (v.map_sub_le (f1.bound x) (hQuadBounds.bound x)) ?_
  rw [map_pow]
  exact pow_le_pow_left' (valuation_remainder_le hc x) 2

include a0

theorem correction_residual_add_bound (x y : F) :
    v (quadraticCorrectionDefect D δ0 fullDeriv q0 quadForm6 φ (x + y) - quadraticCorrectionDefect D δ0 fullDeriv q0 quadForm6 φ x - quadraticCorrectionDefect D δ0 fullDeriv q0 quadForm6 φ y) ≤
      v 2 * max (v x) (v y) ^ 2 := by
  have hA1 := f1.add x y
  have hQuadOp := hQuadBounds.add x y
  have hΔ := a0.add x y
  simp only [Nat.cast_ofNat] at hΔ
  have e : quadraticCorrectionDefect D δ0 fullDeriv q0 quadForm6 φ (x + y) - quadraticCorrectionDefect D δ0 fullDeriv q0 quadForm6 φ x - quadraticCorrectionDefect D δ0 fullDeriv q0 quadForm6 φ y =
      (quadForm6 (x + y) - quadForm6 x - quadForm6 y - x * y - ((fullDeriv (x + y) - fullDeriv x - fullDeriv y) / 2) ^ 2) -
      (q0 (x + y) - q0 x - q0 y - x * y - ((δ0 (x + y) - δ0 x - δ0 y) / 2) ^ 2) +
      (δ0 (x + y) - δ0 x - δ0 y) *
        (r D δ0 fullDeriv φ (x + y) - r D δ0 fullDeriv φ x - r D δ0 fullDeriv φ y) -
      2 * (r D δ0 fullDeriv φ x * r D δ0 fullDeriv φ y) -
      2 * ((r D δ0 fullDeriv φ (x + y) - r D δ0 fullDeriv φ x - r D δ0 fullDeriv φ y) * r D δ0 fullDeriv φ x) -
      2 * ((r D δ0 fullDeriv φ (x + y) - r D δ0 fullDeriv φ x - r D δ0 fullDeriv φ y) * r D δ0 fullDeriv φ y) := by
    rw [delta_eq_base_add_deriv_add_remainder D δ0 fullDeriv φ (x + y), delta_eq_base_add_deriv_add_remainder D δ0 fullDeriv φ x, delta_eq_base_add_deriv_add_remainder D δ0 fullDeriv φ y, map_add D x y]
    unfold quadraticCorrectionDefect; ring
  rw [e]
  have hx : v x ≤ max (v x) (v y) := le_max_left _ _
  have hy : v y ≤ max (v x) (v y) := le_max_right _ _
  have hrX2 := (valuation_remainder_le hc x).trans hx
  have hrY := (valuation_remainder_le hc y).trans hy
  have hRs := (valuation_remainder_le hc (x + y)).trans (v.map_add x y)
  have hX : v (r D δ0 fullDeriv φ (x + y) - r D δ0 fullDeriv φ x - r D δ0 fullDeriv φ y) ≤ max (v x) (v y) :=
    v.map_sub_le (v.map_sub_le hRs hrX2) hrY
  have sq' : max (v x) (v y) ^ 2 = max (v x) (v y) * max (v x) (v y) := sq _
  have h3 : v ((δ0 (x + y) - δ0 x - δ0 y) *
      (r D δ0 fullDeriv φ (x + y) - r D δ0 fullDeriv φ x - r D δ0 fullDeriv φ y)) ≤ v 2 * max (v x) (v y) ^ 2 := by
    rw [map_mul, sq', ← mul_assoc]; exact mul_le_mul' hΔ hX
  have h4 : v (2 * (r D δ0 fullDeriv φ x * r D δ0 fullDeriv φ y)) ≤ v 2 * max (v x) (v y) ^ 2 := by
    rw [map_mul, map_mul, sq']; exact mul_le_mul' le_rfl (mul_le_mul' hrX2 hrY)
  have h5 : v (2 * ((r D δ0 fullDeriv φ (x + y) - r D δ0 fullDeriv φ x - r D δ0 fullDeriv φ y) * r D δ0 fullDeriv φ x)) ≤
      v 2 * max (v x) (v y) ^ 2 := by
    rw [map_mul, map_mul, sq']; exact mul_le_mul' le_rfl (mul_le_mul' hX hrX2)
  have hPowBound44 : v (2 * ((r D δ0 fullDeriv φ (x + y) - r D δ0 fullDeriv φ x - r D δ0 fullDeriv φ y) * r D δ0 fullDeriv φ y)) ≤
      v 2 * max (v x) (v y) ^ 2 := by
    rw [map_mul, map_mul, sq']; exact mul_le_mul' le_rfl (mul_le_mul' hX hrY)
  exact v.map_sub_le (v.map_sub_le (v.map_sub_le (v.map_add_le (v.map_sub_le hA1 hQuadOp) h3) h4) h5) hPowBound44

theorem correction_defect_mul_error_le (x y : F) :
    v (quadraticCorrectionDefect D δ0 fullDeriv q0 quadForm6 φ (x * y) - x ^ 2 * quadraticCorrectionDefect D δ0 fullDeriv q0 quadForm6 φ y -
      y ^ 2 * quadraticCorrectionDefect D δ0 fullDeriv q0 quadForm6 φ x) ≤ v 2 * (v x * v y) ^ 2 := by
  have hA1 := f1.mul x y
  have hQuadOp := hQuadBounds.mul x y
  have hΔ := a0.mul x y
  simp only [Nat.cast_ofNat] at hΔ
  have e : quadraticCorrectionDefect D δ0 fullDeriv q0 quadForm6 φ (x * y) - x ^ 2 * quadraticCorrectionDefect D δ0 fullDeriv q0 quadForm6 φ y -
      y ^ 2 * quadraticCorrectionDefect D δ0 fullDeriv q0 quadForm6 φ x =
      (quadForm6 (x * y) - x ^ 2 * quadForm6 y - y ^ 2 * quadForm6 x - ((fullDeriv (x * y) - x * fullDeriv y - y * fullDeriv x) / 2) ^ 2) -
      (q0 (x * y) - x ^ 2 * q0 y - y ^ 2 * q0 x - ((δ0 (x * y) - x * δ0 y - y * δ0 x) / 2) ^ 2) +
      (δ0 (x * y) - x * δ0 y - y * δ0 x) *
        (r D δ0 fullDeriv φ (x * y) - x * r D δ0 fullDeriv φ y - y * r D δ0 fullDeriv φ x) -
      2 * ((x * y) * (r D δ0 fullDeriv φ x * r D δ0 fullDeriv φ y)) -
      2 * ((r D δ0 fullDeriv φ (x * y) - x * r D δ0 fullDeriv φ y - y * r D δ0 fullDeriv φ x) *
        (x * r D δ0 fullDeriv φ y)) -
      2 * ((r D δ0 fullDeriv φ (x * y) - x * r D δ0 fullDeriv φ y - y * r D δ0 fullDeriv φ x) *
        (y * r D δ0 fullDeriv φ x)) := by
    rw [delta_eq_base_add_deriv_add_remainder D δ0 fullDeriv φ (x * y), delta_eq_base_add_deriv_add_remainder D δ0 fullDeriv φ x, delta_eq_base_add_deriv_add_remainder D δ0 fullDeriv φ y, D.leibniz x y,
      smul_eq_mul, smul_eq_mul]
    unfold quadraticCorrectionDefect; ring
  rw [e]
  have hrX2 := valuation_remainder_le hc x
  have hrY := valuation_remainder_le hc y
  have hxy : v (x * r D δ0 fullDeriv φ y) ≤ v x * v y := by rw [map_mul]; exact mul_le_mul' le_rfl hrY
  have hyx : v (y * r D δ0 fullDeriv φ x) ≤ v x * v y := by
    rw [map_mul, mul_comm (v x)]; exact mul_le_mul' le_rfl hrX2
  have hRs : v (r D δ0 fullDeriv φ (x * y)) ≤ v x * v y := (valuation_remainder_le hc (x * y)).trans (map_mul v x y).le
  have hY : v (r D δ0 fullDeriv φ (x * y) - x * r D δ0 fullDeriv φ y - y * r D δ0 fullDeriv φ x) ≤ v x * v y :=
    v.map_sub_le (v.map_sub_le hRs hxy) hyx
  have sq' : (v x * v y) ^ 2 = (v x * v y) * (v x * v y) := sq _
  have h3 : v ((δ0 (x * y) - x * δ0 y - y * δ0 x) *
      (r D δ0 fullDeriv φ (x * y) - x * r D δ0 fullDeriv φ y - y * r D δ0 fullDeriv φ x)) ≤
        v 2 * (v x * v y) ^ 2 := by
    rw [map_mul, sq', ← mul_assoc]; exact mul_le_mul' hΔ hY
  have h4 : v (2 * ((x * y) * (r D δ0 fullDeriv φ x * r D δ0 fullDeriv φ y))) ≤ v 2 * (v x * v y) ^ 2 := by
    rw [map_mul, map_mul, map_mul, map_mul, sq']
    exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' hrX2 hrY))
  have h5 : v (2 * ((r D δ0 fullDeriv φ (x * y) - x * r D δ0 fullDeriv φ y - y * r D δ0 fullDeriv φ x) *
      (x * r D δ0 fullDeriv φ y))) ≤ v 2 * (v x * v y) ^ 2 := by
    rw [map_mul, map_mul, sq']; exact mul_le_mul' le_rfl (mul_le_mul' hY hxy)
  have hPowBound44 : v (2 * ((r D δ0 fullDeriv φ (x * y) - x * r D δ0 fullDeriv φ y - y * r D δ0 fullDeriv φ x) *
      (y * r D δ0 fullDeriv φ x))) ≤ v 2 * (v x * v y) ^ 2 := by
    rw [map_mul, map_mul, sq']; exact mul_le_mul' le_rfl (mul_le_mul' hY hyx)
  exact v.map_sub_le (v.map_sub_le (v.map_sub_le (v.map_add_le (v.map_sub_le hA1 hQuadOp) h3) h4) h5) hPowBound44

end Core

end directional_triple_form_bound

namespace directional_triple_form_bound

section Key
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
  {v : Valuation F Γ}

omit [Algebra K F] in
theorem valuation_mul_le_mul3 {x y x' y' : F} (hx : v x ≤ v x') (hy : v y ≤ v y') : v (x * y) ≤ v (x' * y') := by
  rw [map_mul, map_mul]; exact mul_le_mul' hx hy

omit [Algebra K F] in
theorem valuation_pow_le_pow {x y : F} (n : ℕ) (h : v x ≤ v y) : v (x ^ n) ≤ v (y ^ n) := by
  rw [map_pow, map_pow]; exact pow_le_pow_left' h n

omit [Algebra K F] in
theorem valuation_two_mul_le (x : F) : v (2 * x) ≤ v x := by
  rw [map_mul]
  refine mul_le_of_le_one_left' ?_
  rw [← one_add_one_eq_two]
  exact v.map_add_le (by simp) (by simp)

omit [Algebra K F] in
theorem valuation_two_mul_prod_le (c : Γ) {P Q : F} (hP : v P ≤ c) (hQ : v Q ≤ c) : v (2 * (P * Q)) ≤ v 2 * c ^ 2 := by
  rw [map_mul, map_mul, sq]; exact mul_le_mul' le_rfl (mul_le_mul' hP hQ)

variable (T : F → F)
  (hAddLe3 : ∀ x y, v (T (x + y) - T x - T y) ≤ v 2 * max (v x) (v y) ^ 2)
  (hmul : ∀ x y, v (T (x * y) - x ^ 2 * T y - y ^ 2 * T x) ≤ v 2 * (v x * v y) ^ 2)
  (hle : ∀ x, v (T x) ≤ v x ^ 2) {t : F} (ht : IsApproximateSquareBasis v t)
  (hB : ∀ g, v (D g * t) ≤ v g * v (D t))
include hAddLe3 hmul hle ht hB

theorem valuation_deriv_sq_cross_diff_le (g : F) : v (D t ^ 2 * T g - D g ^ 2 * T t) ≤ v (2 * g ^ 2 * D t ^ 2) := by
  obtain ⟨a, b, he⟩ := ht.2.2 g
  obtain ⟨e, hEDef⟩ : ∃ e, e = g - a ^ 2 - t * b ^ 2 := ⟨_, rfl⟩
  have hg : g = a ^ 2 + t * b ^ 2 + e := by rw [hEDef]; ring
  rw [← hEDef] at he
  have h2 : v (2 : F) ≤ 1 := by
    rw [← one_add_one_eq_two]; exact v.map_add_le (by simp) (by simp)
  have hValELeG : v e ≤ v g := he.trans (mul_le_of_le_one_left' h2)
  have hS : v (a ^ 2 + t * b ^ 2) ≤ v g := by
    rw [show a ^ 2 + t * b ^ 2 = g - e by rw [hg]; ring]
    exact (v.map_sub g e).trans (max_le le_rfl hValELeG)
  have hSpec := ht.2.1 a b
  rw [hSpec] at hS
  have ha : v a ^ 2 ≤ v g := (le_max_left _ _).trans hS
  have hTBSqLe : v t * v b ^ 2 ≤ v g := (le_max_right _ _).trans hS
  have hASqLe : v (a ^ 2) ≤ v g := by rw [map_pow]; exact ha
  have hValTBSqLe : v (t * b ^ 2) ≤ v g := by rw [map_mul, map_pow]; exact hTBSqLe
  have hS2 : v (a ^ 2 + t * b ^ 2) ≤ v g := by rw [hSpec]; exact max_le ha hTBSqLe
  have hTeLe : v (T e) ≤ v 2 * v g ^ 2 := by
    refine (hle e).trans ?_
    rw [sq, sq, ← mul_assoc]; exact mul_le_mul' he hValELeG
  have E2 := (hAddLe3 (a ^ 2 + t * b ^ 2) e).trans
    (mul_le_mul' le_rfl (pow_le_pow_left' (max_le hS2 hValELeG) 2))
  have hSumLe := (hAddLe3 (a ^ 2) (t * b ^ 2)).trans
    (mul_le_mul' le_rfl (pow_le_pow_left' (max_le hASqLe hValTBSqLe) 2))
  have hTwoATaLe : v (2 * (a ^ 2 * T a)) ≤ v 2 * v g ^ 2 :=
    valuation_two_mul_prod_le _ hASqLe ((hle a).trans ha)
  have hMulAA := hmul a a
  rw [← sq a, ← sq (v a)] at hMulAA
  have hMulSqLe := hMulAA.trans (mul_le_mul' le_rfl (pow_le_pow_left' ha 2))
  have E6 : v (2 * ((t * b ^ 2) * (t * T b))) ≤ v 2 * v g ^ 2 := by
    refine valuation_two_mul_prod_le _ hValTBSqLe ((valuation_mul_le_mul3 le_rfl ((hle b).trans_eq (map_pow v b 2).symm)).trans hValTBSqLe)
  have E7 : v (t ^ 2 * (T (b ^ 2) - b ^ 2 * T b - b ^ 2 * T b)) ≤ v 2 * v g ^ 2 := by
    have h7 := hmul b b
    rw [← sq b, ← sq (v b)] at h7
    rw [map_mul, map_pow]
    calc v t ^ 2 * v (T (b ^ 2) - b ^ 2 * T b - b ^ 2 * T b)
        ≤ v t ^ 2 * (v 2 * (v b ^ 2) ^ 2) := mul_le_mul' le_rfl h7
      _ = v 2 * (v t * v b ^ 2) ^ 2 := by rw [mul_pow, mul_left_comm]
      _ ≤ v 2 * v g ^ 2 := mul_le_mul' le_rfl (pow_le_pow_left' hTBSqLe 2)
  have E8 := hmul t (b ^ 2)
  rw [map_pow] at E8
  have hEighthSqLe := E8.trans (mul_le_mul' le_rfl (pow_le_pow_left' hTBSqLe 2))
  have hA : v (T g - (b ^ 2) ^ 2 * T t) ≤ v (2 * g ^ 2) := by
    rw [map_mul, map_pow]
    have eq : T g - (b ^ 2) ^ 2 * T t =
        T e + (T (a ^ 2 + t * b ^ 2 + e) - T (a ^ 2 + t * b ^ 2) - T e) +
        (T (a ^ 2 + t * b ^ 2) - T (a ^ 2) - T (t * b ^ 2)) + 2 * (a ^ 2 * T a) +
        (T (a ^ 2) - a ^ 2 * T a - a ^ 2 * T a) + 2 * ((t * b ^ 2) * (t * T b)) +
        t ^ 2 * (T (b ^ 2) - b ^ 2 * T b - b ^ 2 * T b) +
        (T (t * b ^ 2) - t ^ 2 * T (b ^ 2) - (b ^ 2) ^ 2 * T t) := by
      rw [← hg]; ring
    rw [eq]
    exact v.map_add_le (v.map_add_le (v.map_add_le (v.map_add_le (v.map_add_le (v.map_add_le
      (v.map_add_le hTeLe E2) hSumLe) hTwoATaLe) hMulSqLe) E6) E7) hEighthSqLe
  obtain ⟨Z, hZDef⟩ : ∃ Z, Z = 2 * a * D a + 2 * t * b * D b + D e := ⟨_, rfl⟩
  have hDgEq : D g = b ^ 2 * D t + Z := by
    rw [hZDef, hg, map_add, map_add, sq, sq, D.leibniz, D.leibniz, D.leibniz]
    simp only [smul_eq_mul]; ring
  have hDxtLe : ∀ x, v (D x * t) ≤ v (x * D t) := fun x => (hB x).trans_eq (map_mul v x (D t)).symm
  have hTZLe : v (t * Z) ≤ v (2 * (g * D t)) := by
    rw [show t * Z = 2 * (a * (D a * t)) + 2 * ((t * b) * (D b * t)) + D e * t by
      rw [hZDef]; ring]
    refine v.map_add_le (v.map_add_le ?_ ?_) ?_
    · refine (valuation_mul_le_mul3 le_rfl (valuation_mul_le_mul3 le_rfl (hDxtLe a))).trans ?_
      rw [show a * (a * D t) = a ^ 2 * D t by ring]
      exact valuation_mul_le_mul3 le_rfl (valuation_mul_le_mul3 hASqLe le_rfl)
    · refine (valuation_mul_le_mul3 le_rfl (valuation_mul_le_mul3 le_rfl (hDxtLe b))).trans ?_
      rw [show t * b * (b * D t) = (t * b ^ 2) * D t by ring]
      exact valuation_mul_le_mul3 le_rfl (valuation_mul_le_mul3 hValTBSqLe le_rfl)
    · refine (hDxtLe e).trans ?_
      rw [map_mul, map_mul, map_mul, ← mul_assoc]
      exact mul_le_mul' he le_rfl
  have hTtLe : v (T t) ≤ v (t ^ 2) := (hle t).trans_eq (map_pow v t 2).symm
  rw [hDgEq]
  rw [show D t ^ 2 * T g - (b ^ 2 * D t + Z) ^ 2 * T t =
      D t ^ 2 * (T g - (b ^ 2) ^ 2 * T t) - T t * (2 * (b ^ 2 * D t * Z)) - T t * Z ^ 2 by ring]
  refine v.map_sub_le (v.map_sub_le ?_ ?_) ?_
  · refine (valuation_mul_le_mul3 le_rfl hA).trans (le_of_eq ?_)
    congr 1; ring
  · refine (valuation_mul_le_mul3 hTtLe le_rfl).trans ?_
    rw [show t ^ 2 * (2 * (b ^ 2 * D t * Z)) = (t * b ^ 2) * (t * Z) * (2 * D t) by ring]
    refine (valuation_mul_le_mul3 (valuation_mul_le_mul3 hValTBSqLe hTZLe) le_rfl).trans ?_
    rw [show g * (2 * (g * D t)) * (2 * D t) = 2 * (2 * (g ^ 2 * D t ^ 2)) by ring]
    refine (valuation_two_mul_le _).trans (le_of_eq ?_)
    congr 1; ring
  · refine (valuation_mul_le_mul3 hTtLe le_rfl).trans ?_
    rw [show t ^ 2 * Z ^ 2 = (t * Z) ^ 2 by ring]
    refine (valuation_pow_le_pow 2 hTZLe).trans ?_
    rw [show (2 * (g * D t)) ^ 2 = 2 * (2 * (g ^ 2 * D t ^ 2)) by ring]
    refine (valuation_two_mul_le _).trans (le_of_eq ?_)
    congr 1; ring

end Key

end directional_triple_form_bound

namespace directional_triple_form_bound

section DerivationBounds2
variable {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F] {D : Derivation K F F}
  {v : Valuation F Γ} {δ0 fullDeriv q0 quadForm6 : F → F} {φ : F}
  (hc : ∀ g, v (fullDeriv g - δ0 g - φ * D g) ≤ v 2 * v g) (hQuadBounds : QuadraticCorrectionBounds v δ0 q0)
  (f1 : QuadraticCorrectionBounds v fullDeriv quadForm6) (a0 : IsApproximateDerivation2 2 v δ0) {t : F} (ht : IsApproximateSquareBasis v t)
  (hB : ∀ g, v (D g * t) ≤ v g * v (D t)) (hDtNeZero2 : D t ≠ 0)
include hc hQuadBounds f1 a0 ht hB hDtNeZero2

theorem triple_form_difference_bound {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    v (quadraticSymbol D fullDeriv quadForm6 g h - quadraticSymbol D δ0 q0 g h) ≤ v 2 * size D v δ0 g h ^ 2 := by
  have hCorrection := valuation_deriv_sq_cross_diff_le (quadraticCorrectionDefect D δ0 fullDeriv q0 quadForm6 φ) (correction_residual_add_bound hc hQuadBounds f1 a0) (correction_defect_mul_error_le hc hQuadBounds f1 a0)
    (valuation_correction_defect_le_sq hc hQuadBounds f1) ht hB
  have hDecomp : ∀ z, quadForm6 z = q0 z + quadraticCorrectionDefect D δ0 fullDeriv q0 quadForm6 φ z + r D δ0 fullDeriv φ z ^ 2 := fun z => by
    unfold quadraticCorrectionDefect; ring
  have hDeltaEq : ∀ z, fullDeriv z = δ0 z + φ * D z + 2 * r D δ0 fullDeriv φ z := delta_eq_base_add_deriv_add_remainder D δ0 fullDeriv φ
  have hTwist := valuation_correction_defect_le_sq hc hQuadBounds f1
  have hR := valuation_remainder_le hc
  generalize quadraticCorrectionDefect D δ0 fullDeriv q0 quadForm6 φ = T at hCorrection hDecomp hTwist
  generalize r D δ0 fullDeriv φ = R at hDecomp hDeltaEq hR
  have hκ : ∀ z, v (T z - D z ^ 2 * (T t / D t ^ 2)) ≤ v (2 * z ^ 2) := by
    intro z
    have hpos : 0 < v (D t ^ 2) := zero_lt_iff.mpr ((v.ne_zero_iff).mpr (pow_ne_zero 2 hDtNeZero2))
    have e : D t ^ 2 * (T z - D z ^ 2 * (T t / D t ^ 2)) = D t ^ 2 * T z - D z ^ 2 * T t := by
      field_simp
    have k := hCorrection z
    rw [← e, show 2 * z ^ 2 * D t ^ 2 = D t ^ 2 * (2 * z ^ 2) by ring, map_mul, map_mul] at k
    exact (mul_le_mul_iff_right₀ hpos).mp k
  have hj : v (halfSymbol D δ0 g h) ≤ size D v δ0 g h := le_max_left _ _
  have hBlockGLe : v (logDeriv2 D g) ≤ size D v δ0 g h := (le_max_left _ _).trans (le_max_right _ _)
  have hBlockHLe : v (logDeriv2 D h) ≤ size D v δ0 g h := (le_max_right _ _).trans (le_max_right _ _)
  have hρ : ∀ z, z ≠ 0 → v (R z / z) ≤ 1 := fun z hz => by
    rw [Valuation.map_div]
    exact (div_le_one₀ (zero_lt_iff.mpr ((v.ne_zero_iff).mpr hz))).mpr (hR z)
  have eq : quadraticSymbol D fullDeriv quadForm6 g h - quadraticSymbol D δ0 q0 g h =
      2 * (halfSymbol D δ0 g h * (R g / g * logDeriv2 D h - R h / h * logDeriv2 D g)) +
      2 * ((R g / g) ^ 2 * logDeriv2 D h ^ 2 + (R h / h) ^ 2 * logDeriv2 D g ^ 2 -
        (R g / g * (R h / h)) * (logDeriv2 D g * logDeriv2 D h)) +
      2 * ((T t / D t ^ 2 * logDeriv2 D h ^ 2) * logDeriv2 D g ^ 2) +
      (T g - D g ^ 2 * (T t / D t ^ 2)) / g ^ 2 * logDeriv2 D h ^ 2 +
      (T h - D h ^ 2 * (T t / D t ^ 2)) / h ^ 2 * logDeriv2 D g ^ 2 := by
    simp only [quadraticSymbol, halfSymbol, symbol, logDeriv2]
    rw [hDeltaEq g, hDeltaEq h, hDecomp g, hDecomp h]
    ring
  rw [eq]
  have hL : v (R g / g * logDeriv2 D h - R h / h * logDeriv2 D g) ≤ size D v δ0 g h :=
    v.map_sub_le (by rw [map_mul]; exact (mul_le_of_le_one_left' (hρ g hg)).trans hBlockHLe)
      (by rw [map_mul]; exact (mul_le_of_le_one_left' (hρ h hh)).trans hBlockGLe)
  have T1 := valuation_two_mul_prod_le _ hj hL
  have hDiffLe : v (2 * ((R g / g) ^ 2 * logDeriv2 D h ^ 2 + (R h / h) ^ 2 * logDeriv2 D g ^ 2 -
      (R g / g * (R h / h)) * (logDeriv2 D g * logDeriv2 D h))) ≤ v 2 * size D v δ0 g h ^ 2 := by
    rw [map_mul]
    refine mul_le_mul' le_rfl (v.map_sub_le (v.map_add_le ?_ ?_) ?_)
    · rw [map_mul, map_pow, map_pow]
      exact (mul_le_of_le_one_left' (pow_le_one' (hρ g hg) 2)).trans (pow_le_pow_left' hBlockHLe 2)
    · rw [map_mul, map_pow, map_pow]
      exact (mul_le_of_le_one_left' (pow_le_one' (hρ h hh) 2)).trans (pow_le_pow_left' hBlockGLe 2)
    · rw [map_mul, map_mul, map_mul]
      refine (mul_le_of_le_one_left' (mul_le_one' (hρ g hg) (hρ h hh))).trans ?_
      rw [sq]; exact mul_le_mul' hBlockGLe hBlockHLe
  have hC : v (T t / D t ^ 2 * logDeriv2 D h ^ 2) ≤ 1 := by
    rw [logDeriv2, div_pow, div_mul_div_comm, Valuation.map_div]
    refine (div_le_one₀ (zero_lt_iff.mpr ((v.ne_zero_iff).mpr
      (mul_ne_zero (pow_ne_zero 2 hDtNeZero2) (pow_ne_zero 2 hh))))).mpr ?_
    calc v (T t * D h ^ 2) ≤ v (t ^ 2 * D h ^ 2) :=
          valuation_mul_le_mul3 ((hTwist t).trans_eq (map_pow v t 2).symm) le_rfl
      _ = v ((D h * t) ^ 2) := by rw [show t ^ 2 * D h ^ 2 = (D h * t) ^ 2 by ring]
      _ ≤ v ((h * D t) ^ 2) := valuation_pow_le_pow 2 ((hB h).trans_eq (map_mul v h (D t)).symm)
      _ = v (D t ^ 2 * h ^ 2) := by rw [show (h * D t) ^ 2 = D t ^ 2 * h ^ 2 by ring]
  have hTermLe : v (2 * ((T t / D t ^ 2 * logDeriv2 D h ^ 2) * logDeriv2 D g ^ 2)) ≤ v 2 * size D v δ0 g h ^ 2 := by
    rw [map_mul, map_mul]
    refine mul_le_mul' le_rfl ((mul_le_of_le_one_left' hC).trans ?_)
    rw [map_pow]; exact pow_le_pow_left' hBlockGLe 2
  have hk : ∀ z, z ≠ 0 → v ((T z - D z ^ 2 * (T t / D t ^ 2)) / z ^ 2) ≤ v 2 := fun z hz => by
    rw [Valuation.map_div, div_le_iff₀ (zero_lt_iff.mpr ((v.ne_zero_iff).mpr (pow_ne_zero 2 hz)))]
    exact (hκ z).trans_eq (map_mul v 2 (z ^ 2))
  have hQuotLe : v ((T g - D g ^ 2 * (T t / D t ^ 2)) / g ^ 2 * logDeriv2 D h ^ 2) ≤
      v 2 * size D v δ0 g h ^ 2 := by
    rw [map_mul, map_pow]; exact mul_le_mul' (hk g hg) (pow_le_pow_left' hBlockHLe 2)
  have T5 : v ((T h - D h ^ 2 * (T t / D t ^ 2)) / h ^ 2 * logDeriv2 D g ^ 2) ≤
      v 2 * size D v δ0 g h ^ 2 := by
    rw [map_mul, map_pow]; exact mul_le_mul' (hk h hh) (pow_le_pow_left' hBlockGLe 2)
  exact v.map_add_le (v.map_add_le (v.map_add_le (v.map_add_le T1 hDiffLe) hTermLe) hQuotLe) T5

end DerivationBounds2

end directional_triple_form_bound

theorem directional_triple_form_bound : DirectionalTripleFormBound := by
  intro K F _ _ _ _ _ D u hu S q0 q hb hfProp hf d g h hg hh
  obtain ⟨t, ht⟩ := hb
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨φ, hφ⟩ := S.compat d
  simp only [Nat.cast_ofNat] at hφ
  have hDtNeZero2 : D t ≠ 0 := by
    intro h0
    obtain ⟨i, j, hij⟩ := hu.exists_nondegenerate_index
    have h1 := ht.2 (u i / u j)
    rw [h0, map_zero, mul_zero] at h1
    have h2 : D (u i / u j) * t = 0 := (S.projectedUnitValuation).zero_iff.mp (le_antisymm h1 zero_le)
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact hij h3
    · exact ht.1.1 h3
  exact ArithmeticCore.DiophantineExamples.directional_triple_form_bound.triple_form_difference_bound hφ hfProp (ArithmeticCore.DiophantineExamples.directional_triple_form_bound.quadratic_bounds_at_base S d (hf d)) S.generatorPencil2
    ht.1 ht.2 hDtNeZero2 hg hh

end ArithmeticCore.DiophantineExamples
