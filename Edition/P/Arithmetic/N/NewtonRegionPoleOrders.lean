/- Reading edition
Gives membership facts for the lattice region under the Newton line and order bounds for
monomials. Shows that the plane equation forces pole orders in ratio b over a, and that y
is regular where x is.
-/

import P.Arithmetic.S.ScalarExtensionModuliFramework
import P.Arithmetic.F.FrameDerivationAtUniformizer

namespace ArithmeticCore.ValuedFunctionFields.curve2.PlanePresentation

open ArithmeticCore.ValuedFunctionFields ArithmeticCore.ValuedFunctionFields.curve2

theorem mem_newtonRegion_iff {a b : ℕ} {p : ℕ × ℕ} :
    p ∈ le_ack_five_factorial_add a b ↔ (p.1 < b + 1 ∧ p.2 < a) ∧ a * p.1 + b * p.2 ≤ a * b := by
  simp [le_ack_five_factorial_add, Finset.mem_filter, Finset.mem_product]

theorem corner_mem_newtonRegion {a b : ℕ} (ha : 0 < a) : (b, 0) ∈ le_ack_five_factorial_add a b := by
  rw [mem_newtonRegion_iff]
  exact ⟨⟨Nat.lt_succ_self b, ha⟩, by simp⟩

theorem min_lt_monomial_order {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    {p : ℕ × ℕ} (hp : p ∈ le_ack_five_factorial_add a b) (hNonzero : p ≠ (b, 0)) {v w : ℤ} (hWitness : v < 0) :
    min ((a : ℤ) * w) ((b : ℤ) * v) < (p.1 : ℤ) * v + (p.2 : ℤ) * w := by
  obtain ⟨⟨-, hj⟩, hw⟩ := mem_newtonRegion_iff.mp hp
  obtain ⟨i, j⟩ := p
  simp only at hj hw ⊢
  have hlt : a * i + b * j < a * b := by
    rcases lt_or_eq_of_le hw with h | h
    · exact h
    exfalso
    have hdvd : a ∣ b * j := ⟨b - i, by rw [Nat.mul_sub, ← h]; omega⟩
    have hj0 : j = 0 := Nat.eq_zero_of_dvd_of_lt (hab.dvd_of_dvd_mul_left hdvd) hj
    subst hj0
    have : i = b := by
      simp only [mul_zero, add_zero] at h
      exact Nat.eq_of_mul_eq_mul_left ha h
    exact hNonzero (by rw [this])
  have hlt' : (a : ℤ) * i + b * j < a * b := by exact_mod_cast hlt
  set M := min ((a : ℤ) * w) ((b : ℤ) * v) with hM
  have h1 : M ≤ a * w := min_le_left _ _
  have h2 : M ≤ b * v := min_le_right _ _
  have hbv : (b : ℤ) * v < 0 := mul_neg_of_pos_of_neg (by exact_mod_cast hb) hWitness
  have hMNeg : M < 0 := lt_of_le_of_lt h2 hbv
  have e1 : ((a : ℤ) * i) * M ≤ ((a : ℤ) * i) * (b * v) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have e2 : ((b : ℤ) * j) * M ≤ ((b : ℤ) * j) * (a * w) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have hMulLt : ((a : ℤ) * b) * M < ((a : ℤ) * i + b * j) * M := mul_lt_mul_of_neg_right hlt' hMNeg
  have hABPos : (0 : ℤ) < a * b := by positivity
  by_contra hcon
  have hLeOfNotLt := not_lt.mp hcon
  nlinarith

theorem pole_lt_monomial_order {a b : ℕ} {p : ℕ × ℕ} (hp : p ∈ le_ack_five_factorial_add a b) {v w : ℤ}
    (hWitness : 0 ≤ v) (hw : w < 0) : (a : ℤ) * w < (p.1 : ℤ) * v + (p.2 : ℤ) * w := by
  have hj : (p.2 : ℤ) < a := by exact_mod_cast (mem_newtonRegion_iff.mp hp).1.2
  have hi : (0 : ℤ) ≤ (p.1 : ℤ) * v := mul_nonneg (by positivity) hWitness
  nlinarith

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

theorem order_pow24 (hM : OrderMul) (P : Place5 k F) {y : F} {j : ℕ} (h : y ≠ 0 ∨ j = 0) :
    P.order3 (y ^ j) = j * P.order3 y := by
  rcases h with h | h
  · exact P.order_pow18 hM h j
  · subst h
    simp [P.order_one13 hM]

theorem monomial_order_bound (hM : OrderMul) (hC : orderConstZero) (P : Place5 k F) {x y : F} (hx : x ≠ 0)
    (c : k) (i j : ℕ) {n : ℤ} (hn : (y ≠ 0 ∨ j = 0) → n ≤ i * P.order3 x + j * P.order3 y) :
    P.OrderAtLeast3 n (algebraMap k F c * x ^ i * y ^ j) := by
  by_cases hc : c = 0
  · exact Or.inl (by simp [hc])
  by_cases hy : y = 0 ∧ j ≠ 0
  · exact Or.inl (by simp [hy.1, zero_pow hy.2])
  have h' : y ≠ 0 ∨ j = 0 := by tauto
  have hYPowNe : y ^ j ≠ 0 := by
    rcases h' with h' | h'
    · exact pow_ne_zero j h'
    · simp [h']
  refine Or.inr ?_
  rw [mul_assoc, P.order_const_mul hM hC hc, hM k F P _ _ (pow_ne_zero i hx) hYPowNe,
    P.order_pow18 hM hx, order_pow24 hM P h']
  exact hn h'

theorem add_ne_zero_of_higher_order (hM : OrderMul) (P : Place5 k F) {u s : F} (hu : u ≠ 0)
    (hs : P.OrderAtLeast3 (P.order3 u + 1) s) : u + s ≠ 0 := by
  intro h
  have hus : u = -s := eq_neg_of_add_eq_zero_left h
  have := P.bounded_neg7 hM hs
  rw [← hus] at this
  have := (P.upperTail_iff_of_ne_zero hu).mp this
  omega

variable {a b : ℕ} {c : ℕ × ℕ → k}

omit [IsCurveFunctionField k F] in
theorem aeval_planeCurvePoly (x y : F) :
    MvPolynomial.aeval ![x, y] (planeCurvePolynomial a b c) =
      y ^ a + ∑ p ∈ le_ack_five_factorial_add a b, algebraMap k F (c p) * x ^ p.1 * y ^ p.2 := by
  simp [planeCurvePolynomial, map_sum]

theorem pole_orders_ratio (h : FunctionFieldInputs) (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hc : c (b, 0) ≠ 0) {x y : F} (hx : x ≠ 0)
    (heq : y ^ a + ∑ p ∈ le_ack_five_factorial_add a b, algebraMap k F (c p) * x ^ p.1 * y ^ p.2 = 0)
    (P : Place5 k F) (hP : P.order3 x < 0) : (a : ℤ) * P.order3 y = b * P.order3 x := by
  have hM := h.existence3
  have hC := h.valZero
  have hA := h.dualSpan
  by_contra hNonzero
  rw [← Finset.add_sum_erase _ _ (corner_mem_newtonRegion ha), pow_zero, mul_one] at heq
  dsimp only at heq
  set T := ∑ p ∈ (le_ack_five_factorial_add a b).erase (b, 0), algebraMap k F (c p) * x ^ p.1 * y ^ p.2 with hT
  have hBoundMin : P.OrderAtLeast3 (min ((a : ℤ) * P.order3 y) ((b : ℤ) * P.order3 x) + 1) T := by
    refine P.bounded_sum27 hA _ _ _ fun p hp => monomial_order_bound hM hC P hx _ _ _ fun _ => ?_
    exact min_lt_monomial_order ha hb hab (Finset.mem_of_mem_erase hp)
      (Finset.ne_of_mem_erase hp) hP
  have hcx : algebraMap k F (c (b, 0)) * x ^ b ≠ 0 :=
    mul_ne_zero ((map_ne_zero _).mpr hc) (pow_ne_zero _ hx)
  have hValMul : P.order3 (algebraMap k F (c (b, 0)) * x ^ b) = b * P.order3 x := by
    rw [P.order_const_mul hM hC hc, P.order_pow18 hM hx]
  rcases lt_or_gt_of_ne hNonzero with hlt | hlt
  ·
    have hy : y ≠ 0 := by
      rintro rfl
      have := P.valuation_order_zero
      rw [this] at hlt
      have : (b : ℤ) * P.order3 x < 0 := mul_neg_of_pos_of_neg (by exact_mod_cast hb) hP
      omega
    have hya : P.order3 (y ^ a) = a * P.order3 y := P.order_pow18 hM hy a
    refine add_ne_zero_of_higher_order hM P (u := y ^ a) (s := algebraMap k F (c (b, 0)) * x ^ b + T)
      (pow_ne_zero a hy) ?_ (by linear_combination heq)
    rw [hya]
    refine hA k F P _ _ _ (Or.inr (by rw [hValMul]; omega)) ?_
    rwa [min_eq_left hlt.le] at hBoundMin
  ·
    refine add_ne_zero_of_higher_order hM P (s := y ^ a + T) hcx ?_ (by linear_combination heq)
    rw [hValMul]
    refine hA k F P _ _ _ ?_ ?_
    · by_cases hy : y = 0
      · exact Or.inl (by simp [hy, ha.ne'])
      · exact Or.inr (by rw [P.order_pow18 hM hy]; omega)
    · rwa [min_eq_right hlt.le] at hBoundMin

theorem regular_of_x_regular (h : FunctionFieldInputs) {x y : F} (hx : x ≠ 0)
    (heq : y ^ a + ∑ p ∈ le_ack_five_factorial_add a b, algebraMap k F (c p) * x ^ p.1 * y ^ p.2 = 0)
    (P : Place5 k F) (hP : 0 ≤ P.order3 x) : P.OrderAtLeast3 0 y := by
  have hM := h.existence3
  by_cases hy : y = 0
  · exact Or.inl hy
  refine Or.inr (not_lt.mp fun hw => add_ne_zero_of_higher_order hM P (pow_ne_zero a hy) ?_ heq)
  rw [P.order_pow18 hM hy]
  refine P.bounded_sum27 h.dualSpan _ _ _ fun p hp => monomial_order_bound hM h.valZero P hx _ _ _ fun _ => ?_
  have := pole_lt_monomial_order hp hP hw
  omega

end ArithmeticCore.ValuedFunctionFields.curve2.PlanePresentation
