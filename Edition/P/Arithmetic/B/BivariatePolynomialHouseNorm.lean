/- Reading edition
Defines a norm by summing coefficient houses and proves estimates for sums, products,
powers, both partial derivatives, and conversion between norm and coefficient bounds.
-/

import P.Arithmetic.P.PlaneModelHeightReductionFramework

noncomputable section
namespace ArithmeticCore.PlaneModel2
open NumberField Polynomial IntermediateField Module WithZero D

variable {K : Type} [Field K] [NumberField K]

def houseSum (P : (𝓞 K)[X][X]) : ℝ :=
  ∑ i ∈ P.support, ∑ j ∈ (P.coeff i).support, house (((P.coeff i).coeff j : 𝓞 K) : K)

section CoefficientNorms
variable {R : Type*} [Semiring R] (f : R → ℝ)

private def coeffSum3 (p : R[X]) : ℝ := ∑ j ∈ p.support, f (p.coeff j)

variable {f}

private theorem coeff_sum_eq_sum_of_support_subset2 (h0 : f 0 = 0) {p : R[X]} {s : Finset ℕ} (hs : p.support ⊆ s) :
    coeffSum3 f p = ∑ j ∈ s, f (p.coeff j) :=
  Finset.sum_subset hs fun _ _ hj => by rw [notMem_support_iff.mp hj, h0]

private theorem coeff_sum_nonneg (hnn : ∀ a, 0 ≤ f a) (p : R[X]) : 0 ≤ coeffSum3 f p :=
  Finset.sum_nonneg fun _ _ => hnn _

private theorem apply_coeff_le_coeff_sum (h0 : f 0 = 0) (hnn : ∀ a, 0 ≤ f a) (p : R[X]) (j : ℕ) :
    f (p.coeff j) ≤ coeffSum3 f p := by
  by_cases hj : j ∈ p.support
  · exact Finset.single_le_sum (f := fun i => f (p.coeff i)) (fun i _ => hnn _) hj
  · rw [notMem_support_iff.mp hj, h0]
    exact coeff_sum_nonneg hnn p

private theorem coeff_sum_zero : coeffSum3 f (0 : R[X]) = 0 := by
  simp [coeffSum3]

private theorem coeff_sum_monomial2 (h0 : f 0 = 0) (n : ℕ) (c : R) : coeffSum3 f (monomial n c) = f c := by
  rw [coeff_sum_eq_sum_of_support_subset2 h0 (support_monomial_subset n c), Finset.sum_singleton, coeff_monomial_same]

private theorem coeff_sum_add_le4 (h0 : f 0 = 0) (hSubadditive : ∀ a b, f (a + b) ≤ f a + f b) (p q : R[X]) :
    coeffSum3 f (p + q) ≤ coeffSum3 f p + coeffSum3 f q := by
  rw [coeff_sum_eq_sum_of_support_subset2 h0 (support_add (p := p) (q := q)),
    coeff_sum_eq_sum_of_support_subset2 h0 (Finset.subset_union_left (s₂ := q.support)),
    coeff_sum_eq_sum_of_support_subset2 h0 (Finset.subset_union_right (s₁ := p.support)), ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => by rw [coeff_add]; exact hSubadditive _ _

private theorem coeff_sum_sum_le2 (h0 : f 0 = 0) (hSubadditive : ∀ a b, f (a + b) ≤ f a + f b) {ι : Type*}
    (s : Finset ι) (g : ι → R[X]) : coeffSum3 f (∑ i ∈ s, g i) ≤ ∑ i ∈ s, coeffSum3 f (g i) :=
  Finset.le_sum_of_subadditive (coeffSum3 f) coeff_sum_zero.le (coeff_sum_add_le4 h0 hSubadditive) s g

private theorem coeff_sum_mul_le3 (h0 : f 0 = 0) (hSubadditive : ∀ a b, f (a + b) ≤ f a + f b)
    (hmul : ∀ a b, f (a * b) ≤ f a * f b) (p q : R[X]) :
    coeffSum3 f (p * q) ≤ coeffSum3 f p * coeffSum3 f q := by
  calc coeffSum3 f (p * q)
      = coeffSum3 f (∑ i ∈ p.support, ∑ j ∈ q.support, monomial (i + j) (p.coeff i * q.coeff j)) := by
        rw [mul_eq_sum_sum]; rfl
    _ ≤ ∑ i ∈ p.support, coeffSum3 f (∑ j ∈ q.support, monomial (i + j) (p.coeff i * q.coeff j)) :=
        coeff_sum_sum_le2 h0 hSubadditive _ _
    _ ≤ ∑ i ∈ p.support, ∑ j ∈ q.support, coeffSum3 f (monomial (i + j) (p.coeff i * q.coeff j)) :=
        Finset.sum_le_sum fun i _ => coeff_sum_sum_le2 h0 hSubadditive _ _
    _ ≤ ∑ i ∈ p.support, ∑ j ∈ q.support, f (p.coeff i) * f (q.coeff j) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
          rw [coeff_sum_monomial2 h0]; exact hmul _ _
    _ = coeffSum3 f p * coeffSum3 f q := by rw [coeffSum3, coeffSum3, Finset.sum_mul_sum]

private theorem apply_nsmul_le (h0 : f 0 = 0) (hSubadditive : ∀ a b, f (a + b) ≤ f a + f b) (m : ℕ) (a : R) :
    f (m • a) ≤ m * f a := by
  induction m with
  | zero => simp [h0]
  | succ m ih =>
    rw [succ_nsmul]
    push_cast
    linarith [hSubadditive (m • a) a]

private theorem coeff_sum_derivative_le (h0 : f 0 = 0) (hSubadditive : ∀ a b, f (a + b) ≤ f a + f b)
    (hnn : ∀ a, 0 ≤ f a) (p : R[X]) : coeffSum3 f (derivative p) ≤ p.natDegree * coeffSum3 f p := by
  calc coeffSum3 f (derivative p)
      = coeffSum3 f (∑ n ∈ p.support, C (p.coeff n * n) * X ^ (n - 1)) := by
        rw [derivative_apply]; rfl
    _ ≤ ∑ n ∈ p.support, coeffSum3 f (C (p.coeff n * n) * X ^ (n - 1)) := coeff_sum_sum_le2 h0 hSubadditive _ _
    _ ≤ ∑ n ∈ p.support, (p.natDegree : ℝ) * f (p.coeff n) := Finset.sum_le_sum fun n hn => by
        rw [C_mul_X_pow_eq_monomial, coeff_sum_monomial2 h0, ← nsmul_eq_mul']
        exact (apply_nsmul_le h0 hSubadditive n _).trans <| mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (le_natDegree_of_mem_supp n hn)) (hnn _)
    _ = p.natDegree * coeffSum3 f p := by rw [coeffSum3, Finset.mul_sum]

end CoefficientNorms

private def integerHouse (a : 𝓞 K) : ℝ := house (a : K)

private theorem integer_house_zero : integerHouse (0 : 𝓞 K) = 0 := by
  simp [integerHouse, house]

private theorem integer_house_nonneg (a : 𝓞 K) : 0 ≤ integerHouse a := house_nonneg _

private theorem integer_house_add_le (a b : 𝓞 K) : integerHouse (a + b) ≤ integerHouse a + integerHouse b := by
  simpa [integerHouse] using house_add_le (a : K) b

private theorem integer_house_mul_le (a b : 𝓞 K) : integerHouse (a * b) ≤ integerHouse a * integerHouse b := by
  simpa [integerHouse] using house_mul_le (a : K) b

private def polyHouseSum (p : (𝓞 K)[X]) : ℝ := coeffSum3 integerHouse p

private theorem poly_house_sum_zero : polyHouseSum (0 : (𝓞 K)[X]) = 0 := coeff_sum_zero

private theorem poly_house_sum_nonneg (p : (𝓞 K)[X]) : 0 ≤ polyHouseSum p :=
  coeff_sum_nonneg integer_house_nonneg p

private theorem poly_house_sum_add_le (p q : (𝓞 K)[X]) :
    polyHouseSum (p + q) ≤ polyHouseSum p + polyHouseSum q :=
  coeff_sum_add_le4 integer_house_zero integer_house_add_le p q

private theorem poly_house_sum_mul_le (p q : (𝓞 K)[X]) :
    polyHouseSum (p * q) ≤ polyHouseSum p * polyHouseSum q :=
  coeff_sum_mul_le3 integer_house_zero integer_house_add_le integer_house_mul_le p q

private theorem house_sum_eq_coeff_sum (P : (𝓞 K)[X][X]) : houseSum P = coeffSum3 polyHouseSum P := rfl

theorem house_sum_nonneg (P : (𝓞 K)[X][X]) : 0 ≤ houseSum P :=
  coeff_sum_nonneg poly_house_sum_nonneg P

theorem house_coeff_coeff_le_house_sum (P : (𝓞 K)[X][X]) (i j : ℕ) :
    house (((P.coeff i).coeff j : 𝓞 K) : K) ≤ houseSum P :=
  (apply_coeff_le_coeff_sum integer_house_zero integer_house_nonneg (P.coeff i) j).trans
    ((apply_coeff_le_coeff_sum poly_house_sum_zero poly_house_sum_nonneg P i).trans_eq (house_sum_eq_coeff_sum P).symm)

theorem house_sum_C (p : (𝓞 K)[X]) :
    houseSum (C p) = ∑ j ∈ p.support, house ((p.coeff j : 𝓞 K) : K) := by
  rw [house_sum_eq_coeff_sum, ← monomial_zero_left, coeff_sum_monomial2 poly_house_sum_zero]
  rfl

theorem house_sum_add_le (P Q : (𝓞 K)[X][X]) : houseSum (P + Q) ≤ houseSum P + houseSum Q :=
  coeff_sum_add_le4 poly_house_sum_zero poly_house_sum_add_le P Q

theorem house_sum_mul_le (P Q : (𝓞 K)[X][X]) : houseSum (P * Q) ≤ houseSum P * houseSum Q :=
  coeff_sum_mul_le3 poly_house_sum_zero poly_house_sum_add_le poly_house_sum_mul_le P Q

theorem house_sum_pow_le (P : (𝓞 K)[X][X]) (n : ℕ) : houseSum (P ^ n) ≤ max 1 (houseSum P) ^ n := by
  induction n with
  | zero =>
    have h1 : house (1 : K) = 1 := by simpa using house_pow (1 : K) 0
    rw [pow_zero, pow_zero, house_sum_eq_coeff_sum, ← C_1, ← monomial_zero_left,
      coeff_sum_monomial2 poly_house_sum_zero, polyHouseSum, ← C_1, ← monomial_zero_left,
      coeff_sum_monomial2 integer_house_zero, integerHouse]
    simp [h1]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (house_sum_mul_le _ _).trans <| mul_le_mul ih (le_max_right _ _) (house_sum_nonneg P)
      (pow_nonneg (zero_le_one.trans (le_max_left _ _)) n)

theorem house_sum_derivative_le (P : (𝓞 K)[X][X]) :
    houseSum (derivative P) ≤ P.natDegree * houseSum P :=
  coeff_sum_derivative_le poly_house_sum_zero poly_house_sum_add_le poly_house_sum_nonneg P

theorem house_sum_coeff_derivative_le (P : (𝓞 K)[X][X]) (n : ℕ) (hn : ∀ i, (P.coeff i).natDegree ≤ n) :
    houseSum (P.sum fun i p => monomial i (derivative p)) ≤ n * houseSum P := by
  rw [house_sum_eq_coeff_sum, house_sum_eq_coeff_sum, Polynomial.sum_def]
  calc coeffSum3 polyHouseSum (∑ i ∈ P.support, monomial i (derivative (P.coeff i)))
      ≤ ∑ i ∈ P.support, coeffSum3 polyHouseSum (monomial i (derivative (P.coeff i))) :=
        coeff_sum_sum_le2 poly_house_sum_zero poly_house_sum_add_le _ _
    _ ≤ ∑ i ∈ P.support, (n : ℝ) * polyHouseSum (P.coeff i) := Finset.sum_le_sum fun i _ => by
        rw [coeff_sum_monomial2 poly_house_sum_zero]
        exact (coeff_sum_derivative_le integer_house_zero integer_house_add_le integer_house_nonneg _).trans <|
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hn i)) (poly_house_sum_nonneg _)
    _ = n * coeffSum3 polyHouseSum P := by rw [coeffSum3, Finset.mul_sum]

private theorem house_coeff_coeff_le_exp_of_sized {P : (𝓞 K)[X][X]} {n : ℕ} {Λ : ℝ} (h : Sized2 P n Λ) (i j : ℕ) :
    house (((P.coeff i).coeff j : 𝓞 K) : K) ≤ Real.exp Λ := by
  have hl := (h.2 i).2 j
  rw [Real.log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one (le_max_left _ _))] at hl
  exact (le_max_right _ _).trans hl

theorem house_sum_le_of_sized {P : (𝓞 K)[X][X]} {n : ℕ} {Λ : ℝ} (h : Sized2 P n Λ) :
    houseSum P ≤ (n + 1) ^ 2 * Real.exp Λ := by
  rw [house_sum_eq_coeff_sum, coeff_sum_eq_sum_of_support_subset2 poly_house_sum_zero (supp_subset_range (Nat.lt_succ_of_le h.1))]
  calc ∑ i ∈ Finset.range (n + 1), polyHouseSum (P.coeff i)
      ≤ ∑ i ∈ Finset.range (n + 1), ((n + 1) * Real.exp Λ : ℝ) := Finset.sum_le_sum fun i _ => by
        rw [polyHouseSum, coeff_sum_eq_sum_of_support_subset2 integer_house_zero
          (supp_subset_range (Nat.lt_succ_of_le (h.2 i).1))]
        calc ∑ j ∈ Finset.range (n + 1), integerHouse ((P.coeff i).coeff j)
            ≤ ∑ j ∈ Finset.range (n + 1), Real.exp Λ :=
              Finset.sum_le_sum fun j _ => house_coeff_coeff_le_exp_of_sized h i j
          _ = (n + 1) * Real.exp Λ := by simp
    _ = (n + 1) ^ 2 * Real.exp Λ := by simp; ring

theorem sized_of_house_sum_le {P : (𝓞 K)[X][X]} {n : ℕ} {Λ : ℝ} (hΛ : 0 ≤ Λ) (hDegLe81 : P.natDegree ≤ n)
    (hCoeffDegreeLe : ∀ i, (P.coeff i).natDegree ≤ n) (h : houseSum P ≤ Real.exp Λ) : Sized2 P n Λ := by
  refine ⟨hDegLe81, fun i => ⟨hCoeffDegreeLe i, fun j => ?_⟩⟩
  rw [Real.log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one (le_max_left _ _))]
  exact max_le (Real.one_le_exp hΛ) ((house_coeff_coeff_le_house_sum P i j).trans h)

end ArithmeticCore.PlaneModel2
