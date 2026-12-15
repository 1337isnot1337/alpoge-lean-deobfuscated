/- Reading edition
Combines polynomial valuation estimates, derivative order bounds at infinity, and a graph
maximum principle to derive the 2-adic four-polynomial degree bound from auxiliary
hypotheses.
-/

import P.Arithmetic.F.FourPolynomialDegreeAndPlaceReductions

noncomputable section

namespace ArithmeticCore.DiophantineExamples

open ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth Polynomial Equiv
open Classical

namespace padic_degree_bound_of_auxiliary_bounds

def mk (r : ℝ) (k : ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex (r, k)) : Multiplicative (ℝ ×ₗ ℤ)) : WithZero _)

lemma mk_ne_zero2 (r : ℝ) (k : ℤ) : mk r k ≠ 0 := WithZero.coe_ne_zero

lemma dim_mk (r : ℝ) (k : ℤ) : size2 (mk r k) = r := by
  simp [size2, mk]

lemma valuationOrder_mk2 (r : ℝ) (k : ℤ) : secondaryOrder (mk r k) = -k := by
  simp [secondaryOrder, mk]


lemma eq_mk_dim_order2 {γ : Γ} (h : γ ≠ 0) : γ = mk (size2 γ) (-secondaryOrder γ) := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp only [size2, secondaryOrder, mk, h, ↓reduceDIte, neg_neg, WithZero.unzero_coe]
  congr 1

lemma mk_mul_mk2 (r r' : ℝ) (k k' : ℤ) : mk r k * mk r' k' = mk (r + r') (k + k') := by
  simp only [mk, ← WithZero.coe_mul]
  rfl

lemma mk_zero_zero6 : mk 0 0 = 1 := rfl

lemma valuationOrder_one6 : secondaryOrder (1 : Γ) = 0 := by rw [← mk_zero_zero6, valuationOrder_mk2]; rfl

lemma dim_one18 : size2 (1 : Γ) = 0 := by rw [← mk_zero_zero6, dim_mk]

lemma mk_le_mk_iff2 (r r' : ℝ) (k k' : ℤ) : mk r k ≤ mk r' k' ↔ r < r' ∨ r = r' ∧ k ≤ k' := by
  simp only [mk, WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  exact Prod.Lex.toLex_le_toLex

lemma valuationOrder_mul6 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : secondaryOrder (a * b) = secondaryOrder a + secondaryOrder b := by
  rw [eq_mk_dim_order2 ha, eq_mk_dim_order2 hb, mk_mul_mk2, valuationOrder_mk2, valuationOrder_mk2, valuationOrder_mk2]; ring

lemma dim_mul25 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : size2 (a * b) = size2 a + size2 b := by
  rw [eq_mk_dim_order2 ha, eq_mk_dim_order2 hb, mk_mul_mk2, dim_mk, dim_mk, dim_mk]

lemma valuationOrder_pow4 {a : Γ} (ha : a ≠ 0) (n : ℕ) : secondaryOrder (a ^ n) = n * secondaryOrder a := by
  induction n with
  | zero => simp [valuationOrder_one6]
  | succ n ih => rw [pow_succ, valuationOrder_mul6 (pow_ne_zero _ ha) ha, ih]; push_cast; ring

lemma dim_pow {a : Γ} (ha : a ≠ 0) (n : ℕ) : size2 (a ^ n) = n * size2 a := by
  induction n with
  | zero => simp [dim_one18]
  | succ n ih => rw [pow_succ, dim_mul25 (pow_ne_zero _ ha) ha, ih]; push_cast; ring

lemma valuationOrder_inv3 {a : Γ} (ha : a ≠ 0) : secondaryOrder a⁻¹ = -secondaryOrder a := by
  have h := valuationOrder_mul6 (inv_ne_zero ha) ha
  rw [inv_mul_cancel₀ ha] at h
  rw [valuationOrder_one6] at h
  omega

lemma le_one_iff_order_nonneg6 {a : Γ} (ha : a ≠ 0) (hl : size2 a = 0) : a ≤ 1 ↔ 0 ≤ secondaryOrder a := by
  have e := eq_mk_dim_order2 ha
  rw [hl] at e
  rw [e, ← mk_zero_zero6, mk_le_mk_iff2, valuationOrder_mk2]
  constructor
  · rintro (h | ⟨-, h⟩)
    · exact absurd h (lt_irrefl _)
    · omega
  · intro h; right; exact ⟨rfl, by omega⟩

lemma lt_one_iff_order_pos3 {a : Γ} (ha : a ≠ 0) (hl : size2 a = 0) : a < 1 ↔ 0 < secondaryOrder a := by
  have e := eq_mk_dim_order2 ha
  rw [hl] at e
  rw [← not_le, e, ← mk_zero_zero6, mk_le_mk_iff2, valuationOrder_mk2]
  constructor
  · intro h; by_contra h'; exact h (Or.inr ⟨rfl, by omega⟩)
  · rintro h (h' | ⟨-, h'⟩)
    · exact absurd h' (lt_irrefl _)
    · omega

lemma lt_one_of_dim_neg {a : Γ} (ha : a ≠ 0) (hl : size2 a < 0) : a < 1 := by
  have e := eq_mk_dim_order2 ha
  rw [← not_le, e, ← mk_zero_zero6, mk_le_mk_iff2]
  rintro (h | ⟨h, -⟩) <;> linarith

lemma dim_neg_of_lt_one_of_order_zero2 {a : Γ} (ha : a ≠ 0) (h : a < 1) (ho : secondaryOrder a = 0) : size2 a < 0 := by
  have e := eq_mk_dim_order2 ha
  rw [ho] at e
  rw [e, ← mk_zero_zero6, ← not_le, mk_le_mk_iff2] at h
  by_contra h'
  push Not at h'
  rcases eq_or_lt_of_le h' with h'' | h''
  · exact h (Or.inr ⟨h'', le_refl _⟩)
  · exact h (Or.inl h'')

lemma eq_one_of_dim_order_zero12 {a : Γ} (ha : a ≠ 0) (hl : size2 a = 0) (ho : secondaryOrder a = 0) : a = 1 := by
  rw [eq_mk_dim_order2 ha, hl, ho]; rfl

end padic_degree_bound_of_auxiliary_bounds

namespace padic_degree_bound_of_auxiliary_bounds
variable {K : Type} [Field K]

lemma valuation_algebraMap_const {v : Valuation (RatFunc K) Γ} (hWitness : IsGeometricValuation K v) {c : K} (hc : c ≠ 0) :
    v (algebraMap K (RatFunc K) c) = 1 :=
  eq_one_of_dim_order_zero12 (v.ne_zero_iff.2 ((_root_.map_ne_zero _).2 hc)) (hWitness.1 _) (hWitness.2 c)

lemma place_monomial_eq_X_pow {v : Valuation (RatFunc K) Γ} (hWitness : IsGeometricValuation K v) {c : K} (hc : c ≠ 0) (n : ℕ) :
    v (algebraMap K[X] (RatFunc K) (C c * X ^ n)) = v RatFunc.X ^ n := by
  rw [map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X, map_mul, map_pow,
    ← RatFunc.algebraMap_eq_C, valuation_algebraMap_const hWitness hc, one_mul]

lemma place_poly_le_one_of_X_le_one {v : Valuation (RatFunc K) Γ} (hWitness : IsGeometricValuation K v) (hX : v RatFunc.X ≤ 1) (p : K[X]) :
    v (algebraMap K[X] (RatFunc K) p) ≤ 1 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact v.map_add_le hp hq
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial]
    by_cases hc : c = 0
    · simp [hc]
    · rw [place_monomial_eq_X_pow hWitness hc]; exact pow_le_one' hX n

lemma place_poly_eq_one_of_eval_ne_zero {v : Valuation (RatFunc K) Γ} (hWitness : IsGeometricValuation K v) (hX : v RatFunc.X ≤ 1) {b : K}
    (hb : v (RatFunc.X - algebraMap K (RatFunc K) b) < 1) (p : K[X]) (hp : p.eval b ≠ 0) :
    v (algebraMap K[X] (RatFunc K) p) = 1 := by
  obtain ⟨s, hs⟩ := X_sub_C_dvd_sub_C_eval (a := b) (p := p)
  have e : p = C (p.eval b) + (X - C b) * s := by rw [← hs]; ring
  have h1 : v (algebraMap K[X] (RatFunc K) (C (p.eval b))) = 1 := by
    rw [RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C]; exact valuation_algebraMap_const hWitness hp
  have h2 : v (algebraMap K[X] (RatFunc K) ((X - C b) * s)) < 1 := by
    rw [map_mul, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C,
      ← RatFunc.algebraMap_eq_C, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (place_poly_le_one_of_X_le_one hWitness hX s)) hb
  rw [e, map_add, Valuation.map_add_eq_of_lt_left v (by rwa [h1]), h1]

lemma exists_root_of_valuation_lt_one [IsAlgClosed K] {v : Valuation (RatFunc K) Γ} (hWitness : IsGeometricValuation K v)
    {p : K[X]} (hp : p ≠ 0) (h : v (algebraMap K[X] (RatFunc K) p) < 1) :
    ∃ b, p.eval b = 0 ∧ v (RatFunc.X - algebraMap K (RatFunc K) b) < 1 := by
  by_contra hNonzero
  push Not at hNonzero
  have hr := C_leadingCoeff_mul_prod_multiset_X_sub_C
    (splits_iff_card_roots.mp (IsAlgClosed.splits p))
  refine (not_le.2 h) ?_
  rw [← hr, map_mul, map_mul, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C,
    valuation_algebraMap_const hWitness (leadingCoeff_ne_zero.2 hp), one_mul, map_multiset_prod, map_multiset_prod]
  apply Multiset.one_le_prod
  intro a ha
  simp only [Multiset.map_map, Multiset.mem_map, Function.comp] at ha
  obtain ⟨b, hb, rfl⟩ := ha
  rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C]
  exact hNonzero b ((mem_roots hp).1 hb)

lemma place_poly_le_X_pow_natDegree {v : Valuation (RatFunc K) Γ} (hWitness : IsGeometricValuation K v) (hX : 1 ≤ v RatFunc.X) (p : K[X]) :
    v (algebraMap K[X] (RatFunc K) p) ≤ v RatFunc.X ^ p.natDegree := by
  conv_lhs => rw [as_sum_range_C_mul_X_pow p]
  rw [map_sum]
  apply v.map_sum_le
  intro i hi
  by_cases hc : p.coeff i = 0
  · simp [hc]
  · rw [place_monomial_eq_X_pow hWitness hc]
    exact pow_le_pow_right₀ hX (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

lemma place_poly_eq_X_pow_of_one_lt_X {v : Valuation (RatFunc K) Γ} (hWitness : IsGeometricValuation K v) (hX : 1 < v RatFunc.X) {p : K[X]}
    (hp : p ≠ 0) : v (algebraMap K[X] (RatFunc K) p) = v RatFunc.X ^ p.natDegree := by
  conv_lhs => rw [← eraseLead_add_C_mul_X_pow p]
  have hm := place_monomial_eq_X_pow hWitness (leadingCoeff_ne_zero.2 hp) p.natDegree
  rw [map_add, Valuation.map_add_eq_of_lt_right v, hm]
  rw [hm]
  rcases eraseLead_natDegree_lt_or_eraseLead_eq_zero p with h | h
  · exact lt_of_le_of_lt (place_poly_le_X_pow_natDegree hWitness hX.le _) (pow_lt_pow_right₀ hX h)
  · rw [h, map_zero, v.map_zero]
    exact pow_pos (lt_trans zero_lt_one hX) _

lemma order_poly_of_one_lt_X {v : Valuation (RatFunc K) Γ} (hWitness : IsGeometricValuation K v) (hX : 1 < v RatFunc.X) {p : K[X]}
    (hp : p ≠ 0) : secondaryOrder (v (algebraMap K[X] (RatFunc K) p)) = p.natDegree * secondaryOrder (v RatFunc.X) := by
  rw [place_poly_eq_X_pow_of_one_lt_X hWitness hX hp, valuationOrder_pow4 (v.ne_zero_iff.2 RatFunc.X_ne_zero)]

variable (D : Derivation K (RatFunc K) (RatFunc K))

lemma derivation_algebraMap_polynomial (hD : D RatFunc.X = 1) (p : K[X]) :
    D (algebraMap K[X] (RatFunc K) p) = algebraMap K[X] (RatFunc K) (derivative p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, derivative_add, map_add]
  | monomial n c =>
    have e1 : ∀ m (a : K), algebraMap K[X] (RatFunc K) (monomial m a) = a • RatFunc.X ^ m := by
      intro m a
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_C,
        RatFunc.algebraMap_X, ← RatFunc.algebraMap_eq_C, Algebra.smul_def]
    rw [e1, D.map_smul, D.leibniz_pow, hD, derivative_monomial, e1]
    simp only [Algebra.smul_def, nsmul_eq_mul, map_mul, map_natCast, Algebra.algebraMap_self,
      RingHom.id_apply]
    try ring

lemma deriv_div_mul_sq {a b : RatFunc K} (hb : b ≠ 0) : D (a / b) * b ^ 2 = b * D a - a * D b := by
  have h := D.leibniz (a / b) b
  rw [div_mul_cancel₀ a hb, smul_eq_mul, smul_eq_mul] at h
  rw [h]; field_simp; ring

lemma wronskian_natDegree_add_one_le (p q : K[X]) (h : derivative p * q - p * derivative q ≠ 0) :
    (derivative p * q - p * derivative q).natDegree + 1 ≤ p.natDegree + q.natDegree := by
  have hA : derivative p * q = 0 ∨
      (derivative p * q).natDegree + 1 ≤ p.natDegree + q.natDegree := by
    by_cases hp : p.natDegree = 0
    · left; rw [derivative_of_natDegree_zero hp, zero_mul]
    · right
      have := natDegree_derivative_lt hp
      have := natDegree_mul_le (p := derivative p) (q := q)
      omega
  have hB : p * derivative q = 0 ∨
      (p * derivative q).natDegree + 1 ≤ p.natDegree + q.natDegree := by
    by_cases hq : q.natDegree = 0
    · left; rw [derivative_of_natDegree_zero hq, mul_zero]
    · right
      have := natDegree_derivative_lt hq
      have := natDegree_mul_le (p := p) (q := derivative q)
      omega
  have hs := natDegree_sub_le (derivative p * q) (p * derivative q)
  rcases hA with hA | hA <;> rcases hB with hB | hB
  · exact absurd (by rw [hA, hB, sub_zero]) h
  · rw [hA, zero_sub, natDegree_neg]
    rw [hA, zero_sub] at h
    exact hB
  · rw [hB, sub_zero]; rw [hB, sub_zero] at h; omega
  · have := max_le_iff.2 ⟨Nat.le_of_succ_le hA, Nat.le_of_succ_le hB⟩
    omega

end padic_degree_bound_of_auxiliary_bounds

namespace padic_degree_bound_of_auxiliary_bounds
variable {K : Type} [Field K] (D : Derivation K (RatFunc K) (RatFunc K))

lemma derivative_order_bounds_at_infinity (hD : D RatFunc.X = 1) {v : Valuation (RatFunc K) Γ} (hWitness : IsGeometricValuation K v)
    (hX : 1 < v RatFunc.X) (g : RatFunc K) (hg : D g ≠ 0) :
    (0 ≤ secondaryOrder (v g) → 2 * -secondaryOrder (v RatFunc.X) ≤ secondaryOrder (v (D g))) ∧
      -secondaryOrder (v RatFunc.X) ≤ secondaryOrder (v (D g)) - secondaryOrder (v g) := by
  have hXZero : v RatFunc.X ≠ 0 := v.ne_zero_iff.2 RatFunc.X_ne_zero
  have ho : secondaryOrder (v RatFunc.X) < 0 := by
    have := mt (le_one_iff_order_nonneg6 hXZero (hWitness.1 _)).2 (not_le.2 hX); omega
  have hinj := RatFunc.algebraMap_injective K
  obtain ⟨p, q, hq, rfl⟩ : ∃ p q : K[X], q ≠ 0 ∧
      g = algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q :=
    ⟨g.num, g.denom, g.denom_ne_zero, g.num_div_denom.symm⟩
  have hPrimeBound : algebraMap K[X] (RatFunc K) q ≠ 0 := (map_ne_zero_iff _ hinj).2 hq
  have hKey := deriv_div_mul_sq D (a := algebraMap K[X] (RatFunc K) p) hPrimeBound
  rw [derivation_algebraMap_polynomial D hD, derivation_algebraMap_polynomial D hD, ← map_mul, ← map_mul, ← map_sub] at hKey
  set r := q * derivative p - p * derivative q with hr
  have hr0 : r ≠ 0 := by
    intro h0; rw [h0, map_zero] at hKey
    exact hg ((mul_eq_zero.1 hKey).resolve_right (pow_ne_zero _ hPrimeBound))
  have hp : p ≠ 0 := by rintro rfl; simp at hg
  have hDerivNe7 : v (D (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q)) ≠ 0 :=
    v.ne_zero_iff.2 hg
  have hvAux : v (algebraMap K[X] (RatFunc K) q) ≠ 0 := v.ne_zero_iff.2 hPrimeBound
  have e1 := congrArg (fun z => secondaryOrder (v z)) hKey
  simp only [map_mul, map_pow] at e1
  rw [valuationOrder_mul6 hDerivNe7 (pow_ne_zero _ hvAux), valuationOrder_pow4 hvAux, order_poly_of_one_lt_X hWitness hX hq, order_poly_of_one_lt_X hWitness hX hr0] at e1
  have hValG : v (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q) ≠ 0 :=
    v.ne_zero_iff.2 (div_ne_zero ((map_ne_zero_iff _ hinj).2 hp) hPrimeBound)
  have e2 : secondaryOrder (v (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q)) +
      secondaryOrder (v (algebraMap K[X] (RatFunc K) q)) = secondaryOrder (v (algebraMap K[X] (RatFunc K) p)) := by
    rw [← valuationOrder_mul6 hValG hvAux, ← map_mul, div_mul_cancel₀ _ hPrimeBound]
  rw [order_poly_of_one_lt_X hWitness hX hq, order_poly_of_one_lt_X hWitness hX hp] at e2
  have hw : r = derivative p * q - p * derivative q := by rw [hr]; ring
  have hdr := wronskian_natDegree_add_one_le p q (hw ▸ hr0)
  rw [← hw] at hdr
  set o := secondaryOrder (v RatFunc.X)
  constructor
  · intro hg0
    have hpq : p.natDegree ≤ q.natDegree := by
      by_contra h; push Not at h
      have : (0 : ℤ) < (p.natDegree - q.natDegree : ℤ) := by omega
      nlinarith
    have key : r.natDegree + 2 ≤ 2 * q.natDegree := by
      rcases lt_or_eq_of_le hpq with hlt | heq
      · omega
      · set c := p.leadingCoeff / q.leadingCoeff
        have hlq : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hq
        have hc : c ≠ 0 := div_ne_zero (leadingCoeff_ne_zero.2 hp) hlq
        set p1 := p - C c * q
        have hw1 : r = derivative p1 * q - p1 * derivative q := by
          rw [hr]; simp only [p1, derivative_sub, derivative_C_mul]; ring
        have hp1 : p1 ≠ 0 := by intro h0; rw [h0] at hw1; simp at hw1; exact hr0 hw1
        have hdeg : p.degree = (C c * q).degree := by
          rw [degree_C_mul hc, degree_eq_natDegree hp, degree_eq_natDegree hq, heq]
        have hlc : p.leadingCoeff = (C c * q).leadingCoeff := by
          rw [leadingCoeff_mul, leadingCoeff_C, div_mul_cancel₀ _ hlq]
        have h1 := natDegree_lt_natDegree hp1 (degree_sub_lt_left hdeg hp hlc)
        have h2 := wronskian_natDegree_add_one_le p1 q (hw1 ▸ hr0)
        rw [← hw1] at h2
        omega
    have h3 : (0 : ℤ) ≤ 2 * q.natDegree - r.natDegree - 2 := by omega
    push_cast at e1
    nlinarith [mul_nonneg h3 (neg_nonneg.2 ho.le)]
  · have h3 : (0 : ℤ) ≤ p.natDegree + q.natDegree - r.natDegree - 1 := by omega
    push_cast at e1
    nlinarith [mul_nonneg h3 (neg_nonneg.2 ho.le)]

lemma exists_nondegenerate_index [IsAlgClosed K] [CharZero K] (hD : D RatFunc.X = 1) (u : Fin 4 → K[X])
    (hNonzero : ∀ i, u i ≠ 0) (hcop : ∀ π, Irreducible π → ∃ i, ¬ π ∣ u i) {i0 : Fin 4}
    (hd : 0 < (u i0).natDegree) :
    ∃ i j, D (algebraMap K[X] (RatFunc K) (u i) / algebraMap K[X] (RatFunc K) (u j)) ≠ 0 := by
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_root (u i0)
    (by rw [degree_eq_natDegree (hNonzero i0)]; exact_mod_cast hd.ne')
  obtain ⟨j, hj⟩ := hcop _ (irreducible_X_sub_C b)
  have hJ6 : (u j).eval b ≠ 0 := fun h => hj (dvd_iff_isRoot.2 h)
  refine ⟨i0, j, fun h0 => ?_⟩
  have hinj := RatFunc.algebraMap_injective K
  have hjAux2 : algebraMap K[X] (RatFunc K) (u j) ≠ 0 := (map_ne_zero_iff _ hinj).2 (hNonzero j)
  have e := deriv_div_mul_sq D (a := algebraMap K[X] (RatFunc K) (u i0)) hjAux2
  rw [h0, zero_mul, derivation_algebraMap_polynomial D hD, derivation_algebraMap_polynomial D hD, ← map_mul, ← map_mul, ← map_sub, eq_comm,
    map_eq_zero_iff _ hinj] at e
  have hk := (rootMultiplicity_pos (hNonzero i0)).2 hb
  obtain ⟨s, hs, hs2⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd (u i0) (hNonzero i0) b
  generalize rootMultiplicity b (u i0) = k at hs hk
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [hs, derivative_mul, derivative_X_sub_C_pow, Nat.add_sub_cancel] at e
  have hEstimate12 : (X - C b) ^ k' * (u j * (C ((k' + 1 : ℕ) : K) * s + (X - C b) * derivative s) -
      (X - C b) * s * derivative (u j)) = 0 := by
    rw [← e]; ring
  rcases mul_eq_zero.1 hEstimate12 with h | h
  · exact pow_ne_zero _ (X_sub_C_ne_zero b) h
  · have := congrArg (eval b) h
    simp only [eval_sub, eval_mul, eval_add, eval_C, eval_X, sub_self, zero_mul, add_zero,
      sub_zero, eval_zero] at this
    have hsb : s.eval b ≠ 0 := fun h' => hs2 (dvd_iff_isRoot.2 h')
    have hkBound5 : ((k' + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.2 k'.succ_ne_zero
    exact mul_ne_zero hJ6 (mul_ne_zero hkBound5 hsb) this

end padic_degree_bound_of_auxiliary_bounds

namespace padic_degree_bound_of_auxiliary_bounds

lemma finite_bounded_coeff_set {F : Type} [Field F] (N : ℕ) (L : List F) : (boundedLaurentProducts N L).Finite := by
  refine ((Set.Finite.pi (t := fun _ : Fin L.length => Set.Icc (-(N : ℤ)) N)
    (fun _ => Set.finite_Icc _ _)).image (fun e => ∏ i, L.get i ^ e i)).subset ?_
  rintro g ⟨e, he, rfl⟩
  exact ⟨e, fun i _ => abs_le.mp (he i), rfl⟩

lemma false_of_positive_root_slope {K F : Type} [Field K] [Field F] [Algebra K F] {p : ℕ} {D : Derivation K F F}
    {base : Set F} {T : (F → F) → Set F} (C : ValuationComplexes.Complex p K F D base T) (L : C.V → ℝ)
    (s : (Σ x, (C.S x).Dir) → ℤ)
    (h1 : ∀ x, ∃ f : (C.S x).Dir → ℤ, f.support.Finite ∧ (∀ d, s ⟨x, d⟩ ≤ f d) ∧ ∑ᶠ d, f d ≤ 0)
    (h2 : ∀ e e', C.Edge e e' → ∃ len : ℝ, 0 < len ∧ L e'.1 = L e.1 - len * s e)
    (h3 : ∀ x d, (¬ ∃ e', C.Edge ⟨x, d⟩ e') → 0 ≤ s ⟨x, d⟩)
    (d0 : (C.S C.root).Dir) (h4 : 0 < s ⟨C.root, d0⟩) : False := by
  have := C.finite
  have : Nonempty C.V := ⟨C.root⟩
  obtain ⟨x0, hx0⟩ := Finite.exists_max L
  have key : ∀ x, L x = L x0 → ∀ d, s ⟨x, d⟩ = 0 := by
    intro x hx d
    have hnn : ∀ d, 0 ≤ s ⟨x, d⟩ := by
      intro d
      by_cases he : ∃ e', C.Edge ⟨x, d⟩ e'
      · obtain ⟨e', heBound2⟩ := he
        obtain ⟨len, hlen, hL⟩ := h2 _ _ heBound2
        have hle := hx0 e'.1
        by_contra hneg
        push Not at hneg
        have hs : (s ⟨x, d⟩ : ℝ) < 0 := by exact_mod_cast hneg
        have : L e'.1 > L x0 := by rw [hL, ← hx]; nlinarith
        linarith
      · exact h3 x d he
    obtain ⟨f, hfin, hMulEvalBound, hsum⟩ := h1 x
    have hfNeZero2 : ∀ d, 0 ≤ f d := fun d => (hnn d).trans (hMulEvalBound d)
    have := single_le_finsum d hfin hfNeZero2
    have := hnn d
    have := hMulEvalBound d
    omega
  have step : ∀ a c, (∃ d d', C.Edge ⟨a, d⟩ ⟨c, d'⟩) → L c = L x0 → L a = L x0 := by
    rintro a c ⟨d, d', he⟩ hc
    obtain ⟨len, -, hL⟩ := h2 _ _ (C.symm _ _ he)
    rw [hL]
    simp only [key c hc d', Int.cast_zero, mul_zero, sub_zero]
    exact hc
  have imported_bound_spec : ∀ a, Relation.ReflTransGen (fun y z => ∃ d d', C.Edge ⟨y, d⟩ ⟨z, d'⟩) a x0 →
      L a = L x0 := by
    intro a h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => rfl
    | head hac _ ih => exact step _ _ hac ih
  exact absurd (key _ (imported_bound_spec _ (C.conn x0)) d0) h4.ne'

end padic_degree_bound_of_auxiliary_bounds

namespace padic_degree_bound_of_auxiliary_bounds
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]

lemma totalRadius_order_pos (D : Derivation K (RatFunc K) (RatFunc K)) (hD : D RatFunc.X = 1)
    (hGlobal : RadiusOrderLowerBound) (u : Fin 4 → K[X]) (m : K[X]) (d r : ℕ)
    (hSolution : ArithmeticCore.DiophantineExamples.NondegenerateSolution D (fun i => algebraMap K[X] (RatFunc K) (u i)))
    (hNonzero : ∀ i, u i ≠ 0) (hcop : ∀ π, Irreducible π → ∃ i, ¬ π ∣ u i)
    (hdeg : ∃ i, (u i).natDegree = d)
    (hDegBound : ∀ i, (u i).natDegree = d ∨ ((u i).natDegree < d ∧ (u i).natDegree + 7 ≤ d + r))
    (hm : m ≠ 0) (hDivEq2 : ∀ i π, Irreducible π → π ∣ u i → π ^ 7 ∣ u i * m)
    (hlt : m.natDegree + r < 14)
    (w : Valuation (RatFunc K) Γ) (δ : RatFunc K → RatFunc K) (v : Valuation (RatFunc K) Γ)
    (n : ℤ) (hn : 0 ≤ n) (hWitness : IsGeometricValuation K v)
    (hDSpec : ∀ g, D g ≠ 0 → (0 ≤ secondaryOrder (v g) → n ≤ secondaryOrder (v (D g))) ∧ n - 1 ≤ secondaryOrder (v (D g)) - secondaryOrder (v g))
    (hδ : ∀ g, v (δ g) ≤ v g)
    (hT : ∀ g ∈ ArithmeticCore.DiophantineExamples.pairing_radical_bound D δ (fun i => algebraMap K[X] (RatFunc K) (u i)) ∪
      {algebraMap K[X] (RatFunc K) m}, secondaryOrder (w g) = secondaryOrder (v g) ∧ (w g ≤ 1 → v g ≤ 1)) :
    0 ≤ secondaryOrder (ArithmeticCore.DiophantineExamples.pairingGrowth D w δ (fun i => algebraMap K[X] (RatFunc K) (u i))) +
        14 * secondaryOrder (w (algebraMap K[X] (RatFunc K) m)) ∧
      (secondaryOrder (v RatFunc.X) < 0 →
        0 < secondaryOrder (ArithmeticCore.DiophantineExamples.pairingGrowth D w δ (fun i => algebraMap K[X] (RatFunc K) (u i))) +
          14 * secondaryOrder (w (algebraMap K[X] (RatFunc K) m))) := by
  set U : Fin 4 → RatFunc K := fun i => algebraMap K[X] (RatFunc K) (u i) with hU
  set M := algebraMap K[X] (RatFunc K) m with hM
  have hinj := RatFunc.algebraMap_injective K
  have hTLeT : ∀ g ∈ ArithmeticCore.DiophantineExamples.pairing_radical_bound D δ U, secondaryOrder (w g) = secondaryOrder (v g) ∧ (w g ≤ 1 → v g ≤ 1) :=
    fun g hg => hT g (Or.inl hg)
  rw [(hT M (Or.inr rfl)).1]
  have hXZero : v RatFunc.X ≠ 0 := v.ne_zero_iff.2 RatFunc.X_ne_zero
  have hvU : ∀ i, v (U i) ≠ 0 := fun i => v.ne_zero_iff.2 ((map_ne_zero_iff _ hinj).2 (hNonzero i))
  have hvAux5 : v M ≠ 0 := v.ne_zero_iff.2 ((map_ne_zero_iff _ hinj).2 hm)
  by_cases hX : secondaryOrder (v RatFunc.X) < 0
  ·
    have hX1 : 1 < v RatFunc.X := by
      rw [← not_le, le_one_iff_order_nonneg6 hXZero (hWitness.1 _)]; omega
    set k := -secondaryOrder (v RatFunc.X) with hk
    have hkReal : 0 < k := by omega
    obtain ⟨i0, hiBound3⟩ := hdeg
    have hnA : n746359 v U = v RatFunc.X ^ d := by
      apply le_antisymm
      · apply Finset.sup_le
        intro i _
        simp only [hU]
        rw [place_poly_eq_X_pow_of_one_lt_X hWitness hX1 (hNonzero i)]
        apply pow_le_pow_right₀ hX1.le
        rcases hDegBound i with h | h <;> omega
      · rw [← hiBound3, ← place_poly_eq_X_pow_of_one_lt_X hWitness hX1 (hNonzero i0)]
        exact Finset.le_sup (f := fun i => v (U i)) (Finset.mem_univ i0)
    set t : ℤ := max (7 - (r : ℤ)) 0 with ht
    have hValEq : ∀ i, normalizedCoordOrder v U i = 0 ∨ k * t ≤ normalizedCoordOrder v U i := by
      intro i
      have e : normalizedCoordOrder v U i = k * (d - (u i).natDegree) := by
        simp only [normalizedCoordOrder]
        rw [hnA, valuationOrder_pow4 hXZero, show U i = algebraMap K[X] (RatFunc K) (u i) from rfl,
          order_poly_of_one_lt_X hWitness hX1 (hNonzero i), hk]
        ring
      rw [e]
      rcases hDegBound i with h | h
      · left; rw [h]; ring
      · right; apply mul_le_mul_of_nonneg_left _ hkReal.le
        omega
    have hE := hGlobal K (RatFunc K) D U hSolution w δ v (2 * k) k (k * t) hWitness hkReal.le
      (mul_nonneg hkReal.le (le_max_right _ _)) (fun g hg => by
        obtain ⟨a1, a2⟩ := derivative_order_bounds_at_infinity D hD hWitness hX1 g hg
        exact ⟨fun h => by have := a1 h; omega, by omega⟩) hδ hValEq hTLeT
    have h7 : 0 ≤ 7 - t := by omega
    rw [max_eq_left (by nlinarith)] at hE
    have hmo : secondaryOrder (v M) = -(k * m.natDegree) := by
      rw [hM, order_poly_of_one_lt_X hWitness hX1 hm, hk]; ring
    rw [hmo]
    have h13 : 7 - t + m.natDegree ≤ 13 := by omega
    have := mul_le_mul_of_nonneg_left h13 hkReal.le
    refine ⟨by nlinarith, fun _ => by nlinarith⟩
  ·
    push Not at hX
    have hX1 : v RatFunc.X ≤ 1 := (le_one_iff_order_nonneg6 hXZero (hWitness.1 _)).2 hX
    have hpos : ∀ p : K[X], p ≠ 0 → 0 ≤ secondaryOrder (v (algebraMap K[X] (RatFunc K) p)) := fun p hp =>
      (le_one_iff_order_nonneg6 (v.ne_zero_iff.2 ((map_ne_zero_iff _ hinj).2 hp)) (hWitness.1 _)).1
        (place_poly_le_one_of_X_le_one hWitness hX1 p)
    have hunit : ∃ j, v (U j) = 1 := by
      by_cases h : ∃ i, v (U i) < 1
      · obtain ⟨i, hi⟩ := h
        obtain ⟨b, -, hb⟩ := exists_root_of_valuation_lt_one hWitness (hNonzero i) hi
        obtain ⟨j, hj⟩ := hcop _ (irreducible_X_sub_C b)
        exact ⟨j, place_poly_eq_one_of_eval_ne_zero hWitness hX1 hb _ (fun h => hj (dvd_iff_isRoot.2 h))⟩
      · push Not at h
        exact ⟨0, le_antisymm (place_poly_le_one_of_X_le_one hWitness hX1 _) (h 0)⟩
    obtain ⟨j, hj⟩ := hunit
    have hnA : n746359 v U = 1 :=
      le_antisymm (Finset.sup_le fun i _ => place_poly_le_one_of_X_le_one hWitness hX1 _)
        (hj ▸ Finset.le_sup (f := fun i => v (U i)) (Finset.mem_univ j))
    set μ := secondaryOrder (v M) with hμ
    have hμ0 : 0 ≤ μ := hpos m hm
    have hValEq : ∀ i, normalizedCoordOrder v U i = 0 ∨ max (7 - μ) 0 ≤ normalizedCoordOrder v U i := by
      intro i
      have e : normalizedCoordOrder v U i = secondaryOrder (v (U i)) := by simp only [normalizedCoordOrder, hnA, valuationOrder_one6, sub_zero]
      rw [e]
      have h0 := hpos (u i) (hNonzero i)
      rcases eq_or_lt_of_le h0 with h | h
      · left; exact h.symm
      · right
        have hStrict3 : v (U i) < 1 := (lt_one_iff_order_pos3 (hvU i) (hWitness.1 _)).2 h
        obtain ⟨b, hNonneg6, hb⟩ := exists_root_of_valuation_lt_one hWitness (hNonzero i) hStrict3
        obtain ⟨s, hs⟩ := hDivEq2 i _ (irreducible_X_sub_C b) (dvd_iff_isRoot.2 hNonneg6)
        have hs0 : s ≠ 0 := by rintro rfl; simp [hNonzero i, hm] at hs
        have hBAux2 : RatFunc.X - algebraMap K (RatFunc K) b =
            algebraMap K[X] (RatFunc K) (X - C b) := by
          rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
        have hb1 : v (RatFunc.X - algebraMap K (RatFunc K) b) ≠ 0 :=
          v.ne_zero_iff.2 (by rw [hBAux2]; exact (map_ne_zero_iff _ hinj).2 (X_sub_C_ne_zero b))
        have hbo := (lt_one_iff_order_pos3 hb1 (hWitness.1 _)).1 hb
        have e2 := congrArg (fun z => secondaryOrder (v (algebraMap K[X] (RatFunc K) z))) hs
        simp only [map_mul, map_pow, ← hBAux2] at e2
        rw [valuationOrder_mul6 (hvU i) hvAux5, valuationOrder_mul6 (pow_ne_zero _ hb1) (v.ne_zero_iff.2
          ((map_ne_zero_iff _ hinj).2 hs0)), valuationOrder_pow4 hb1] at e2
        have := hpos s hs0
        push_cast at e2
        have e3 : secondaryOrder (v (U i)) + μ = 7 * secondaryOrder (v (RatFunc.X - algebraMap K (RatFunc K) b)) +
          secondaryOrder (v (algebraMap K[X] (RatFunc K) s)) := e2
        have h' : 0 < secondaryOrder (v (U i)) := h
        omega
    have hE := hGlobal K (RatFunc K) D U hSolution w δ v n 1 (max (7 - μ) 0) hWitness zero_le_one
      (le_max_right _ _) (fun g hg => by simpa using hDSpec g hg) hδ hValEq hTLeT
    exact ⟨by omega, fun h => absurd h (not_lt.2 hX)⟩

end padic_degree_bound_of_auxiliary_bounds

theorem padic_degree_bound_of_auxiliary_bounds : PadicClosureReduction := by
  intro hCardIter hSBound2 hG
  obtain ⟨⟨⟨hPowEq2, -, -, -⟩, -, hFoundation3, -, -, -⟩, -, -, -, -, hDecomp22, hGridBoundary, hGlobal, -, hMain19⟩ :=
    hG
  intro u m d r hsum hNonzero hoff hcop hd hdeg hDegBound hm hDivEq2
  by_contra hlt
  push Not at hlt
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨D, hDX, hC⟩ := hCardIter 2
  have hinj := RatFunc.algebraMap_injective (PadicAlgCl 2)
  set U : Fin 4 → RatFunc (PadicAlgCl 2) :=
    fun i => algebraMap (PadicAlgCl 2)[X] (RatFunc (PadicAlgCl 2)) (u i) with hU
  set M := algebraMap (PadicAlgCl 2)[X] (RatFunc (PadicAlgCl 2)) m with hM
  have hSolution : ArithmeticCore.DiophantineExamples.NondegenerateSolution D U := by
    refine ⟨?_, fun i => (map_ne_zero_iff _ hinj).2 (hNonzero i), fun i j hij => ?_, ?_⟩
    · simp only [hU]; rw [← map_sum, hsum, map_zero]
    · simp only [hU]; rw [← map_add]; exact (map_ne_zero_iff _ hinj).2 (hoff i j hij)
    · obtain ⟨i0, hiBound3⟩ := hdeg
      exact padic_degree_bound_of_auxiliary_bounds.exists_nondegenerate_index D hDX u hNonzero hcop (i0 := i0) (hiBound3 ▸ hd)
  set B : Set (RatFunc (PadicAlgCl 2)) := ArithmeticCore.DiophantineExamples.base_proof U ∪ {M} with hB
  set T : (RatFunc (PadicAlgCl 2) → RatFunc (PadicAlgCl 2)) → Set (RatFunc (PadicAlgCl 2)) :=
    fun δ => ArithmeticCore.DiophantineExamples.pairing_radical_bound D δ U ∪ {M} with hT
  have hBf : B.Finite := by
    refine Set.Finite.union (((Set.finite_range U).union (Set.finite_range
      (fun ij : Fin 4 × Fin 4 => U ij.1 + U ij.2))).subset ?_) (Set.finite_singleton _)
    rintro g (⟨i, rfl⟩ | ⟨i, j, rfl⟩)
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨(i, j), rfl⟩
  have hAuxEstimate5 : ∀ δ, (T δ).Finite := fun δ =>
    (padic_degree_bound_of_auxiliary_bounds.finite_bounded_coeff_set _ _).union (Set.finite_singleton _)
  obtain ⟨C, ⟨hdisc⟩⟩ := hC B T hBf hAuxEstimate5
  have h2 : ∀ x, (C.S x).projectedUnitValuation 2 < 1 := fun x => by simpa using (C.S x).small
  have hTwoPow : ∀ x hInvol, (C.S x).w hInvol 2 < 1 := by
    intro x hInvol
    have h0 : (C.S x).projectedUnitValuation 2 ≠ 0 := ((C.S x).projectedUnitValuation).ne_zero_iff.2 two_ne_zero
    have hdNonneg : (C.S x).w hInvol 2 ≠ 0 := ((C.S x).w hInvol).ne_zero_iff.2 two_ne_zero
    exact padic_degree_bound_of_auxiliary_bounds.lt_one_of_dim_neg hdNonneg
      (by rw [(C.S x).size hInvol 2]; exact padic_degree_bound_of_auxiliary_bounds.dim_neg_of_lt_one_of_order_zero2 h0 (h2 x) ((C.S x).real2 2))
  have hStarEq : ∀ x, ∃ q0 : RatFunc (PadicAlgCl 2) → RatFunc (PadicAlgCl 2),
      ∃ q : (C.S x).Dir → RatFunc (PadicAlgCl 2) → RatFunc (PadicAlgCl 2),
      (∃ t, IsDerivativeControlParameter2 (C.S x) t) ∧ QuadraticCorrectionBounds (C.S x).projectedUnitValuation (C.S x).δ0 q0 ∧
        ∀ hInvol, QuadraticCorrectionBounds ((C.S x).w hInvol) ((C.S x).δ hInvol) (q hInvol) := by
    intro x
    obtain ⟨⟨t, ht⟩, hdir⟩ := hSBound2 (PadicAlgCl 2) D (C.S x) hDX (hdisc.independence x)
    obtain ⟨q0, hqPos2⟩ := hPowEq2 (PadicAlgCl 2) _ D U hSolution _ _ t (h2 x) (C.S x).alpha_grade_zero_projection ht.1
    have hq : ∀ hInvol, ∃ q, QuadraticCorrectionBounds ((C.S x).w hInvol) ((C.S x).δ hInvol) q := fun hInvol => by
      obtain ⟨t', ht'⟩ := hdir hInvol
      exact hPowEq2 (PadicAlgCl 2) _ D U hSolution _ _ t' (hTwoPow x hInvol) ((C.S x).ap hInvol) ht'
    choose q hq using hq
    exact ⟨q0, q, ⟨t, ht⟩, hqPos2, hq⟩
  choose q0 q hq0Mem hqPos2 hq using hStarEq
  have hcont := fun x =>
    hFoundation3 (PadicAlgCl 2) _ D U hSolution (C.S x) (q0 x) (q x) (hq0Mem x) (hqPos2 x) (hq x)
  let s : (Σ x, (C.S x).Dir) → ℤ := fun e =>
    secondaryOrder (ArithmeticCore.DiophantineExamples.pairingGrowth D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) U) + 14 * secondaryOrder ((C.S e.1).w e.2 M)
  let L : C.V → ℝ := fun x =>
    size2 (ArithmeticCore.DiophantineExamples.pairingGrowth D (C.S x).projectedUnitValuation (C.S x).δ0 U) + 14 * size2 ((C.S x).projectedUnitValuation M)
  have hL : ∀ x hInvol, L x = size2 (ArithmeticCore.DiophantineExamples.pairingGrowth D ((C.S x).w hInvol) ((C.S x).δ hInvol) U) +
      14 * size2 ((C.S x).w hInvol M) := by
    intro x hInvol; simp only [L]; rw [hcont x hInvol, (C.S x).size hInvol M]
  have hEndpoint : ∀ x hInvol (n : ℤ), 0 ≤ n → (C.S x).hasCompatibleOrderValuation (T ((C.S x).δ hInvol)) n hInvol →
      0 ≤ s ⟨x, hInvol⟩ ∧ (n = 2 → 0 < s ⟨x, hInvol⟩) := by
    rintro x hInvol n hn ⟨v, hlg, hc, hDSpec, hδ, hTAux2⟩
    have hb := padic_degree_bound_of_auxiliary_bounds.totalRadius_order_pos D hDX hGlobal u m d r hSolution hNonzero hcop hdeg hDegBound hm hDivEq2 hlt
      ((C.S x).w hInvol) ((C.S x).δ hInvol) v n hn ⟨hlg, hc⟩ hDSpec hδ hTAux2
    refine ⟨hb.1, fun hn2 => hb.2 ?_⟩
    by_contra hX
    push Not at hX
    have := (hDSpec RatFunc.X (by rw [hDX]; exact one_ne_zero)).1 hX
    rw [hDX, map_one, padic_degree_bound_of_auxiliary_bounds.valuationOrder_one6, hn2] at this
    omega
  have h1 : ∀ x, ∃ f : (C.S x).Dir → ℤ, f.support.Finite ∧ (∀ hInvol, s ⟨x, hInvol⟩ ≤ f hInvol) ∧
      ∑ᶠ hInvol, f hInvol ≤ 0 := by
    intro x
    obtain ⟨f, hf, hMulEvalBound, hsum'⟩ :=
      hDecomp22 (PadicAlgCl 2) _ D U hSolution (C.S x) (q0 x) (q x) (hq0Mem x) (hqPos2 x) (hq x)
    have hfin := (C.S x).fin M
    have hsupp : (Function.support fun hInvol => 14 * secondaryOrder ((C.S x).w hInvol M)).Finite :=
      hfin.subset (fun hInvol hDegreeLe => by
        simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hDegreeLe; exact hDegreeLe.2)
    refine ⟨fun hInvol => f hInvol + 14 * secondaryOrder ((C.S x).w hInvol M), ?_, fun hInvol => ?_, ?_⟩
    · refine (hf.union hsupp).subset ?_
      intro hInvol hDegreeLe
      by_contra hn
      simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hn
      simp [hn.1, hn.2] at hDegreeLe
    · have := hMulEvalBound hInvol
      simp only [directionalRadiusOrder] at this
      simp only [s]
      omega
    · rw [finsum_add_distrib hf hsupp, ← mul_finsum (fun hInvol => secondaryOrder ((C.S x).w hInvol M)) 14,
        (C.S x).sum M]
      simpa using hsum'
  have h2' : ∀ e e', C.Edge e e' → ∃ len : ℝ, 0 < len ∧ L e'.1 = L e.1 - len * s e := by
    intro e e' he
    obtain ⟨hδ, len, hlen, hg⟩ := C.edge e e' he
    obtain ⟨g, hWeightAux, hBezout2, hBound26⟩ := (hMain19 (PadicAlgCl 2) _ D U hSolution ((C.S e.1).w e.2)
      ((C.S e'.1).w e'.2) ((C.S e.1).δ e.2) (q e.1 e.2)).1
      (fun g hg' => (hg g (Or.inl hg')).2.2)
    obtain ⟨-, l1, -⟩ := hg g (Or.inl hWeightAux)
    obtain ⟨-, routing_lower_bound, -⟩ := hg M (Or.inr rfl)
    refine ⟨len, hlen, ?_⟩
    simp only [s]
    rw [hL e'.1 e'.2, hL e.1 e.2, ← hδ, hBound26, hBezout2, l1, routing_lower_bound]
    push_cast
    ring
  have h3 : ∀ x hInvol, (¬ ∃ e', C.Edge ⟨x, hInvol⟩ e') → 0 ≤ s ⟨x, hInvol⟩ := by
    intro x hInvol hne'
    rcases C.kinds x hInvol with he | hfr | ⟨n, hn, hElim2⟩
    · exact absurd he hne'
    · have h0 := (hGridBoundary (PadicAlgCl 2) _ D U hSolution (C.S x) (q0 x) (q x) (hq0Mem x) (hqPos2 x) (hq x)
        hInvol B Set.subset_union_left).1 hfr
      obtain ⟨R, hR, hSqBound⟩ := hfr
      have hMReal := hR M (Or.inr rfl)
      have a1 := (hSqBound M hMReal.1).2.2
      have a2 := (hSqBound _ hMReal.2).2.2
      have hMBound : (C.S x).w hInvol M ≠ 0 :=
        ((C.S x).w hInvol).ne_zero_iff.2 ((map_ne_zero_iff _ hinj).2 hm)
      rw [map_inv₀, padic_degree_bound_of_auxiliary_bounds.valuationOrder_inv3 hMBound] at a2
      simp only [directionalRadiusOrder] at h0
      simp only [s]
      omega
    · exact (hEndpoint x hInvol n hn hElim2).1
  exact padic_degree_bound_of_auxiliary_bounds.false_of_positive_root_slope C L s h1 h2' h3 (hdisc.up C.root)
    ((hEndpoint _ _ 2 (by norm_num) hdisc.top).2 rfl)

end ArithmeticCore.DiophantineExamples
