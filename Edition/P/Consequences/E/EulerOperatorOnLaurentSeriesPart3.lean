/- Reading edition
Introduces the operator multiplying the n-th Laurent coefficient by n, proves it is a
derivation, and shows series with vanishing constant terms against powers of J are images
of polynomials in J.
-/

module
public import P.Consequences.M.MatrixFourierTransformsAndFrickeSums

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

private noncomputable def eulerDeriv (f : LaurentSeries ℂ) : LaurentSeries ℂ where
  coeff n := n * f.coeff n
  isPWO_support' := f.isPWO_support.mono fun n hn => by
    simp only [Function.mem_support, ne_eq, HahnSeries.mem_support] at hn ⊢
    exact right_ne_zero_of_mul hn

private theorem eulerDeriv_coeff (f : LaurentSeries ℂ) (n : ℤ) : (eulerDeriv f).coeff n = n * f.coeff n :=
  rfl

private theorem eulerDeriv_support_subset (f : LaurentSeries ℂ) : (eulerDeriv f).support ⊆ f.support :=
  fun n hn => by
    rw [HahnSeries.mem_support, eulerDeriv_coeff] at hn
    exact (HahnSeries.mem_support _ _).2 (right_ne_zero_of_mul hn)

private theorem eulerDeriv_add (f g : LaurentSeries ℂ) : eulerDeriv (f + g) = eulerDeriv f + eulerDeriv g := by
  ext n
  simp only [eulerDeriv_coeff, HahnSeries.coeff_add, mul_add]

private theorem algebraMap_mul_coeff (c : ℂ) (f : LaurentSeries ℂ) (n : ℤ) :
    (algebraMap ℂ (LaurentSeries ℂ) c * f).coeff n = c * f.coeff n := by
  rw [LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]

private theorem eulerDeriv_algebraMap_mul (c : ℂ) (f : LaurentSeries ℂ) :
    eulerDeriv (algebraMap ℂ (LaurentSeries ℂ) c * f) = algebraMap ℂ (LaurentSeries ℂ) c * eulerDeriv f := by
  ext n
  rw [eulerDeriv_coeff, algebraMap_mul_coeff, algebraMap_mul_coeff, eulerDeriv_coeff]
  ring

private theorem eulerDeriv_one : eulerDeriv 1 = 0 := by
  ext n
  rw [eulerDeriv_coeff, HahnSeries.coeff_one, HahnSeries.coeff_zero]
  split_ifs with h <;> simp [h]

private theorem eulerDeriv_mul (f g : LaurentSeries ℂ) :
    eulerDeriv (f * g) = eulerDeriv f * g + f * eulerDeriv g := by
  ext n
  rw [HahnSeries.coeff_add, HahnSeries.coeff_mul_left' f.isPWO_support (eulerDeriv_support_subset f),
    HahnSeries.coeff_mul_right' g.isPWO_support (eulerDeriv_support_subset g), eulerDeriv_coeff,
    HahnSeries.coeff_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun pair24 hij => ?_
  obtain ⟨-, -, hsum⟩ := Finset.mem_antidiagonal.1 hij
  rw [eulerDeriv_coeff, eulerDeriv_coeff, ← hsum]
  push_cast
  ring

private theorem eulerDeriv_coeff_zero (f : LaurentSeries ℂ) : (eulerDeriv f).coeff 0 = 0 := by
  simp [eulerDeriv_coeff]

private theorem mul_eulerDeriv_pow (J : LaurentSeries ℂ) (n : ℕ) :
    J * eulerDeriv (J ^ n) = (n : LaurentSeries ℂ) * (J ^ n * eulerDeriv J) := by
  induction n with
  | zero => simp [eulerDeriv_one]
  | succ n ih =>
    rw [pow_succ, eulerDeriv_mul]
    push_cast
    linear_combination J * ih

private theorem natCast_mul_coeff (k : ℕ) (x : LaurentSeries ℂ) (n : ℤ) :
    ((k : LaurentSeries ℂ) * x).coeff n = k * x.coeff n := by
  rw [← nsmul_eq_mul, HahnSeries.coeff_smul, nsmul_eq_mul]

private theorem pow_mul_eulerDeriv_pow_coeff_zero {J : LaurentSeries ℂ} (hIndexJ : J ≠ 0) (k a : ℕ) :
    (J ^ k * eulerDeriv (J ^ a)).coeff 0 = 0 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp [eulerDeriv_one]
  have key : ((k + a : ℕ) : LaurentSeries ℂ) * (J ^ k * eulerDeriv (J ^ a)) =
      (a : LaurentSeries ℂ) * eulerDeriv (J ^ (k + a)) := by
    refine mul_left_cancel₀ hIndexJ ?_
    linear_combination ((k + a : ℕ) : LaurentSeries ℂ) * J ^ k * mul_eulerDeriv_pow J a -
      (a : LaurentSeries ℂ) * mul_eulerDeriv_pow J (k + a)
  have := congrArg (fun x : LaurentSeries ℂ => x.coeff 0) key
  simp only [natCast_mul_coeff, eulerDeriv_coeff_zero, mul_zero] at this
  exact (mul_eq_zero.1 this).resolve_left (by exact_mod_cast (by omega : k + a ≠ 0))

private theorem pow_mul_eulerDeriv_aeval_coeff_zero {J : LaurentSeries ℂ} (hIndexJ : J ≠ 0)
    (P : Polynomial ℂ) (k : ℕ) : (J ^ k * eulerDeriv (Polynomial.aeval J P)).coeff 0 = 0 := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add, eulerDeriv_add, mul_add, HahnSeries.coeff_add, hP, hQ, add_zero]
  | monomial a c =>
    rw [Polynomial.aeval_monomial, eulerDeriv_algebraMap_mul, mul_left_comm, algebraMap_mul_coeff,
      pow_mul_eulerDeriv_pow_coeff_zero hIndexJ, mul_zero]

private theorem le_of_mem_support_of_coeff_eq_zero {x : LaurentSeries ℂ} {a n : ℤ} (hx : ∀ m < a, x.coeff m = 0)
    (hn : n ∈ x.support) : a ≤ n := by
  by_contra h
  exact (HahnSeries.mem_support _ _).1 hn (hx n (not_le.1 h))

private theorem mul_coeff_eq_zero_of_lt_add {x y : LaurentSeries ℂ} {a b : ℤ} (hx : ∀ m < a, x.coeff m = 0)
    (hy : ∀ m < b, y.coeff m = 0) {n : ℤ} (hn : n < a + b) : (x * y).coeff n = 0 := by
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun pair24 hij => ?_
  obtain ⟨h1, h2, h3⟩ := Finset.mem_antidiagonal.1 hij
  have := le_of_mem_support_of_coeff_eq_zero hx h1
  have := le_of_mem_support_of_coeff_eq_zero hy h2
  omega

private theorem mul_coeff_add_eq_mul_coeff {x y : LaurentSeries ℂ} {a b : ℤ} (hx : ∀ m < a, x.coeff m = 0)
    (hy : ∀ m < b, y.coeff m = 0) : (x * y).coeff (a + b) = x.coeff a * y.coeff b := by
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_single (a, b) (fun pair24 hij hNonzero => ?_) (fun hab => ?_)
  · obtain ⟨h1, h2, h3⟩ := Finset.mem_antidiagonal.1 hij
    have := le_of_mem_support_of_coeff_eq_zero hx h1
    have := le_of_mem_support_of_coeff_eq_zero hy h2
    exact absurd (Prod.ext (by omega) (by omega)) hNonzero
  · by_cases ha : x.coeff a = 0
    · rw [ha, zero_mul]
    by_cases hb : y.coeff b = 0
    · rw [hb, mul_zero]
    exact absurd (Finset.mem_antidiagonal.2 ⟨(HahnSeries.mem_support _ _).2 ha,
      (HahnSeries.mem_support _ _).2 hb, rfl⟩) hab

private theorem coeff_pow_neg_and_vanish_below {J : LaurentSeries ℂ} (hIndexJ : J.coeff (-1) = 1)
    (hJ' : ∀ n < -1, J.coeff n = 0) (a : ℕ) :
    (J ^ a).coeff (-(a : ℤ)) = 1 ∧ ∀ n < -(a : ℤ), (J ^ a).coeff n = 0 := by
  induction a with
  | zero =>
    refine ⟨by simp, fun n hn => ?_⟩
    rw [pow_zero, HahnSeries.coeff_one]
    split_ifs with h0
    · exact absurd h0 (by omega)
    · rfl
  | succ a ih =>
    rw [pow_succ]
    refine ⟨?_, fun n hn => mul_coeff_eq_zero_of_lt_add ih.2 hJ' (by omega)⟩
    have e : -((a + 1 : ℕ) : ℤ) = -(a : ℤ) + -1 := by push_cast; ring
    rw [e, mul_coeff_add_eq_mul_coeff ih.2 hJ', ih.1, hIndexJ, one_mul]

private theorem eulerDeriv_aeval_monomial_coeff (J : LaurentSeries ℂ) (a : ℕ) (c : ℂ) (n : ℤ) :
    (eulerDeriv (Polynomial.aeval J (Polynomial.monomial a c))).coeff n = c * (n * (J ^ a).coeff n) := by
  rw [Polynomial.aeval_monomial, eulerDeriv_coeff, algebraMap_mul_coeff]
  ring

private theorem exists_poly_eulerDeriv_eq_of_bounded {J : LaurentSeries ℂ} (hIndexJ : J.coeff (-1) = 1)
    (hJ' : ∀ n < -1, J.coeff n = 0) (N : ℕ) :
    ∀ h : LaurentSeries ℂ, (∀ k : ℕ, (J ^ k * h).coeff 0 = 0) → (∀ n < -(N : ℤ), h.coeff n = 0) →
      ∃ P : Polynomial ℂ, eulerDeriv (Polynomial.aeval J P) = h := by
  have hJNeZero : J ≠ 0 := fun h0 => by simp [h0] at hIndexJ
  induction N with
  | zero =>
    intro h hh hLow4
    refine ⟨0, ?_⟩
    rw [map_zero]
    by_contra hNonzero
    have hne' : h ≠ 0 := fun h0 => hNonzero (by
      rw [h0]; ext n; rw [eulerDeriv_coeff, HahnSeries.coeff_zero, mul_zero])
    have hm : h.coeff h.order ≠ 0 :=
      HahnSeries.leadingCoeff_eq (x := h) ▸ HahnSeries.leadingCoeff_ne_zero.2 hne'
    have h0 : h.coeff 0 = 0 := by simpa using hh 0
    have hpos : 0 < h.order := by
      rcases lt_trichotomy h.order 0 with h1 | h1 | h1
      · exact absurd (hLow4 _ (by simpa using h1)) hm
      · exact absurd (h1 ▸ h0) hm
      · exact h1
    have key := mul_coeff_add_eq_mul_coeff (y := h) (b := h.order) (coeff_pow_neg_and_vanish_below hIndexJ hJ' h.order.toNat).2
      (fun m hm' => HahnSeries.coeff_eq_zero_of_lt_order hm')
    rw [(coeff_pow_neg_and_vanish_below hIndexJ hJ' h.order.toNat).1, one_mul, Int.toNat_of_nonneg hpos.le,
      neg_add_cancel] at key
    exact hm (key ▸ hh h.order.toNat)
  | succ N ih =>
    intro h hh hLow4
    obtain ⟨c, hc⟩ : ∃ c, h.coeff (-((N + 1 : ℕ) : ℤ)) = c := ⟨_, rfl⟩
    set Q : Polynomial ℂ := Polynomial.monomial (N + 1) (-(c / (N + 1)))
    obtain ⟨P, hP⟩ := ih (h - eulerDeriv (Polynomial.aeval J Q))
      (fun k => by
        rw [mul_sub, HahnSeries.coeff_sub, hh, pow_mul_eulerDeriv_aeval_coeff_zero hJNeZero, sub_zero])
      (fun n hn => by
        rw [HahnSeries.coeff_sub, eulerDeriv_aeval_monomial_coeff]
        rcases lt_or_eq_of_le (show n ≤ -((N + 1 : ℕ) : ℤ) by omega) with h1 | h1
        · rw [hLow4 n h1, (coeff_pow_neg_and_vanish_below hIndexJ hJ' (N + 1)).2 n h1]
          ring
        · rw [h1, hc, (coeff_pow_neg_and_vanish_below hIndexJ hJ' (N + 1)).1]
          have : ((N : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
          push_cast
          field_simp
          ring)
    exact ⟨P + Q, by rw [map_add, eulerDeriv_add, hP, sub_add_cancel]⟩

theorem exists_poly_coeff_eq_mul_coeff {J h : LaurentSeries ℂ} (hIndexJ : J.coeff (-1) = 1)
    (hJ' : ∀ n < -1, J.coeff n = 0) (hh : ∀ k : ℕ, (J ^ k * h).coeff 0 = 0) :
    ∃ P : Polynomial ℂ, ∀ n : ℤ, h.coeff n = n * (Polynomial.aeval J P).coeff n := by
  obtain ⟨P, hP⟩ := exists_poly_eulerDeriv_eq_of_bounded hIndexJ hJ' (-h.order).toNat h hh
    (fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (by omega))
  exact ⟨P, fun n => by rw [← hP, eulerDeriv_coeff]⟩

end ArithmeticResults
