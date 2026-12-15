/- Reading edition
Defines natural-valued seminorm and degree bounds on rings, extends them to polynomial
coefficients and controls evaluations of integer polynomials at bounded inputs.
-/

module
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Polynomial.AlgebraMap

@[expose] public section

namespace ArithmeticCore.PolynomialSizeBounds2

variable {R : Type*} [CommRing R]

structure IsNatSeminorm (ν : R → ℕ) : Prop where
  zero : ν 0 = 0
  one_le : ν 1 ≤ 1
  add_le : ∀ x y, ν (x + y) ≤ ν x + ν y
  mul_le : ∀ x y, ν (x * y) ≤ ν x * ν y
  neg : ∀ x, ν (-x) = ν x

structure IsDegreeBound (δ : R → ℕ) : Prop where
  zero : δ 0 = 0
  one : δ 1 = 0
  add_le : ∀ x y, δ (x + y) ≤ max (δ x) (δ y)
  mul_le : ∀ x y, δ (x * y) ≤ δ x + δ y
  neg : ∀ x, δ (-x) = δ x

namespace IsNatSeminorm
variable {ν : R → ℕ}

theorem scheme_sub_le_sum_pair (h : IsNatSeminorm ν) (x y : R) : ν (x - y) ≤ ν x + ν y := by
  rw [sub_eq_add_neg, ← h.neg y]; exact h.add_le _ _

theorem val_sum_le_log_card (h : IsNatSeminorm ν) {ι : Type*} (s : Finset ι) (f : ι → R) :
    ν (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ν (f i) :=
  Finset.le_sum_of_subadditive ν h.zero.le h.add_le s f

theorem map_prod_le (h : IsNatSeminorm ν) {ι : Type*} (s : Finset ι) (f : ι → R) :
    ν (∏ i ∈ s, f i) ≤ ∏ i ∈ s, ν (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h.one_le
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (h.mul_le _ _).trans (Nat.mul_le_mul_left _ ih)

theorem twice_pow_le (h : IsNatSeminorm ν) (x : R) (k : ℕ) : ν (x ^ k) ≤ ν x ^ k := by
  induction k with
  | zero => simpa using h.one_le
  | succ k ih => rw [pow_succ, pow_succ]; exact (h.mul_le _ _).trans (Nat.mul_le_mul_right _ ih)

theorem map_aeval_le (h : IsNatSeminorm ν) {τ : Type*} (f : τ → R) (hf : ∀ i, ν (f i) ≤ 1)
    (hc : ∀ c : ℤ, ν (algebraMap ℤ R c) ≤ c.natAbs) (P : MvPolynomial τ ℤ) :
    ν (MvPolynomial.aeval f P) ≤ ∑ d ∈ P.support, (P.coeff d).natAbs := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine (h.val_sum_le_log_card _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  have hp : ν (∏ i ∈ d.support, f i ^ d i) ≤ 1 :=
    (h.map_prod_le _ _).trans (Finset.prod_le_one
      fun i _ => (h.twice_pow_le _ _).trans (pow_le_one₀ (Nat.zero_le _) (hf i)))
  calc ν (algebraMap ℤ R (P.coeff d) * ∏ i ∈ d.support, f i ^ d i)
      ≤ ν (algebraMap ℤ R (P.coeff d)) * ν (∏ i ∈ d.support, f i ^ d i) := h.mul_le _ _
    _ ≤ (P.coeff d).natAbs * 1 := Nat.mul_le_mul (hc _) hp
    _ = (P.coeff d).natAbs := mul_one _

theorem polynomial_aeval_le (h : IsNatSeminorm ν) (x : R) (hx : ν x ≤ 1)
    (hc : ∀ c : ℤ, ν (algebraMap ℤ R c) ≤ c.natAbs) (Φ : Polynomial ℤ) :
    ν (Polynomial.aeval x Φ) ≤ ∑ i ∈ Finset.range (Φ.natDegree + 1), (Φ.coeff i).natAbs := by
  rw [Polynomial.aeval_eq_sum_range]
  refine (h.val_sum_le_log_card _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Algebra.smul_def]
  calc ν (algebraMap ℤ R (Φ.coeff i) * x ^ i) ≤ ν (algebraMap ℤ R (Φ.coeff i)) * ν (x ^ i) :=
      h.mul_le _ _
    _ ≤ (Φ.coeff i).natAbs * 1 := Nat.mul_le_mul (hc _) ((h.twice_pow_le _ _).trans (pow_le_one₀
        (Nat.zero_le _) hx))
    _ = (Φ.coeff i).natAbs := mul_one _

end IsNatSeminorm

namespace IsDegreeBound
variable {δ : R → ℕ}

theorem val_sum_le_log_card (h : IsDegreeBound δ) {ι : Type*} (s : Finset ι) (f : ι → R) {c : ℕ} (hf : ∀ i ∈ s,
    δ (f i) ≤ c) :
    δ (∑ i ∈ s, f i) ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h.add_le _ _).trans (max_le (hf i (Finset.mem_insert_self _ _))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj)))

theorem map_prod_le (h : IsDegreeBound δ) {ι : Type*} (s : Finset ι) (f : ι → R) :
    δ (∏ i ∈ s, f i) ≤ ∑ i ∈ s, δ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.one]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h.mul_le _ _).trans (Nat.add_le_add_left ih _)

theorem twice_pow_le (h : IsDegreeBound δ) (x : R) (k : ℕ) : δ (x ^ k) ≤ k * δ x := by
  induction k with
  | zero => simp [h.one]
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact (h.mul_le _ _).trans (Nat.add_le_add_right ih _)

theorem map_aeval_le (h : IsDegreeBound δ) {τ : Type*} (f : τ → R) (hf : ∀ i, δ (f i) ≤ 1)
    (hc : ∀ c : ℤ, δ (algebraMap ℤ R c) = 0) (P : MvPolynomial τ ℤ) :
    δ (MvPolynomial.aeval f P) ≤ P.totalDegree := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine h.val_sum_le_log_card _ _ fun d hd => (h.mul_le _ _).trans ?_
  rw [hc, Nat.zero_add]
  refine (h.map_prod_le _ _).trans ((Finset.sum_le_sum fun i _ => (h.twice_pow_le _ _).trans
    (Nat.mul_le_mul_left _ (hf i))).trans ?_)
  simp only [mul_one]
  exact MvPolynomial.le_totalDegree hd

theorem polynomial_aeval_le (h : IsDegreeBound δ) (x : R) (hx : δ x ≤ 1)
    (hc : ∀ c : ℤ, δ (algebraMap ℤ R c) = 0) (Φ : Polynomial ℤ) :
    δ (Polynomial.aeval x Φ) ≤ Φ.natDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  refine h.val_sum_le_log_card _ _ fun i hi => ?_
  rw [Algebra.smul_def]
  refine (h.mul_le _ _).trans ?_
  rw [hc, Nat.zero_add]
  exact (h.twice_pow_le _ _).trans ((Nat.mul_le_mul_left _ hx).trans (by simp at hi; omega))

end IsDegreeBound

theorem is_nat_seminorm_nat_abs : IsNatSeminorm Int.natAbs :=
  ⟨rfl, by simp, Int.natAbs_add_le, fun x y => (Int.natAbs_mul x y).le, Int.natAbs_neg⟩

theorem is_degree_bound_total_degree {σ : Type*} : IsDegreeBound (MvPolynomial.totalDegree : MvPolynomial σ R → ℕ) :=
  ⟨MvPolynomial.totalDegree_zero, MvPolynomial.totalDegree_one, MvPolynomial.totalDegree_add,
    MvPolynomial.totalDegree_mul, MvPolynomial.totalDegree_neg⟩

section Lift
variable {σ : Type*} {ν δ : R → ℕ}

def mvPolynomialCoeffSum (ν : R → ℕ) (p : MvPolynomial σ R) : ℕ := ∑ m ∈ p.support, ν (p.coeff m)

def mvPolynomialCoeffDegree (δ : R → ℕ) (p : MvPolynomial σ R) : ℕ := p.support.sup fun m => δ (p.coeff m)

def polynomialCoeffSum (ν : R → ℕ) (p : Polynomial R) : ℕ := ∑ i ∈ p.support, ν (p.coeff i)

def polynomialCoeffDegree (δ : R → ℕ) (p : Polynomial R) : ℕ := p.support.sup fun i => δ (p.coeff i)

theorem mv_coeff_norm_eq_sum_of_support_subset (h0 : ν 0 = 0) {p : MvPolynomial σ R} {s : Finset (σ →₀ ℕ)}
    (hs : p.support ⊆ s) : mvPolynomialCoeffSum ν p = ∑ m ∈ s, ν (p.coeff m) :=
  Finset.sum_subset hs fun m _ hm => by rw [MvPolynomial.notMem_support_iff.1 hm, h0]

theorem coeff_norm_eq_sum_of_support_subset7 (h0 : ν 0 = 0) {p : Polynomial R} {s : Finset ℕ} (hs : p.support ⊆ s)
    :
    polynomialCoeffSum ν p = ∑ i ∈ s, ν (p.coeff i) :=
  Finset.sum_subset hs fun i _ hi => by rw [Polynomial.notMem_support_iff.1 hi, h0]

theorem mv_coeff_le_coeff_norm (h0 : ν 0 = 0) (p : MvPolynomial σ R) (m : σ →₀ ℕ) : ν (p.coeff m) ≤ mvPolynomialCoeffSum ν p
    := by
  by_cases hm : m ∈ p.support
  · exact Finset.single_le_sum (f := fun m => ν (p.coeff m)) (fun _ _ => Nat.zero_le _) hm
  · rw [MvPolynomial.notMem_support_iff.1 hm, h0]; exact Nat.zero_le _

theorem coeff_le_coeff_norm2 (h0 : ν 0 = 0) (p : Polynomial R) (i : ℕ) : ν (p.coeff i) ≤ polynomialCoeffSum ν p := by
  by_cases hi : i ∈ p.support
  · exact Finset.single_le_sum (f := fun i => ν (p.coeff i)) (fun _ _ => Nat.zero_le _) hi
  · rw [Polynomial.notMem_support_iff.1 hi, h0]; exact Nat.zero_le _

theorem mv_support_card_le_coeff_norm (hpos : ∀ x : R, x ≠ 0 → 1 ≤ ν x) (p : MvPolynomial σ R) :
    p.support.card ≤ mvPolynomialCoeffSum ν p := by
  rw [Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun m hm => hpos _ (MvPolynomial.mem_support_iff.1 hm)

theorem mv_coeff_norm_monomial_le (h0 : ν 0 = 0) (m : σ →₀ ℕ) (c : R) : mvPolynomialCoeffSum ν (MvPolynomial.monomial m
    c) ≤ ν c := by
  classical
  rw [mv_coeff_norm_eq_sum_of_support_subset h0 MvPolynomial.support_monomial_subset, Finset.sum_singleton,
    MvPolynomial.coeff_monomial]
  simp

theorem coeff_norm_monomial_le3 (h0 : ν 0 = 0) (i : ℕ) (c : R) : polynomialCoeffSum ν (Polynomial.monomial i c)
    ≤ ν c := by
  classical
  rw [coeff_norm_eq_sum_of_support_subset7 h0 (Polynomial.support_monomial_subset i c), Finset.sum_singleton,
    Polynomial.coeff_monomial]
  simp

theorem mv_coeff_norm_add_le (h : IsNatSeminorm ν) (p q : MvPolynomial σ R) : mvPolynomialCoeffSum ν (p + q) ≤ mvPolynomialCoeffSum ν p +
    mvPolynomialCoeffSum ν q := by
  classical
  rw [mv_coeff_norm_eq_sum_of_support_subset h.zero MvPolynomial.support_add,
    mv_coeff_norm_eq_sum_of_support_subset (p := p) (s := p.support ∪ q.support) h.zero Finset.subset_union_left,
    mv_coeff_norm_eq_sum_of_support_subset (p := q) (s := p.support ∪ q.support) h.zero Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using h.add_le (p.coeff m) (q.coeff m)

theorem coeff_norm_add_le7 (h : IsNatSeminorm ν) (p q : Polynomial R) : polynomialCoeffSum ν (p + q) ≤ polynomialCoeffSum ν p +
    polynomialCoeffSum ν q := by
  classical
  rw [coeff_norm_eq_sum_of_support_subset7 h.zero Polynomial.support_add,
    coeff_norm_eq_sum_of_support_subset7 (p := p) (s := p.support ∪ q.support) h.zero Finset.subset_union_left,
    coeff_norm_eq_sum_of_support_subset7 (p := q) (s := p.support ∪ q.support) h.zero Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by simpa using h.add_le (p.coeff i) (q.coeff i)

theorem IsNatSeminorm.mvPolynomial_lift (h : IsNatSeminorm ν) : IsNatSeminorm (mvPolynomialCoeffSum ν : MvPolynomial σ R → ℕ) where
  zero := by simp [mvPolynomialCoeffSum]
  one_le := by
    have := mv_coeff_norm_monomial_le (σ := σ) h.zero 0 (1 : R)
    rw [← MvPolynomial.C_apply, MvPolynomial.C_1] at this
    exact this.trans h.one_le
  add_le := mv_coeff_norm_add_le h
  mul_le p q := by
    classical
    have e : p * q = ∑ m ∈ p.support, ∑ n ∈ q.support,
        MvPolynomial.monomial (m + n) (p.coeff m * q.coeff n) := by
      conv_lhs => rw [MvPolynomial.as_sum p, MvPolynomial.as_sum q]
      rw [Finset.sum_mul_sum]
      simp only [MvPolynomial.monomial_mul_monomial]
    have hs := Finset.le_sum_of_subadditive (ι := σ →₀ ℕ) (mvPolynomialCoeffSum ν : MvPolynomial σ R → ℕ) (by
        simp [mvPolynomialCoeffSum]) (mv_coeff_norm_add_le h)
    rw [e]
    calc mvPolynomialCoeffSum ν (∑ m ∈ p.support, ∑ n ∈ q.support,
        MvPolynomial.monomial (m + n) (p.coeff m * q.coeff n))
        ≤ ∑ m ∈ p.support, ∑ n ∈ q.support, ν (p.coeff m) * ν (q.coeff n) :=
          (hs _ _).trans (Finset.sum_le_sum fun m _ => (hs _ _).trans
            (Finset.sum_le_sum fun n _ => (mv_coeff_norm_monomial_le h.zero _ _).trans (h.mul_le _ _)))
      _ = mvPolynomialCoeffSum ν p * mvPolynomialCoeffSum ν q := by rw [mvPolynomialCoeffSum, mvPolynomialCoeffSum, Finset.sum_mul_sum]
  neg p := by simp [mvPolynomialCoeffSum, h.neg]

theorem IsNatSeminorm.polynomial_lift (h : IsNatSeminorm ν) : IsNatSeminorm (polynomialCoeffSum ν : Polynomial R → ℕ) where
  zero := by simp [polynomialCoeffSum]
  one_le := by
    have := coeff_norm_monomial_le3 h.zero 0 (1 : R)
    rw [Polynomial.monomial_zero_left, Polynomial.C_1] at this
    exact this.trans h.one_le
  add_le := coeff_norm_add_le7 h
  mul_le p q := by
    classical
    have e : p * q = ∑ m ∈ p.support, ∑ n ∈ q.support,
        Polynomial.monomial (m + n) (p.coeff m * q.coeff n) := by
      conv_lhs => rw [Polynomial.as_sum_support p, Polynomial.as_sum_support q]
      rw [Finset.sum_mul_sum]
      simp only [Polynomial.monomial_mul_monomial]
    have hs := Finset.le_sum_of_subadditive (ι := ℕ) (polynomialCoeffSum ν : Polynomial R → ℕ) (by simp
        [polynomialCoeffSum])
      (coeff_norm_add_le7 h)
    rw [e]
    calc polynomialCoeffSum ν (∑ m ∈ p.support, ∑ n ∈ q.support,
        Polynomial.monomial (m + n) (p.coeff m * q.coeff n))
        ≤ ∑ m ∈ p.support, ∑ n ∈ q.support, ν (p.coeff m) * ν (q.coeff n) :=
          (hs _ _).trans (Finset.sum_le_sum fun m _ => (hs _ _).trans
            (Finset.sum_le_sum fun n _ => (coeff_norm_monomial_le3 h.zero _ _).trans (h.mul_le _ _)))
      _ = polynomialCoeffSum ν p * polynomialCoeffSum ν q := by rw [polynomialCoeffSum, polynomialCoeffSum, Finset.sum_mul_sum]
  neg p := by simp [polynomialCoeffSum, Polynomial.support_neg, Polynomial.coeff_neg, h.neg]

theorem mv_coeff_degree_le_iff (h0 : δ 0 = 0) {p : MvPolynomial σ R} {c : ℕ} : mvPolynomialCoeffDegree δ p ≤ c ↔ ∀ m,
    δ (p.coeff m) ≤ c := by
  refine ⟨fun hp m => ?_, fun hp => Finset.sup_le fun m _ => hp m⟩
  by_cases hm : m ∈ p.support
  · exact (Finset.le_sup (f := fun m => δ (p.coeff m)) hm).trans hp
  · rw [MvPolynomial.notMem_support_iff.1 hm, h0]; exact Nat.zero_le _

theorem coeff_degree_le_iff (h0 : δ 0 = 0) {p : Polynomial R} {c : ℕ} : polynomialCoeffDegree δ p ≤ c ↔ ∀ i,
    δ (p.coeff i) ≤ c := by
  refine ⟨fun hp i => ?_, fun hp => Finset.sup_le fun i _ => hp i⟩
  by_cases hi : i ∈ p.support
  · exact (Finset.le_sup (f := fun i => δ (p.coeff i)) hi).trans hp
  · rw [Polynomial.notMem_support_iff.1 hi, h0]; exact Nat.zero_le _

theorem IsDegreeBound.mvPolynomial_lift (h : IsDegreeBound δ) : IsDegreeBound (mvPolynomialCoeffDegree δ : MvPolynomial σ R → ℕ) where
  zero := by simp [mvPolynomialCoeffDegree]
  one := by
    classical
    refine Nat.le_zero.1 ((mv_coeff_degree_le_iff h.zero).2 fun m => ?_)
    rw [MvPolynomial.coeff_one]
    split_ifs <;> simp [h.one, h.zero]
  add_le p q := (mv_coeff_degree_le_iff h.zero).2 fun m => by
    have e : (p + q).coeff m = p.coeff m + q.coeff m := by simp
    rw [e]
    exact (h.add_le (p.coeff m) (q.coeff m)).trans (max_le_max ((mv_coeff_degree_le_iff h.zero).1 le_rfl m)
        ((mv_coeff_degree_le_iff h.zero).1 le_rfl m))
  mul_le p q := (mv_coeff_degree_le_iff h.zero).2 fun m => by
    classical
    rw [MvPolynomial.coeff_mul]
    exact h.val_sum_le_log_card _ _ fun x _ => (h.mul_le _ _).trans
      (Nat.add_le_add ((mv_coeff_degree_le_iff h.zero).1 le_rfl _) ((mv_coeff_degree_le_iff h.zero).1 le_rfl _))
  neg p := by simp [mvPolynomialCoeffDegree, h.neg]

theorem IsDegreeBound.polynomial_lift (h : IsDegreeBound δ) : IsDegreeBound (polynomialCoeffDegree δ : Polynomial R → ℕ) where
  zero := by simp [polynomialCoeffDegree]
  one := by
    refine Nat.le_zero.1 ((coeff_degree_le_iff h.zero).2 fun i => ?_)
    rw [Polynomial.coeff_one]
    split_ifs <;> simp [h.one, h.zero]
  add_le p q := (coeff_degree_le_iff h.zero).2 fun i => by
    rw [Polynomial.coeff_add]
    exact (h.add_le _ _).trans (max_le_max ((coeff_degree_le_iff h.zero).1 le_rfl i) ((coeff_degree_le_iff
        h.zero).1 le_rfl i))
  mul_le p q := (coeff_degree_le_iff h.zero).2 fun i => by
    rw [Polynomial.coeff_mul]
    exact h.val_sum_le_log_card _ _ fun x _ => (h.mul_le _ _).trans
      (Nat.add_le_add ((coeff_degree_le_iff h.zero).1 le_rfl _) ((coeff_degree_le_iff h.zero).1 le_rfl _))
  neg p := by simp [polynomialCoeffDegree, Polynomial.support_neg, Polynomial.coeff_neg, h.neg]

theorem mv_coeff_degree_monomial_le (h0 : δ 0 = 0) (m : σ →₀ ℕ) (c : R) : mvPolynomialCoeffDegree δ (MvPolynomial.monomial m c)
    ≤ δ c := by
  classical
  refine (mv_coeff_degree_le_iff h0).2 fun m' => ?_
  rw [MvPolynomial.coeff_monomial]
  split_ifs <;> simp [h0]

theorem coeff_degree_monomial_le (h0 : δ 0 = 0) (i : ℕ) (c : R) : polynomialCoeffDegree δ (Polynomial.monomial i c) ≤
    δ c := by
  classical
  refine (coeff_degree_le_iff h0).2 fun i' => ?_
  rw [Polynomial.coeff_monomial]
  split_ifs <;> simp [h0]

theorem mv_coeff_norm_C_le (h0 : ν 0 = 0) (c : R) : mvPolynomialCoeffSum ν (MvPolynomial.C c : MvPolynomial σ R) ≤ ν c
    := by
  rw [MvPolynomial.C_apply]; exact mv_coeff_norm_monomial_le h0 0 c

theorem mv_coeff_norm_X_le (h0 : ν 0 = 0) (h1 : ν 1 ≤ 1) (i : σ) : mvPolynomialCoeffSum ν (MvPolynomial.X i :
    MvPolynomial σ R) ≤ 1 := by
  rw [← pow_one (MvPolynomial.X i), MvPolynomial.X_pow_eq_monomial]
  exact (mv_coeff_norm_monomial_le h0 _ 1).trans h1

theorem coeff_norm_C_le3 (h0 : ν 0 = 0) (c : R) : polynomialCoeffSum ν (Polynomial.C c) ≤ ν c := by
  rw [← Polynomial.monomial_zero_left]; exact coeff_norm_monomial_le3 h0 0 c

theorem coeff_norm_X_le2 (h0 : ν 0 = 0) (h1 : ν 1 ≤ 1) : polynomialCoeffSum ν (Polynomial.X : Polynomial R) ≤ 1
    := by
  rw [← Polynomial.monomial_one_one_eq_X]; exact (coeff_norm_monomial_le3 h0 1 1).trans h1

theorem mv_coeff_degree_C_le (h0 : δ 0 = 0) (c : R) : mvPolynomialCoeffDegree δ (MvPolynomial.C c : MvPolynomial σ R) ≤ δ c :=
    by
  rw [MvPolynomial.C_apply]; exact mv_coeff_degree_monomial_le h0 0 c

theorem mv_coeff_degree_X_le_zero (h0 : δ 0 = 0) (h1 : δ 1 = 0) (i : σ) : mvPolynomialCoeffDegree δ (MvPolynomial.X i : MvPolynomial
    σ R) ≤ 0 := by
  rw [← pow_one (MvPolynomial.X i), MvPolynomial.X_pow_eq_monomial, ← h1]
  exact mv_coeff_degree_monomial_le h0 _ 1

theorem coeff_degree_C_le (h0 : δ 0 = 0) (c : R) : polynomialCoeffDegree δ (Polynomial.C c) ≤ δ c := by
  rw [← Polynomial.monomial_zero_left]; exact coeff_degree_monomial_le h0 0 c

theorem coeff_degree_X_le_zero (h0 : δ 0 = 0) (h1 : δ 1 = 0) : polynomialCoeffDegree δ (Polynomial.X : Polynomial R) ≤ 0 :=
    by
  rw [← Polynomial.monomial_one_one_eq_X, ← h1]; exact coeff_degree_monomial_le h0 1 1

theorem IsDegreeBound.scheme_sub_le_sum_pair (h : IsDegreeBound δ) (x y : R) : δ (x - y) ≤ max (δ x) (δ y) := by
  rw [sub_eq_add_neg, ← h.neg y]; exact h.add_le _ _

end Lift

end ArithmeticCore.PolynomialSizeBounds2
