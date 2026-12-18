/- Reading edition
Develops homogeneous polynomial evaluation on the projective line, characterizes vanishing
order by factorization and proves that coprime polynomial pairs have no common projective
zero.
-/

module

public import P.PrimeCoordinates.P.ProjectivePolynomialPairScores

@[expose] public section

open Polynomial
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.ProjectivePolynomialPairs

variable {k : Type} [Field k] {A : Type} [CommRing A] [Algebra k A]

def homEval (D : ℕ) (q : k[X]) (x y : A) : A := MvPolynomial.aeval ![x, y] (q.homogenize D)

theorem homEval_eq_fin_sum (D : ℕ) (q : k[X]) (x y : A) :
    homEval D q x y = ∑ i ∈ Finset.range (D + 1), algebraMap k A (q.coeff i) * x ^ i * y ^ (D - i) := by
  rw [homEval, homogenize, map_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [MvPolynomial.aeval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two, mul_assoc]

theorem homEval_add (D : ℕ) (p q : k[X]) (x y : A) : homEval D (p + q) x y = homEval D p x y + homEval D q x y := by
  simp [homEval]

theorem homEval_sub (D : ℕ) (p q : k[X]) (x y : A) : homEval D (p - q) x y = homEval D p x y - homEval D q x y := by
  simp [homEval]

theorem homEval_const_mul (D : ℕ) (c : k) (q : k[X]) (x y : A) :
    homEval D (C c * q) x y = algebraMap k A c * homEval D q x y := by
  simp [homEval]

theorem homEval_sum {ι : Type} (s : Finset ι) (D : ℕ) (q : ι → k[X]) (x y : A) :
    homEval D (∑ i ∈ s, q i) x y = ∑ i ∈ s, homEval D (q i) x y := by
  simp [homEval, homogenize_finsetSum]

theorem homEval_one (D : ℕ) (x y : A) : homEval D (1 : k[X]) x y = y ^ D := by
  simp [homEval]

theorem homEval_mul {D E : ℕ} {p q : k[X]} (hp : p.natDegree ≤ D) (hq : q.natDegree ≤ E) (x y : A) :
    homEval (D + E) (p * q) x y = homEval D p x y * homEval E q x y := by
  simp [homEval, homogenize_mul p q hp hq]

theorem nat_degree_linear_pow_le {L : k[X]} (hL : L.natDegree ≤ 1) (n : ℕ) : (L ^ n).natDegree ≤ n := by
  simpa using natDegree_pow_le_of_le n hL

theorem homEval_linear_pow {L : k[X]} (hL : L.natDegree ≤ 1) (n : ℕ) (x y : A) :
    homEval n (L ^ n) x y = homEval 1 L x y ^ n := by
  induction n with
  | zero => simp [homEval_one]
  | succ n ih => rw [pow_succ, homEval_mul (nat_degree_linear_pow_le hL n) hL, ih, pow_succ]

theorem homEval_linear (a b : k) (x y : A) :
    homEval 1 (C a * X + C b) x y = algebraMap k A a * x + algebraMap k A b * y := by
  simp [homEval]

theorem homEval_scale (D : ℕ) (q : k[X]) (c x y : A) : homEval D q (c * x) (c * y) = c ^ D * homEval D q x y := by
  rw [homEval_eq_fin_sum, homEval_eq_fin_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  rw [Nat.add_sub_cancel_left]
  ring

theorem homEval_X_one {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) : homEval D q X 1 = q :=
  aeval_homogenize_X_one q hq

theorem homEval_eval_one {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) (v : k) : homEval D q v 1 = q.eval v := by
  rw [homEval, aeval_homogenize_of_eq_one hq _ (by simp)]
  simp

theorem homEval_one_zero (D : ℕ) (q : k[X]) : homEval D q (1 : k) 0 = q.coeff D := by
  rw [homEval_eq_fin_sum, Finset.sum_range_succ, Finset.sum_eq_zero]
  · simp
  · intro i hi
    have : D - i ≠ 0 := Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hi)
    simp [this]

theorem nat_degree_homEval_linear_le (D : ℕ) (q : k[X]) {L L' : k[X]} (hL : L.natDegree ≤ 1) (hL' : L'.natDegree ≤ 1) :
    (homEval D q L L').natDegree ≤ D := by
  rw [homEval_eq_fin_sum]
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  have hi' : i ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [mul_assoc, algebraMap_eq]
  refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
  have h₁ := nat_degree_linear_pow_le hL i
  have h₂ := nat_degree_linear_pow_le hL' (D - i)
  omega

theorem homEval_comp_linear (D : ℕ) (q : k[X]) {L L' : k[X]} (hL : L.natDegree ≤ 1) (hL' : L'.natDegree ≤ 1) (x y : A) :
    homEval D (homEval D q L L') x y = homEval D q (homEval 1 L x y) (homEval 1 L' x y) := by
  rw [homEval_eq_fin_sum D q L L', homEval_sum, homEval_eq_fin_sum D q]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  rw [Nat.add_sub_cancel_left, mul_assoc, algebraMap_eq, homEval_const_mul,
    homEval_mul (nat_degree_linear_pow_le hL i) (nat_degree_linear_pow_le hL' j), homEval_linear_pow hL,
        homEval_linear_pow hL',
    mul_assoc]

def projectiveNumerator (s : OnePoint k) : k := s.elim 1 id
def projectiveDenominator (s : OnePoint k) : k := s.elim 0 fun _ => 1
def val (D : ℕ) (q : k[X]) (s : OnePoint k) : k := homEval D q (projectiveNumerator s) (projectiveDenominator s)
def pointLinear (s : OnePoint k) : k[X] := s.elim 1 fun v => X - C v

theorem nat_degree_left_le_pair_degree (f g : k[X]) : f.natDegree ≤ pairDegree f g := le_max_left _ _

theorem nat_degree_right_le_pair_degree (f g : k[X]) : g.natDegree ≤ pairDegree f g := le_max_right _ _

theorem val_infty (D : ℕ) (q : k[X]) : val D q OnePoint.infty = q.coeff D := homEval_one_zero D q

theorem val_coe {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) (v : k) : val D q v = q.eval v := homEval_eval_one hq v

theorem natDegree_linear_le_one (s : OnePoint k) : (pointLinear s).natDegree ≤ 1 := by
  cases s <;> simp [pointLinear]

theorem point_polynomial_ne_zero (s : OnePoint k) : pointLinear s ≠ 0 := by
  cases s <;> simp [pointLinear, X_sub_C_ne_zero]

theorem val_point_linear_self (s : OnePoint k) : val 1 (pointLinear s) s = 0 := by
  cases s with
  | infty => simp [val_infty, pointLinear, coeff_one]
  | coe v => rw [val_coe (natDegree_linear_le_one _)]; simp [pointLinear]

theorem eq_const_mul_point_linear_of_val_zero {L : k[X]} (hL : L.natDegree ≤ 1) {s : OnePoint k} (h : val 1 L s = 0) :
    ∃ c : k, L = C c * pointLinear s := by
  obtain ⟨a, b, rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one hL
  cases s with
  | infty => exact ⟨b, by simpa [val, homEval_linear, projectiveNumerator, projectiveDenominator, pointLinear] using h⟩
  | coe v =>
    have hb : b = -(a * v) := by
      simp only [val, homEval_linear, projectiveNumerator, projectiveDenominator, OnePoint.elim_some, id,
          Algebra.algebraMap_self_apply] at h
      linear_combination h
    exact ⟨a, by simp [hb, pointLinear, sub_eq_add_neg, mul_add]⟩

theorem coprime_point_linear_of_val_ne_zero {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) {s : OnePoint k} (h : val D q s ≠ 0) :
    IsCoprime (pointLinear s) q := by
  cases s with
  | infty => exact isCoprime_one_left
  | coe v =>
    rw [val_coe hq] at h
    exact (irreducible_X_sub_C v).coprime_iff_not_dvd.mpr fun hd => h (dvd_iff_isRoot.mp hd)

theorem target_polynomial_eq_homEval (l : OnePoint k) (f g : k[X]) : targetPolynomial l f g =
    homEval 1 (pointLinear l) g f := by
  cases l <;> simp [targetPolynomial, pointLinear, homEval]

theorem projective_pair_eval_eq_ratio (f g : k[X]) (s : OnePoint k) :
    projectivePairEval f g s = projectiveRatio (val (pairDegree f g) f s) (val (pairDegree f g) g s) := by
  cases s with
  | infty => simp [projectivePairEval, val_infty]
  | coe v => rw [val_coe (nat_degree_left_le_pair_degree f g), val_coe (nat_degree_right_le_pair_degree f g)]; rfl

theorem le_vanishing_order_iff_factorization {b : OnePoint k} {D m : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) (h₀ : q ≠ 0) :
    m ≤ projectiveVanishingOrder b D q ↔ ∃ (E : ℕ) (r : k[X]), D = m + E ∧ r.natDegree ≤ E ∧ q = pointLinear b ^ m * r := by
  cases b with
  | infty =>
    simp only [projectiveVanishingOrder, pointLinear, OnePoint.elim_infty, one_pow, one_mul]
    constructor
    · intro h
      exact ⟨D - m, q, by omega, by omega, rfl⟩
    · rintro ⟨E, r, rfl, hr, rfl⟩
      omega
  | coe v =>
    simp only [projectiveVanishingOrder, pointLinear, OnePoint.elim_some]
    rw [le_rootMultiplicity_iff h₀]
    constructor
    · rintro ⟨r, rfl⟩
      have hr : r ≠ 0 := right_ne_zero_of_mul h₀
      rw [natDegree_mul (left_ne_zero_of_mul h₀) hr, natDegree_pow, natDegree_X_sub_C, mul_one] at hq
      exact ⟨D - m, r, by omega, by omega, rfl⟩
    · rintro ⟨E, r, -, -, rfl⟩
      exact dvd_mul_right _ _

theorem vanishing_order_const_mul (b : OnePoint k) (D : ℕ) {c : k} (hc : c ≠ 0) (q : k[X]) :
    projectiveVanishingOrder b D (C c * q) = projectiveVanishingOrder b D q := by
  cases b with
  | infty => simp [projectiveVanishingOrder, natDegree_C_mul hc]
  | coe v =>
    rcases eq_or_ne q 0 with rfl | hq
    · simp
    · simp [projectiveVanishingOrder, rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hc) hq)]

theorem val_ne_zero_or_of_coprime {f g : k[X]} (h : IsCoprime f g) (s : OnePoint k) :
    val (pairDegree f g) f s ≠ 0 ∨ val (pairDegree f g) g s ≠ 0 := by
  cases s with
  | infty =>
    rw [val_infty, val_infty]
    by_contra hc
    push Not at hc
    have key : ∀ {p : k[X]} {D : ℕ}, p.natDegree ≤ D → p.coeff D = 0 → p = 0 ∨ p.natDegree < D :=
      fun {p D} hp h0 => hp.eq_or_lt.imp_left fun e => leadingCoeff_eq_zero.mp (by rw [leadingCoeff, e, h0])
    have hNeZeroOrNeZero := h.ne_zero_or_ne_zero
    rcases key (le_max_left _ _) hc.1 with hf | hf <;> rcases key (le_max_right _ _) hc.2 with hg | hg <;>
      simp_all [pairDegree]
    omega
  | coe v =>
    rw [val_coe (nat_degree_left_le_pair_degree f g), val_coe (nat_degree_right_le_pair_degree f g)]
    exact aeval_ne_zero_of_isCoprime h v

theorem pair_degree_eq_of_val_infty_ne_zero {D : ℕ} {f g : k[X]} (hf : f.natDegree ≤ D) (hg : g.natDegree ≤ D)
    (h : val D f OnePoint.infty ≠ 0 ∨ val D g OnePoint.infty ≠ 0) : pairDegree f g = D := by
  rw [val_infty, val_infty] at h
  refine le_antisymm (max_le hf hg) ?_
  rcases h with h | h
  · exact le_max_of_le_left (le_natDegree_of_ne_zero h)
  · exact le_max_of_le_right (le_natDegree_of_ne_zero h)

theorem ratio_mul_left_cancel {c : k} (hc : c ≠ 0) (x y : k) : projectiveRatio (c * x) (c * y) = projectiveRatio x y := by
  by_cases hx : x = 0 <;> simp [projectiveRatio, hc, hx, mul_div_mul_left _ _ hc]

theorem exists_scale_projective_coordinates {x y : k} (h : x ≠ 0 ∨ y ≠ 0) :
    ∃ c : k, c ≠ 0 ∧ y = c * projectiveNumerator (projectiveRatio x y) ∧ x = c * projectiveDenominator
        (projectiveRatio x y) := by
  by_cases hx : x = 0
  · exact ⟨y, h.resolve_left (not_not.mpr hx), by simp [projectiveRatio, hx,
      projectiveNumerator], by simp [projectiveRatio, hx, projectiveDenominator]⟩
  · exact ⟨x, hx, by simp [projectiveRatio, hx, projectiveNumerator, mul_div_cancel₀], by simp [projectiveRatio,
      hx, projectiveDenominator]⟩

end AuxiliaryTheory.PrimeCoordinates.ProjectivePolynomialPairs
