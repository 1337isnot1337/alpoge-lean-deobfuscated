import RationalAbc.ProjectiveScore
import Mathlib.Algebra.Polynomial.Homogenize
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Degree.SmallDegree

/-!
# Homogeneous evaluation and multiplicities

For a polynomial q of degree at most D, homEval is the degree-D
binary form Y^D q(X/Y). The coefficients also define it on Y = 0.
At infinity each missing top power of q gives another factor of Y.
The factorization theorem keeps track of these powers in the degree
budget, even though setting Y = 1 erases them.

Reading edition of Alpöge–Anonymous–Claude, project 11, P.M51580.
-/

open Polynomial
noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveScore.Homogeneous

variable {k : Type} [Field k] {A : Type} [CommRing A] [Algebra k A]

-- Project 11 · P.M51580 · lines 13–20
def homEval (D : ℕ) (q : k[X]) (x y : A) : A := MvPolynomial.aeval ![x, y] (q.homogenize D)

theorem homEval_eq_sum (D : ℕ) (q : k[X]) (x y : A) :
    homEval D q x y = ∑ i ∈ Finset.range (D + 1), algebraMap k A (q.coeff i) * x ^ i * y ^ (D - i) := by
  rw [homEval, homogenize, map_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [MvPolynomial.aeval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two, mul_assoc]

-- Project 11 · P.M51580 · lines 21–50
theorem homEval_add (D : ℕ) (p q : k[X]) (x y : A) : homEval D (p + q) x y = homEval D p x y + homEval D q x y := by
  simp [homEval]

theorem homEval_sub (D : ℕ) (p q : k[X]) (x y : A) : homEval D (p - q) x y = homEval D p x y - homEval D q x y := by
  simp [homEval]

theorem homEval_C_mul (D : ℕ) (c : k) (q : k[X]) (x y : A) :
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

theorem degree_linear_pow_le {L : k[X]} (hL : L.natDegree ≤ 1) (n : ℕ) : (L ^ n).natDegree ≤ n := by
  simpa using natDegree_pow_le_of_le n hL

theorem homEval_linear_pow {L : k[X]} (hL : L.natDegree ≤ 1) (n : ℕ) (x y : A) :
    homEval n (L ^ n) x y = homEval 1 L x y ^ n := by
  induction n with
  | zero => simp [homEval_one]
  | succ n ih => rw [pow_succ, homEval_mul (degree_linear_pow_le hL n) hL, ih, pow_succ]

-- Project 11 · P.M51580 · lines 51–75
theorem homEval_linear (a b : k) (x y : A) :
    homEval 1 (C a * X + C b) x y = algebraMap k A a * x + algebraMap k A b * y := by
  simp [homEval]

theorem homEval_scale (D : ℕ) (q : k[X]) (c x y : A) : homEval D q (c * x) (c * y) = c ^ D * homEval D q x y := by
  rw [homEval_eq_sum, homEval_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  rw [Nat.add_sub_cancel_left]
  ring

theorem homEval_X_one {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) : homEval D q X 1 = q :=
  aeval_homogenize_X_one q hq

theorem homEval_at_finite {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) (v : k) : homEval D q v 1 = q.eval v := by
  rw [homEval, aeval_homogenize_of_eq_one hq _ (by simp)]
  simp

theorem homEval_at_infty (D : ℕ) (q : k[X]) : homEval D q (1 : k) 0 = q.coeff D := by
  rw [homEval_eq_sum, Finset.sum_range_succ, Finset.sum_eq_zero]
  · simp
  · intro i hi
    have : D - i ≠ 0 := Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hi)
    simp [this]

-- Project 11 · P.M51580 · lines 76–95
theorem degree_substitution_le (D : ℕ) (q : k[X]) {L L' : k[X]} (hL : L.natDegree ≤ 1) (hL' : L'.natDegree ≤ 1) :
    (homEval D q L L').natDegree ≤ D := by
  rw [homEval_eq_sum]
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  have hi' : i ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [mul_assoc, algebraMap_eq]
  refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
  have h₁ := degree_linear_pow_le hL i
  have h₂ := degree_linear_pow_le hL' (D - i)
  omega

theorem homEval_substitution (D : ℕ) (q : k[X]) {L L' : k[X]} (hL : L.natDegree ≤ 1) (hL' : L'.natDegree ≤ 1) (x y : A) :
    homEval D (homEval D q L L') x y = homEval D q (homEval 1 L x y) (homEval 1 L' x y) := by
  rw [homEval_eq_sum D q L L', homEval_sum, homEval_eq_sum D q]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  rw [Nat.add_sub_cancel_left, mul_assoc, algebraMap_eq, homEval_C_mul,
    homEval_mul (degree_linear_pow_le hL i) (degree_linear_pow_le hL' j), homEval_linear_pow hL, homEval_linear_pow hL',
    mul_assoc]

-- Project 11 · P.M51580 · lines 96–119
def firstCoord (s : OnePoint k) : k := s.elim 1 id
def secondCoord (s : OnePoint k) : k := s.elim 0 fun _ => 1
def homValue (D : ℕ) (q : k[X]) (s : OnePoint k) : k := homEval D q (firstCoord s) (secondCoord s)
def nodeFactor (s : OnePoint k) : k[X] := s.elim 1 fun v => X - C v

theorem degree_first_le (f g : k[X]) : f.natDegree ≤ pairDegree f g := le_max_left _ _

theorem degree_second_le (f g : k[X]) : g.natDegree ≤ pairDegree f g := le_max_right _ _

theorem homValue_infty (D : ℕ) (q : k[X]) : homValue D q OnePoint.infty = q.coeff D := homEval_at_infty D q

theorem homValue_coe {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) (v : k) : homValue D q v = q.eval v := homEval_at_finite hq v

theorem degree_nodeFactor_le (s : OnePoint k) : (nodeFactor s).natDegree ≤ 1 := by
  cases s <;> simp [nodeFactor]

theorem nodeFactor_ne_zero (s : OnePoint k) : nodeFactor s ≠ 0 := by
  cases s <;> simp [nodeFactor, X_sub_C_ne_zero]

theorem homValue_nodeFactor (s : OnePoint k) : homValue 1 (nodeFactor s) s = 0 := by
  cases s with
  | infty => simp [homValue_infty, nodeFactor, coeff_one]
  | coe v => rw [homValue_coe (degree_nodeFactor_le _)]; simp [nodeFactor]

-- Project 11 · P.M51580 · lines 120–147
theorem linear_multiple_of_vanish {L : k[X]} (hL : L.natDegree ≤ 1) {s : OnePoint k} (h : homValue 1 L s = 0) :
    ∃ c : k, L = C c * nodeFactor s := by
  obtain ⟨a, b, rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one hL
  cases s with
  | infty => exact ⟨b, by simpa [homValue, homEval_linear, firstCoord, secondCoord, nodeFactor] using h⟩
  | coe v =>
    have hb : b = -(a * v) := by
      simp only [homValue, homEval_linear, firstCoord, secondCoord, OnePoint.elim_some, id, Algebra.algebraMap_self_apply] at h
      linear_combination h
    exact ⟨a, by simp [hb, nodeFactor, sub_eq_add_neg, mul_add]⟩

theorem isCoprime_of_homValue_ne_zero {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) {s : OnePoint k} (h : homValue D q s ≠ 0) :
    IsCoprime (nodeFactor s) q := by
  cases s with
  | infty => exact isCoprime_one_left
  | coe v =>
    rw [homValue_coe hq] at h
    exact (irreducible_X_sub_C v).coprime_iff_not_dvd.mpr fun hd => h (dvd_iff_isRoot.mp hd)

theorem targetEquation_homEval (l : OnePoint k) (f g : k[X]) : targetEquation l f g = homEval 1 (nodeFactor l) g f := by
  cases l <;> simp [targetEquation, nodeFactor, homEval]

theorem projectiveMap_homValue (f g : k[X]) (s : OnePoint k) :
    projectiveMap f g s = ratio (homValue (pairDegree f g) f s) (homValue (pairDegree f g) g s) := by
  cases s with
  | infty => simp [projectiveMap, homValue_infty]
  | coe v => rw [homValue_coe (degree_first_le f g), homValue_coe (degree_second_le f g)]; rfl

-- Project 11 · P.M51580 · lines 148–177
theorem le_pointOrder_iff_factor {b : OnePoint k} {D m : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) (h₀ : q ≠ 0) :
    m ≤ pointOrder b D q ↔ ∃ (E : ℕ) (r : k[X]), D = m + E ∧ r.natDegree ≤ E ∧ q = nodeFactor b ^ m * r := by
  cases b with
  | infty =>
    simp only [pointOrder, nodeFactor, OnePoint.elim_infty, one_pow, one_mul]
    constructor
    · intro h
      exact ⟨D - m, q, by omega, by omega, rfl⟩
    · rintro ⟨E, r, rfl, hr, rfl⟩
      omega
  | coe v =>
    simp only [pointOrder, nodeFactor, OnePoint.elim_some]
    rw [le_rootMultiplicity_iff h₀]
    constructor
    · rintro ⟨r, rfl⟩
      have hr : r ≠ 0 := right_ne_zero_of_mul h₀
      rw [natDegree_mul (left_ne_zero_of_mul h₀) hr, natDegree_pow, natDegree_X_sub_C, mul_one] at hq
      exact ⟨D - m, r, by omega, by omega, rfl⟩
    · rintro ⟨E, r, -, -, rfl⟩
      exact dvd_mul_right _ _

theorem pointOrder_C_mul (b : OnePoint k) (D : ℕ) {c : k} (hc : c ≠ 0) (q : k[X]) :
    pointOrder b D (C c * q) = pointOrder b D q := by
  cases b with
  | infty => simp [pointOrder, natDegree_C_mul hc]
  | coe v =>
    rcases eq_or_ne q 0 with rfl | hq
    · simp
    · simp [pointOrder, rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hc) hq)]

-- Project 11 · P.M51580 · lines 178–202
theorem homValue_pair_ne_zero {f g : k[X]} (h : IsCoprime f g) (s : OnePoint k) :
    homValue (pairDegree f g) f s ≠ 0 ∨ homValue (pairDegree f g) g s ≠ 0 := by
  cases s with
  | infty =>
    rw [homValue_infty, homValue_infty]
    by_contra hc
    push Not at hc
    have key : ∀ {p : k[X]} {D : ℕ}, p.natDegree ≤ D → p.coeff D = 0 → p = 0 ∨ p.natDegree < D :=
      fun {p D} hp h0 => hp.eq_or_lt.imp_left fun e => leadingCoeff_eq_zero.mp (by rw [leadingCoeff, e, h0])
    have nonzero_pair := h.ne_zero_or_ne_zero
    rcases key (le_max_left _ _) hc.1 with hf | hf <;> rcases key (le_max_right _ _) hc.2 with hg | hg <;>
      simp_all [pairDegree]
    omega
  | coe v =>
    rw [homValue_coe (degree_first_le f g), homValue_coe (degree_second_le f g)]
    exact aeval_ne_zero_of_isCoprime h v

theorem pairDegree_of_infty {D : ℕ} {f g : k[X]} (hf : f.natDegree ≤ D) (hg : g.natDegree ≤ D)
    (h : homValue D f OnePoint.infty ≠ 0 ∨ homValue D g OnePoint.infty ≠ 0) : pairDegree f g = D := by
  rw [homValue_infty, homValue_infty] at h
  refine le_antisymm (max_le hf hg) ?_
  rcases h with h | h
  · exact le_max_of_le_left (le_natDegree_of_ne_zero h)
  · exact le_max_of_le_right (le_natDegree_of_ne_zero h)

-- Project 11 · P.M51580 · lines 203–210
theorem ratio_scale {c : k} (hc : c ≠ 0) (x y : k) : ratio (c * x) (c * y) = ratio x y := by
  by_cases hx : x = 0 <;> simp [ratio, hc, hx, mul_div_mul_left _ _ hc]

theorem exists_ratio_scale {x y : k} (h : x ≠ 0 ∨ y ≠ 0) :
    ∃ c : k, c ≠ 0 ∧ y = c * firstCoord (ratio x y) ∧ x = c * secondCoord (ratio x y) := by
  by_cases hx : x = 0
  · exact ⟨y, h.resolve_left (not_not.mpr hx), by simp [ratio, hx, firstCoord], by simp [ratio, hx, secondCoord]⟩
  · exact ⟨x, hx, by simp [ratio, hx, firstCoord, mul_div_cancel₀], by simp [ratio, hx, secondCoord]⟩

end RationalAbcReading.Preliminary.Exchange.ProjectiveScore.Homogeneous
