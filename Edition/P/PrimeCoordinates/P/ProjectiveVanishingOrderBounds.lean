/- Reading edition
Gives basic lemmas on target polynomials and projective vanishing orders on the projective
line. Bounds root multiplicity sums by degree, handles powers and coprimality, and derives
upper bounds for pair scores, including nonpositivity for two points.
-/

module
public import P.PrimeCoordinates.P.PolynomialPairVanishingScores

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.Congruence3

variable {k : Type} [Field k]

@[simp] theorem targetPolynomial_infty (f g : k[X]) : targetPolynomial OnePoint.infty f g = f := rfl
@[simp] theorem targetPolynomial_coe (v : k) (f g : k[X]) : targetPolynomial (v : OnePoint k) f g = g - C v * f := rfl
@[simp] theorem projectiveVanishingOrder_infty (D : ℕ) (q : k[X]) : projectiveVanishingOrder OnePoint.infty D q = D - q.natDegree := rfl
@[simp] theorem projectiveVanishingOrder_coe (v : k) (D : ℕ) (q : k[X]) :
    projectiveVanishingOrder (v : OnePoint k) D q = rootMultiplicity v q := rfl

theorem nat_degree_left_le_pair_degree2 (f g : k[X]) : f.natDegree ≤ pairDegree f g := le_max_left _ _
theorem nat_degree_right_le_pair_degree2 (f g : k[X]) : g.natDegree ≤ pairDegree f g := le_max_right _ _

theorem nat_degree_target_polynomial_le2 (l : OnePoint k) (f g : k[X]) :
    (targetPolynomial l f g).natDegree ≤ pairDegree f g := by
  cases l with
  | infty => exact nat_degree_left_le_pair_degree2 f g
  | coe v =>
    exact (natDegree_sub_le _ _).trans
      (max_le (nat_degree_right_le_pair_degree2 f g)
        ((natDegree_C_mul_le v f).trans (nat_degree_left_le_pair_degree2 f g)))

private theorem sum_rootMultiplicity_le_natDegree {q : k[X]} (S : Finset k) :
    ∑ x ∈ S, rootMultiplicity x q ≤ q.natDegree := by
  classical
  calc ∑ x ∈ S, rootMultiplicity x q = ∑ x ∈ S, q.roots.count x := by simp [count_roots]
    _ ≤ ∑ x ∈ S ∪ q.roots.toFinset, q.roots.count x :=
        Finset.sum_le_sum_of_subset Finset.subset_union_left
    _ = Multiset.card q.roots := Multiset.sum_count_eq_card fun x hx => by simp [hx]
    _ ≤ q.natDegree := card_roots' q

theorem sum_projectiveVanishingOrder_le {D : ℕ} {q : k[X]} (hq : q ≠ 0) (hD : q.natDegree ≤ D)
    (N : Finset (OnePoint k)) :
    ∑ v ∈ N, projectiveVanishingOrder v D q ≤ D := by
  classical
  let e : k ↪ OnePoint k := ⟨(↑), OnePoint.coe_injective⟩
  let S : Finset k := N.preimage (↑) OnePoint.coe_injective.injOn
  have hN : N ⊆ insert OnePoint.infty (S.map e) := by
    intro v hWitness
    cases v with
    | infty => exact Finset.mem_insert_self _ _
    | coe x => exact Finset.mem_insert_of_mem (Finset.mem_map_of_mem e (by simpa [S] using hWitness))
  calc ∑ v ∈ N, projectiveVanishingOrder v D q ≤ ∑ v ∈ insert OnePoint.infty (S.map e), projectiveVanishingOrder v D q :=
        Finset.sum_le_sum_of_subset hN
    _ = (D - q.natDegree) + ∑ x ∈ S, rootMultiplicity x q := by
        rw [Finset.sum_insert (by simp [e]), Finset.sum_map]
        rfl
    _ ≤ (D - q.natDegree) + q.natDegree := Nat.add_le_add_left (sum_rootMultiplicity_le_natDegree S) _
    _ = D := Nat.sub_add_cancel hD

theorem projectiveVanishingOrder_le {D : ℕ} {q : k[X]} (hq : q ≠ 0) (hD : q.natDegree ≤ D) (v : OnePoint k) :
    projectiveVanishingOrder v D q ≤ D := by
  simpa using sum_projectiveVanishingOrder_le hq hD {v}

theorem rootMultiplicity_pow_of_ne_zero2 {q : k[X]} (hq : q ≠ 0) (v : k) (n : ℕ) :
    rootMultiplicity v (q ^ n) = n * rootMultiplicity v q := by
  induction n with
  | zero => rw [pow_zero, zero_mul, ← C_1, rootMultiplicity_C]
  | succ n ih =>
    rw [pow_succ, Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero n hq) hq), ih]
    ring

theorem projectiveVanishingOrder_pow {q : k[X]} (hq : q ≠ 0) (v : OnePoint k) (D n : ℕ) :
    projectiveVanishingOrder v (n * D) (q ^ n) = n * projectiveVanishingOrder v D q := by
  cases v with
  | infty =>
    show n * D - (q ^ n).natDegree = n * (D - q.natDegree)
    rw [natDegree_pow, mul_tsub]
  | coe x => exact rootMultiplicity_pow_of_ne_zero2 hq x n

theorem pairDegree_pow (f g : k[X]) (n : ℕ) : pairDegree (f ^ n) (g ^ n) = n * pairDegree f g := by
  unfold pairDegree
  rw [natDegree_pow, natDegree_pow, mul_max_of_nonneg _ _ n.zero_le]

theorem pairDegree_zero_of_target_zero {f g : k[X]} (h : IsCoprime f g) {l : OnePoint k}
    (hl : targetPolynomial l f g = 0) :
    pairDegree f g = 0 := by
  cases l with
  | infty =>
    have hf : f = 0 := hl
    subst hf
    have hg := natDegree_eq_zero_of_isUnit (isCoprime_zero_left.mp h)
    simp [pairDegree, hg]
  | coe v =>
    have hg : g = C v * f := sub_eq_zero.mp hl
    subst hg
    have hf := natDegree_eq_zero_of_isUnit (isCoprime_self.mp h.of_mul_right_right)
    have hvf := natDegree_C_mul_le v f
    unfold pairDegree
    omega

theorem target_unique_of_eq_zero {f g : k[X]} (h : IsCoprime f g) {l l' : OnePoint k}
    (hl : targetPolynomial l f g = 0) (hl' : targetPolynomial l' f g = 0) : l = l' := by
  have hinf : ∀ w : k, f = 0 → g - C w * f ≠ 0 := by
    intro w hf hw
    rw [hf, mul_zero, sub_zero] at hw
    rw [hf, hw] at h
    exact not_isUnit_zero (isCoprime_zero_left.mp h)
  cases l with
  | infty =>
    cases l' with
    | infty => rfl
    | coe w => exact absurd hl' (hinf w hl)
  | coe v =>
    cases l' with
    | infty => exact absurd hl (hinf v hl')
    | coe w =>
      have hWitness : g - C v * f = 0 := hl
      have hw : g - C w * f = 0 := hl'
      have hf : f ≠ 0 := fun hf => hinf v hf hWitness
      have hC : C v * f = C w * f := by linear_combination hw - hWitness
      rw [C_inj.mp (mul_right_cancel₀ hf hC)]

theorem localPairScore_of_target_ne_zero (a : ℕ) (b l : OnePoint k) {f g : k[X]} (hl : targetPolynomial l f g ≠ 0) :
    localPairScore a b l f g = min (a : ℤ) (2 * projectiveVanishingOrder b (pairDegree f g) (targetPolynomial l f g) - a) := by
  simp only [localPairScore, hl, ↓reduceIte]

theorem localPairScore_le_weight (a : ℕ) (b l : OnePoint k) (f g : k[X]) : localPairScore a b l f g ≤ a := by
  unfold localPairScore
  split_ifs
  exacts [le_rfl, min_le_left _ _]

theorem diagonalScore_le_of_degree_zero (a : ℕ) (N : Finset (OnePoint k)) {f g : k[X]} (h : IsCoprime f g)
    (hD : pairDegree f g = 0) : diagonalPairScore (fun _ => a) N f g ≤ (2 - N.card) * a := by
  classical
  have hDiagonalScoreBound : ∀ v ∈ N,
      localPairScore a v v f g ≤ -a + if targetPolynomial v f g = 0 then 2 * (a : ℤ) else 0 := by
    intro v _
    by_cases h0 : targetPolynomial v f g = 0
    · simp only [h0, ↓reduceIte]
      linarith [localPairScore_le_weight a v v f g]
    · simp only [h0, ↓reduceIte]
      rw [localPairScore_of_target_ne_zero a v v h0, hD]
      have hTargetOrderZero : projectiveVanishingOrder v 0 (targetPolynomial v f g) = 0 :=
        Nat.le_zero.mp (projectiveVanishingOrder_le h0 ((nat_degree_target_polynomial_le2 v f g).trans hD.le) v)
      rw [hTargetOrderZero]
      simp
  have hZeroTargetCardLeOne : (N.filter fun v => targetPolynomial v f g = 0).card ≤ 1 :=
    Finset.card_le_one.mpr fun x hx y hy =>
      target_unique_of_eq_zero h (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
  have hsum := Finset.sum_le_sum hDiagonalScoreBound
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul] at hsum
  have hZeroCountLeOne : ((N.filter fun v => targetPolynomial v f g = 0).card : ℤ) ≤ 1 := by exact_mod_cast hZeroTargetCardLeOne
  have ha : (0 : ℤ) ≤ a := Int.natCast_nonneg a
  have hScoreEqDiagonalSum : diagonalPairScore (fun _ => a) N f g = ∑ v ∈ N, localPairScore a v v f g := by
    simp [diagonalPairScore, pairScore, hD]
  rw [hScoreEqDiagonalSum]
  nlinarith

theorem diagonalScore_eq_of_degree_ne_zero (a : ℕ) (N : Finset (OnePoint k)) {f g : k[X]} (h : IsCoprime f g)
    (hD : pairDegree f g ≠ 0) :
    diagonalPairScore (fun _ => a) N f g =
      ∑ v ∈ N, min (a : ℤ) (2 * projectiveVanishingOrder v (pairDegree f g) (targetPolynomial v f g) - a) - 2 * pairDegree f g := by
  unfold diagonalPairScore pairScore
  congr 1
  exact Finset.sum_congr rfl fun v _ =>
    localPairScore_of_target_ne_zero a v v fun h0 => hD (pairDegree_zero_of_target_zero h h0)

theorem target_order_le_pairDegree {f g : k[X]} (h : IsCoprime f g) (hD : pairDegree f g ≠ 0) (v : OnePoint k) :
    projectiveVanishingOrder v (pairDegree f g) (targetPolynomial v f g) ≤ pairDegree f g :=
  projectiveVanishingOrder_le (fun h0 => hD (pairDegree_zero_of_target_zero h h0)) (nat_degree_target_polynomial_le2 v f g) v

theorem diagonalScore_le_degree_bound (a : ℕ) (N : Finset (OnePoint k)) {f g : k[X]} (h : IsCoprime f g)
    (hD : pairDegree f g ≠ 0) :
    diagonalPairScore (fun _ => a) N f g ≤ N.card * min (a : ℤ) (2 * pairDegree f g - a) - 2 * pairDegree f g := by
  rw [diagonalScore_eq_of_degree_ne_zero a N h hD]
  have hsum : ∑ v ∈ N, min (a : ℤ) (2 * projectiveVanishingOrder v (pairDegree f g) (targetPolynomial v f g) - a) ≤
      ∑ v ∈ N, min (a : ℤ) (2 * pairDegree f g - a) :=
    Finset.sum_le_sum fun v _ =>
      min_le_min le_rfl (by
        have := target_order_le_pairDegree h hD v
        omega)
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  linarith

theorem diagonalScore_nonpos_of_card_two (a : ℕ) {N : Finset (OnePoint k)} (h2 : N.card = 2) {f g : k[X]}
    (h : IsCoprime f g) : diagonalPairScore (fun _ => a) N f g ≤ 0 := by
  by_cases hD : pairDegree f g = 0
  · simpa [h2] using diagonalScore_le_of_degree_zero a N h hD
  · have ht := diagonalScore_le_degree_bound a N h hD
    simp only [h2, Nat.cast_ofNat] at ht
    linarith [min_le_left (a : ℤ) (2 * pairDegree f g - a), min_le_right (a : ℤ) (2 * pairDegree f g - a)]

end AuxiliaryTheory.PrimeCoordinates.Congruence3
