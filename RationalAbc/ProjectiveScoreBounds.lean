import RationalAbc.ProjectiveScore
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Tactic.Linarith

/-!
# Bounds for a diagonal score with constant weight

On the projective line the order at infinity makes up the difference
between the degree of a nonzero polynomial and its ambient degree.
For a coprime pair of positive degree D this bounds each local score
by min(a, 2D − a). A constant pair needs separate treatment since
one of its target equations may vanish identically.

Reading edition of Alpöge–Anonymous–Claude, project 11, P.M64846.
-/

open Polynomial
noncomputable section

namespace RationalAbcReading.Preliminary.Exchange.ProjectiveScore


variable {k : Type} [Field k]

-- Project 11 · P.M64846 · lines 14–17
@[simp]
theorem targetEquation_infty (f g : k[X]) : targetEquation OnePoint.infty f g = f := rfl
@[simp]
theorem targetEquation_coe (v : k) (f g : k[X]) : targetEquation (v : OnePoint k) f g = g - C v * f := rfl
@[simp]
theorem pointOrder_infty (D : ℕ) (q : k[X]) : pointOrder OnePoint.infty D q = D - q.natDegree := rfl
@[simp]
theorem pointOrder_coe (v : k) (D : ℕ) (q : k[X]) : pointOrder (v : OnePoint k) D q = rootMultiplicity v q := rfl

-- Project 11 · P.M64846 · lines 19–27
theorem left_le_pairDegree (f g : k[X]) : f.natDegree ≤ pairDegree f g := le_max_left _ _
theorem right_le_pairDegree (f g : k[X]) : g.natDegree ≤ pairDegree f g := le_max_right _ _

theorem targetEquation_degree (l : OnePoint k) (f g : k[X]) : (targetEquation l f g).natDegree ≤ pairDegree f g := by
  induction l using OnePoint.rec with
  | infty => exact left_le_pairDegree f g
  | coe v =>
    refine (natDegree_sub_le _ _).trans (max_le (right_le_pairDegree f g) ?_)
    exact (natDegree_C_mul_le _ _).trans (left_le_pairDegree f g)

-- Project 11 · P.M64846 · lines 29–47
/-- Sum over all finite roots with multiplicity, then include the order at infinity. -/
theorem sum_pointOrder_le {D : ℕ} {q : k[X]} (hq : q ≠ 0) (hD : q.natDegree ≤ D) (N : Finset (OnePoint k)) :
    ∑ v ∈ N, pointOrder v D q ≤ D := by
  classical
  let S : Finset (OnePoint k) := q.roots.toFinset.map ⟨(↑), OnePoint.coe_injective⟩
  have hS : OnePoint.infty ∉ S := by simp [S]
  have h₁ : ∑ v ∈ N, pointOrder v D q ≤ ∑ v ∈ insert OnePoint.infty S, pointOrder v D q := by
    refine Finset.sum_le_sum_of_ne_zero fun v _ hneOrder => ?_
    induction v using OnePoint.rec with
    | infty => exact Finset.mem_insert_self _ _
    | coe v =>
      refine Finset.mem_insert_of_mem (Finset.mem_map.2 ⟨v, ?_, rfl⟩)
      rw [Multiset.mem_toFinset, mem_roots hq]
      exact (rootMultiplicity_pos hq).1 (Nat.pos_of_ne_zero hneOrder)
  have h₂ : ∑ v ∈ S, pointOrder v D q = q.roots.card := by
    rw [Finset.sum_map, ← Multiset.toFinset_sum_count_eq]
    exact Finset.sum_congr rfl fun v _ => (count_roots q).symm
  rw [Finset.sum_insert hS, h₂, pointOrder_infty] at h₁
  have := card_roots' q
  omega

-- Project 11 · P.M64846 · lines 49–50
theorem pointOrder_le {D : ℕ} {q : k[X]} (hq : q ≠ 0) (hD : q.natDegree ≤ D) (v : OnePoint k) : pointOrder v D q ≤ D := by
  simpa using sum_pointOrder_le hq hD {v}

-- Project 11 · P.M64846 · lines 52–65
theorem rootMultiplicity_power {q : k[X]} (hq : q ≠ 0) (v : k) (n : ℕ) :
    rootMultiplicity v (q ^ n) = n * rootMultiplicity v q := by
  induction n with
  | zero => simp [rootMultiplicity_eq_zero]
  | succ n ih => rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hq) hq), ih, Nat.succ_mul]

theorem pointOrder_pow {q : k[X]} (hq : q ≠ 0) (v : OnePoint k) (D n : ℕ) :
    pointOrder v (n * D) (q ^ n) = n * pointOrder v D q := by
  induction v using OnePoint.rec with
  | infty => rw [pointOrder_infty, pointOrder_infty, natDegree_pow, Nat.mul_sub]
  | coe v => exact rootMultiplicity_power hq v n

theorem pairDegree_pow (f g : k[X]) (n : ℕ) : pairDegree (f ^ n) (g ^ n) = n * pairDegree f g := by
  rw [pairDegree, pairDegree, natDegree_pow, natDegree_pow, Nat.mul_max_mul_left]

-- Project 11 · P.M64846 · lines 67–79
/-- If a target equation vanishes identically, coprimality forces both polynomials to be constant. -/
theorem degree_zero_of_target_eq_zero {f g : k[X]} (h : IsCoprime f g) {l : OnePoint k} (hl : targetEquation l f g = 0) :
    pairDegree f g = 0 := by
  induction l using OnePoint.rec with
  | infty =>
    obtain rfl : f = 0 := hl
    rw [pairDegree, natDegree_eq_zero_of_isUnit (isCoprime_zero_left.1 h)]
    rfl
  | coe v =>
    obtain rfl : g = C v * f := sub_eq_zero.1 hl
    have hf : f.natDegree = 0 := natDegree_eq_zero_of_isUnit (h.isUnit_of_dvd (dvd_mul_left _ _))
    have := natDegree_C_mul_le v f
    rw [pairDegree]
    omega

-- Project 11 · P.M64846 · lines 81–96
/-- Two distinct zero equations would force both members of the pair to vanish. -/
theorem unique_zero_target {f g : k[X]} (h : IsCoprime f g) {l l' : OnePoint k} (hl : targetEquation l f g = 0)
    (hl' : targetEquation l' f g = 0) : l = l' := by
  have hne : ¬ (f = 0 ∧ g = 0) := fun e => not_isCoprime_zero_zero (e.1 ▸ e.2 ▸ h)
  induction l using OnePoint.rec with
  | infty =>
    induction l' using OnePoint.rec with
    | infty => rfl
    | coe w => exact absurd ⟨hl, by simpa [show f = 0 from hl] using hl'⟩ hne
  | coe v =>
    induction l' using OnePoint.rec with
    | infty => exact absurd ⟨hl', by simpa [show f = 0 from hl'] using hl⟩ hne
    | coe w =>
      have e : g = C v * f := sub_eq_zero.1 hl
      have e' : g = C w * f := sub_eq_zero.1 hl'
      have hf : f ≠ 0 := fun h0 => hne ⟨h0, by simp [e, h0]⟩
      rw [C_injective (mul_right_cancel₀ hf (e.symm.trans e'))]

-- Project 11 · P.M64846 · lines 98–105
theorem localScore_of_ne_zero (a : ℕ) (b l : OnePoint k) {f g : k[X]} (hl : targetEquation l f g ≠ 0) :
    localScore a b l f g = min (a : ℤ) (2 * pointOrder b (pairDegree f g) (targetEquation l f g) - a) := ite_eq_right hl

theorem localScore_le (a : ℕ) (b l : OnePoint k) (f g : k[X]) : localScore a b l f g ≤ a := by
  unfold localScore
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

-- Project 11 · P.M64846 · lines 107–127
/-- At most one node earns full weight. Every other node contributes at most −a. -/
theorem score_constPair_le (a : ℕ) (N : Finset (OnePoint k)) {f g : k[X]} (h : IsCoprime f g)
    (hD : pairDegree f g = 0) : score (fun _ => a) N f g ≤ (2 - N.card) * a := by
  classical
  have hc : ∀ v ∈ N, localScore a v v f g ≤ (if targetEquation v f g = 0 then 2 * (a : ℤ) else 0) - a := by
    intro v _
    split_ifs with hv
    · linarith [localScore_le a v v f g]
    · have := pointOrder_le hv (targetEquation_degree v f g) v
      rw [localScore_of_ne_zero a v v hv]
      refine (min_le_right _ _).trans ?_
      omega
  have hcard : (N.filter fun v => targetEquation v f g = 0).card ≤ 1 :=
    Finset.card_le_one.2 fun v hv w hw =>
      unique_zero_target h (Finset.mem_filter.1 hv).2 (Finset.mem_filter.1 hw).2
  have hs := Finset.sum_le_sum hc
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const, nsmul_eq_mul,
    nsmul_eq_mul] at hs
  have hcount : ((N.filter fun v => targetEquation v f g = 0).card : ℤ) ≤ 1 := by exact_mod_cast hcard
  have ha : (0 : ℤ) ≤ a := Int.natCast_nonneg a
  simp only [score, totalScore, id, hD]
  nlinarith

-- Project 11 · P.M64846 · lines 129–134
theorem score_of_positive_degree (a : ℕ) (N : Finset (OnePoint k)) {f g : k[X]} (h : IsCoprime f g) (hD : pairDegree f g ≠ 0) :
    score (fun _ => a) N f g =
      ∑ v ∈ N, min (a : ℤ) (2 * pointOrder v (pairDegree f g) (targetEquation v f g) - a) - 2 * pairDegree f g := by
  simp only [score, totalScore, id]
  congr 1
  exact Finset.sum_congr rfl fun v _ => localScore_of_ne_zero a v v fun e => hD (degree_zero_of_target_eq_zero h e)

-- Project 11 · P.M64846 · lines 136–145
theorem targetOrder_le {f g : k[X]} (h : IsCoprime f g) (hD : pairDegree f g ≠ 0) (v : OnePoint k) :
    pointOrder v (pairDegree f g) (targetEquation v f g) ≤ pairDegree f g :=
  pointOrder_le (fun e => hD (degree_zero_of_target_eq_zero h e)) (targetEquation_degree v f g) v

theorem score_le_of_positive_degree (a : ℕ) (N : Finset (OnePoint k)) {f g : k[X]} (h : IsCoprime f g) (hD : pairDegree f g ≠ 0) :
    score (fun _ => a) N f g ≤ N.card * min (a : ℤ) (2 * pairDegree f g - a) - 2 * pairDegree f g := by
  rw [score_of_positive_degree a N h hD, ← nsmul_eq_mul, ← Finset.sum_const]
  refine sub_le_sub_right (Finset.sum_le_sum fun v _ => min_le_min_left _ ?_) _
  have := targetOrder_le h hD v
  omega

-- Project 11 · P.M64846 · lines 147–153
/-- With two nodes, min(a, 2D − a) ≤ D offsets the entire degree penalty. -/
theorem score_two_nodes_le_zero (a : ℕ) {N : Finset (OnePoint k)} (h2 : N.card = 2) {f g : k[X]}
    (h : IsCoprime f g) : score (fun _ => a) N f g ≤ 0 := by
  by_cases hD : pairDegree f g = 0
  · simpa [h2] using score_constPair_le a N h hD
  · have := score_le_of_positive_degree a N h hD
    rw [h2] at this
    omega

end RationalAbcReading.Preliminary.Exchange.ProjectiveScore
