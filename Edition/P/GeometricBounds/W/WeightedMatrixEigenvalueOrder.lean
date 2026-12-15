/- Reading edition
Bounds coefficient windows of principal minors and characteristic polynomial coefficients
for matrices of Laurent series with weighted windows, and concludes that the eigenvalue's
order is at most the matrix size times e.
-/

import P.GeometricBounds.C.CellDecompositionStepInterfaces

noncomputable section

open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.Genus2.HasUniversalTranslatedEvaluator

variable {L : Type} [Field L]

private def IsCoeffWindow (a b : ℤ) (y : LaurentSeries L) : Prop :=
  ∀ n, y.coeff n ≠ 0 → a ≤ n ∧ n ≤ b

private theorem isCoeffWindow_zero (a b : ℤ) : IsCoeffWindow a b (0 : LaurentSeries L) := fun n hn => by
  simp at hn

private theorem IsCoeffWindow.add {a b : ℤ} {x y : LaurentSeries L} (hx : IsCoeffWindow a b x)
    (hy : IsCoeffWindow a b y) : IsCoeffWindow a b (x + y) := by
  intro n hn
  rw [HahnSeries.coeff_add] at hn
  by_cases h : x.coeff n = 0
  · rw [h, zero_add] at hn
    exact hy n hn
  · exact hx n h

private theorem IsCoeffWindow.neg2 {a b : ℤ} {x : LaurentSeries L} (hx : IsCoeffWindow a b x) :
    IsCoeffWindow a b (-x) := by
  intro n hn
  rw [HahnSeries.coeff_neg, neg_ne_zero] at hn
  exact hx n hn

private theorem IsCoeffWindow.mul {a b c d : ℤ} {x y : LaurentSeries L} (hx : IsCoeffWindow a b x)
    (hy : IsCoeffWindow c d y) : IsCoeffWindow (a + c) (b + d) (x * y) := by
  intro n hn
  obtain ⟨p, hp, q, hq, rfl⟩ := Set.mem_add.mp (HahnSeries.support_mul_subset hn)
  have h1 := hx p hp
  have h2 := hy q hq
  constructor <;> omega

private theorem isCoeffWindow_sum {α : Type} (s : Finset α) (f : α → LaurentSeries L) {a b : ℤ}
    (h : ∀ i ∈ s, IsCoeffWindow a b (f i)) : IsCoeffWindow a b (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isCoeffWindow_zero a b
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem isCoeffWindow_prod {α : Type} (s : Finset α) (f : α → LaurentSeries L) (a b : α → ℤ)
    (h : ∀ i ∈ s, IsCoeffWindow (a i) (b i) (f i)) :
    IsCoeffWindow (∑ i ∈ s, a i) (∑ i ∈ s, b i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro n hn
    rw [Finset.prod_empty, HahnSeries.coeff_one] at hn
    rw [Finset.sum_empty, Finset.sum_empty]
    split_ifs at hn with h0
    · omega
    · exact absurd rfl hn
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem principal_minor_det_window {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (LaurentSeries L)) (w : ι → ℕ) (e : ℕ)
    (hA : ∀ i j, IsCoeffWindow ((w j : ℤ) - w i - e) 0 (A i j)) (s : Finset ι) :
    IsCoeffWindow (-((s.card : ℤ) * e)) 0 (A.submatrix (Subtype.val : s → ι) Subtype.val).det := by
  rw [Matrix.det_apply]
  refine isCoeffWindow_sum _ _ fun σ _ => ?_
  have hp := isCoeffWindow_prod Finset.univ
    (fun i : s => A.submatrix (Subtype.val : s → ι) Subtype.val (σ i) i)
    (fun i : s => (w (i : ι) : ℤ) - w (σ i : ι) - e) (fun _ => 0) fun i _ => hA _ _
  have hsum : ∑ i : s, ((w (i : ι) : ℤ) - w (σ i : ι) - e) = -((s.card : ℤ) * e) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Equiv.sum_comp σ (fun i : s => (w (i : ι) : ℤ))]
    simp
  rw [hsum, Finset.sum_const_zero] at hp
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ <;> rw [hσ]
  · rwa [one_smul]
  · rw [Units.neg_smul, one_smul]
    exact hp.neg2

private theorem charpoly_coeff_window {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (LaurentSeries L)) (w : ι → ℕ) (e : ℕ)
    (hA : ∀ i j, IsCoeffWindow ((w j : ℤ) - w i - e) 0 (A i j)) (k : ℕ) (hk : k ≤ Fintype.card ι) :
    IsCoeffWindow (-((k : ℤ) * e)) 0 (A.charpoly.coeff (Fintype.card ι - k)) := by
  rw [Matrix.charpoly_coeff_eq_sum_minors A k hk]
  have hs : IsCoeffWindow (-((k : ℤ) * e)) 0 (∑ s ∈ Finset.univ.powersetCard k,
      (A.submatrix (Subtype.val : s → ι) Subtype.val).det) := by
    refine isCoeffWindow_sum _ _ fun s hs => ?_
    have := principal_minor_det_window A w e hA s
    rwa [(Finset.mem_powersetCard.mp hs).2] at this
  rcases neg_one_pow_eq_or (LaurentSeries L) k with h | h <;> rw [h]
  · rwa [one_mul]
  · rw [neg_one_mul]
    exact hs.neg2

private theorem IsCoeffWindow.order_mem_window {a b : ℤ} {x : LaurentSeries L} (hx : IsCoeffWindow a b x) (h0 : x ≠ 0) :
    a ≤ x.order ∧ x.order ≤ b :=
  hx _ (mt HahnSeries.coeff_order_eq_zero.mp h0)

theorem weighted_eigenvalue_order_bound : WeightedMatrixEigenvalueOrderBound := by
  intro L ι _ _ m w h e A hm hrel hA
  classical
  have hOrderBound : ∀ i j, IsCoeffWindow ((w j : ℤ) - w i - e) 0 (A i j) := fun i j n hn => hA i j n hn
  have hDetZero : (Matrix.scalar ι h - A).det = 0 := by
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨m, fun h0 => ?_, ?_⟩
    · obtain ⟨i, hi⟩ := hm
      exact hi (congrFun h0 i)
    · funext i
      rw [Matrix.sub_mulVec, Pi.sub_apply, Pi.zero_apply, sub_eq_zero, Matrix.scalar_apply,
        Matrix.mulVec_diagonal, hrel i]
      rfl
  have heval : A.charpoly.eval h = 0 := by
    rw [Matrix.eval_charpoly]
    exact hDetZero
  by_cases hh : h = 0
  · rw [hh, HahnSeries.order_zero]
    positivity
  by_contra hlt
  push Not at hlt
  set N := Fintype.card ι
  set v := h.order with hWitness
  set c := fun k => A.charpoly.coeff k
  have hNatDeg : A.charpoly.natDegree = N := Matrix.charpoly_natDegree_eq_dim A
  have hLeadCoeff : c N = 1 := by
    have := (Matrix.charpoly_monic A).coeff_natDegree
    rwa [hNatDeg] at this
  have hbound : ∀ k ≤ N, c k ≠ 0 → -(((N - k : ℕ) : ℤ) * e) ≤ (c k).order ∧ (c k).order ≤ 0 :=
    fun k hk hck => by
      have := charpoly_coeff_window A w e hOrderBound (N - k) (Nat.sub_le _ _)
      rw [Nat.sub_sub_self hk] at this
      exact this.order_mem_window hck
  have hex : ∃ k, c k ≠ 0 := ⟨N, by rw [hLeadCoeff]; exact one_ne_zero⟩
  set j := Nat.find hex with hj
  have hcj : c j ≠ 0 := Nat.find_spec hex
  have hjLeN : j ≤ N := Nat.find_min' hex (by rw [hLeadCoeff]; exact one_ne_zero)
  have hTermNeZero : c j * h ^ j ≠ 0 := mul_ne_zero hcj (pow_ne_zero _ hh)
  have hOrderEq : (c j * h ^ j).order = (c j).order + j * v := by
    rw [HahnSeries.order_mul hcj (pow_ne_zero _ hh), HahnSeries.order_pow, nsmul_eq_mul]
  have hsum : ∑ k ∈ Finset.range (N + 1), c k * h ^ k = 0 := by
    rw [← hNatDeg, ← Polynomial.eval_eq_sum_range]
    exact heval
  have hcoeff := congrArg (fun y : LaurentSeries L => y.coeff (c j * h ^ j).order) hsum
  simp only [HahnSeries.coeff_sum, HahnSeries.coeff_zero] at hcoeff
  rw [Finset.sum_eq_single j] at hcoeff
  · exact hTermNeZero (HahnSeries.coeff_order_eq_zero.mp hcoeff)
  · intro k hk hkj
    have hkLeN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rcases lt_or_gt_of_ne hkj with hlt' | hgt
    · have : c k = 0 := by
        by_contra hNonzero
        exact Nat.find_min hex hlt' hNonzero
      rw [this, zero_mul, HahnSeries.coeff_zero]
    · by_cases hck : c k = 0
      · rw [hck, zero_mul, HahnSeries.coeff_zero]
      apply HahnSeries.coeff_eq_zero_of_lt_order
      rw [HahnSeries.order_mul hck (pow_ne_zero _ hh), HahnSeries.order_pow, nsmul_eq_mul, hOrderEq]
      have h1 := (hbound k hkLeN hck).1
      have h2 := (hbound j hjLeN hcj).2
      have hNeLtV : (N : ℤ) * e < v := by exact_mod_cast hlt
      have he : (0 : ℤ) ≤ e := by positivity
      have hkj' : (j : ℤ) + 1 ≤ k := by exact_mod_cast hgt
      have hCastSub : ((N - k : ℕ) : ℤ) = N - k := by push_cast [hkLeN]; ring
      rw [hCastSub] at h1
      have hv1 : ((j : ℤ) + 1) * v ≤ k * v :=
        mul_le_mul_of_nonneg_right hkj' (by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℤ) N) he])
      have hkeNonneg : (0 : ℤ) ≤ k * e := by positivity
      rw [← hWitness]
      linarith
  · intro hj'
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hjLeN)) hj'

end ArithmeticCore.MilnorWood2.Genus2.HasUniversalTranslatedEvaluator
