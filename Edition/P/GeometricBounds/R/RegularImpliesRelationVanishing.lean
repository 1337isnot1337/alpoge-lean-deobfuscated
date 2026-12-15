/- Reading edition
Develops linearity and vanishing properties of slice coefficients and proves that negative
coefficients of any regular Laurent function give a family annihilating the relation
vectors.
-/

import P.GeometricBounds.R.RelationVectorConstruction
import P.GeometricBounds.L.LaurentAdjoinApproximation
import P.GeometricBounds.R.RegularFunctionHomogeneousCriterion

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.PlaneCurveHeights.Descent10.RegularFunctionBasisExists.RegularImpliesRelation

open ArithmeticCore.MilnorWood2.PlaneCurveHeights ArithmeticCore.MilnorWood2.PlaneCurveHeights.Descent10.RegularFunctionBasisExists.RelationVectorConstruction

variable {R : Type} [CommRing R]

private lemma algebraMap_eq_single4 (c : R) : algebraMap R R⸨X⸩ c = HahnSeries.single 0 c := by
  rw [HahnSeries.algebraMap_apply']
  simp [HahnSeries.ofPowerSeries_C, HahnSeries.C_apply]

private lemma pow_orderTop_ge3 {x : R⸨X⸩} {a : ℤ} (h : (a : WithTop ℤ) ≤ x.orderTop) (n : ℕ) :
    ((n * a : ℤ) : WithTop ℤ) ≤ (x ^ n).orderTop := by
  induction n with
  | zero =>
    rw [pow_zero, ← HahnSeries.single_zero_one]
    simpa using HahnSeries.orderTop_single_le (a := (0 : ℤ)) (r := (1 : R))
  | succ n ih =>
    rw [pow_succ]
    refine le_trans ?_ HahnSeries.orderTop_add_le_mul
    have := add_le_add ih h
    rw [← WithTop.coe_add] at this
    simpa [add_mul] using this

private lemma aeval_orderTop_nonneg3 {X : Fin 3 → R⸨X⸩} (hX : ∀ i, ((0 : ℤ) : WithTop ℤ) ≤ (X i).orderTop)
    (F : MvPolynomial (Fin 3) R) : ((0 : ℤ) : WithTop ℤ) ≤ (aeval X F).orderTop := by
  induction F using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C, algebraMap_eq_single4]
    exact HahnSeries.orderTop_single_le
  | add p q hp hq => rw [map_add]; exact le_trans (le_min hp hq) HahnSeries.min_orderTop_le_orderTop_add
  | mul_X p i hp =>
    rw [map_mul, aeval_X]
    refine le_trans ?_ HahnSeries.orderTop_add_le_mul
    simpa using add_le_add hp (hX i)


def dehomogenize10 : CoordDual R →ₐ[R] CoordDual R := aeval ![MvPolynomial.X 0, 1, MvPolynomial.X 2]

lemma dehomogenize_monomial2 (m : Fin 3 →₀ ℕ) (c : R) :
    dehomogenize10 (monomial m c) = monomial (Finsupp.single 0 (m 0) + Finsupp.single 2 (m 2)) c := by
  rw [dehomogenize10, aeval_monomial, Finsupp.prod_pow, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, one_pow, mul_one, algebraMap_eq]
  rw [monomial_eq, Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add])]
  simp [Finsupp.prod_single_index, mul_comm, mul_left_comm, mul_assoc]

lemma slice_coeff_eq_dehomogenize_coeff (F : CoordDual R) (i k : ℕ) :
    sliceCoeff F i k = (dehomogenize10 F).coeff (Finsupp.single 0 i + Finsupp.single 2 k) := by
  conv_rhs => rw [F.as_sum]
  simp only [map_sum, dehomogenize_monomial2, coeff_sum, coeff_monomial, sliceCoeff]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  apply propext
  constructor
  · rintro ⟨h0, h2⟩
    rw [h0, h2]
  · intro h
    have h0 := DFunLike.congr_fun h 0
    have h2 := DFunLike.congr_fun h 2
    simp at h0 h2
    exact ⟨h0, h2⟩

lemma slice_coeff_add (F F' : CoordDual R) (i k : ℕ) : sliceCoeff (F + F') i k = sliceCoeff F i k + sliceCoeff F' i k := by
  simp [slice_coeff_eq_dehomogenize_coeff]

lemma slice_coeff_sub (F F' : CoordDual R) (i k : ℕ) : sliceCoeff (F - F') i k = sliceCoeff F i k - sliceCoeff F' i k := by
  simp [slice_coeff_eq_dehomogenize_coeff]

lemma slice_coeff_const_mul (a : R) (F : CoordDual R) (i k : ℕ) : sliceCoeff (C a * F) i k = a * sliceCoeff F i k := by
  simp [slice_coeff_eq_dehomogenize_coeff]

lemma slice_coeff_sum {ι : Type} (s : Finset ι) (F : ι → CoordDual R) (i k : ℕ) :
    sliceCoeff (∑ x ∈ s, F x) i k = ∑ x ∈ s, sliceCoeff (F x) i k := by
  simp [slice_coeff_eq_dehomogenize_coeff, coeff_sum]

lemma slice_coeff_x0_pow_mul (p : ℕ) (F : CoordDual R) (i k : ℕ) :
    sliceCoeff (MvPolynomial.X 0 ^ p * F) i k = if p ≤ i then sliceCoeff F (i - p) k else 0 := by
  rw [slice_coeff_eq_dehomogenize_coeff, map_mul, map_pow, dehomogenize10, aeval_X]
  simp only [Matrix.cons_val_zero]
  rw [X_pow_eq_monomial, coeff_monomial_mul']
  by_cases h : p ≤ i
  · rw [if_pos, if_pos h, one_mul, slice_coeff_eq_dehomogenize_coeff]
    · congr 1
      ext a
      fin_cases a <;> simp [Finsupp.single_apply]
    · intro a
      fin_cases a <;> simp [Finsupp.single_apply, h]
  · rw [if_neg, if_neg h]
    intro hle
    have := hle 0
    simp at this
    exact h this

lemma slice_coeff_homogeneous_eq_zero {H : CoordDual R} {n : ℕ} (hH : H.IsHomogeneous n) {i k : ℕ}
    (h : n < i + k) : sliceCoeff H i k = 0 := by
  apply Finset.sum_eq_zero
  intro m hm
  obtain ⟨hm, h0, h2⟩ := Finset.mem_filter.mp hm
  exfalso
  have := hH (mem_support_iff.mp hm)
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at this
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three] at this
  omega

lemma degree_of_x0_pow_mul_lt {F : CoordDual R} {δ : ℕ} (h : degreeOf 2 F < δ) (p : ℕ) :
    degreeOf 2 (MvPolynomial.X 0 ^ p * F) < δ := by
  refine lt_of_le_of_lt (degreeOf_mul_le _ _ _) ?_
  rw [degreeOf_X_pow_of_ne p (by decide : (2 : Fin 3) ≠ 0), zero_add]
  exact h

lemma aeval_branch_eq_zero {δ : ℕ} {G : CoordDual R} {X : Fin 3 → R⸨X⸩} (hP : IsNormalizedPlaneBranch δ G X) :
    aeval X G = 0 := by
  obtain ⟨ρ, hρ⟩ := hP.2.2.2.2.2
  exact hρ.1

lemma degree_pos_of_branch [Nontrivial R] {δ : ℕ} {G : CoordDual R} {X : Fin 3 → R⸨X⸩} (hP : IsNormalizedPlaneBranch δ G X) :
    0 < δ := by
  by_contra h
  have hδ : δ = 0 := by omega
  have hG := hP.1
  rw [hδ, ← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hG
  have h1 := hP.2.2.1
  rw [hδ, Finsupp.single_zero] at h1
  have h0 := aeval_branch_eq_zero hP
  rw [hG, h1, map_one, map_one] at h0
  exact one_ne_zero h0

lemma exists_reduced_representative2 {δ : ℕ} {G : CoordDual R} {X : Fin 3 → R⸨X⸩} (hP : IsNormalizedPlaneBranch δ G X) (hδ : 0 < δ)
    (A : CoordDual R) : ∃ quotientPoly : CoordDual R, degreeOf 2 quotientPoly < δ ∧ aeval X quotientPoly = aeval X A := by
  obtain ⟨Q, quotientPoly, -, hIndexWeightEq, hA⟩ := Descent10.RegularFunctionBasisExists.HomogeneousDivisionByMonic.exists_linear_form_decomposition hδ hP.1 hP.2.2.1
    (homogenize_isHomogeneous3 (F := A) le_rfl)
  refine ⟨quotientPoly, hIndexWeightEq, ?_⟩
  rw [← aeval_homogenize hP.2.2.2.2.1 A.totalDegree A, hA, map_add, map_mul,
    aeval_branch_eq_zero hP, zero_mul, zero_add]

lemma exists_homogeneous_reduced_rep {δ n : ℕ} {G : CoordDual R} {X : Fin 3 → R⸨X⸩} (hP : IsNormalizedPlaneBranch δ G X)
    (hδ : 0 < δ) {H : CoordDual R} (hH : H.IsHomogeneous n) :
    ∃ H0 : CoordDual R, H0.IsHomogeneous n ∧ degreeOf 2 H0 < δ ∧ aeval X H0 = aeval X H := by
  obtain ⟨Q, H0, hHeight31, hIndexWeightEq, hA⟩ := Descent10.RegularFunctionBasisExists.HomogeneousDivisionByMonic.exists_linear_form_decomposition hδ hP.1 hP.2.2.1 hH
  refine ⟨H0, hHeight31, hIndexWeightEq, ?_⟩
  rw [hA, map_add, map_mul, aeval_branch_eq_zero hP, zero_mul, zero_add]

lemma slice_coeff_vanish_of_regular_sum {D : Type} [CommRing D] [IsDomain D] (hK : DivisibilityOfBranchVanishing) {δ : ℕ}
    {G : CoordDual D} {X : Fin 3 → D⸨X⸩} (hP : IsNormalizedPlaneBranch δ G X) {F : CoordDual D} (hF : degreeOf 2 F < δ)
    {M n : ℕ} {a b : D⸨X⸩} (ha : a ∈ (aeval X : CoordDual D →ₐ[D] D⸨X⸩).range) {H : CoordDual D}
    (hH : H.IsHomogeneous n) (hb : b * X 0 ^ n = aeval X H) (h : (a + b) * X 0 ^ M = aeval X F)
    {j k : ℕ} (hj : 0 < j) (hjk : j < k) (hJLeM : j ≤ M) : sliceCoeff F (M - j) k = 0 := by
  have hδ := degree_pos_of_branch hP
  obtain ⟨A, hA⟩ := ha
  have hA' : aeval X A = a := hA
  subst hA'
  obtain ⟨quotientPoly, hCoeffNe8, hApproxSpec⟩ := exists_reduced_representative2 hP hδ A
  obtain ⟨H0, hHeight31, hHeightZero, hHeightAux21⟩ := exists_homogeneous_reduced_rep hP hδ hH
  set Φ := MvPolynomial.X 0 ^ n * F - MvPolynomial.X 0 ^ (M + n) * quotientPoly - MvPolynomial.X 0 ^ M * H0 with hPhiDef
  have hΦ : aeval X Φ = 0 := by
    simp only [hPhiDef, map_sub, map_mul, map_pow, aeval_X, hApproxSpec, hHeightAux21, ← h, ← hb]
    ring
  have hIndexWeightEq : degreeOf 2 Φ < δ := by
    refine lt_of_le_of_lt (degreeOf_sub_le _ _ _) (max_lt (lt_of_le_of_lt (degreeOf_sub_le _ _ _)
      (max_lt (degree_of_x0_pow_mul_lt hF _) (degree_of_x0_pow_mul_lt hCoeffNe8 _))) (degree_of_x0_pow_mul_lt hHeightZero _))
  have := slice_coeff_eq_zero_of_aeval_zero hK hP hIndexWeightEq hΦ (M - j + n) k
  rw [hPhiDef, slice_coeff_sub, slice_coeff_sub, slice_coeff_x0_pow_mul, slice_coeff_x0_pow_mul, slice_coeff_x0_pow_mul,
    if_pos (by omega), if_neg (by omega), Nat.add_sub_cancel] at this
  split_ifs at this with hM
  · rw [slice_coeff_homogeneous_eq_zero hHeight31 (by omega : n < M - j + n - M + k)] at this
    simpa using this
  · simpa using this


private lemma orderTop_nonneg {δ : ℕ} {G : CoordDual R} {X : Fin 3 → R⸨X⸩} (hP : IsNormalizedPlaneBranch δ G X) (i : Fin 3) :
    ((0 : ℤ) : WithTop ℤ) ≤ (X i).orderTop := by
  obtain ⟨ρ, hρ⟩ := hP.2.2.2.2.2
  rw [HahnSeries.le_orderTop_iff_forall]
  intro j hj
  exact (hρ.2.1 i).2 j (by exact_mod_cast hj)

private lemma one_le_orderTop_third {δ : ℕ} {G : CoordDual R} {X : Fin 3 → R⸨X⸩} (hP : IsNormalizedPlaneBranch δ G X) :
    ((1 : ℤ) : WithTop ℤ) ≤ (X 2).orderTop := by
  obtain ⟨ρ, hρ⟩ := hP.2.2.2.2.2
  rw [HahnSeries.le_orderTop_iff_forall]
  intro j hj
  have hj' : j < 1 := by exact_mod_cast hj
  rcases lt_or_eq_of_le (show j ≤ 0 by omega) with h | h
  · exact (hρ.2.1 2).2 j h
  · rw [h]; simpa using (hρ.2.1 2).1

private lemma coeff_eq_ite_of_sub_eq {δ : ℕ} {G : CoordDual R} {X : Fin 3 → R⸨X⸩} (hP : IsNormalizedPlaneBranch δ G X) {e u : R⸨X⸩}
    (hu : u ∈ (aeval X : CoordDual R →ₐ[R] R⸨X⸩).range) {n : ℕ} (he : 1 - e = X 2 ^ (n + 1) * u) {i : ℤ}
    (hi : i < n + 1) : e.coeff i = if i = 0 then 1 else 0 := by
  have hOrderGe : (((n + 1 : ℕ) : ℤ) : WithTop ℤ) ≤ (X 2 ^ (n + 1) * u).orderTop := by
    obtain ⟨U, rfl⟩ := hu
    refine le_trans ?_ HahnSeries.orderTop_add_le_mul
    have h1 := pow_orderTop_ge3 (one_le_orderTop_third hP) (n + 1)
    have h2 := aeval_orderTop_nonneg3 (orderTop_nonneg hP) U
    have := add_le_add h1 h2
    rw [← WithTop.coe_add] at this
    simpa using this
  have hz := HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (by exact_mod_cast hi) hOrderGe)
  rw [← he] at hz
  have : e = 1 - (1 - e) := by ring
  rw [this, HahnSeries.coeff_sub, hz, sub_zero, ← HahnSeries.single_zero_one, HahnSeries.coeff_single]
  by_cases h0 : i = 0 <;> simp [h0]

section Domain

variable {D : Type} [CommRing D] [IsDomain D]

private def poleElement (X : Fin 3 → D⸨X⸩) (E : ℕ → CoordDual D) (n : ℕ) : D⸨X⸩ :=
  HahnSeries.single (-((n + 1 : ℕ) : ℤ)) (1 : D) * aeval X (E n)

private lemma poleElement_mul_X_pow {X : Fin 3 → D⸨X⸩} (hs : X 0 = HahnSeries.single 1 1) (E : ℕ → CoordDual D)
    (n : ℕ) : poleElement X E n * X 0 ^ (n + 1) = aeval X (E n) := by
  rw [poleElement, hs, HahnSeries.single_pow, mul_comm, ← mul_assoc, HahnSeries.single_mul_single]
  simp

private lemma poleElement_coeff_neg {δ : ℕ} {G : CoordDual D} {X : Fin 3 → D⸨X⸩} (hP : IsNormalizedPlaneBranch δ G X)
    {E : ℕ → CoordDual D} (hE : IsIdempotentFamily δ X E) (n m : ℕ) :
    (poleElement X E n).coeff (-((m + 1 : ℕ) : ℤ)) = if m = n then 1 else 0 := by
  rw [poleElement, HahnSeries.coeff_single_mul, one_mul]
  obtain ⟨u, hu, he⟩ := (hE n).2.1
  rw [coeff_eq_ite_of_sub_eq hP hu he (by push_cast; omega)]
  by_cases h : m = n
  · subst h; simp
  · rw [if_neg (by push_cast; omega), if_neg h]

private lemma poleElement_mul_pow_mem_range {X : Fin 3 → D⸨X⸩} (hs : X 0 = HahnSeries.single 1 1)
    {δ : ℕ} {E : ℕ → CoordDual D} (hE : IsIdempotentFamily δ X E) (n : ℕ) :
    poleElement X E n * X 2 ^ (n + 1) ∈ (aeval X : CoordDual D →ₐ[D] D⸨X⸩).range := by
  obtain ⟨w, hw, hw'⟩ := (hE n).2.2.1
  have : poleElement X E n * X 2 ^ (n + 1) = w := by
    rw [poleElement, mul_assoc, mul_comm (aeval X (E n)), hw', ← mul_assoc, hs, HahnSeries.single_pow,
      HahnSeries.single_mul_single]
    simp
  rw [this]
  exact hw

theorem relation_sum_zero_of_regular (hB : LaurentBranchProperties) (hK : DivisibilityOfBranchVanishing) {δ : ℕ} {G : CoordDual D} {X : Fin 3 → D⸨X⸩}
    (hP : IsNormalizedPlaneBranch δ G X) {E : ℕ → CoordDual D} (hE : IsIdempotentFamily δ X E) (c : ℕ →₀ D) {y : D⸨X⸩}
    (hy : y ∈ regularSubalgebra3 X) (hc : ∀ n : ℕ, y.coeff (-(n + 1 : ℕ) : ℤ) = c n) :
    (c.sum fun n a => a • relationVector δ E n) = 0 := by
  have hδ := degree_pos_of_branch hP
  have hs : X 0 = HahnSeries.single 1 1 := hP.2.2.2.1
  have h1 : X 1 = 1 := hP.2.2.2.2.1
  obtain ⟨ρ, hρ⟩ := hP.2.2.2.2.2
  have hz : ∀ n ≤ 0, (X 2).coeff n = 0 := by
    intro n hn
    rcases lt_or_eq_of_le hn with h | h
    · exact (hρ.2.1 2).2 n h
    · rw [h]; simpa using (hρ.2.1 2).1
  have hreg : HasLocalRepresentation X y := (((hB δ D G hP.1).2 _ X ρ hρ).1 y).mp hy
  obtain ⟨⟨N, H, hH, hFirstFamily⟩, ⟨N', H', hSecondFamily, hClosedReal⟩⟩ :=
    (Descent10.RegularFunctionBasisExists.RegularDifferentialCriterion2.isRegularDifferentialCoeff_iff (by rw [hs]; simp) (by rw [h1]; simp)
      (hz 0 le_rfl) y).mp hreg
  set L := c.support.sup id + δ + N + N' + 1 with hL
  have hLeL : ∀ n ∈ c.support, n + 1 ≤ L := fun n hn => by
    have := Finset.le_sup (f := id) hn
    simp only [id] at this
    omega
  set W := ∑ n ∈ c.support, algebraMap D D⸨X⸩ (c n) * poleElement X E n with hW
  set F := ∑ n ∈ c.support, C (c n) * (MvPolynomial.X 0 ^ (L - (n + 1)) * E n) with hF
  have hWMul : W * X 0 ^ L = aeval X F := by
    rw [hW, hF, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [map_mul, aeval_C, map_mul, map_pow, aeval_X, ← poleElement_mul_X_pow hs E n]
    conv_lhs => rw [show L = (n + 1) + (L - (n + 1)) by have := hLeL n hn; omega, pow_add]
    ring
  have hCoeffEq : ∀ m : ℕ, W.coeff (-(m + 1 : ℕ) : ℤ) = c m := by
    intro m
    rw [hW]
    simp only [HahnSeries.coeff_sum, algebraMap_eq_single4, HahnSeries.coeff_single_mul, sub_zero,
      poleElement_coeff_neg hP hE, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    split_ifs with hm
    · rfl
    · exact (Finsupp.notMem_support_iff.mp hm).symm
  set v := y - W with hWitness
  have hNegCoeffZero : ∀ i < 0, v.coeff i = 0 := by
    intro i hi
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, i = -((m + 1 : ℕ) : ℤ) := ⟨(-i - 1).toNat, by omega⟩
    rw [hWitness, HahnSeries.coeff_sub, hc, hCoeffEq, sub_self]
  have hXRange : ∀ i, X i ∈ (aeval X : CoordDual D →ₐ[D] D⸨X⸩).range := fun i => ⟨MvPolynomial.X i, aeval_X _ _⟩
  have hvs : v * X 0 ^ L ∈ (aeval X : CoordDual D →ₐ[D] D⸨X⸩).range := by
    rw [hWitness, sub_mul, hWMul]
    refine Subalgebra.sub_mem _ ?_ ⟨F, rfl⟩
    rw [show L = N + (L - N) by omega, pow_add, ← mul_assoc, hFirstFamily]
    exact Subalgebra.mul_mem _ ⟨H, rfl⟩ (Subalgebra.pow_mem _ (hXRange 0) _)
  have hShiftInRange : v * X 2 ^ L ∈ (aeval X : CoordDual D →ₐ[D] D⸨X⸩).range := by
    rw [hWitness, sub_mul]
    refine Subalgebra.sub_mem _ ?_ ?_
    · rw [show L = N' + (L - N') by omega, pow_add, ← mul_assoc, hClosedReal]
      exact Subalgebra.mul_mem _ ⟨H', rfl⟩ (Subalgebra.pow_mem _ (hXRange 2) _)
    · rw [hW, Finset.sum_mul]
      refine Subalgebra.sum_mem _ fun n hn => ?_
      rw [mul_assoc, show L = (n + 1) + (L - (n + 1)) by have := hLeL n hn; omega, pow_add,
        ← mul_assoc (poleElement X E n)]
      exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Subalgebra.mul_mem _
        (poleElement_mul_pow_mem_range hs hE n) (Subalgebra.pow_mem _ (hXRange 2) _))
  obtain ⟨hBaseStep, ⟨u, hu, hUEq⟩, ⟨w, hw, hWEq⟩, ⟨t, ht, het⟩⟩ := hE (L - 1)
  rw [show L - 1 + 1 = L by omega] at hUEq hWEq
  have hSeriesStep := Descent10.RegularFunctionBasisExists.LaurentAdjoinApproximation.exists_truncated_range_approx hs h1 hz le_rfl ⟨E (L - 1), rfl⟩
    ⟨u, hu, hUEq⟩ ⟨w, hw, hWEq⟩ ⟨t, ht, het⟩ hNegCoeffZero hvs hShiftInRange
  have hDegLt : degreeOf 2 F < δ := by
    rw [hF]
    refine Finset.sum_induction _ (fun P : CoordDual D => degreeOf 2 P < δ) (fun a b ha hb =>
      lt_of_le_of_lt (degreeOf_add_le _ _ _) (max_lt ha hb)) (by simpa using hδ) ?_
    intro n _
    exact lt_of_le_of_lt (degreeOf_C_mul_le _ _ _) (degree_of_x0_pow_mul_lt (hE n).1 _)
  have hsum : (-v + y) * X 0 ^ L = aeval X F := by rw [← hWMul, hWitness]; ring
  have hStep := fun {j k : ℕ} (hj : 0 < j) (hjk : j < k) (hjLe10 : j ≤ L) =>
    slice_coeff_vanish_of_regular_sum hK hP hDegLt (Subalgebra.neg_mem _ hSeriesStep) hH hFirstFamily hsum hj hjk hjLe10
  funext ι
  obtain ⟨⟨k, j⟩, hkj⟩ := genusIndexEquiv δ ι
  have hmem := (genusIndexEquiv δ ι).2
  simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ioo] at hmem
  rw [Finsupp.sum, Finset.sum_apply, Pi.zero_apply]
  have key : sliceCoeff F (L - (genusIndexEquiv δ ι).1.2) (genusIndexEquiv δ ι).1.1 =
      ∑ n ∈ c.support, (c n • relationVector δ E n) ι := by
    rw [hF, slice_coeff_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have := hLeL n hn
    rw [slice_coeff_const_mul, slice_coeff_x0_pow_mul, Pi.smul_apply, smul_eq_mul, relationVector]
    congr 1
    by_cases hjn : (genusIndexEquiv δ ι).1.2 ≤ n + 1
    · rw [ite_cond_eq_true _ _ (eq_true (by omega)), ite_cond_eq_true _ _ (eq_true hjn)]
      congr 1
      omega
    · rw [ite_cond_eq_false _ _ (eq_false (by omega)), ite_cond_eq_false _ _ (eq_false hjn)]
  rw [← key]
  exact hStep hmem.2.1 hmem.2.2 (by omega)

end Domain

end ArithmeticCore.MilnorWood2.PlaneCurveHeights.Descent10.RegularFunctionBasisExists.RegularImpliesRelation
