/- Reading edition
Shows that a finitely supported coefficient family annihilates the relation vectors
exactly when some regular Laurent function has those negative coefficients, using slice
coefficients, homogenization and order estimates.
-/

import P.GeometricBounds.R.RegularImpliesRelationVanishing

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.PlaneCurveHeights.Descent10.RegularFunctionBasisExists.CechRelationCharacterization

open ArithmeticCore.MilnorWood2.PlaneCurveHeights ArithmeticCore.MilnorWood2.PlaneCurveHeights.Descent10.RegularFunctionBasisExists.RelationVectorConstruction
  ArithmeticCore.MilnorWood2.PlaneCurveHeights.Descent10.RegularFunctionBasisExists.RegularImpliesRelation

variable {R : Type} [CommRing R]

private lemma algebraMap_eq_single (c : R) : algebraMap R R⸨X⸩ c = HahnSeries.single 0 c := by
  rw [HahnSeries.algebraMap_apply']
  simp [HahnSeries.ofPowerSeries_C, HahnSeries.C_apply]

private lemma order_top_pow_ge {x : R⸨X⸩} {a : ℤ} (h : (a : WithTop ℤ) ≤ x.orderTop) (n : ℕ) :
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

private lemma aeval_order_top_nonneg {X : Fin 3 → R⸨X⸩} (hX : ∀ i, ((0 : ℤ) : WithTop ℤ) ≤ (X i).orderTop)
    (F : MvPolynomial (Fin 3) R) : ((0 : ℤ) : WithTop ℤ) ≤ (aeval X F).orderTop := by
  induction F using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C, algebraMap_eq_single]
    exact HahnSeries.orderTop_single_le
  | add p q hp hq => rw [map_add]; exact le_trans (le_min hp hq) HahnSeries.min_orderTop_le_orderTop_add
  | mul_X p i hp =>
    rw [map_mul, aeval_X]
    refine le_trans ?_ HahnSeries.orderTop_add_le_mul
    simpa using add_le_add hp (hX i)


private lemma branch_coord_order_nonneg {δ : ℕ} {G : CoordDual R} {X : Fin 3 → R⸨X⸩} (hP : IsNormalizedPlaneBranch δ G X) (i : Fin 3) :
    ((0 : ℤ) : WithTop ℤ) ≤ (X i).orderTop := by
  obtain ⟨ρ, hρ⟩ := hP.2.2.2.2.2
  rw [HahnSeries.le_orderTop_iff_forall]
  intro j hj
  exact (hρ.2.1 i).2 j (by exact_mod_cast hj)

private lemma third_coord_order_pos {δ : ℕ} {G : CoordDual R} {X : Fin 3 → R⸨X⸩} (hP : IsNormalizedPlaneBranch δ G X) :
    ((1 : ℤ) : WithTop ℤ) ≤ (X 2).orderTop := by
  obtain ⟨ρ, hρ⟩ := hP.2.2.2.2.2
  rw [HahnSeries.le_orderTop_iff_forall]
  intro j hj
  have hj' : j < 1 := by exact_mod_cast hj
  rcases lt_or_eq_of_le (show j ≤ 0 by omega) with h | h
  · exact (hρ.2.1 2).2 j h
  · rw [h]; simpa using (hρ.2.1 2).1

private lemma coeff_of_one_sub_eq_pow_mul {δ : ℕ} {G : CoordDual R} {X : Fin 3 → R⸨X⸩} (hP : IsNormalizedPlaneBranch δ G X) {e u : R⸨X⸩}
    (hu : u ∈ (aeval X : CoordDual R →ₐ[R] R⸨X⸩).range) {n : ℕ} (he : 1 - e = X 2 ^ (n + 1) * u) {i : ℤ}
    (hi : i < n + 1) : e.coeff i = if i = 0 then 1 else 0 := by
  have hOrderGe : (((n + 1 : ℕ) : ℤ) : WithTop ℤ) ≤ (X 2 ^ (n + 1) * u).orderTop := by
    obtain ⟨U, rfl⟩ := hu
    refine le_trans ?_ HahnSeries.orderTop_add_le_mul
    have h1 := order_top_pow_ge (third_coord_order_pos hP) (n + 1)
    have h2 := aeval_order_top_nonneg (branch_coord_order_nonneg hP) U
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

private def polarElement (X : Fin 3 → D⸨X⸩) (E : ℕ → CoordDual D) (n : ℕ) : D⸨X⸩ :=
  HahnSeries.single (-((n + 1 : ℕ) : ℤ)) (1 : D) * aeval X (E n)

private lemma polar_element_mul_x0_pow {X : Fin 3 → D⸨X⸩} (hs : X 0 = HahnSeries.single 1 1) (E : ℕ → CoordDual D)
    (n : ℕ) : polarElement X E n * X 0 ^ (n + 1) = aeval X (E n) := by
  rw [polarElement, hs, HahnSeries.single_pow, mul_comm, ← mul_assoc, HahnSeries.single_mul_single]
  simp

private lemma polar_element_coeff_neg {δ : ℕ} {G : CoordDual D} {X : Fin 3 → D⸨X⸩} (hP : IsNormalizedPlaneBranch δ G X)
    {E : ℕ → CoordDual D} (hE : IsIdempotentFamily δ X E) (n m : ℕ) :
    (polarElement X E n).coeff (-((m + 1 : ℕ) : ℤ)) = if m = n then 1 else 0 := by
  rw [polarElement, HahnSeries.coeff_single_mul, one_mul]
  obtain ⟨u, hu, he⟩ := (hE n).2.1
  rw [coeff_of_one_sub_eq_pow_mul hP hu he (by push_cast; omega)]
  by_cases h : m = n
  · subst h; simp
  · rw [if_neg (by push_cast; omega), if_neg h]

private lemma polar_element_mul_z_pow_mem {X : Fin 3 → D⸨X⸩} (hs : X 0 = HahnSeries.single 1 1)
    {δ : ℕ} {E : ℕ → CoordDual D} (hE : IsIdempotentFamily δ X E) (n : ℕ) :
    polarElement X E n * X 2 ^ (n + 1) ∈ (aeval X : CoordDual D →ₐ[D] D⸨X⸩).range := by
  obtain ⟨w, hw, hw'⟩ := (hE n).2.2.1
  have : polarElement X E n * X 2 ^ (n + 1) = w := by
    rw [polarElement, mul_assoc, mul_comm (aeval X (E n)), hw', ← mul_assoc, hs, HahnSeries.single_pow,
      HahnSeries.single_mul_single]
    simp
  rw [this]
  exact hw


lemma homogenize_homogeneous_of_slice_zero {P : CoordDual R} {M : ℕ}
    (h : ∀ i k, M < i + k → sliceCoeff P i k = 0) : (homogenize11 M P).IsHomogeneous M := by
  intro d hd
  have hd' := mem_support_iff.mpr hd
  obtain ⟨m, hm, hdm⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hd')
  have hDegEq := Finset.mem_singleton.mp (support_monomial_subset hdm)
  rw [hDegEq] at hd
  rw [coeff_homogenize_exponent2] at hd
  have hle : m 0 + m 2 ≤ M := by
    by_contra hlt
    exact hd (h _ _ (by omega))
  rw [hDegEq]
  have := homogenize_exponent_degree2 (D := M) hle
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one]
  exact this

lemma slice_coeff_monomial (t : Fin 3 →₀ ℕ) (a : R) (i k : ℕ) :
    sliceCoeff (monomial t a) i k = if t 0 = i ∧ t 2 = k then a else 0 := by
  rw [slice_coeff_eq_dehomogenize_coeff, dehomogenize_monomial2, coeff_monomial]
  by_cases h : t 0 = i ∧ t 2 = k
  · rw [if_pos, if_pos h]
    rw [h.1, h.2]
  · rw [if_neg, if_neg h]
    intro he
    apply h
    have h0 := DFunLike.congr_fun he 0
    have h2 := DFunLike.congr_fun he 2
    simp at h0 h2
    exact ⟨h0, h2⟩

def quotientByXPow (L : ℕ) (F : CoordDual R) : CoordDual R :=
  ∑ m ∈ F.support.filter (fun m => L ≤ m 0), monomial (m - Finsupp.single 0 L) (F.coeff m)

lemma slice_coeff_remaining_part (L : ℕ) (F : CoordDual R) (i k : ℕ) :
    sliceCoeff (quotientByXPow L F) i k = sliceCoeff F (i + L) k := by
  rw [quotientByXPow, slice_coeff_sum]
  simp only [slice_coeff_monomial, Finsupp.tsub_apply, Finsupp.single_apply]
  rw [Finset.sum_filter, sliceCoeff, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, tsub_zero]
  by_cases h1 : L ≤ m 0 <;> by_cases h2 : m 2 = k <;> by_cases h3 : m 0 = i + L <;> simp [h1, h2, h3] <;> omega

def remainderModXPow (L : ℕ) (F : CoordDual R) : CoordDual R := F - MvPolynomial.X 0 ^ L * quotientByXPow L F

lemma slice_coeff_initial_part (L : ℕ) (F : CoordDual R) (i k : ℕ) :
    sliceCoeff (remainderModXPow L F) i k = if i < L then sliceCoeff F i k else 0 := by
  rw [remainderModXPow, slice_coeff_sub, slice_coeff_x0_pow_mul, slice_coeff_remaining_part]
  by_cases h : i < L
  · rw [if_neg (by omega), if_pos h, sub_zero]
  · rw [if_pos (by omega), if_neg h, Nat.sub_add_cancel (by omega), sub_self]

lemma slice_coeff_eq_zero_of_degree_le {F : CoordDual R} {δ : ℕ} (hF : degreeOf 2 F < δ) {i k : ℕ} (hk : δ ≤ k) :
    sliceCoeff F i k = 0 := by
  apply Finset.sum_eq_zero
  intro m hm
  obtain ⟨hm, -, h2⟩ := Finset.mem_filter.mp hm
  exfalso
  have := monomial_le_degreeOf 2 hm
  omega

theorem exists_regular_of_relation_zero (hB : LaurentBranchProperties) (hK : DivisibilityOfBranchVanishing) {δ : ℕ} {G : CoordDual D}
    {X : Fin 3 → D⸨X⸩} (hP : IsNormalizedPlaneBranch δ G X) {E : ℕ → CoordDual D} (hE : IsIdempotentFamily δ X E) (c : ℕ →₀ D)
    (h0 : (c.sum fun n a => a • relationVector δ E n) = 0) :
    ∃ y ∈ regularSubalgebra3 X, ∀ n : ℕ, y.coeff (-(n + 1 : ℕ) : ℤ) = c n := by
  have hδ := degree_pos_of_branch hP
  have hs : X 0 = HahnSeries.single 1 1 := hP.2.2.2.1
  have h1 : X 1 = 1 := hP.2.2.2.2.1
  obtain ⟨ρ, hρ⟩ := hP.2.2.2.2.2
  have hz : ∀ n ≤ 0, (X 2).coeff n = 0 := by
    intro n hn
    rcases lt_or_eq_of_le hn with h | h
    · exact (hρ.2.1 2).2 n h
    · rw [h]; simpa using (hρ.2.1 2).1
  set L := c.support.sup id + δ + 1 with hL
  have hLeL : ∀ n ∈ c.support, n + 1 ≤ L := fun n hn => by
    have := Finset.le_sup (f := id) hn
    simp only [id] at this
    omega
  set W := ∑ n ∈ c.support, algebraMap D D⸨X⸩ (c n) * polarElement X E n with hW
  set F := ∑ n ∈ c.support, C (c n) * (MvPolynomial.X 0 ^ (L - (n + 1)) * E n) with hF
  have hWMul : W * X 0 ^ L = aeval X F := by
    rw [hW, hF, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [map_mul, aeval_C, map_mul, map_pow, aeval_X, ← polar_element_mul_x0_pow hs E n]
    conv_lhs => rw [show L = (n + 1) + (L - (n + 1)) by have := hLeL n hn; omega, pow_add]
    ring
  have hCoeffEq : ∀ m : ℕ, W.coeff (-(m + 1 : ℕ) : ℤ) = c m := by
    intro m
    rw [hW]
    simp only [HahnSeries.coeff_sum, algebraMap_eq_single, HahnSeries.coeff_single_mul, sub_zero,
      polar_element_coeff_neg hP hE, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    split_ifs with hm
    · rfl
    · exact (Finsupp.notMem_support_iff.mp hm).symm
  have hXRange : ∀ i, X i ∈ (aeval X : CoordDual D →ₐ[D] D⸨X⸩).range := fun i => ⟨MvPolynomial.X i, aeval_X _ _⟩
  have hWRange : W * X 2 ^ L ∈ (aeval X : CoordDual D →ₐ[D] D⸨X⸩).range := by
    rw [hW, Finset.sum_mul]
    refine Subalgebra.sum_mem _ fun n hn => ?_
    rw [mul_assoc, show L = (n + 1) + (L - (n + 1)) by have := hLeL n hn; omega, pow_add,
      ← mul_assoc (polarElement X E n)]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Subalgebra.mul_mem _
      (polar_element_mul_z_pow_mem hs hE n) (Subalgebra.pow_mem _ (hXRange 2) _))
  have hDegLt : degreeOf 2 F < δ := by
    rw [hF]
    refine Finset.sum_induction _ (fun P : CoordDual D => degreeOf 2 P < δ) (fun a b ha hb =>
      lt_of_le_of_lt (degreeOf_add_le _ _ _) (max_lt ha hb)) (by simpa using hδ) ?_
    intro n _
    exact lt_of_le_of_lt (degreeOf_C_mul_le _ _ _) (degree_of_x0_pow_mul_lt (hE n).1 _)
  have hCrossZero : ∀ i k, i < L → L < i + k → sliceCoeff F i k = 0 := by
    intro i k hi hik
    by_cases hk : δ ≤ k
    · exact slice_coeff_eq_zero_of_degree_le hDegLt hk
    have hmem : (⟨k, L - i⟩ : Σ _ : ℕ, ℕ) ∈ (Finset.range δ).sigma fun k => Finset.Ioo 0 k := by
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ioo]
      omega
    set ι := (genusIndexEquiv δ).symm ⟨_, hmem⟩
    have hι : genusIndexEquiv δ ι = ⟨_, hmem⟩ := by simp [ι]
    have hCoeffZero := congrFun h0 ι
    rw [Finsupp.sum, Finset.sum_apply, Pi.zero_apply] at hCoeffZero
    have hLe : (genusIndexEquiv δ ι).1.2 ≤ L := by rw [hι]; dsimp only; omega
    have key : sliceCoeff F (L - (genusIndexEquiv δ ι).1.2) (genusIndexEquiv δ ι).1.1 =
        ∑ n ∈ c.support, (c n • relationVector δ E n) ι := by
      rw [hF, slice_coeff_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      have := hLeL n hn
      rw [slice_coeff_const_mul, slice_coeff_x0_pow_mul, Pi.smul_apply, smul_eq_mul, relationVector]
      congr 1
      by_cases hjn : (genusIndexEquiv δ ι).1.2 ≤ n + 1
      · rw [if_pos (by omega), if_pos hjn]
        congr 1
        omega
      · rw [if_neg (by omega), if_neg hjn]
    rw [hCoeffZero, hι] at key
    simpa [show L - (L - i) = i by omega] using key
  set a := aeval X (quotientByXPow L F) with ha
  have haS : a ∈ (aeval X : CoordDual D →ₐ[D] D⸨X⸩).range := ⟨quotientByXPow L F, rfl⟩
  set B := homogenize11 L (remainderModXPow L F) with hBDef
  have hBHomogeneous : B.IsHomogeneous L := by
    apply homogenize_homogeneous_of_slice_zero
    intro i k hik
    rw [slice_coeff_initial_part]
    split_ifs with hi
    · exact hCrossZero i k hi hik
    · rfl
  refine ⟨W - a, ?_, ?_⟩
  · have hyL : (W - a) * X 0 ^ L = aeval X B := by
      rw [hBDef, aeval_homogenize h1, remainderModXPow, sub_mul, hWMul, ha, map_sub, map_mul, map_pow, aeval_X]
      ring
    have hyz : (W - a) * X 2 ^ L ∈ (aeval X : CoordDual D →ₐ[D] D⸨X⸩).range := by
      rw [sub_mul]
      exact Subalgebra.sub_mem _ hWRange (Subalgebra.mul_mem _ haS (Subalgebra.pow_mem _ (hXRange 2) _))
    obtain ⟨P, hP0⟩ := hyz
    have hAevalP : aeval X P = (W - a) * X 2 ^ L := hP0
    obtain ⟨P0, hPZeroMem, hPZeroCoeffNe⟩ := exists_reduced_representative2 hP hδ P
    obtain ⟨definableDets, hQNonneg, hDerivQMem, hQAux⟩ := exists_homogeneous_reduced_rep hP hδ
      (hBHomogeneous.mul (isHomogeneous_X_pow (2 : Fin 3) L))
    have hdiff : aeval X (MvPolynomial.X 0 ^ L * P0 - definableDets) = 0 := by
      rw [map_sub, map_mul, map_pow, aeval_X, hPZeroCoeffNe, hAevalP, hQAux, map_mul, map_pow, aeval_X, ← hyL]
      ring
    have hDegreeLt : degreeOf 2 (MvPolynomial.X 0 ^ L * P0 - definableDets) < δ :=
      lt_of_le_of_lt (degreeOf_sub_le _ _ _) (max_lt (degree_of_x0_pow_mul_lt hPZeroMem _) hDerivQMem)
    have hHomogeneous : (homogenize11 L P0).IsHomogeneous L := by
      apply homogenize_homogeneous_of_slice_zero
      intro i k hik
      have := slice_coeff_eq_zero_of_aeval_zero hK hP hDegreeLt hdiff (i + L) k
      rw [slice_coeff_sub, slice_coeff_x0_pow_mul, if_pos (by omega), Nat.add_sub_cancel,
        slice_coeff_homogeneous_eq_zero hQNonneg (by omega), sub_zero] at this
      exact this
    have hreg : HasLocalRepresentation X (W - a) :=
      (Descent10.RegularFunctionBasisExists.RegularDifferentialCriterion2.isRegularDifferentialCoeff_iff (by rw [hs]; simp) (by rw [h1]; simp)
        (hz 0 le_rfl) _).mpr ⟨⟨L, B, hBHomogeneous, hyL⟩, ⟨L, homogenize11 L P0, hHomogeneous,
          by rw [aeval_homogenize h1, hPZeroCoeffNe, hAevalP]⟩⟩
    exact (((hB δ D G hP.1).2 _ X ρ hρ).1 _).mpr hreg
  · intro n
    rw [HahnSeries.coeff_sub, hCoeffEq]
    have hneg : HahnSeries.coeff a (-((n + 1 : ℕ) : ℤ)) = 0 := by
      apply HahnSeries.coeff_eq_zero_of_lt_orderTop
      refine lt_of_lt_of_le ?_ (aeval_order_top_nonneg (branch_coord_order_nonneg hP) _)
      exact_mod_cast (by omega : (-((n + 1 : ℕ) : ℤ)) < 0)
    rw [hneg, sub_zero]

theorem relation_zero_iff_exists_regular (hB : LaurentBranchProperties) (hK : DivisibilityOfBranchVanishing) {δ : ℕ} {G : CoordDual D}
    {X : Fin 3 → D⸨X⸩} (hP : IsNormalizedPlaneBranch δ G X) {E : ℕ → CoordDual D} (hE : IsIdempotentFamily δ X E) (c : ℕ →₀ D) :
    (c.sum fun n a => a • relationVector δ E n) = 0 ↔
      ∃ y ∈ regularSubalgebra3 X, ∀ n : ℕ, y.coeff (-(n + 1 : ℕ) : ℤ) = c n :=
  ⟨exists_regular_of_relation_zero hB hK hP hE c,
    fun ⟨_, hy, hc⟩ => relation_sum_zero_of_regular hB hK hP hE c hy hc⟩

end Domain

end ArithmeticCore.MilnorWood2.PlaneCurveHeights.Descent10.RegularFunctionBasisExists.CechRelationCharacterization
