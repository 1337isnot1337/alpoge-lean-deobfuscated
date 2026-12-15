/- Reading edition
Shows that a homogeneous function integral over theta-generated algebras is already
integral over the rational algebra they generate, by homogenizing monic relations and
descending spans to a cyclotomic field.
-/

module
public import P.AbelianHeights.T.ThetaChartGrowthImpliesIntegrality
public import P.AbelianHeights.C.CyclotomicAdjoinScalarDescent
public import P.AbelianHeights.U.UniformThetaReductionLevels

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

open ArithmeticCore.HeightUnderFieldExtension

section Descent

variable {ι : Type} [Fintype ι]

private theorem homogeneous_pow {d : ℕ} {F : SiegelChartAlgebra g} (hF : isHomogeneousInScale d F) (n : ℕ) :
    isHomogeneousInScale (d * n) (F ^ n) := by
  induction n with
  | zero => simpa using is_homogeneous_in_scale_const (g := g) 1
  | succ n ih =>
    rw [pow_succ, mul_add, mul_one]
    exact ih.mul hF

private theorem homogeneous_prod {κ : Type*} (s : Finset κ) {d : κ → ℕ} {G : κ → SiegelChartAlgebra g}
    (h : ∀ i ∈ s, isHomogeneousInScale (d i) (G i)) : isHomogeneousInScale (∑ i ∈ s, d i) (∏ i ∈ s, G i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using is_homogeneous_in_scale_const (g := g) 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem homogeneous_sum {κ : Type*} (s : Finset κ) {d : ℕ} {G : κ → SiegelChartAlgebra g}
    (h : ∀ i ∈ s, isHomogeneousInScale d (G i)) : isHomogeneousInScale d (∑ i ∈ s, G i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using is_homogeneous_in_scale_zero (g := g) d
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem homogeneous_aeval_of_homogeneous {S : Type*} [CommRing S] [Algebra S (SiegelChartAlgebra g)]
    (h0 : ∀ c : S, isHomogeneousInScale 0 (algebraMap S (SiegelChartAlgebra g) c)) {k : ℕ} {F : ι → SiegelChartAlgebra g}
    (hF : ∀ i, isHomogeneousInScale k (F i)) {e : ℕ} {R : MvPolynomial ι S} (hR : R.IsHomogeneous e) :
    isHomogeneousInScale (k * e) (MvPolynomial.aeval F R) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine homogeneous_sum _ fun s hs => ?_
  have hSumExponentsEq : ∑ i, s i = e := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_apply]
    exact (hR.degree_eq_sum_deg_support hs).symm
  have h1 := (h0 (R.coeff s)).mul
    (homogeneous_prod Finset.univ fun i _ => homogeneous_pow (hF i) (s i))
  rwa [zero_add, ← Finset.mul_sum, hSumExponentsEq] at h1

omit [Fintype ι] in
private theorem exists_monic_relation_of_isIntegral {S : Type*} [CommRing S] [Algebra S (SiegelChartAlgebra g)]
    {F : ι → SiegelChartAlgebra g} {P : SiegelChartAlgebra g} (h : IsIntegral (Algebra.adjoin S (Set.range F)) P) :
    ∃ (m : ℕ) (R : ℕ → MvPolynomial ι S),
      P ^ m + ∑ j ∈ Finset.range m, MvPolynomial.aeval F (R j) * P ^ j = 0 := by
  obtain ⟨p, hp, hpP⟩ := h
  have hc : ∀ j, ∃ R : MvPolynomial ι S, MvPolynomial.aeval F R = (p.coeff j : SiegelChartAlgebra g) := by
    intro j
    have hj : (p.coeff j : SiegelChartAlgebra g) ∈ (MvPolynomial.aeval (R := S) F).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]
      exact (p.coeff j).2
    obtain ⟨R, hR⟩ := hj
    exact ⟨R, hR⟩
  choose R hR using hc
  refine ⟨p.natDegree, R, ?_⟩
  rw [hp.as_sum] at hpP
  simpa [Polynomial.eval₂_finsetSum, hR] using hpP

private theorem homogeneous_monic_relation {S : Type*} [CommRing S] [Algebra S (SiegelChartAlgebra g)]
    (h0 : ∀ c : S, isHomogeneousInScale 0 (algebraMap S (SiegelChartAlgebra g) c)) {k T : ℕ} (hk : 0 < k)
    {F : ι → SiegelChartAlgebra g} (hF : ∀ i, isHomogeneousInScale k (F i)) {P : SiegelChartAlgebra g} (hP : isHomogeneousInScale (k * T) P)
    {m : ℕ} {R : ℕ → MvPolynomial ι S}
    (h : P ^ m + ∑ j ∈ Finset.range m, MvPolynomial.aeval F (R j) * P ^ j = 0) :
    P ^ m + ∑ j ∈ Finset.range m,
      MvPolynomial.aeval F (MvPolynomial.homogeneousComponent ((m - j) * T) (R j)) * P ^ j = 0 := by
  classical
  set N := ∑ j ∈ Finset.range m, (R j).totalDegree + 1 with hN
  have hHomogeneousSumEq : ∀ j ∈ Finset.range m,
      ∑ e ∈ Finset.range N, MvPolynomial.homogeneousComponent e (R j) = R j := by
    intro j hj
    conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent (R j)]
    refine (Finset.sum_subset (Finset.range_subset_range.2 ?_) fun e he hENotMem => ?_).symm
    · have := Finset.single_le_sum (f := fun j => (R j).totalDegree) (fun _ _ => Nat.zero_le _) hj
      omega
    · refine MvPolynomial.homogeneousComponent_eq_zero _ _ ?_
      simp only [Finset.mem_range] at hENotMem
      omega
  let G : ℕ → SiegelChartAlgebra g := fun d => (if d = k * T * m then P ^ m else 0) +
    ∑ j ∈ Finset.range m, ∑ e ∈ Finset.range N,
      if k * e + k * T * j = d then MvPolynomial.aeval F (MvPolynomial.homogeneousComponent e (R j)) * P ^ j
      else 0
  have hG : ∀ d, isHomogeneousInScale d (G d) := by
    intro d
    refine isHomogeneousInScale.add ?_ (homogeneous_sum _ fun j _ => homogeneous_sum _ fun e _ => ?_)
    · split_ifs with hd
      · subst hd
        exact homogeneous_pow hP m
      · exact is_homogeneous_in_scale_zero d
    · split_ifs with hd
      · subst hd
        exact (homogeneous_aeval_of_homogeneous h0 hF (MvPolynomial.homogeneousComponent_isHomogeneous e (R j))).mul
          (homogeneous_pow hP j)
      · exact is_homogeneous_in_scale_zero d
  set D := k * T * m + k * N + 1 with hD
  have hsum : ∑ d ∈ Finset.range D, G d = 0 := by
    refine Eq.trans ?_ h
    simp only [G, Finset.sum_add_distrib]
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.2 (by omega)), Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := Finset.range D)]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    conv_rhs => rw [← hHomogeneousSumEq j hj, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [Finset.sum_ite_eq, ite_eq_left]
    simp only [Finset.mem_range] at hj he ⊢
    have h1 : k * e < k * N := Nat.mul_lt_mul_of_pos_left he hk
    have h2 : k * T * j ≤ k * T * m := Nat.mul_le_mul_left _ hj.le
    omega
  have hz := homogeneous_terms_zero_of_sum_zero hG hsum (k * T * m) (by omega)
  simp only [G] at hz
  rw [← hz]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [Finset.mem_range] at hj
  rw [Finset.sum_eq_single ((m - j) * T)]
  · rw [ite_eq_left]
    have hl : m = j + (m - j) := by omega
    conv_rhs => rw [hl]
    ring
  · intro e _ he
    rw [ite_eq_right]
    intro hMem
    apply he
    have h4 : e + j * T = m * T := Nat.eq_of_mul_eq_mul_left hk (by linarith)
    rw [Nat.sub_mul]
    omega
  · intro he
    simp only [Finset.mem_range, not_lt] at he
    have := Finset.single_le_sum (f := fun j => (R j).totalDegree) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 hj)
    rw [MvPolynomial.homogeneousComponent_eq_zero _ _ (by omega)]
    simp

private theorem rootOfUnity_isIntegral {M : ℕ} (hM : 0 < M) : IsIntegral ℚ (thetaRootOfUnity M) := by
  have hn : 0 < 8 * M ^ 2 := by positivity
  refine IsIntegral.of_pow hn ?_
  have h1 : thetaRootOfUnity M ^ (8 * M ^ 2) = 1 := by
    rw [thetaRootOfUnity, ← Complex.exp_nat_mul]
    have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
    rw [show ((8 * M ^ 2 : ℕ) : ℂ) * (2 * Real.pi * I / (8 * M ^ 2)) = 2 * Real.pi * I by
      push_cast
      field_simp]
    exact Complex.exp_two_pi_mul_I
  rw [h1]
  exact isIntegral_one

private theorem mem_twist_field_span_of_mem_complex_span {M : ℕ} (hM : 0 < M) {s : Set (SiegelChartAlgebra g)} (hs : s ⊆ thetaJacobianAlgebra g M)
    {x : SiegelChartAlgebra g} (hx : x ∈ thetaJacobianAlgebra g M) (h : x ∈ Submodule.span ℂ s) :
    x ∈ Submodule.span (IntermediateField.adjoin ℚ {thetaRootOfUnity M}) s := by
  set K := IntermediateField.adjoin ℚ {thetaRootOfUnity M}
  obtain ⟨t, hTSubset, hSpanEq, hli⟩ := exists_linearIndependent K s
  rw [← hSpanEq]
  by_contra hxt
  have hXNotMemT : x ∉ t := fun hx' => hxt (Submodule.subset_span hx')
  have hK : LinearIndepOn K id (insert x t) := (linearIndepOn_id_insert hXNotMemT).2 ⟨hli, hxt⟩
  have hmem : ∀ y : ↥(insert x t), (y : SiegelChartAlgebra g) ∈ thetaJacobianAlgebra g M := by
    intro y
    rcases y.2 with hy | hy
    · rw [hy]
      exact hx
    · exact hs (hTSubset hy)
  have hC : LinearIndepOn ℂ id (insert x t) :=
    level_structure_scalar_descent (g := g) hM _ (fun y : ↥(insert x t) => (y : SiegelChartAlgebra g)) hmem hK
  refine ((linearIndepOn_id_insert hXNotMemT).1 hC).2 ?_
  refine Submodule.span_le.2 (fun y hy => ?_) h
  have hy' : y ∈ Submodule.span K t := hSpanEq ▸ Submodule.subset_span hy
  exact Submodule.span_le_restrictScalars K ℂ t hy'

private theorem isIntegral_of_pow_mem_span {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] {x : B}
    {m : ℕ} (h : x ^ m ∈ Submodule.span A (Set.range fun j : Fin m => x ^ (j : ℕ))) : IsIntegral A x := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 h
  refine ⟨Polynomial.X ^ m - ∑ i : Fin m, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ),
    Polynomial.monic_X_pow_sub (Polynomial.degree_sum_fin_lt c), ?_⟩
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum, sub_eq_zero, ← hc]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, Algebra.smul_def]

private theorem isIntegral_of_integral_over_closure {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    {x : B} (h : IsIntegral (integralClosure R B) x) : IsIntegral R x :=
  isIntegral_trans x h

private theorem exists_pow_mem_twist_field_span_of_integral {M : ℕ} (hM : 0 < M) {k T : ℕ} (hk : 0 < k) {F : ι → SiegelChartAlgebra g}
    {P : SiegelChartAlgebra g} (hF : ∀ i, F i ∈ thetaJacobianAlgebra g M ∧ isHomogeneousInScale k (F i)) (hP : P ∈ thetaJacobianAlgebra g M)
    (hWeighted8 : isHomogeneousInScale (k * T) P) (hInt : IsIntegral (Algebra.adjoin ℂ (Set.range F)) P) :
    ∃ m : ℕ, P ^ m ∈ Submodule.span (IntermediateField.adjoin ℚ {thetaRootOfUnity M})
      {y | ∃ (α : ι →₀ ℕ) (j : ℕ), j < m ∧ y = (∏ i, F i ^ α i) * P ^ j} := by
  obtain ⟨m, R, hR⟩ := exists_monic_relation_of_isIntegral hInt
  have hRh := homogeneous_monic_relation (fun c => is_homogeneous_in_scale_const c) hk (fun i => (hF i).2) hWeighted8 hR
  refine ⟨m, mem_twist_field_span_of_mem_complex_span hM ?_ (pow_mem hP m) ?_⟩
  · rintro y ⟨α, j, -, rfl⟩
    exact mul_mem (prod_mem fun i _ => pow_mem (hF i).1 _) (pow_mem hP j)
  · rw [eq_neg_of_add_eq_zero_left hRh]
    refine Submodule.neg_mem _ (Submodule.sum_mem _ fun j hj => ?_)
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.sum_mul]
    refine Submodule.sum_mem _ fun α _ => ?_
    rw [mul_assoc, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, j, Finset.mem_range.1 hj, rfl⟩)

private theorem isIntegral_of_pow_mem_rational_span {M : ℕ} (hM : 0 < M) {F : ι → SiegelChartAlgebra g} {P : SiegelChartAlgebra g} {m : ℕ}
    (h : P ^ m ∈ Submodule.span (IntermediateField.adjoin ℚ {thetaRootOfUnity M})
      {y | ∃ (α : ι →₀ ℕ) (j : ℕ), j < m ∧ y = (∏ i, F i ^ α i) * P ^ j}) :
    IsIntegral (Algebra.adjoin ℚ (Set.range F)) P := by
  set C := Algebra.adjoin ℚ (Set.range F)
  have hAdjoinIntegral : ∀ c : IntermediateField.adjoin ℚ {thetaRootOfUnity M}, IsIntegral C (algebraMap ℂ (SiegelChartAlgebra g) c) := by
    intro c
    have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {thetaRootOfUnity M}) :=
      IntermediateField.adjoin.finiteDimensional (rootOfUnity_isIntegral hM)
    have h1 : IsIntegral ℚ (c : ℂ) := (Algebra.IsIntegral.isIntegral c).algebraMap
    have h2 : IsIntegral ℚ (algebraMap ℂ (SiegelChartAlgebra g) c) := h1.algebraMap
    exact h2.tower_top
  have hMemIntegral : ∀ y ∈ C, IsIntegral C y := fun y hy => isIntegral_algebraMap (x := (⟨y, hy⟩ : C))
  have hPowMemSpan : P ^ m ∈ Submodule.span (integralClosure C (SiegelChartAlgebra g))
      (Set.range fun j : Fin m => P ^ (j : ℕ)) := by
    refine Submodule.span_induction ?_ (Submodule.zero_mem _) (fun _ _ _ _ => Submodule.add_mem _) ?_ h
    · rintro y ⟨α, j, hj, rfl⟩
      have hα : (∏ i, F i ^ α i) ∈ integralClosure C (SiegelChartAlgebra g) :=
        hMemIntegral _ (prod_mem fun i _ => pow_mem (Algebra.subset_adjoin (Set.mem_range_self i)) _)
      exact Submodule.smul_mem _ (⟨_, hα⟩ : integralClosure C (SiegelChartAlgebra g))
        (Submodule.subset_span (Set.mem_range_self (⟨j, hj⟩ : Fin m)))
    · intro c y _ hy
      have hc : algebraMap ℂ (SiegelChartAlgebra g) c ∈ integralClosure C (SiegelChartAlgebra g) := hAdjoinIntegral c
      have h1 := Submodule.smul_mem _ (⟨_, hc⟩ : integralClosure C (SiegelChartAlgebra g)) hy
      convert h1 using 1
      change (c : ℂ) • y = algebraMap ℂ (SiegelChartAlgebra g) c * y
      exact Algebra.smul_def (c : ℂ) y
  exact isIntegral_of_integral_over_closure (isIntegral_of_pow_mem_span hPowMemSpan)

end Descent

theorem rational_integrality_of_level {g M : ℕ} {c : ℝ} (hL : IsAdmissibleThetaLevel g c M) :
    thetaJacobianIntegralityOfGrowth g M := by
  intro ι _ k T F P hF hk hP hWeighted8 hFinalInput
  have hM : 0 < M := hL.scaled_adjoint_product_nonneg
  have hInt := theta_integral_of_admissible_growth hL ι k T F P
    (fun i => ⟨Algebra.subset_adjoin (hF i).1, (hF i).2⟩) hk (Algebra.subset_adjoin hP) hWeighted8 hFinalInput
  obtain ⟨m, hm⟩ := exists_pow_mem_twist_field_span_of_integral hM hk hF hP hWeighted8 hInt
  obtain ⟨m', R', hR'⟩ := exists_monic_relation_of_isIntegral (isIntegral_of_pow_mem_rational_span hM hm)
  have hRatConst : ∀ c : ℚ, isHomogeneousInScale 0 (algebraMap ℚ (SiegelChartAlgebra g) c) := fun c => by
    rw [IsScalarTower.algebraMap_apply ℚ ℂ (SiegelChartAlgebra g)]
    exact is_homogeneous_in_scale_const _
  have hEvalBound6 := homogeneous_monic_relation hRatConst hk (fun i => (hF i).2) hWeighted8 hR'
  refine ⟨m', fun i => MvPolynomial.homogeneousComponent (i * T) (R' (m' - i)),
    fun i => MvPolynomial.homogeneousComponent_isHomogeneous _ _, ?_⟩
  rw [← hEvalBound6]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  dsimp only
  rw [Nat.sub_sub_self (Finset.mem_range.1 hj).le]

theorem eventually_rational_integrality (h : UniformThetaChartReduction) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M → 4 ∣ M →
    thetaJacobianIntegralityOfGrowth g M := by
  obtain ⟨c, M₀, hLargeMBound⟩ := exists_eventually_admissible_level h g
  exact ⟨M₀, fun M hMGeThreshold hM h4 => rational_integrality_of_level (hLargeMBound M hMGeThreshold hM h4)⟩

end ArithmeticCore.AbelianHeights2
