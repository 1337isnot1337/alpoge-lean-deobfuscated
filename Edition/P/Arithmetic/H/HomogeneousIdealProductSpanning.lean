/- Reading edition
Uses powers of polynomial submodules and homogeneous components to derive spanning by
products of homogeneous ideal generators and linear forms.
-/

module
public import P.Arithmetic.H.HomogeneousInterpolationAndDeterminantLaws

@[expose] public section

noncomputable section

namespace ArithmeticCore.AmpleCotangent2.TangentHeightLowerBound

open MvPolynomial Pointwise

variable {K : Type} [Field K] {n : ℕ}

theorem prod_mem_submodule_pow_sum {ι : Type} (M : Submodule K (MvPolynomial (Fin n) K)) (s : Finset ι)
    (f : ι → MvPolynomial (Fin n) K) (k : ι → ℕ) (h : ∀ i ∈ s, f i ∈ M ^ k i) :
    ∏ i ∈ s, f i ∈ M ^ (∑ i ∈ s, k i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Submodule.one_le.1 (le_refl (1 : Submodule K (MvPolynomial (Fin n) K)))
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, pow_add]
    exact Submodule.mul_mem_mul (h j (Finset.mem_insert_self j s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem homogeneous_mem_pow_of_vars_mem (M : Submodule K (MvPolynomial (Fin n) K)) (hX : ∀ j, X j ∈ M) {N : ℕ}
    {q : MvPolynomial (Fin n) K} (hq : q.IsHomogeneous N) : q ∈ M ^ N := by
  rw [q.as_sum]
  refine Submodule.sum_mem _ fun μ hμ => ?_
  have hDegreeMu : Finsupp.degree μ = N := by
    rw [Finsupp.degree_eq_weight_one]
    exact hq (mem_support_iff.1 hμ)
  have hMonomialEqSmul : monomial μ (q.coeff μ) = q.coeff μ • monomial μ (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hMonomialEqSmul]
  refine Submodule.smul_mem _ _ ?_
  rw [monomial_eq, map_one, one_mul, Finsupp.prod, ← hDegreeMu, Finsupp.degree_apply]
  exact prod_mem_submodule_pow_sum M _ _ _ fun i _ => Submodule.pow_mem_pow M (hX i) _

theorem homogeneous_of_mem_span_vars_pow (N : ℕ) {q : MvPolynomial (Fin n) K}
    (hq : q ∈ Submodule.span K (Set.range (X : Fin n → MvPolynomial (Fin n) K)) ^ N) : q.IsHomogeneous N := by
  induction N generalizing q with
  | zero =>
    rw [pow_zero] at hq
    obtain ⟨c, rfl⟩ := Submodule.mem_one.1 hq
    rw [Algebra.algebraMap_eq_smul_one]
    exact (mem_homogeneousSubmodule _ _).1
      (Submodule.smul_mem _ c ((mem_homogeneousSubmodule _ _).2 (isHomogeneous_one _ _)))
  | succ N ih =>
    rw [pow_succ] at hq
    refine (Submodule.mul_le (P := homogeneousSubmodule (Fin n) K (N + 1))).2 (fun x hx y hy => ?_) hq
    have hX : Submodule.span K (Set.range (X : Fin n → MvPolynomial (Fin n) K)) ≤
        homogeneousSubmodule (Fin n) K 1 := by
      rw [Submodule.span_le]
      rintro p ⟨j, rfl⟩
      exact (mem_homogeneousSubmodule _ _).2 (isHomogeneous_X K j)
    exact (mem_homogeneousSubmodule _ _).2 ((ih hx).mul ((mem_homogeneousSubmodule _ _).1 (hX hy)))

theorem mem_ideal_of_homogeneous_degree_le (I : Ideal (MvPolynomial (Fin n) K)) {N₀ d : ℕ}
    (hI : ∀ q : MvPolynomial (Fin n) K, q.IsHomogeneous N₀ → q ∈ I) (hd : N₀ ≤ d) {q : MvPolynomial (Fin n) K}
    (hq : q.IsHomogeneous d) : q ∈ I := by
  set P := Submodule.span K (Set.range (X : Fin n → MvPolynomial (Fin n) K))
  have hP : q ∈ P ^ N₀ * P ^ (d - N₀) := by
    rw [← pow_add, Nat.add_sub_cancel' hd]
    exact homogeneous_mem_pow_of_vars_mem P (fun j => Submodule.subset_span ⟨j, rfl⟩) hq
  have hle : P ^ N₀ * P ^ (d - N₀) ≤ I.restrictScalars K :=
    Submodule.mul_le.2 fun x hx y _ =>
      I.mul_mem_right y (hI x (homogeneous_of_mem_span_vars_pow N₀ hx))
  exact hle hP

theorem homogeneous_component_mul_homogeneous3 {m d : ℕ} (c w : MvPolynomial (Fin n) K) (hw : w.IsHomogeneous m)
    (hmLeD3 : m ≤ d) : homogeneousComponent d (c * w) = homogeneousComponent (d - m) c * w := by
  conv_lhs => rw [← sum_homogeneousComponent c, Finset.sum_mul, map_sum]
  have hComponentProduct : ∀ k, homogeneousComponent d (homogeneousComponent k c * w) =
      if k = d - m then homogeneousComponent k c * w else 0 := fun k => by
    rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).2
      ((homogeneousComponent_isHomogeneous k c).mul hw))]
    exact if_congr (by omega) rfl rfl
  simp_rw [hComponentProduct]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [homogeneousComponent_eq_zero _ _ (by simp at h; omega), zero_mul]

theorem mem_span_mul_homogeneous_of_mem_ideal {α : Type} (ω : α → MvPolynomial (Fin n) K) {m d : ℕ}
    (hω : ∀ e, (ω e).IsHomogeneous m) (hmLeD3 : m ≤ d) {q : MvPolynomial (Fin n) K} (hq : q.IsHomogeneous d)
    (hI : q ∈ Ideal.span (Set.range ω)) :
    q ∈ Submodule.span K (Set.range ω) * homogeneousSubmodule (Fin n) K (d - m) := by
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hI
  have hq' : q = homogeneousComponent d q := by
    simp [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).2 hq)]
  rw [hq', ← hc, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun e _ => ?_
  rw [smul_eq_mul, homogeneous_component_mul_homogeneous3 _ _ (hω e) hmLeD3,
    mul_comm (homogeneousComponent (d - m) (c e))]
  exact Submodule.mul_mem_mul (Submodule.subset_span ⟨e, rfl⟩)
    ((mem_homogeneousSubmodule _ _).2 (homogeneousComponent_isHomogeneous _ _))

theorem exists_prod_eq_of_mem_range_pow {ι : Type} (f : ι → MvPolynomial (Fin n) K) {k : ℕ}
    {u : MvPolynomial (Fin n) K} (hu : u ∈ Set.range f ^ k) : ∃ A : Fin k → ι, ∏ i, f (A i) = u := by
  obtain ⟨g, hg⟩ := Set.mem_pow.1 hu
  refine ⟨fun i => (g i).2.choose, ?_⟩
  rw [← hg, List.prod_ofFn]
  exact Finset.prod_congr rfl fun i _ => (g i).2.choose_spec

theorem homogeneous_span_of_ideal_membership : HomogeneousFormProductSpanning := by
  intro K _ n α π ω l m N₀ hm hω _ hl hI a
  set W := Submodule.span K (Set.range ω)
  set M := Submodule.span K (Set.range l)
  have key : ∀ (a : ℕ) (q : MvPolynomial (Fin n) K), q.IsHomogeneous (N₀ + a * m) → q ∈ W ^ a * M ^ N₀ := by
    intro a
    induction a with
    | zero =>
      intro q hq
      rw [pow_zero, one_mul]
      exact homogeneous_mem_pow_of_vars_mem M hl (by simpa using hq)
    | succ a ih =>
      intro q hq
      have hmem := mem_span_mul_homogeneous_of_mem_ideal ω hω (by nlinarith) hq
        (mem_ideal_of_homogeneous_degree_le _ hI (by omega) hq)
      have hsub : N₀ + (a + 1) * m - m = N₀ + a * m := by rw [add_one_mul]; omega
      rw [hsub] at hmem
      refine (Submodule.mul_le.2 fun w hw h hh => ?_) hmem
      rw [pow_succ', mul_assoc]
      exact Submodule.mul_mem_mul hw (ih h ((mem_homogeneousSubmodule _ _).1 hh))
  intro q hq
  have hle : W ^ a * M ^ N₀ ≤
      Submodule.span K (Set.range fun AB : (Fin a → α) × (Fin N₀ → π) => formProduct ω l AB.1 AB.2) := by
    rw [Submodule.span_pow, Submodule.span_pow, Submodule.span_mul_span, Submodule.span_le]
    rintro x hx
    obtain ⟨u, hu, v, hVMem, rfl⟩ := Set.mem_mul.1 hx
    obtain ⟨A, rfl⟩ := exists_prod_eq_of_mem_range_pow ω hu
    obtain ⟨B, rfl⟩ := exists_prod_eq_of_mem_range_pow l hVMem
    exact Submodule.subset_span ⟨(A, B), rfl⟩
  exact hle (key a q hq)

end ArithmeticCore.AmpleCotangent2.TangentHeightLowerBound
