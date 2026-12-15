/- Reading edition
Homogenizes polynomials by powers of the first coordinate and proves that complex points
of a model detect homogeneous relations and that finitely many elements share a point with
values.
-/

import P.Arithmetic.R.ReductionStepInterfaces

noncomputable section

namespace ArithmeticCore.imports

open ArithmeticCore.PluriformRegularity

namespace complex_point_density_and_evaluation

open MvPolynomial ArithmeticCore.V.SchemeSetting2

def homogenizeAtZero2 {n : ℕ} (e : ℕ) (g : MvPolynomial (Fin (n + 1)) ℂ) :
    MvPolynomial (Fin (n + 1)) ℂ :=
  ∑ i ∈ Finset.range (e + 1), X 0 ^ (e - i) * homogeneousComponent i g

theorem is_homogeneous_homogenize_at_zero {n : ℕ} (e : ℕ) (g : MvPolynomial (Fin (n + 1)) ℂ) :
    (homogenizeAtZero2 e g).IsHomogeneous e := by
  apply IsHomogeneous.sum
  intro i hi
  have hi' : i ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have := (isHomogeneous_X_pow (R := ℂ) (0 : Fin (n + 1)) (e - i)).mul
    (homogeneousComponent_isHomogeneous i g)
  rwa [Nat.sub_add_cancel hi'] at this

theorem sum_homogeneous_components_eq {n e : ℕ} (g : MvPolynomial (Fin (n + 1)) ℂ) (he : g.totalDegree ≤ e) :
    ∑ i ∈ Finset.range (e + 1), homogeneousComponent i g = g := by
  conv_rhs => rw [← sum_homogeneousComponent g]
  symm
  apply Finset.sum_subset
  · intro i hi
    simp only [Finset.mem_range] at *
    omega
  · intro i _ hi
    apply homogeneousComponent_eq_zero
    simp only [Finset.mem_range] at hi
    omega

theorem aeval_homogenize_of_zero_eq_one {n : ℕ} {A : Type} [CommRing A] [Algebra ℂ A] (y : Fin (n + 1) → A)
    (hy : y 0 = 1) {e : ℕ} (g : MvPolynomial (Fin (n + 1)) ℂ) (he : g.totalDegree ≤ e) :
    aeval y (homogenizeAtZero2 e g) = aeval y g := by
  conv_rhs => rw [← sum_homogeneous_components_eq g he]
  simp [homogenizeAtZero2, map_sum, hy]

theorem exists_normalized_point_aeval_ne_zero {K : Type} [Field K] [Algebra ℂ K] (X : ImportedModel ℂ K)
    (h : MvPolynomial (Fin (X.M + 1)) ℂ) (hh : aeval X.x h ≠ 0) :
    ∃ y, IsProjectivePoint X y ∧ y 0 = 1 ∧ aeval y h ≠ 0 := by
  classical
  set P : Ideal (MvPolynomial (Fin (X.M + 1)) ℂ) := RingHom.ker (aeval (R := ℂ) X.x)
  have : P.IsPrime := RingHom.ker_isPrime _
  have hP : h ∉ vanishingIdeal ℂ (zeroLocus ℂ P) := by
    rw [IsPrime.vanishingIdeal_zeroLocus (K := ℂ) P]
    exact fun hm => hh (RingHom.mem_ker.mp hm)
  simp only [mem_vanishingIdeal_iff, not_forall] at hP
  obtain ⟨y, hy, hyh⟩ := hP
  have h0 : y 0 = 1 := by
    have hm : (MvPolynomial.X 0 - 1 : MvPolynomial (Fin (X.M + 1)) ℂ) ∈ P := by
      rw [RingHom.mem_ker]
      simp [ArithmeticCore.V.SchemeSetting2.ImportedModel.x_zero]
    have := hy _ hm
    simp only [map_sub, aeval_X, map_one] at this
    exact sub_eq_zero.mp this
  refine ⟨y, ⟨fun hz => ?_, fun G e _ hG => hy G (RingHom.mem_ker.mpr hG)⟩, h0, hyh⟩
  have := congrFun hz 0
  simp [h0] at this

end complex_point_density_and_evaluation

theorem complex_point_density_and_evaluation : complexPointDensityAndEvaluation := by
  intro K _ _ X
  classical
  refine ⟨fun G e _ hGProp => ?_, fun T => ?_⟩
  · by_contra hNonzero
    obtain ⟨y, hy, -, hyProp⟩ := ArithmeticCore.imports.complex_point_density_and_evaluation.exists_normalized_point_aeval_ne_zero X G hNonzero
    exact hyProp (hGProp y hy)
  · have rep : ∀ r : K, ∃ g h : MvPolynomial (Fin (X.M + 1)) ℂ,
        MvPolynomial.aeval X.x h ≠ 0 ∧
          r = MvPolynomial.aeval X.x g / MvPolynomial.aeval X.x h := by
      intro r
      obtain ⟨a, s, ha, hs, hs0, rfl⟩ := exists_eq_div_of_mem_chart X 0 r
      have hx : (fun i => X.x i / X.x 0) = X.x := by
        funext i
        rw [X.x_zero, div_one]
      rw [ArithmeticCore.V.SchemeSetting2.ImportedModel.chart2, hx, Algebra.adjoin_range_eq_range_aeval] at ha hs
      obtain ⟨g, rfl⟩ := (AlgHom.mem_range _).mp ha
      obtain ⟨h, rfl⟩ := (AlgHom.mem_range _).mp hs
      exact ⟨g, h, hs0, rfl⟩
    choose g h hh hr using rep
    have hProdNeZero : MvPolynomial.aeval X.x (∏ r ∈ T, h r) ≠ 0 := by
      rw [map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun r _ => hh r
    obtain ⟨y, hy, hy0, hyh⟩ := ArithmeticCore.imports.complex_point_density_and_evaluation.exists_normalized_point_aeval_ne_zero X _ hProdNeZero
    rw [map_prod] at hyh
    refine ⟨y, hy, fun r hrMem => ?_⟩
    have hyr : MvPolynomial.aeval y (h r) ≠ 0 := Finset.prod_ne_zero_iff.mp hyh r hrMem
    set e := max (g r).totalDegree (h r).totalDegree
    have hg : (g r).totalDegree ≤ e := le_max_left _ _
    have hh' : (h r).totalDegree ≤ e := le_max_right _ _
    refine ⟨_, ArithmeticCore.imports.complex_point_density_and_evaluation.homogenizeAtZero2 e (g r),
      ArithmeticCore.imports.complex_point_density_and_evaluation.homogenizeAtZero2 e (h r), e,
      ArithmeticCore.imports.complex_point_density_and_evaluation.is_homogeneous_homogenize_at_zero e _,
      ArithmeticCore.imports.complex_point_density_and_evaluation.is_homogeneous_homogenize_at_zero e _, ?_, ?_, rfl⟩
    · rwa [ArithmeticCore.imports.complex_point_density_and_evaluation.aeval_homogenize_of_zero_eq_one y hy0 _ hh']
    · rw [ArithmeticCore.imports.complex_point_density_and_evaluation.aeval_homogenize_of_zero_eq_one X.x X.x_zero _ hg,
        ArithmeticCore.imports.complex_point_density_and_evaluation.aeval_homogenize_of_zero_eq_one X.x X.x_zero _ hh']
      exact hr r

end ArithmeticCore.imports
