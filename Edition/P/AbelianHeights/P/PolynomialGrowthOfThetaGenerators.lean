/- Reading edition
Uses integral dependence to bound theta constants by normalization coordinates and extends
polynomial growth bounds to the generated algebra at admissible levels.
-/

module
public import P.AbelianHeights.H.HomogeneousThetaAlgebraNormalization
public import P.AbelianHeights.T.ThetaAlgebraGrowthBounds
public import P.Arithmetic.C.ComplexRootBoundHomogeneousCoeffs
public import P.AbelianHeights.U.UniformThetaReductionLevels

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

open ArithmeticCore.HeightUnderFieldExtension

private theorem value_aeval_normalization_forms {M : ℕ} (N : ThetaNormalization g M) (x : siegelChartOpen g)
    (q : MvPolynomial (ExtendedSymmetricIndex g) ℂ) :
    (MvPolynomial.aeval (fun i => ∑ b, (N.coeff i b : ℂ) • thetaGenerator (g := g) M b) q).1 x =
      MvPolynomial.eval (fun i => (N.normalizedGenerator i).1 x) q := by
  have h := congrArg (fun φ : MvPolynomial (ExtendedSymmetricIndex g) ℂ →ₐ[ℂ] ℂ => φ q)
    (MvPolynomial.comp_aeval (R := ℂ) (fun i => ∑ b, (N.coeff i b : ℂ) • thetaGenerator (g := g) M b)
      (holomorphicAlgebra.value2 x))
  simp only [AlgHom.comp_apply] at h
  change holomorphicAlgebra.value2 x _ = _
  rw [h, MvPolynomial.aeval_eq_eval₂Hom]
  rfl

theorem ThetaNormalization.theta_norm_le_mul_normalization_norm {M : ℕ} (N : ThetaNormalization g M) : ∃ C : ℝ,
    ∀ x : siegelChartOpen g, ‖fun a => (thetaGenerator M a).1 x‖ ≤ C * ‖fun i => (N.normalizedGenerator i).1 x‖ := by
  have hC : ∀ a, ∃ C : ℝ, ∀ x : siegelChartOpen g, ‖(thetaGenerator M a).1 x‖ ≤ C * ‖fun i => (N.normalizedGenerator i).1 x‖ := by
    intro a
    obtain ⟨m, Q, -, hQ, heq⟩ := N.integral a
    obtain ⟨C, hC⟩ := root_norm_le_of_homogeneous_coeffs m Q hQ
    refine ⟨C, fun x => hC _ _ ?_⟩
    have h := congrArg (holomorphicAlgebra.value2 x) heq
    simp only [map_add, map_sum, map_mul, map_pow, map_zero] at h
    simpa only [holomorphicAlgebra.value2, AlgHom.comp_apply, Subalgebra.coe_val, Pi.evalAlgHom_apply,
      ← value_aeval_normalization_forms N x] using h
  choose C hC using hC
  refine ⟨∑ a, max (C a) 0, fun x => ?_⟩
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => (hC a x).trans ?_
  gcongr
  exact (le_max_left _ _).trans (Finset.single_le_sum (f := fun a => max (C a) 0)
    (fun b _ => le_max_right _ _) (Finset.mem_univ a))

private def HasNormalizedPolynomialGrowth {M : ℕ} (N : ThetaNormalization g M) (F : SiegelChartAlgebra g) : Prop :=
  ∃ (C : ℝ) (D : ℕ), 0 ≤ C ∧ ∀ x : siegelChartOpen g, ‖F.1 x‖ ≤ C * (1 + ‖fun i => (N.normalizedGenerator i).1 x‖) ^ D

private theorem one_le_one_add_norm {ι : Type*} [Fintype ι] (w : ι → ℂ) : 1 ≤ 1 + ‖w‖ :=
  le_add_of_nonneg_right (norm_nonneg w)

private theorem polynomial_growth_bound_mono_degree {M : ℕ} {N : ThetaNormalization g M} {F : SiegelChartAlgebra g} {C : ℝ} {D E : ℕ}
    (hC : 0 ≤ C) (hDE : D ≤ E) (h : ∀ x : siegelChartOpen g, ‖F.1 x‖ ≤ C * (1 + ‖fun i => (N.normalizedGenerator i).1 x‖) ^ D)
    (x : siegelChartOpen g) : ‖F.1 x‖ ≤ C * (1 + ‖fun i => (N.normalizedGenerator i).1 x‖) ^ E :=
  (h x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_one_add_norm _) hDE) hC)

private theorem HasNormalizedPolynomialGrowth.add {M : ℕ} {N : ThetaNormalization g M} {F G : SiegelChartAlgebra g}
    (hF : HasNormalizedPolynomialGrowth N F) (hG : HasNormalizedPolynomialGrowth N G) : HasNormalizedPolynomialGrowth N (F + G) := by
  obtain ⟨C, D, hC, hF⟩ := hF
  obtain ⟨C', D', hC', hG⟩ := hG
  refine ⟨C + C', max D D', add_nonneg hC hC', fun x => ?_⟩
  calc ‖(F + G).1 x‖ ≤ ‖F.1 x‖ + ‖G.1 x‖ := norm_add_le _ _
    _ ≤ C * (1 + ‖fun i => (N.normalizedGenerator i).1 x‖) ^ max D D' + C' * (1 + ‖fun i => (N.normalizedGenerator i).1 x‖) ^ max D D' :=
      add_le_add (polynomial_growth_bound_mono_degree hC (le_max_left _ _) hF x) (polynomial_growth_bound_mono_degree hC' (le_max_right _ _) hG x)
    _ = _ := by ring

private theorem HasNormalizedPolynomialGrowth.mul {M : ℕ} {N : ThetaNormalization g M} {F G : SiegelChartAlgebra g}
    (hF : HasNormalizedPolynomialGrowth N F) (hG : HasNormalizedPolynomialGrowth N G) : HasNormalizedPolynomialGrowth N (F * G) := by
  obtain ⟨C, D, hC, hF⟩ := hF
  obtain ⟨C', D', hC', hG⟩ := hG
  refine ⟨C * C', D + D', mul_nonneg hC hC', fun x => ?_⟩
  calc ‖(F * G).1 x‖ = ‖F.1 x‖ * ‖G.1 x‖ := norm_mul _ _
    _ ≤ (C * (1 + ‖fun i => (N.normalizedGenerator i).1 x‖) ^ D) * (C' * (1 + ‖fun i => (N.normalizedGenerator i).1 x‖) ^ D') :=
      mul_le_mul (hF x) (hG x) (norm_nonneg _) (by positivity)
    _ = _ := by ring

private theorem polynomial_height_bound_const {M : ℕ} (N : ThetaNormalization g M) (r : ℂ) :
    HasNormalizedPolynomialGrowth N (algebraMap ℂ (SiegelChartAlgebra g) r) :=
  ⟨‖r‖, 0, norm_nonneg r, fun x => by simp⟩

private theorem polynomial_height_bound_sum {M : ℕ} {N : ThetaNormalization g M} (s : Finset ℕ) (G : ℕ → SiegelChartAlgebra g)
    (hG : ∀ d ∈ s, HasNormalizedPolynomialGrowth N (G d)) : HasNormalizedPolynomialGrowth N (∑ d ∈ s, G d) := by
  induction s using Finset.induction_on with
  | empty => simpa using polynomial_height_bound_const N 0
  | insert d s hd ih =>
    rw [Finset.sum_insert hd]
    exact (hG d (Finset.mem_insert_self d s)).add (ih fun e he => hG e (Finset.mem_insert_of_mem he))

theorem ThetaNormalization.polynomial_growth_of_mem_theta_algebra {M : ℕ} {c : ℝ} (hL : IsAdmissibleThetaLevel g c M) :
    ∀ (N : ThetaNormalization g M) (F : SiegelChartAlgebra g), F ∈ thetaGeneratorAlgebra g M → ∃ (C : ℝ) (D : ℕ),
      ∀ x : siegelChartOpen g, ‖F.1 x‖ ≤ C * (1 + ‖fun i => (N.normalizedGenerator i).1 x‖) ^ D := by
  intro N F hF
  obtain ⟨C₁, hC₁⟩ := N.theta_norm_le_mul_normalization_norm
  have hUniformCondition : ∀ (d : ℕ) (G : SiegelChartAlgebra g), G ∈ thetaJacobianAlgebra g M → isHomogeneousInScale d G → HasNormalizedPolynomialGrowth N G := by
    intro d G hG hDegreeCondition
    obtain ⟨K, hK⟩ := growth_bound_by_theta_constants hL d G hG hDegreeCondition
    refine ⟨max K 0 * max C₁ 0 ^ d, d, by positivity, fun x => ?_⟩
    have hθ : ‖fun a => (thetaGenerator M a).1 x‖ ≤ max C₁ 0 * (1 + ‖fun i => (N.normalizedGenerator i).1 x‖) :=
      (hC₁ x).trans (mul_le_mul (le_max_left _ _) (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)
        (le_max_right _ _))
    calc ‖G.1 x‖ ≤ K * ‖fun a => (thetaGenerator M a).1 x‖ ^ d := hK x
      _ ≤ max K 0 * ‖fun a => (thetaGenerator M a).1 x‖ ^ d := by gcongr; exact le_max_left _ _
      _ ≤ max K 0 * (max C₁ 0 * (1 + ‖fun i => (N.normalizedGenerator i).1 x‖)) ^ d := by gcongr
      _ = _ := by rw [mul_pow, mul_assoc]
  have hP : HasNormalizedPolynomialGrowth N F := by
    refine Algebra.adjoin_induction (p := fun F _ => HasNormalizedPolynomialGrowth N F) (fun G hG => ?_)
      (polynomial_height_bound_const N) (fun _ _ _ _ hF hG => hF.add hG) (fun _ _ _ _ hF hG => hF.mul hG) hF
    obtain ⟨D, G', hG', rfl⟩ := theta_jacobian_homogeneous_decomp g M G hG
    exact polynomial_height_bound_sum _ _ fun d _ => hUniformCondition d (G' d) (hG' d).1 (hG' d).2
  obtain ⟨C, D, -, hCD⟩ := hP
  exact ⟨C, D, hCD⟩

theorem ThetaNormalization.eventually_polynomial_growth_in_generators (h : UniformThetaChartReduction) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M →
    4 ∣ M → ∀ (N : ThetaNormalization g M) (F : SiegelChartAlgebra g), F ∈ thetaGeneratorAlgebra g M → ∃ (C : ℝ) (D : ℕ),
      ∀ x : siegelChartOpen g, ‖F.1 x‖ ≤ C * (1 + ‖fun i => (N.normalizedGenerator i).1 x‖) ^ D := by
  obtain ⟨c, M₀, hLargeMSpec⟩ := exists_eventually_admissible_level h g
  exact ⟨M₀, fun M hMThreshold hM h4 N F hF => N.polynomial_growth_of_mem_theta_algebra (hLargeMSpec M hMThreshold hM h4) F hF⟩

end ArithmeticCore.AbelianHeights2
