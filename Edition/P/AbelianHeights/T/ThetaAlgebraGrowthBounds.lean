/- Reading edition
Proves weight d elements of the theta function algebra grow at most like the d-th power of
theta constants, transferring bounds from reduced regions via reduction maps.
-/

module
public import P.AbelianHeights.T.ThetaFunctionPolynomialGrowth
public import P.AbelianHeights.T.ThetaConstantUniformLowerBound
public import P.AbelianHeights.M.ModularTransformationComposition
public import P.AbelianHeights.F.FiniteLiftClosureOfThetaSubalgebra
public import P.AbelianHeights.U.UniformThetaReductionLevels

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

open ArithmeticCore.HeightUnderFieldExtension

private theorem weight_of_transform {M d : ℕ} {G F : SiegelChartAlgebra g} (hG : G ∈ thetaJacobianAlgebra g M)
    (Γ : ThetaChartTransformation g M) (hΓ : Γ.comap7 G = F) (hF : isHomogeneousInScale d F) : isHomogeneousInScale d G := by
  obtain ⟨D, H, hH, rfl⟩ := theta_jacobian_homogeneous_decomp g M G hG
  set H' : ℕ → SiegelChartAlgebra g := fun e => if e < D then H e else 0 with hHDef8
  have hPropH : ∀ e, isHomogeneousInScale e (H' e) := fun e => by
    by_cases he : e < D
    · simpa [hHDef8, he] using (hH e).2
    · simpa [hHDef8, he] using is_homogeneous_in_scale_zero (g := g) e
  have hsum : ∑ e ∈ Finset.range D, H e = ∑ e ∈ Finset.range (max D (d + 1)), H' e := by
    rw [← Finset.sum_range_add_sum_Ico _ (le_max_left D (d + 1)),
      Finset.sum_eq_zero (s := Finset.Ico D _) fun e he => by
        simp [hHDef8, not_lt.2 (Finset.mem_Ico.1 he).1], add_zero]
    exact Finset.sum_congr rfl fun e he => by simp [hHDef8, Finset.mem_range.1 he]
  set K : ℕ → SiegelChartAlgebra g := fun e => Γ.comap7 (H' e) + (-1 : ℂ) • (if e = d then F else 0) with hK
  have hKf : ∀ e, isHomogeneousInScale e (K e) := fun e => by
    refine (Γ.liftLaurent_homogeneous (hPropH e)).add (isHomogeneousInScale.smul ?_ _)
    split_ifs with h
    · subst h
      exact hF
    · exact is_homogeneous_in_scale_zero e
  have hSumZero : ∑ e ∈ Finset.range (max D (d + 1)), K e = 0 := by
    have hd : d ∈ Finset.range (max D (d + 1)) := Finset.mem_range.2 (lt_max_of_lt_right (Nat.lt_succ_self d))
    simp only [hK, Finset.sum_add_distrib, ← map_sum, ← hsum, hΓ, neg_one_smul]
    rw [Finset.sum_neg_distrib, Finset.sum_ite_eq']
    simp [hd]
  have hK0 := homogeneous_terms_zero_of_sum_zero hKf hSumZero
  rw [hsum, Finset.sum_eq_single d]
  · exact hPropH d
  · intro e he hed
    apply Γ.liftLaurent_injective
    have h0 := hK0 e (Finset.mem_range.1 he)
    simpa [hK, hed] using h0
  · intro hd
    exact absurd (Finset.mem_range.2 (lt_max_of_lt_right (Nat.lt_succ_self d))) hd

private theorem weight_bound_on_reduced {M d : ℕ} {G : SiegelChartAlgebra g} (hG : G ∈ thetaGeneratedSubalgebra g M)
    (hd : isHomogeneousInScale d G) {c : ℝ} (hc : 0 < c) : ∃ K : ℝ, 0 ≤ K ∧ ∀ y : siegelChartOpen g,
      IsReducedSiegel c (symmetricMatrixOfCoordinates y.1) → ‖G.1 y‖ ≤ K * ‖y.1 none‖ ^ d := by
  obtain ⟨C, D, hC⟩ := polynomial_growth_on_reduced hG hc
  obtain ⟨f, hf⟩ := hd
  refine ⟨max C 0 * 2 ^ D, by positivity, fun y hy => ?_⟩
  obtain ⟨z, hzEq, hzSpec⟩ := exists_siegelChart_point hy.1 1
  have h1 := hC z (hzEq ▸ hy)
  rw [hf z, hzSpec, hzEq, one_pow, one_mul, norm_one] at h1
  rw [hf y, norm_mul, norm_pow, mul_comm]
  gcongr
  calc ‖f (symmetricMatrixOfCoordinates y.1)‖ ≤ C * (1 + 1) ^ D := h1
    _ ≤ max C 0 * 2 ^ D := by
      norm_num

theorem growth_bound_by_theta_constants {g M : ℕ} {c : ℝ} (hL : IsAdmissibleThetaLevel g c M) :
    ∀ (d : ℕ) (F : SiegelChartAlgebra g), F ∈ thetaJacobianAlgebra g M → isHomogeneousInScale d F →
      ∃ C : ℝ, ∀ x : siegelChartOpen g, ‖F.1 x‖ ≤ C * ‖fun a => (thetaGenerator M a).1 x‖ ^ d := by
  have hc := hL.pos3
  have hM := hL.scaled_adjoint_product_nonneg
  have hA := hL.theta_estimates
  intro d F hF hD
  set c₀ : ℝ := 1 / 2 with hCZeroDef
  have hc₀ : 0 < c₀ := by norm_num [hCZeroDef]
  obtain ⟨S, hSR, hS⟩ := exists_lift_finset_of_mem hF
  have hK : ∀ G ∈ S, ∃ K : ℝ, 0 ≤ K ∧ (isHomogeneousInScale d G → ∀ y : siegelChartOpen g,
      IsReducedSiegel c (symmetricMatrixOfCoordinates y.1) → ‖G.1 y‖ ≤ K * ‖y.1 none‖ ^ d) := by
    intro G hG
    by_cases hd : isHomogeneousInScale d G
    · obtain ⟨K, hK0, hK⟩ :=
        weight_bound_on_reduced (minimal_algebra_le_generated g M (hSR G hG)) hd hc
      exact ⟨K, hK0, fun _ => hK⟩
    · exact ⟨0, le_rfl, fun h => absurd h hd⟩
  choose K hK0 hK using hK
  have hSumNonneg : 0 ≤ ∑ G ∈ S.attach, K G.1 G.2 := Finset.sum_nonneg fun G _ => hK0 G.1 G.2
  refine ⟨(∑ G ∈ S.attach, K G.1 G.2) * c₀⁻¹ ^ d, fun x => ?_⟩
  obtain ⟨Γ, hΓ⟩ := hL.reduction_of_genus_le le_rfl (symmetricMatrixOfCoordinates x.1) x.2
  obtain ⟨G, hGMem, hGEq⟩ := hS Γ
  have hWeight := weight_of_transform (hSR G hGMem) Γ hGEq hD
  let x' : siegelChartOpen g := ⟨Γ.map x.1, Γ.mapsTo x.2⟩
  have hx' : symmetricMatrixOfCoordinates x'.1 = Γ.act (symmetricMatrixOfCoordinates x.1) := Γ.map_eq2 x
  have hFEq : F.1 x = G.1 x' := by
    rw [← hGEq]
    rfl
  have hb := hK G hGMem hWeight x' (hx' ▸ hΓ)
  obtain ⟨a, ha⟩ := exists_theta_norm_ge_half2 hM hA _ hΓ
  have hn : ‖fun a => (thetaGenerator M a).1 x'‖ = ‖fun a => (thetaGenerator M a).1 x‖ := Γ.norm_thetaLevelEight_map x
  have hκ : ‖x'.1 none‖ ≤ c₀⁻¹ * ‖fun a => (thetaGenerator M a).1 x‖ := by
    have h1 : ‖(thetaGenerator M a).1 x'‖ ≤ ‖fun a => (thetaGenerator M a).1 x'‖ :=
      norm_le_pi_norm (fun a => (thetaGenerator M a).1 x') a
    rw [scaledThetaConstant_apply, norm_mul, hx', hn] at h1
    rw [le_inv_mul_iff₀ hc₀]
    calc c₀ * ‖x'.1 none‖ ≤ ‖thetaConstant M (Γ.act (symmetricMatrixOfCoordinates x.1)) a‖ * ‖x'.1 none‖ := by gcongr
      _ ≤ _ := by rw [mul_comm]; exact h1
  have hKG : K G hGMem ≤ ∑ G ∈ S.attach, K G.1 G.2 :=
    Finset.single_le_sum (f := fun G : S => K G.1 G.2) (fun G _ => hK0 G.1 G.2) (Finset.mem_attach S ⟨G, hGMem⟩)
  rw [hFEq]
  calc ‖G.1 x'‖ ≤ K G hGMem * ‖x'.1 none‖ ^ d := hb
    _ ≤ (∑ G ∈ S.attach, K G.1 G.2) * (c₀⁻¹ * ‖fun a => (thetaGenerator M a).1 x‖) ^ d := by gcongr
    _ = _ := by rw [mul_pow, mul_assoc]

theorem growth_bound_eventually (h : UniformThetaChartReduction) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M → 4 ∣ M →
    ∀ (d : ℕ) (F : SiegelChartAlgebra g), F ∈ thetaJacobianAlgebra g M → isHomogeneousInScale d F →
      ∃ C : ℝ, ∀ x : siegelChartOpen g, ‖F.1 x‖ ≤ C * ‖fun a => (thetaGenerator M a).1 x‖ ^ d := by
  obtain ⟨c, M₀, hLarge⟩ := exists_eventually_admissible_level h g
  exact ⟨M₀, fun M hM1 hM h4 => growth_bound_by_theta_constants (hLarge M hM1 hM h4)⟩

end ArithmeticCore.AbelianHeights2
