/- Reading edition
Shows that near a base point translated by automorphisms some coordinate chart is
analytic, bounded by three, and has Jacobian determinant at least an exponentially small
radius.
-/

import P.PureShimura.T.ThetaChartLocalInvertibilityProof

set_option autoImplicit false
noncomputable section
namespace PureShimura2.GeometricPointStabilizers.bigN
open Matrix Complex Filter Topology Metric PureShimura2.H PureShimura2.Z
open PureShimura2.Z.Lower (row row_det_eq_pow_mul_jacobian exists_poly_growth mem_domain_of_mem_profile assemble_differential_row_bounds exp_neg_le_of_poly_bound analyticOnNhd_of_differentiableOn)
open PureShimura2.EntrywiseAnalyticAt (ProjectiveThetaImageInvariance blockMinGram hasFamilySizeWithAdvice)
open PureShimura2.FunctionalTranscendence (ThetaCoordinateChange)
open Siegel2.F (embed2)
variable {κ : Type} [Fintype κ] {D : Datum2} {c : ThetaCoordinateChange D} {θ : Vec2 D.n ℝ → κ → ℂ} (hA : ∀ k, AnalyticOnNhd ℂ (fun v => θ (c.pt v) k) c.Ω)
include hA
theorem exists_analytic_chart_with_jacobian_lower_bound (lo : Z.DuplicationModelHeightLowerBound) (hr : ChartTranslationJacobian) (wr : FunctionalTranscendence.BoundedWronskianPowerExpansion) (cn : ProjectiveThetaImageInvariance) {𝒯 : Finset (Finset κ)} {k : ℕ} (b : D.Base 3 θ 𝒯)
    (coordForm : ∀ i, D.IsAutomorphicForm 3 k fun y => θ y i) {v₁ : smallCols c.N} (h₁ : v₁ ∈ c.Ω) (a : D.NilpotentConeData) : ∃ E : ℝ, ∀ t (r : ℝ)
      (ρ : κ → smallCols c.N → κ → ℂ), hasFamilySizeWithAdvice D t → t *ᵥ c.pt v₁ ∈ a.set → r ≤ Real.exp (-(E * (1 + ‖t *ᵥ c.pt v₁‖))) →
      (∀ i, ∀ v ∈ c.Ω, ρ i v = embed2 θ i (t *ᵥ c.pt v)) → ∃ (i₀ : κ) (I : Fin c.N → κ), (∀ i, ‖ρ i₀ v₁ i‖ ≤ 1) ∧
        AnalyticOnNhd ℂ (fun v => ρ i₀ v ∘ I) (ball v₁ r) ∧ (∀ v ∈ ball v₁ r, θ (t *ᵥ c.pt v) i₀ ≠ 0 ∧ ‖ρ i₀ v‖ ≤ 3) ∧
          r ≤ ‖(fderiv ℂ (fun v => ρ i₀ v ∘ I) v₁).det‖ := by
  classical
  have x₁ := (c.bij.1 v₁ h₁).1
  obtain ⟨C₁, l₁⟩ := lo D 3 κ _ _ a three_pos coordForm fun y hy => Function.ne_iff.1 (b.model.ne y hy)
  obtain ⟨C₂, l₂⟩ := lo D 3 (Fin (c.N + 1) → κ) _ (fun J y => (of fun j => row c θ y (J j)).det) a three_pos
    (fun J => wr D c 3 k (fun j y => θ y (J j)) fun j => coordForm _) fun y hy => by
      obtain ⟨i, z⟩ := Function.ne_iff.1 (b.model.ne y hy)
      obtain ⟨I, hI⟩ := FunctionalTranscendence.chart2 b hA (c₀ := i) (c.bij.2 y hy).1 (by rwa [(c.bij.2 y hy).2.1])
      exact ⟨_, (row_det_eq_pow_mul_jacobian hA hy z I).2.trans_ne (mul_ne_zero (pow_ne_zero _ z) (LinearMap.isUnit_det _
        ((LinearMap.isUnit_iff_ker_eq_bot _).2 (LinearMap.ker_eq_bot.2 hI))).ne_zero)⟩
  obtain ⟨B, e, hBAux, hB⟩ := exists_poly_growth b.holomorphic
  obtain ⟨δ, δ0, s, K, -, hApproxBound, hApproxControl⟩ := EntrywiseAnalyticAt.P.controlled_approx_of_same_point c h₁
  obtain ⟨R, hR⟩ := hApproxBound.isBounded.exists_norm_le
  obtain ⟨S, hS⟩ := EntrywiseAnalyticAt.P.exists_entry_bound_by_orbit (D := EntrywiseAnalyticAt.P.channelSide x₁)
  obtain ⟨C, n, g, -⟩ := (cn D).2.2.2.2
  obtain ⟨G, hGPos, hG⟩ : ∃ G : ℝ, 0 < G ∧ ∀ t, hasFamilySizeWithAdvice D t → ∀ v ∈ ball v₁ δ,
      ‖θ (t *ᵥ c.pt v)‖ ≤ G * (1 + ‖t *ᵥ c.pt v₁‖) ^ e := ⟨B * (1 + D.n * (|S| * |R|)) ^ e, by positivity, fun t hZero5 v hWitness => by
    rw [mul_assoc, ← mul_pow, add_mul, one_mul]
    refine (hB _ (hZero5.2 _ (c.bij.1 v (s hWitness)).1)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (add_le_add (EntrywiseAnalyticAt.P.one_le_one_add_norm3 _) ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (Lattice5.abs_mulVec_le
        (K := |S| * (1 + ‖t *ᵥ c.pt v₁‖)) (fun i j => (hS t hZero5.1 i j).1.trans (mul_le_mul_of_nonneg_right
          (le_abs_self S) (by positivity))) _ i).trans ?_)) e) (by positivity))
    rw [mul_assoc (D.n : ℝ), mul_right_comm |S| |R|]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((hR _ (hApproxControl hWitness)).trans (le_abs_self R)) (by positivity))
      (by positivity)⟩
  refine ⟨max (C₁ + e + Fintype.card κ * (4 * G) / δ) (C₂ + (e * (c.N + 1) + n : ℕ) +
    Fintype.card (Fin (c.N + 1) → κ) * (c.N + 1 : ℕ) * B ^ (c.N + 1) * (1 + |C|)), fun t r ρ hZero5 m le hρ => ?_⟩
  have hThetaAnalyticAt : ∀ i, ∀ v ∈ c.Ω, AnalyticAt ℂ (fun v => θ (t *ᵥ c.pt v) i) v := fun i v hWitness =>
    ((hA i _ (c.bij.2 _ (hZero5.2 _ (c.bij.1 v hWitness).1)).1).comp (f := fun v => c.cd (t *ᵥ c.pt v)) (hr D c t hZero5 v hWitness).1).congr
      ((c.op.1.eventually_mem hWitness).mono fun v hWitness => congrArg (θ · i) (c.bij.2 _ (hZero5.2 _ (c.bij.1 v hWitness).1)).2.1)
  have x := mem_domain_of_mem_profile m
  have ne := b.model.ne _ x
  obtain ⟨i₀, -, hMaxNorm⟩ := Finset.univ.exists_max_image (fun i => ‖θ (t *ᵥ c.pt v₁) i‖)
    ((Function.ne_iff.1 ne).imp fun _ _ => Finset.mem_univ _)
  have hPiNormLeMax := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => hMaxNorm i (Finset.mem_univ _)
  have z := norm_pos_iff.1 ((norm_pos_iff.2 ne).trans_le hPiNormLeMax)
  obtain ⟨I, hI⟩ := assemble_differential_row_bounds (row c θ (t *ᵥ c.pt v₁)) (i₀ := i₀) z fun i => hMaxNorm i (Finset.mem_univ _)
  have mono : ∀ {E E' s : ℝ}, r ≤ Real.exp (-(E * (1 + ‖t *ᵥ c.pt v₁‖))) → E' ≤ E →
      Real.exp (-(E' * (1 + ‖t *ᵥ c.pt v₁‖))) ≤ s → r ≤ s := fun a l b =>
    a.trans ((Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right l (by positivity)))).trans b)
  have r1 : r ≤ ‖θ (t *ᵥ c.pt v₁)‖ * δ / (4 * (G * (1 + ‖t *ᵥ c.pt v₁‖) ^ e)) := mono le (le_max_left _ _)
    (exp_neg_le_of_poly_bound ((l₁ _ m).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => norm_le_pi_norm (θ (t *ᵥ c.pt v₁)) i).trans_eq (by
      rw [nsmul_eq_mul, Finset.card_univ]; field_simp))) (by positivity) (by positivity) (norm_nonneg _))
  have hThetaLocalBound := fun v (hWitness : v ∈ ball v₁ r) => analyticOnNhd_of_differentiableOn (F := fun v => θ (t *ᵥ c.pt v)) (differentiableOn_pi.2 fun i v hWitness =>
    (hThetaAnalyticAt i v (s hWitness)).differentiableAt.differentiableWithinAt) (hG t hZero5) δ0 hPiNormLeMax ne ((mem_ball.1 hWitness).trans_le r1)
  refine ⟨i₀, I, fun i => ?_, fun v hWitness => ?_, fun v hWitness => ⟨(hThetaLocalBound v hWitness).2.1, (congrArg norm (hρ _ v (s (hThetaLocalBound v hWitness).1))).trans_le (hThetaLocalBound v hWitness).2.2⟩,
    mono le (le_max_right _ _) (exp_neg_le_of_poly_bound ((l₂ _ m).trans ((Finset.sum_le_card_nsmul _ _ _ fun J _ => hI J).trans ?_))
      (norm_nonneg _) (by positivity) (norm_nonneg _))⟩
  · rw [hρ _ _ h₁]
    exact (norm_div _ _).trans_le (div_le_one_of_le₀ (hMaxNorm i (Finset.mem_univ _)) (norm_nonneg _))
  · have w := s (hThetaLocalBound v hWitness).1
    exact (analyticAt_pi_iff.2 fun p => (hThetaAnalyticAt (I p) v w).fun_div (hThetaAnalyticAt i₀ v w) (hThetaLocalBound v hWitness).2.1).congr
      ((c.op.1.eventually_mem w).mono fun v w => (congrArg (· ∘ I) (hρ i₀ v w)).symm)
  obtain ⟨d, e1⟩ := row_det_eq_pow_mul_jacobian hA x z I
  have e2 : (fderiv ℂ (fun v => ρ i₀ v ∘ I) v₁).det * D.idx5 (t.map ofReal) (c.pt v₁) =
      (fderiv ℂ (fun v p => embed2 θ i₀ (c.pt v) (I p)) (c.cd (t *ᵥ c.pt v₁))).det := by
    rw [((HasFDerivAt.comp (f := fun v => c.cd (t *ᵥ c.pt v)) v₁ d.hasFDerivAt
      (hr D c t hZero5 v₁ h₁).1.differentiableAt.hasFDerivAt).congr_of_eventuallyEq (f₁ := fun v => ρ i₀ v ∘ I)
        ((c.op.1.eventually_mem h₁).mono fun v w => congrArg (· ∘ I) ((hρ i₀ v w).trans
          (congrArg _ (c.bij.2 _ (hZero5.2 _ (c.bij.1 v w).1)).2.1.symm)))).fderiv]
    exact (congrArg (· * _) (LinearMap.det_comp _ _)).trans ((mul_assoc _ _ _).trans
      ((congrArg _ (hr D c t hZero5 v₁ h₁).2).trans (mul_one _)))
  have hPointAux := ((cn D).1 _ (Lattice5.map_ofReal hZero5.1) _ x₁ _ (Lattice5.movesTo_map_ofReal hZero5 x₁)).2.2
  rw [show (t.map ofReal).map star = t.map ofReal from Matrix.ext fun _ _ => conj_ofReal _,
    nonsing_inv_mul_cancel_right _ _ (Lattice5.map_ofReal hZero5.1).1] at hPointAux
  replace hPointAux := hPointAux.trans_le (g _ x₁).2.1
  rw [e1, ← e2, nsmul_eq_mul, Finset.card_univ, norm_mul, norm_mul, norm_pow]
  have hMatrixPointNormNonneg := norm_nonneg (D.idx5 (t.map ofReal) (c.pt v₁))
  have g1 := (g _ x).2.2.2.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C)
    (by positivity)) (g _ x).1.le)
  have t1 := pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm _ i₀).trans (hB _ x)) (c.N + 1)
  have hActionPointBound := EntrywiseAnalyticAt.P.one_le_one_add_norm3 (t *ᵥ c.pt v₁)
  generalize ‖D.idx5 (t.map ofReal) (c.pt v₁)‖ = j at hPointAux hMatrixPointNormNonneg ⊢
  generalize 1 + ‖t *ᵥ c.pt v₁‖ = w at g1 t1 hActionPointBound ⊢
  have hjUpper : j ≤ (1 + |C|) * w ^ n := by
    have := mul_le_mul_of_nonneg_left hPointAux (by positivity : 0 ≤ |C| * w ^ n)
    have := mul_le_mul_of_nonneg_right g1 (sq_nonneg j)
    have := one_le_pow₀ (n := n) hActionPointBound
    linarith [sq_nonneg (j - 1)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul t1 (mul_le_mul_of_nonneg_left hjUpper
    (norm_nonneg _)) (by positivity) (by positivity)) (by positivity)) (by positivity)).trans_eq ?_
  ring

end PureShimura2.GeometricPointStabilizers.bigN
