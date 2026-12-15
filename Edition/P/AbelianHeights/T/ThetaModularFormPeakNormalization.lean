/- Reading edition
Shows elements of the homogeneous theta evaluation space are homogeneous with polynomial
growth, and finds modular translates attaining half their sup ratio at a reduced point,
uniformly in level.
-/

module
public import P.AbelianHeights.T.ThetaAlgebraGrowthBounds
public import P.AbelianHeights.M.ModularTransformationComposition
public import P.AbelianHeights.U.UniformThetaReductionLevels

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

open ArithmeticCore.HeightUnderFieldExtension

private theorem homogeneous_of_action_image {M d : ℕ} {G F : SiegelChartAlgebra g} (hG : G ∈ thetaJacobianAlgebra g M)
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

private theorem homogeneous_of_mem_eval_space {M d : ℕ} {G : SiegelChartAlgebra g} (hG : G ∈ boundedDegreeSpan2 g M d) :
    isHomogeneousInScale d G := by
  induction hG using Submodule.span_induction with
  | mem x hx => exact hx.2
  | zero => exact is_homogeneous_in_scale_zero d
  | add x y _ _ hx hy => exact hx.add hy
  | smul a x _ hx => exact hx.smul a

private theorem growth_bound_of_mem_eval_space {M d : ℕ}
    (hb : ∀ F : SiegelChartAlgebra g, F ∈ thetaJacobianAlgebra g M → isHomogeneousInScale d F →
      ∃ C : ℝ, ∀ x : siegelChartOpen g, ‖F.1 x‖ ≤ C * ‖fun a => (thetaGenerator M a).1 x‖ ^ d)
    {G : SiegelChartAlgebra g} (hG : G ∈ boundedDegreeSpan2 g M d) :
    ∃ C : ℝ, ∀ x : siegelChartOpen g, ‖G.1 x‖ ≤ C * ‖fun a => (thetaGenerator M a).1 x‖ ^ d := by
  induction hG using Submodule.span_induction with
  | mem F hF => exact hb F hF.1 hF.2
  | zero => exact ⟨0, fun x => by
      rw [show (0 : SiegelChartAlgebra g).1 x = 0 from rfl, norm_zero, zero_mul]⟩
  | add F G _ _ hF hG =>
    obtain ⟨C, hC⟩ := hF
    obtain ⟨D, hD⟩ := hG
    refine ⟨C + D, fun x => ?_⟩
    show ‖F.1 x + G.1 x‖ ≤ _
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hC x) (hD x))
  | smul a F _ hF =>
    obtain ⟨C, hC⟩ := hF
    refine ⟨‖a‖ * C, fun x => ?_⟩
    show ‖a * F.1 x‖ ≤ _
    rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg a)

private theorem finite_action_preimages {M d : ℕ} {F : SiegelChartAlgebra g}
    (hF : F ∈ boundedDegreeSpan2 g M d) : ∃ T : Finset (SiegelChartAlgebra g), (∀ G ∈ T, G ∈ boundedDegreeSpan2 g M d) ∧
      ∀ Γ : ThetaChartTransformation g M, ∃ G ∈ T, Γ.comap7 G = F := by
  classical
  obtain ⟨n, a, P, rfl⟩ := Submodule.mem_span_set'.1 hF
  have hS : ∀ i, ∃ S : Finset (SiegelChartAlgebra g), (∀ G ∈ S, G ∈ boundedDegreeSpan2 g M d) ∧
      ∀ Γ : ThetaChartTransformation g M, ∃ G ∈ S, Γ.comap7 G = (P i).1 := by
    intro i
    obtain ⟨hPR, hPSpec⟩ := (P i).2
    obtain ⟨S, hSR, hS⟩ := exists_lift_finset_of_mem hPR
    refine ⟨S.filter fun G => isHomogeneousInScale d G, fun G hG => ?_, fun Γ => ?_⟩
    · obtain ⟨hGMem14, hGFilter⟩ := Finset.mem_filter.1 hG
      exact Submodule.subset_span ⟨hSR G hGMem14, hGFilter⟩
    · obtain ⟨G, hGMem14, hLiftEq25⟩ := hS Γ
      exact ⟨G, Finset.mem_filter.2 ⟨hGMem14, homogeneous_of_action_image (hSR G hGMem14) Γ hLiftEq25 hPSpec⟩, hLiftEq25⟩
  choose S hCoordMem5 hS using hS
  refine ⟨(Fintype.piFinset S).image fun G => ∑ i, a i • G i, fun G hG => ?_, fun Γ => ?_⟩
  · obtain ⟨G', hG', rfl⟩ := Finset.mem_image.1 hG
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hCoordMem5 i _ (Fintype.mem_piFinset.1 hG' i))
  · choose G hGMem14 hLiftEq25 using fun i => hS i Γ
    refine ⟨∑ i, a i • G i, Finset.mem_image.2 ⟨G, Fintype.mem_piFinset.2 hGMem14, rfl⟩, ?_⟩
    simp only [map_sum, map_smul, hLiftEq25]

theorem exists_normalized_peak_point {g M : ℕ} {c : ℝ} (hL : IsAdmissibleThetaLevel g c M) :
    ∀ (d : ℕ) (F : SiegelChartAlgebra g), F ∈ boundedDegreeSpan2 g M d → F ≠ 0 →
      ∃ (Γ : ThetaChartTransformation g M) (G : SiegelChartAlgebra g) (x₀ : siegelChartOpen g) (S : ℝ),
        G ∈ boundedDegreeSpan2 g M d ∧ Γ.comap7 G = F ∧ x₀.1 none = 1 ∧ IsReducedSiegel c (symmetricMatrixOfCoordinates x₀.1) ∧ G.1 x₀ ≠ 0 ∧
        S / 2 * ‖fun a => (thetaGenerator M a).1 x₀‖ ^ d ≤ ‖G.1 x₀‖ ∧
        ∀ y : siegelChartOpen g, ‖G.1 y‖ ≤ S * ‖fun a => (thetaGenerator M a).1 y‖ ^ d := by
  classical
  intro d F hF hF0
  have hLAtC : hasReducedChartRepresentative g M c := hL.reduction_of_genus_le le_rfl
  have hden : ∀ x : siegelChartOpen g, 0 ≤ ‖fun a => (thetaGenerator M a).1 x‖ ^ d := fun x => by positivity
  have hBddAbove : ∀ G ∈ boundedDegreeSpan2 g M d, BddAbove (Set.range fun x : siegelChartOpen g =>
      ‖G.1 x‖ / ‖fun a => (thetaGenerator M a).1 x‖ ^ d) ∧ ∀ x : siegelChartOpen g,
      ‖G.1 x‖ = ‖G.1 x‖ / ‖fun a => (thetaGenerator M a).1 x‖ ^ d * ‖fun a => (thetaGenerator M a).1 x‖ ^ d := by
    intro G hG
    obtain ⟨C, hC⟩ := growth_bound_of_mem_eval_space (growth_bound_by_theta_constants hL d) hG
    refine ⟨⟨max C 0, ?_⟩, fun x => ?_⟩
    · rintro _ ⟨x, rfl⟩
      dsimp only
      rcases (hden x).eq_or_lt with hx | hx
      · rw [← hx, div_zero]
        exact le_max_right _ _
      · exact (div_le_iff₀ hx).2 ((hC x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hx.le))
    · rcases (hden x).eq_or_lt with hx | hx
      · have h1 := hC x
        rw [← hx, mul_zero] at h1
        rw [← hx, mul_zero]
        exact le_antisymm h1 (norm_nonneg _)
      · rw [div_mul_cancel₀ _ hx.ne']
  let s : SiegelChartAlgebra g → ℝ := fun G => ⨆ x : siegelChartOpen g, ‖G.1 x‖ / ‖fun a => (thetaGenerator M a).1 x‖ ^ d
  have hs : ∀ G ∈ boundedDegreeSpan2 g M d, ∀ x : siegelChartOpen g,
      ‖G.1 x‖ ≤ s G * ‖fun a => (thetaGenerator M a).1 x‖ ^ d :=
    fun G hG x => ((hBddAbove G hG).2 x).trans_le
      (mul_le_mul_of_nonneg_right (le_ciSup (hBddAbove G hG).1 x) (hden x))
  obtain ⟨T, hTSub, hT⟩ := finite_action_preimages hF
  set T' := T.filter fun G => ∃ Γ : ThetaChartTransformation g M, Γ.comap7 G = F with hT'
  have hmem : ∀ (Γ : ThetaChartTransformation g M) (G : SiegelChartAlgebra g), G ∈ T → Γ.comap7 G = F → G ∈ T' :=
    fun Γ G hG hLiftEq25 => Finset.mem_filter.2 ⟨hG, Γ, hLiftEq25⟩
  obtain ⟨t, ht⟩ := siegel_coords_nonempty (g := g)
  let x₁ : siegelChartOpen g := ⟨fun o => o.elim 0 t, ht⟩
  have : Nonempty (siegelChartOpen g) := ⟨x₁⟩
  obtain ⟨Γ₀, -⟩ := hLAtC (symmetricMatrixOfCoordinates x₁.1) x₁.2
  obtain ⟨G₀, hGMem4, hGSpec6⟩ := hT Γ₀
  have hTNonempty : T'.Nonempty := ⟨G₀, hmem Γ₀ G₀ hGMem4 hGSpec6⟩
  obtain ⟨G₁, hG₁, hS⟩ := Finset.exists_mem_eq_sup' hTNonempty s
  set S := T'.sup' hTNonempty s with hS4
  have hle : ∀ G ∈ T', s G ≤ S := fun G hG => Finset.le_sup' s hG
  obtain ⟨y₀, hy₀⟩ : ∃ y : siegelChartOpen g, G₀.1 y ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hF0
    have h0 : G₀ = 0 := Subtype.ext (funext fun y => (hcon y).trans rfl)
    rw [← hGSpec6, h0, map_zero]
  have hSPos : 0 < S := by
    have hSpanG0 := hTSub G₀ hGMem4
    have hpos : 0 < ‖G₀.1 y₀‖ := norm_pos_iff.2 hy₀
    have hNormPowPos : 0 < ‖fun a => (thetaGenerator M a).1 y₀‖ ^ d := by
      refine (hden y₀).lt_of_ne fun h0 => hpos.ne' ?_
      rw [(hBddAbove G₀ hSpanG0).2 y₀, ← h0, mul_zero]
    calc 0 < ‖G₀.1 y₀‖ / ‖fun a => (thetaGenerator M a).1 y₀‖ ^ d := div_pos hpos hNormPowPos
      _ ≤ s G₀ := le_ciSup (hBddAbove G₀ hSpanG0).1 y₀
      _ ≤ S := hle G₀ (hmem Γ₀ G₀ hGMem4 hGSpec6)
  obtain ⟨y, hy⟩ : ∃ y : siegelChartOpen g, S / 2 < ‖G₁.1 y‖ / ‖fun a => (thetaGenerator M a).1 y‖ ^ d :=
    exists_lt_of_lt_ciSup (show S / 2 < s G₁ by rw [← hS]; exact half_lt_self hSPos)
  obtain ⟨Γ₁, hGamma1Eq⟩ := (Finset.mem_filter.1 hG₁).2
  have hGSpan := hTSub G₁ (Finset.mem_filter.1 hG₁).1
  have hy2 : S / 2 * ‖fun a => (thetaGenerator M a).1 y‖ ^ d ≤ ‖G₁.1 y‖ :=
    (mul_le_mul_of_nonneg_right hy.le (hden y)).trans_eq ((hBddAbove G₁ hGSpan).2 y).symm
  have hy1 : G₁.1 y ≠ 0 := by
    intro h0
    rw [h0, norm_zero, zero_div] at hy
    linarith
  obtain ⟨Γ', hGammaPrime⟩ := hLAtC (symmetricMatrixOfCoordinates y.1) y.2
  obtain ⟨G, hGMem, hLiftEq25⟩ := hT (Γ'.comp5 Γ₁)
  have hTransformEq4 : Γ'.comap7 G = G₁ :=
    Γ₁.liftLaurent_injective (by rw [← ThetaChartTransformation.comp_liftLaurent, hLiftEq25, hGamma1Eq])
  have hSpanG := hTSub G hGMem
  obtain ⟨f, hf⟩ := homogeneous_of_mem_eval_space hSpanG
  let y' : siegelChartOpen g := ⟨Γ'.map y.1, Γ'.mapsTo y.2⟩
  have hActionEq4 : symmetricMatrixOfCoordinates y'.1 = Γ'.act (symmetricMatrixOfCoordinates y.1) := Γ'.map_eq2 y
  obtain ⟨x₀, hXZero, hPointSpec⟩ := exists_siegelChart_point (τ := symmetricMatrixOfCoordinates y'.1) y'.2 1
  have hGEvalEq : G.1 y' = G₁.1 y := by
    rw [← hTransformEq4]
    rfl
  have hθ : (fun a => (thetaGenerator M a).1 y') = y'.1 none • fun a => (thetaGenerator M a).1 x₀ := by
    funext a
    rw [Pi.smul_apply, smul_eq_mul, scaledThetaConstant_apply, scaledThetaConstant_apply, hXZero, hPointSpec, one_mul]
  have hHomogEval : G.1 y' = y'.1 none ^ d * G.1 x₀ := by
    rw [hf y', hf x₀, hXZero, hPointSpec, one_pow, one_mul]
  have hProdNeZero : y'.1 none ^ d * G.1 x₀ ≠ 0 := hHomogEval ▸ hGEvalEq ▸ hy1
  have hκ : 0 < ‖y'.1 none‖ ^ d := by
    rw [← norm_pow]
    exact norm_pos_iff.2 (left_ne_zero_of_mul hProdNeZero)
  have h1 : S / 2 * ‖fun a => (thetaGenerator M a).1 y'‖ ^ d ≤ ‖G.1 y'‖ := by
    rw [hGEvalEq, show ‖fun a => (thetaGenerator M a).1 y'‖ = ‖fun a => (thetaGenerator M a).1 y‖ from
      Γ'.norm_thetaLevelEight_map y]
    exact hy2
  refine ⟨Γ'.comp5 Γ₁, G, x₀, S, hSpanG, hLiftEq25, hPointSpec, ?_, right_ne_zero_of_mul hProdNeZero, ?_, fun z => ?_⟩
  · rw [hXZero, hActionEq4]
    exact hGammaPrime
  · refine le_of_mul_le_mul_left ?_ hκ
    calc ‖y'.1 none‖ ^ d * (S / 2 * ‖fun a => (thetaGenerator M a).1 x₀‖ ^ d)
        = S / 2 * ‖fun a => (thetaGenerator M a).1 y'‖ ^ d := by
          rw [hθ, norm_smul, mul_pow]
          ring
      _ ≤ ‖G.1 y'‖ := h1
      _ = ‖y'.1 none‖ ^ d * ‖G.1 x₀‖ := by rw [hHomogEval, norm_mul, norm_pow]
  · exact (hs G hSpanG z).trans (mul_le_mul_of_nonneg_right (hle G (hmem _ G hGMem hLiftEq25)) (hden z))

theorem exists_uniform_peak_point (h : UniformThetaChartReduction) (g : ℕ) : ∃ (c : ℝ) (M₀ : ℕ), 0 < c ∧
    ∀ M : ℕ, M₀ ≤ M → 0 < M → 4 ∣ M → ∀ (d : ℕ) (F : SiegelChartAlgebra g), F ∈ boundedDegreeSpan2 g M d → F ≠ 0 →
      ∃ (Γ : ThetaChartTransformation g M) (G : SiegelChartAlgebra g) (x₀ : siegelChartOpen g) (S : ℝ),
        G ∈ boundedDegreeSpan2 g M d ∧ Γ.comap7 G = F ∧ x₀.1 none = 1 ∧ IsReducedSiegel c (symmetricMatrixOfCoordinates x₀.1) ∧ G.1 x₀ ≠ 0 ∧
        S / 2 * ‖fun a => (thetaGenerator M a).1 x₀‖ ^ d ≤ ‖G.1 x₀‖ ∧
        ∀ y : siegelChartOpen g, ‖G.1 y‖ ≤ S * ‖fun a => (thetaGenerator M a).1 y‖ ^ d := by
  obtain ⟨c, M₀, hL⟩ := exists_eventually_admissible_level h g
  have hc : 0 < c := (hL (4 * (M₀ + 1)) (by omega) (by omega) (dvd_mul_right 4 _)).pos3
  exact ⟨c, M₀, hc, fun M hMLarge hM h4 => exists_normalized_peak_point (hL M hMLarge hM h4)⟩

end ArithmeticCore.AbelianHeights2
