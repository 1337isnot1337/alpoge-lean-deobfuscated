/- Reading edition
Uses a reduction to a compact region of Siegel space to show that a finite family of
weighted norms of functions attains a maximum, under symplectic reduction and decay
hypotheses.
-/

module
public import P.AbelianHeights.T.ThetaModularFormVanishingRoadmap
public import P.AbelianHeights.S.SymplecticActionOnSiegelSpacePart2

@[expose] public section

namespace ArithmeticCore.AbelianHeights2

open Matrix

variable {g : ℕ}

private theorem sourceSiegel_I_smul_one : sourceSiegel (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) := by
  refine ⟨Matrix.isSymm_one.smul _, ?_⟩
  have h : (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.im = 1 := by
    ext i j
    by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
  rw [h]
  exact Matrix.PosDef.one

private theorem symplectic_action_one2 (τ : Matrix (Fin g) (Fin g) ℂ) :
    symplecticAction2 1 τ = τ := by
  have h₁ : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₁ = 1 := by
    ext i j; simp [Matrix.toBlocks₁₁, Matrix.one_apply]
  have h₂ : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₂ = 0 := by
    ext i j; simp [Matrix.toBlocks₁₂]
  have h₃ : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₂₁ = 0 := by
    ext i j; simp [Matrix.toBlocks₂₁]
  have h₄ : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₂₂ = 1 := by
    ext i j; simp [Matrix.toBlocks₂₂, Matrix.one_apply]
  simp [symplecticAction2, symplecticNumerator, symplecticDenominator, h₁, h₂, h₃, h₄]

private theorem source_siegel_of_symm_reduced {c : ℝ} (hc : 0 < c) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hs : τ.IsSymm) (hτ : isMinkowskiReduced c τ) : sourceSiegel τ := by
  refine ⟨hs, Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_⟩
  · ext i j
    simp [Matrix.conjTranspose_apply, hs.apply i j]
  · rw [star_trivial]
    obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (funext h)
    have hsum : 0 < ∑ i, (τ i i).im * x i ^ 2 :=
      Finset.sum_pos' (fun i _ => mul_nonneg (hc.le.trans (hτ.1 i)) (sq_nonneg _))
        ⟨j, Finset.mem_univ _, mul_pos (hc.trans_le (hτ.1 j)) (by positivity)⟩
    exact lt_of_lt_of_le (mul_pos hc hsum) (hτ.2.2.1 x)

private theorem is_compact_reduced_im_trace_sublevel {c : ℝ} (R : ℝ) (hc : 0 < c) :
    IsCompact {τ : Matrix (Fin g) (Fin g) ℂ |
      τ.IsSymm ∧ isMinkowskiReduced c τ ∧ ∑ j, (τ j j).im ≤ R} := by
  have hCompact : IsCompact (Set.univ.pi fun _ : Fin g => Set.univ.pi fun _ : Fin g =>
      Metric.closedBall (0 : ℂ) (1 / 2 + R / c) : Set (Matrix (Fin g) (Fin g) ℂ)) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  refine hCompact.of_isClosed_subset ?_ ?_
  · have he : ∀ i j, Continuous fun τ : Matrix (Fin g) (Fin g) ℂ => τ i j :=
      fun i j => continuous_id.matrix_elem i j
    have hY : Continuous fun τ : Matrix (Fin g) (Fin g) ℂ => τ.map Complex.im :=
      continuous_id.matrix_map Complex.continuous_im
    simp only [isMinkowskiReduced, Set.ofPred_and, Set.ofPred_forall]
    refine (isClosed_eq continuous_id.matrix_transpose continuous_id).inter
      (((isClosed_iInter fun i => isClosed_le continuous_const
        (Complex.continuous_im.comp (he i i))).inter
      ((isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le
        (continuous_const.mul (Complex.continuous_im.comp (he i j)).abs)
        ((Complex.continuous_im.comp (he i i)).min (Complex.continuous_im.comp (he j j)))).inter
      ((isClosed_iInter fun m => isClosed_le
        (continuous_const.mul (continuous_finsetSum _ fun i _ =>
          (Complex.continuous_im.comp (he i i)).mul continuous_const))
        (continuous_const.dotProduct (hY.matrix_mulVec continuous_const))).inter
      (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le
        (Complex.continuous_re.comp (he i j)).abs continuous_const)))).inter
      (isClosed_le (continuous_finsetSum _ fun j _ => Complex.continuous_im.comp (he j j))
        continuous_const))
  · rintro τ ⟨-, hτ, hR⟩
    simp only [Set.mem_pi, Set.mem_univ, Metric.mem_closedBall, dist_zero_right, forall_const]
    intro i j
    have hii : (τ i i).im ≤ R := by
      refine le_trans ?_ hR
      exact Finset.single_le_sum (f := fun j => (τ j j).im)
        (fun j _ => hc.le.trans (hτ.1 j)) (Finset.mem_univ i)
    have hImLe : |(τ i j).im| ≤ R / c := by
      rw [le_div_iff₀ hc, mul_comm]
      exact ((hτ.2.1 i j).trans (min_le_left _ _)).trans hii
    calc ‖τ i j‖ ≤ |(τ i j).re| + |(τ i j).im| := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ 1 / 2 + R / c := add_le_add (hτ.2.2.2 i j) hImLe

theorem weighted_norm_max_attained : maxModulusAttained := by
  intro g c a ι _ _ F hc ha hReductionBound hcont hFamilyProp hFamilyBound
  set s : ι → Matrix (Fin g) (Fin g) ℂ → ℝ :=
    fun i τ => ‖F i τ‖ * (τ.map Complex.im).det ^ a with hsDef2
  have hnn : ∀ i τ, sourceSiegel τ → 0 ≤ s i τ := fun i τ hτ =>
    mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hτ.2.det_pos.le a)
  have hReduce : ∀ j τ, sourceSiegel τ →
      ∃ k τ', sourceSiegel τ' ∧ isMinkowskiReduced c τ' ∧ s j τ = s k τ' := by
    intro j τ hτ
    obtain ⟨γ, hγ, hGammaSpec16⟩ := hReductionBound τ hτ
    obtain ⟨-, hActSiegel, hmul⟩ := symplectic_action_well_defined g γ hγ τ hτ
    let gammaElem : symplecticGroup (Fin g) ℤ := ⟨γ, hγ⟩
    have hinv : ((gammaElem⁻¹ : symplecticGroup (Fin g) ℤ) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
        ∈ symplecticGroup (Fin g) ℤ := (gammaElem⁻¹).2
    obtain ⟨k, hk⟩ := hFamilyProp _ hinv j
    refine ⟨k, _, hActSiegel, hGammaSpec16, ?_⟩
    have h1 : symplecticAction2 ((gammaElem⁻¹ : symplecticGroup (Fin g) ℤ) :
        Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (symplecticAction2 γ τ) = τ := by
      rw [← hmul _ hinv]
      have h2 : ((gammaElem⁻¹ : symplecticGroup (Fin g) ℤ) :
          Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) * γ = 1 :=
        congrArg Subtype.val (inv_mul_cancel gammaElem)
      rw [h2, symplectic_action_one2]
    have h3 := hk _ hActSiegel
    rw [h1] at h3
    exact h3
  obtain ⟨τr, hTauR⟩ : ∃ τ, sourceSiegel τ ∧ isMinkowskiReduced c τ := by
    obtain ⟨γ, hγ, hGammaSpec16⟩ := hReductionBound _ sourceSiegel_I_smul_one
    exact ⟨_, (symplectic_action_well_defined g γ hγ _ sourceSiegel_I_smul_one).2.1, hGammaSpec16⟩
  suffices H : ∃ i τ₀, sourceSiegel τ₀ ∧ isMinkowskiReduced c τ₀ ∧
      ∀ j τ, sourceSiegel τ → isMinkowskiReduced c τ → s j τ ≤ s i τ₀ by
    obtain ⟨i, τ₀, h0, hTau0Prop, hmax⟩ := H
    refine ⟨i, τ₀, h0, hTau0Prop, fun j τ hτ => ?_⟩
    obtain ⟨k, τ', h', h'r, he⟩ := hReduce j τ hτ
    show s j τ ≤ s i τ₀
    rw [he]
    exact hmax k τ' h' h'r
  by_cases hpos : ∃ i τ, sourceSiegel τ ∧ isMinkowskiReduced c τ ∧ 0 < s i τ
  swap
  · push Not at hpos
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact ⟨i₀, τr, hTauR.1, hTauR.2, fun j τ hτ hTauNe =>
      (hpos j τ hτ hTauNe).trans (hnn i₀ τr hTauR.1)⟩
  obtain ⟨i₁, τ₁, h₁, hTauMem9, hPos18⟩ := hpos
  obtain ⟨R, hR⟩ := hFamilyBound (s i₁ τ₁ / 2) (by positivity)
  have hK := is_compact_reduced_im_trace_sublevel (g := g) R hc
  set K := {τ : Matrix (Fin g) (Fin g) ℂ |
    τ.IsSymm ∧ isMinkowskiReduced c τ ∧ ∑ j, (τ j j).im ≤ R} with hKDef7
  have hKs : K ⊆ {τ | sourceSiegel τ} := fun τ hτ => source_siegel_of_symm_reduced hc hτ.1 hτ.2.1
  have hTau1Mem : τ₁ ∈ K := by
    refine ⟨h₁.1, hTauMem9, ?_⟩
    by_contra h
    push Not at h
    have := hR i₁ τ₁ h₁ hTauMem9 h.le
    linarith
  have hContOn : ∀ i, ContinuousOn (s i) K := fun i =>
    ((hcont i).mono hKs).norm.mul ((Real.continuous_rpow_const ha).comp
      (continuous_id.matrix_map Complex.continuous_im).matrix_det).continuousOn
  choose hTauMem7 hTau3 hIsMax using fun i => hK.exists_isMaxOn ⟨τ₁, hTau1Mem⟩ (hContOn i)
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => s i (hTauMem7 i)
  refine ⟨i, hTauMem7 i, hKs (hTau3 i), (hTau3 i).2.1, fun j τ hτ hTauNe => ?_⟩
  by_cases ht : R ≤ ∑ j, (τ j j).im
  · have h4 := hR j τ hτ hTauNe ht
    have h5 : s i₁ τ₁ ≤ s i₁ (hTauMem7 i₁) := isMaxOn_iff.mp (hIsMax i₁) τ₁ hTau1Mem
    have hI1 := hi i₁
    linarith
  · push Not at ht
    exact (isMaxOn_iff.mp (hIsMax j) τ ⟨hτ.1, hTauNe, ht.le⟩).trans (hi j)

end ArithmeticCore.AbelianHeights2
