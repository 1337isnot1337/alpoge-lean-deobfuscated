/- Reading edition
Proves the small vector dimension reduction step from the quadratic defect bound by
choosing a maximal slope extension with nearly optimal slope.
-/

import P.SurfaceInequalities.I.InequalityParameterPropositions

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.AuxiliaryCoordinates2

open Module

theorem first : DefectBoundImpliesFiltration := by
  intro hW K W N _ _ _ _ _ Z hFibre A hA η hη
  have : Module.Finite K W := hFibre.fin
  obtain ⟨C, hCPos, hC⟩ := hW K W N Z hFibre (finrank K W)
  set n : ℝ := (finrank K W : ℝ) with hn
  have hNNonneg : 0 ≤ n := Nat.cast_nonneg _
  have mul_growthRate_nonneg : ∀ A' A'' : Submodule K W, A' ≤ A'' → 0 ≤ rankDifference A' A'' := by
    intro A' A'' h
    have h1 : (finrank K A' : ℝ) ≤ finrank K A'' := by
      exact_mod_cast Submodule.finrank_mono h
    simp only [rankDifference]; linarith
  have hGrowthGeOne : ∀ A' A'' : Submodule K W, A' < A'' → 1 ≤ rankDifference A' A'' := by
    intro A' A'' h
    have h1 : (finrank K A' : ℝ) + 1 ≤ finrank K A'' := by
      exact_mod_cast Submodule.finrank_lt_finrank_of_lt h
    simp only [rankDifference]; linarith
  have hRankLe3 : ∀ A' A'' : Submodule K W, rankDifference A' A'' ≤ n := by
    intro A' A''
    have h1 : (finrank K A'' : ℝ) ≤ n := by
      rw [hn]; exact_mod_cast Submodule.finrank_le A''
    have h2 : (0 : ℝ) ≤ finrank K A' := Nat.cast_nonneg _
    simp only [rankDifference]; linarith
  have hGrowthSelf : ∀ A' : Submodule K W, rankDifference A' A' = 0 := by intro A'; simp [rankDifference]
  have hDegreeSelf : ∀ A' : Submodule K W, degreeDifference Z 0 A' A' = 0 := by intro A'; simp [degreeDifference]
  have degree_eq_iSup_approxDegree : ∀ A' A'' : Submodule K W,
      degreeDifference Z 0 A' A'' = Z.B Z.H (Z.c A'') - Z.B Z.H (Z.c A') := by
    intro A' A''; simp [degreeDifference, map_sub]
  set d : ℝ := Z.B Z.H (Z.c ⊤) - Z.B Z.H (Z.c A) with hd
  have hDNonneg : 0 ≤ d := by have := hFibre.pos A; linarith
  have hDegLe : ∀ A'', degreeDifference Z 0 A A'' ≤ d := by
    intro A''; rw [degree_eq_iSup_approxDegree]; have := hFibre.pos A''; linarith
  set S : Set ℝ := (fun A'' => degreeDifference Z 0 A A'' / rankDifference A A'') '' {A'' | A < A''} with hS
  have hALtTop : A < ⊤ := lt_top_iff_ne_top.mpr hA
  have hSNonempty : S.Nonempty := ⟨_, ⊤, hALtTop, rfl⟩
  have hSBdd : BddAbove S := by
    refine ⟨d, ?_⟩
    rintro x ⟨A'', hALe20, rfl⟩
    have h1 := hGrowthGeOne A A'' hALe20
    rw [div_le_iff₀ (by linarith)]
    have := hDegLe A''
    nlinarith
  set μs := sSup S with hμs
  have hSupSlopeNonneg : 0 ≤ μs := by
    have h1 : degreeDifference Z 0 A ⊤ / rankDifference A ⊤ ∈ S := ⟨⊤, hALtTop, rfl⟩
    have h2 := le_csSup hSBdd h1
    have h3 : 0 ≤ degreeDifference Z 0 A ⊤ / rankDifference A ⊤ := by
      apply div_nonneg
      · rw [degree_eq_iSup_approxDegree]; exact hDNonneg
      · exact mul_growthRate_nonneg A ⊤ le_top
    linarith
  have hSlopeLe : ∀ A'', A ≤ A'' → degreeDifference Z 0 A A'' ≤ μs * rankDifference A A'' := by
    intro A'' h
    rcases eq_or_lt_of_le h with h' | h'
    · subst h'; rw [hDegreeSelf, hGrowthSelf]; simp
    · have h1 : degreeDifference Z 0 A A'' / rankDifference A A'' ∈ S := ⟨A'', h', rfl⟩
      have h2 := le_csSup hSBdd h1
      have h3 := hGrowthGeOne A A'' h'
      exact (div_le_iff₀ (by linarith)).mp h2
  set η' : ℝ := min (η / (n + 1)) (min 1 (η / (C * n ^ 4 + 1))) with hHalf
  have hCN4Nonneg : 0 ≤ C * n ^ 4 := by positivity
  have hEtaPos : 0 < η' := by
    simp only [hHalf, lt_min_iff]
    refine ⟨by positivity, by norm_num, by positivity⟩
  have hEtaMul : η' * (n + 1) ≤ η := by
    have : η' ≤ η / (n + 1) := min_le_left _ _
    rwa [le_div_iff₀ (by linarith)] at this
  have hEtaLeOne : η' ≤ 1 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hEtaPrimeMulLe : η' * (C * n ^ 4 + 1) ≤ η := by
    have : η' ≤ η / (C * n ^ 4 + 1) := le_trans (min_le_right _ _) (min_le_right _ _)
    rwa [le_div_iff₀ (by linarith)] at this
  have hEtaPrimeLe : η' ≤ η := by nlinarith
  obtain ⟨x, ⟨A₁, hA₁, rfl⟩, hx⟩ :=
    exists_lt_of_lt_csSup hSNonempty (show μs - η' < μs by linarith)
  have hr1 := hGrowthGeOne A A₁ hA₁
  set μ := degreeDifference Z 0 A A₁ / rankDifference A A₁ with hμ
  have hx' : μs - η' < μ := hx
  have hDegreeEqSlopeMul : degreeDifference Z 0 A A₁ = μ * rankDifference A A₁ := by
    rw [hμ, div_mul_cancel₀]; linarith
  have hMuLe : μ ≤ μs := by
    have := hSlopeLe A₁ hA₁.le
    rw [hμ, div_le_iff₀ (by linarith)]; exact this
  refine ⟨A₁, μ, hA₁, hDegreeEqSlopeMul, by linarith, ?_, ?_, ?_⟩
  · intro A'' h
    have h1 := hSlopeLe A'' h
    have h2 := mul_growthRate_nonneg A A'' h
    nlinarith
  · intro A'' h
    rcases eq_or_lt_of_le h with h' | h'
    · subst h'; rw [hDegreeSelf, hGrowthSelf]; simp
    · have hALe20 : A ≤ A'' := le_trans hA₁.le h
      have h1 := hSlopeLe A'' hALe20
      have h2 : degreeDifference Z 0 A₁ A'' = degreeDifference Z 0 A A'' - degreeDifference Z 0 A A₁ := by
        rw [degree_eq_iSup_approxDegree, degree_eq_iSup_approxDegree, degree_eq_iSup_approxDegree]; ring
      have h3 : rankDifference A₁ A'' = rankDifference A A'' - rankDifference A A₁ := by simp only [rankDifference]; ring
      have h4 := hGrowthGeOne A₁ A'' h'
      have h5 := hRankLe3 A A₁
      rw [h2, hDegreeEqSlopeMul]
      have hGapBound : (μs - μ) * rankDifference A A₁ ≤ η' * n := by
        apply mul_le_mul (by linarith) h5 (by linarith) hEtaPos.le
      have h7 : (η - η') * 1 ≤ (η - η') * rankDifference A₁ A'' :=
        mul_le_mul_of_nonneg_left h4 (by linarith)
      have hTailBound : (η - η') * rankDifference A₁ A'' ≤ (μ + η - μs) * rankDifference A₁ A'' :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have hSplit : μs * rankDifference A A'' = μs * rankDifference A₁ A'' + μs * rankDifference A A₁ := by rw [h3]; ring
      nlinarith
  · have hCrossIneq : ∀ A'', A ≤ A'' → A'' ≤ A₁ →
        rankDifference A A₁ * degreeDifference Z 0 A A'' ≤ rankDifference A A'' * degreeDifference Z 0 A A₁ + η' * n ^ 2 := by
      intro A'' h1 h2
      have g1 := hSlopeLe A'' h1
      have g2 := mul_growthRate_nonneg A A'' h1
      have hRankA := hRankLe3 A A''
      have hRankToA1 := hRankLe3 A A₁
      have hMulSlope : rankDifference A A₁ * degreeDifference Z 0 A A'' ≤ rankDifference A A₁ * (μs * rankDifference A A'') :=
        mul_le_mul_of_nonneg_left g1 (by linarith)
      have hSlopeA1 : μs * rankDifference A A₁ ≤ degreeDifference Z 0 A A₁ + η' * rankDifference A A₁ := by
        rw [hDegreeEqSlopeMul]; nlinarith
      have hMulSlopeA1 : rankDifference A A'' * (μs * rankDifference A A₁) ≤ rankDifference A A'' * (degreeDifference Z 0 A A₁ + η' * rankDifference A A₁) :=
        mul_le_mul_of_nonneg_left hSlopeA1 g2
      have hGrowthProd : rankDifference A A'' * rankDifference A A₁ ≤ n * n :=
        mul_le_mul hRankA hRankToA1 (by linarith) hNNonneg
      have hEtaProd : η' * (rankDifference A A'' * rankDifference A A₁) ≤ η' * (n * n) :=
        mul_le_mul_of_nonneg_left hGrowthProd hEtaPos.le
      nlinarith
    have key := hC 0 (η' * n ^ 2) le_rfl (by positivity) A A₁ hA₁.le (hRankLe3 A A₁) hCrossIneq
    have e1 : C * (η' * n ^ 2) ^ 2 ≤ η' * (C * n ^ 4) := by
      have : C * (η' * n ^ 2) ^ 2 = η' * (η' * (C * n ^ 4)) := by ring
      rw [this]
      apply mul_le_mul_of_nonneg_left _ hEtaPos.le
      nlinarith
    simp only [mul_zero, zero_mul, add_zero] at key
    nlinarith

end ArithmeticCore.BogomolovMiyaokaYauTheory.AuxiliaryCoordinates2
