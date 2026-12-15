/- Reading edition
Proves the degree to the top is nonnegative and inducts on corank to bound the second
Chern difference by the slope times degree, giving the level downward closure statement.
-/

import P.SurfaceInequalities.I.InequalityParameterPropositions

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.AuxiliaryCoordinates2

open Module

namespace slope_bound_of_index

theorem combined_slope_estimate (h x y a μ η r1 R G g : ℝ) (hη : 0 < η) (hEtaLeOne5 : η ≤ 1)
    (ha : 0 ≤ a) (hr1 : 1 ≤ r1) (hR : r1 ≤ R) (hG : G = μ * r1 + g) (hg : 0 ≤ g)
    (hMuLeA : μ ≤ a) (hμ : -η ≤ μ) (hx : h * r1 * x ≤ η + (μ * r1) ^ 2)
    (hy : h * y ≤ (μ + η) * g) :
    h * (x + y) ≤ a * G + η * (1 + R * (a + 1) + G + R) := by
  have h1 : h * x ≤ η + μ ^ 2 * r1 := by
    by_cases hc : h * x ≤ μ ^ 2 * r1
    · linarith
    · replace hc := (not_le.mp hc)
      have hc' : 0 ≤ h * x - μ ^ 2 * r1 := by linarith
      nlinarith [mul_nonneg (sub_nonneg.2 hr1) hc']
  have h2 : μ ^ 2 ≤ a * μ + η * (a + η) := by
    have hEtaMulNonneg : 0 ≤ η * (a + η) := by positivity
    by_cases hm : 0 ≤ μ
    · nlinarith [mul_nonneg hm (sub_nonneg.2 hMuLeA)]
    · replace hm := (not_le.mp hm)
      have e1 : -μ ≤ η := by linarith
      have e2 : a - μ ≤ a + η := by linarith
      have hNonneg : 0 ≤ a - μ := by linarith
      nlinarith [mul_le_mul e1 e2 hNonneg hη.le]
  have hr0 : 0 ≤ r1 := by linarith
  have h3 : μ ^ 2 * r1 ≤ a * μ * r1 + R * (η * (a + η)) := by
    have hEtaMulNonneg : 0 ≤ η * (a + η) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h2 hr0, mul_le_mul_of_nonneg_right hR hEtaMulNonneg]
  have h4 : (μ + η) * g ≤ a * g + η * g := by nlinarith [mul_le_mul_of_nonneg_right hMuLeA hg]
  have h5 : η * g ≤ η * (G + η * R) := by
    have : g ≤ G + η * R := by nlinarith [mul_le_mul_of_nonneg_left hR hη.le]
    exact mul_le_mul_of_nonneg_left this hη.le
  have hRNonneg : 0 ≤ R := by linarith
  have hEtaMul : η * (η * R) ≤ η * R := by
    have : η * R ≤ R := by nlinarith [mul_le_mul_of_nonneg_right hEtaLeOne5 hRNonneg]
    nlinarith [mul_le_mul_of_nonneg_left this hη.le]
  have h7 : R * (η * (a + η)) ≤ η * (R * (a + 1)) := by
    have : a + η ≤ a + 1 := by linarith
    have := mul_le_mul_of_nonneg_left this (mul_nonneg hRNonneg hη.le)
    nlinarith
  nlinarith

variable {K W N : Type} [Field K] [AddCommGroup W] [Module K W] [AddCommGroup N] [Module ℚ N]

theorem degree_difference_add (Z : IntersectionData K W N) (A A₁ : Submodule K W) :
    degreeDifference Z 0 A ⊤ = degreeDifference Z 0 A A₁ + degreeDifference Z 0 A₁ ⊤ := by
  simp only [degreeDifference, map_sub, zero_mul, add_zero]
  ring

theorem degree_to_top_nonneg (Z : IntersectionData K W N) (hDataZ : Z.BoxEstimates) (A : Submodule K W) :
    0 ≤ degreeDifference Z 0 A ⊤ := by
  have := hDataZ.pos A
  simp only [degreeDifference, map_sub, zero_mul, add_zero]
  linarith

theorem slope_bound_by_codim_induction (hI : IndexInequalities) (hF : ApproximateFiltrationExists) (Z : IntersectionData K W N) (hDataZ : Z.BoxEstimates) :
    ∀ k : ℕ, ∀ A : Submodule K W, finrank K W - finrank K A = k → ∀ a : ℝ,
      (∀ A'', A ≤ A'' → degreeDifference Z 0 A A'' ≤ a * rankDifference A A'') →
        Z.B Z.H Z.H * (Z.ch ⊤ - Z.ch A) ≤ a * degreeDifference Z 0 A ⊤ := by
  have := hDataZ.fin
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro A hk a hA
  by_cases htop : A = ⊤
  · subst htop
    simp [degreeDifference]
  obtain ⟨_, hs, -, -⟩ := hI K W N Z hDataZ
  have hlt : A < ⊤ := lt_top_iff_ne_top.2 htop
  have hFinrankLtTop : finrank K A < finrank K (⊤ : Submodule K W) :=
    Submodule.finrank_lt_finrank_of_lt hlt
  have hR1 : 1 ≤ rankDifference A (⊤ : Submodule K W) := by
    have : (finrank K A : ℝ) + 1 ≤ finrank K (⊤ : Submodule K W) := by
      exact_mod_cast Nat.succ_le_of_lt hFinrankLtTop
    simp only [rankDifference]
    linarith
  have hInterpResult := degree_to_top_nonneg Z hDataZ A
  have ha : 0 ≤ a := by
    by_contra hneg
    replace hneg := not_le.mp hneg
    have h1 := hA ⊤ le_top
    have := mul_neg_of_neg_of_pos hneg (by linarith : (0 : ℝ) < rankDifference A ⊤)
    linarith
  set R := rankDifference A (⊤ : Submodule K W) with hRDef
  set G := degreeDifference Z 0 A ⊤ with hGEq2
  set constK : ℝ := 1 + R * (a + 1) + G + R with hKc
  have hK : 0 < constK := by
    have : 0 ≤ R * (a + 1) := by positivity
    linarith
  apply le_of_forall_pos_le_add
  intro ε hε
  set η := min 1 (ε / constK) with hEtaDef
  have hη : 0 < η := lt_min one_pos (div_pos hε hK)
  have hEtaLeOne5 : η ≤ 1 := min_le_left _ _
  have hEtaMulLeEps : η * constK ≤ ε := by
    have : η ≤ ε / constK := min_le_right _ _
    exact (le_div_iff₀ hK).1 this
  obtain ⟨A₁, μ, hA₁, hA1Spec, hμ, -, hIndHyp, hdisc⟩ := hF K W N Z hDataZ A htop η hη
  have hFinrankLt : finrank K A < finrank K A₁ := Submodule.finrank_lt_finrank_of_lt hA₁
  have hFinrankLeW : finrank K A₁ ≤ finrank K W := Submodule.finrank_le A₁
  have hr1 : 1 ≤ rankDifference A A₁ := by
    have : (finrank K A : ℝ) + 1 ≤ finrank K A₁ := by
      exact_mod_cast Nat.succ_le_of_lt hFinrankLt
    simp only [rankDifference]
    linarith
  have hrR : rankDifference A A₁ ≤ R := by
    have : (finrank K A₁ : ℝ) ≤ finrank K (⊤ : Submodule K W) := by
      exact_mod_cast Submodule.finrank_mono (le_top : A₁ ≤ ⊤)
    simp only [hRDef, rankDifference]
    linarith
  have hIhResult := ih (finrank K W - finrank K A₁) (by omega) A₁ rfl (μ + η) hIndHyp
  have hMuLeA : μ ≤ a := by
    have h1 := hA A₁ hA₁.le
    rw [hA1Spec] at h1
    exact le_of_mul_le_mul_right h1 (by linarith)
  have hidx := hs 0 le_rfl (Z.c A₁ - Z.c A)
  simp only [mul_zero, zero_mul, add_zero] at hidx
  have hSlopeEq : Z.B Z.H (Z.c A₁ - Z.c A) = μ * rankDifference A A₁ := by
    rw [← hA1Spec]
    simp only [degreeDifference, zero_mul, add_zero]
  rw [hSlopeEq] at hidx
  have hx : Z.B Z.H Z.H * rankDifference A A₁ * (Z.ch A₁ - Z.ch A) ≤ η + (μ * rankDifference A A₁) ^ 2 := by
    simp only [discriminantDefect] at hdisc
    nlinarith
  have hg0 := degree_to_top_nonneg Z hDataZ A₁
  have hGDecomp : G = μ * rankDifference A A₁ + degreeDifference Z 0 A₁ ⊤ := by
    rw [hGEq2, degree_difference_add Z A A₁, hA1Spec]
  have key := combined_slope_estimate (Z.B Z.H Z.H) (Z.ch A₁ - Z.ch A) (Z.ch ⊤ - Z.ch A₁) a μ η (rankDifference A A₁) R G
    (degreeDifference Z 0 A₁ ⊤) hη hEtaLeOne5 ha hr1 hrR hGDecomp hg0 hMuLeA hμ hx hIhResult
  have : Z.ch A₁ - Z.ch A + (Z.ch ⊤ - Z.ch A₁) = Z.ch ⊤ - Z.ch A := by ring
  rw [this] at key
  linarith

end slope_bound_of_index

theorem slope_bound_of_index : SlopeBoundReduction := by
  intro hI hF K W N _ _ _ _ _ Z hDataZ A a hA
  exact slope_bound_of_index.slope_bound_by_codim_induction hI hF Z hDataZ _ A rfl a hA

end ArithmeticCore.BogomolovMiyaokaYauTheory.AuxiliaryCoordinates2
