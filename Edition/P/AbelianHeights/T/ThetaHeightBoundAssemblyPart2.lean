/- Reading edition
Combines a theta level statement, a Siegel bound, an auxiliary assumption, and projective
invariance of relative log heights to derive a height bound for genus at least two.
-/

module
public import P.AbelianHeights.C.ConeHeightAndThetaLiftingConditions
public import P.AbelianHeights.T.ThetaHeightDiscriminantAssembly

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial NumberField Height Module

private lemma cast_mul_theta_frame_exponent_sub_two (g : ℕ) (hg : 2 ≤ g) :
    ((g * thetaFrameExponent g - 2 : ℕ) : ℝ) = (g : ℝ) * thetaFrameExponent g - 2 := by
  have h2 : 2 ≤ g * thetaFrameExponent g := by
    have : 1 ≤ thetaFrameExponent g := by unfold thetaFrameExponent; omega
    nlinarith
  push_cast [h2]
  ring

theorem theta_height_bound_assembly (hθ : thetaConeExistenceStatement) (hS : ConeHeightBoundWithDiscriminant)
    (hA : BoundedDegreeThetaConeLift) (hR : RelativeLogHeightProjectiveInvariance) : eventualFrameHeightUpperBound := by
  intro g hg
  obtain ⟨M₀, hM0Spec, hThetaLe⟩ := hθ g hg
  refine ⟨M₀, hM0Spec, fun M hM hdvd ε hε => ?_⟩
  obtain ⟨𝒞, b, hCMem, hbSpec⟩ := hThetaLe M hM hdvd
  obtain ⟨D, hD⟩ := hA 𝒞 g M hCMem
  have hg0 : 0 < g := by omega
  have hC : ∀ d : ℕ, ∃ C : ℝ,
      𝒞.NormalizedHeightBound2 g (g * thetaFrameExponent g - 2) (D * d) ε fun D _ => g * D + C :=
    fun d => hS 𝒞 g (g * thetaFrameExponent g - 2) b hg0 hbSpec (D * d) ε hε
  choose C hBound90 using hC
  refine ⟨fun d => d * C d, ?_⟩
  intro τ hτ L L' _ _ _ _ _ i y w hy hw
  obtain ⟨hDomainSpec, hValueData, value, c, hc, signBit⟩ := hCMem.2
  obtain ⟨-, -, ⟨f₀, hf₀⟩, hf0Spec⟩ := signBit τ hτ
  have hExistsNe : ∃ f, thetaFrameDeterminant M τ f ≠ 0 := by
    refine ⟨hValueData f₀, fun h => hf₀ ?_⟩
    rw [hf0Spec f₀, h, mul_zero]
  have hy' : isScaledEmbedding (i.comp (algebraMap L L')) (thetaConstant M τ) y := by
    obtain ⟨κ, hκ⟩ := hy
    exact ⟨κ, by rw [hκ]; rfl⟩
  obtain ⟨L'', _, _, _, i'', hRewrite, hPhiEq, y'', κ, hi'', hiSpec, hκ, hy0, hrel, hΔ, hW⟩ :=
    hD τ hτ hExistsNe L (i.comp (algebraMap L L')) y hy'
  obtain ⟨scalar, hScalarSpec⟩ := hw
  have hScalarNeZero : scalar ≠ 0 := by
    rintro rfl
    obtain ⟨f, hf⟩ := hExistsNe
    exact hf (by rw [hScalarSpec]; simp)
  set w₁ : 𝒞.Φ → L'' := fun f => aeval (𝒞.combineConeCoordinates (y ∘ hRewrite) y'') (𝒞.W f) with hw₁
  have hHeightEq : relativeLogHeight3 L w₁ = relativeLogHeight3 L w := by
    refine hR L L'' L' 𝒞.Φ (Frame g M) i'' i hPhiEq w₁ w (κ * scalar) hi'' (mul_ne_zero hκ hScalarNeZero) ?_
    intro f
    rw [hw₁, hW f, hScalarSpec]
    simp [mul_assoc]
  set d := finrank ℚ L with hd
  have hdPos : (0 : ℝ) < d := by
    rw [hd]; exact_mod_cast Module.finrank_pos
  have hRankMul : finrank ℚ L'' = d * finrank L L'' := (Module.finrank_mul_finrank ℚ L L'').symm
  have hFinrankLe : finrank ℚ L'' ≤ D * d := by
    rw [hRankMul, mul_comm D]
    exact Nat.mul_le_mul_left _ hiSpec
  have hyCompNe : y ∘ hRewrite ≠ 0 := by
    intro h
    apply hy0
    funext a
    have := congrFun h (hRewrite.symm a)
    simpa using this
  have hB := hBound90 d L L'' hFinrankLe (y ∘ hRewrite) y'' hrel hΔ hyCompNe
  rw [logHeight_comp_equiv] at hB
  beta_reduce at hB
  rw [← hd, ← hw₁] at hB
  have hHeightDef : relativeLogHeight3 L w₁ = logHeight w₁ / finrank L L'' := rfl
  have key : (g : ℝ) * relativeLogHeight3 L w₁ =
      d * ((g : ℝ) * logHeight w₁ / finrank ℚ L'') := by
    have hRankPos : (0 : ℝ) < finrank L L'' := by exact_mod_cast Module.finrank_pos
    rw [hHeightDef, hRankMul]
    push_cast
    field_simp
  rw [← hHeightEq, key]
  change _ ≤ _ + (d : ℝ) * C d
  have hB' := mul_le_mul_of_nonneg_left hB hdPos.le
  have hHeightBound : (d : ℝ) * ((((g * thetaFrameExponent g - 2 : ℕ) : ℝ) + ε) * logHeight y / d +
      ((g : ℝ) * (Real.log |(discr L : ℝ)| / d) + C d)) =
      (((g * thetaFrameExponent g - 2 : ℕ) : ℝ) + ε) * logHeight y + g * Real.log |(discr L : ℝ)| +
        d * C d := by
    field_simp
    ring
  rw [hHeightBound, cast_mul_theta_frame_exponent_sub_two g hg] at hB'
  linarith

end ArithmeticCore.AbelianHeights2
