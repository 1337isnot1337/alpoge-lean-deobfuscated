/- Reading edition
Shows boundedness of cone data is monotone in the bound, records arithmetic bounds on the
theta frame exponent, and assembles them into computable bounds for the main constants.
-/

module
public import P.AbelianHeights.E.EffectiveNullstellensatzAndHeightPipeline

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial NumberField Height Module

private lemma Cone.HasComplexityAtMost.mono15 {𝒞 : Cone} {s N : ℕ} (h : 𝒞.HasComplexityAtMost s)
    (hsN : s ≤ N) : 𝒞.HasComplexityAtMost N := by
  have hsLeN : (s : ℤ) ≤ N := by exact_mod_cast hsN
  obtain ⟨coneGenerators, q, hSpan, hcard, hInvGen, hq, hθ, hη, hΦ, hA, hwt, hk, hW, hΔ, hVPrimeSq⟩ := h
  refine ⟨coneGenerators, q, hSpan, hcard.trans hsN,
    fun G hG => ⟨(hInvGen G hG).1.trans hsN, fun a => ((hInvGen G hG).2 a).trans hsLeN⟩,
    fun y => ⟨(hq y).1, (hq y).2.1, (hq y).2.2.1.trans hsN, fun k =>
      ⟨((hq y).2.2.2 k).1.trans hsN, fun a => (((hq y).2.2.2 k).2 a).trans hsLeN⟩⟩,
    hθ.trans hsN, hη.trans hsN, hΦ.trans hsN, hA.trans hsN, fun y => (hwt y).trans hsN,
    hk.trans hsN, fun f => ⟨(hW f).1.trans hsN, fun a => ((hW f).2 a).trans hsLeN⟩,
    fun α => ⟨(hΔ α).1.trans hsN, fun a => ((hΔ α).2 a).trans hsLeN⟩,
    fun α i => ⟨(hVPrimeSq α i).1.trans hsN, fun a => ((hVPrimeSq α i).2 a).trans hsLeN⟩⟩

private lemma Cone.HasComplexityAtMost.k_one_le {𝒞 : Cone} {s : ℕ} (h : 𝒞.HasComplexityAtMost s) : 𝒞.k₁ ≤ s := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hk, -, -, -⟩ := h
  exact hk

private lemma cast_mul_thetaFrameExponent_sub (g : ℕ) (hg : 2 ≤ g) :
    ((g * thetaFrameExponent g - 2 : ℕ) : ℝ) = (g : ℝ) * thetaFrameExponent g - 2 := by
  have h2 : 2 ≤ g * thetaFrameExponent g := by
    have : 1 ≤ thetaFrameExponent g := by unfold thetaFrameExponent; omega
    nlinarith
  push_cast [h2]
  ring

private lemma index_bounds_le_sum (G g k : ℕ) (hk : k ≤ G) :
    G ≤ G + g + g * G + 1 ∧ g ≤ G + g + g * G + 1 ∧ g * k - 2 ≤ G + g + g * G + 1 := by
  have : g * k ≤ g * G := Nat.mul_le_mul_left g hk
  refine ⟨by omega, by omega, by omega⟩

theorem computable_bounds_of_cone : abelianHeightBoundAssembly := by
  intro G M₀ F C hθ hS hA hR g hg
  obtain ⟨hpos, hTheta⟩ := hθ g hg
  refine ⟨hpos, fun M hM hdvd n => ?_⟩
  obtain ⟨𝒞, b, hbG, hTLeH, hsize, hCSpec⟩ := hTheta M hM hdvd
  have hg0 : 0 < g := by omega
  intro τ hτ L L' _ _ _ _ _ i y w hy hw
  obtain ⟨hDomainSpec, hValueData, value, c, hc, signBit⟩ := hTLeH.2
  obtain ⟨-, -, ⟨f₀, hf₀⟩, hf0Spec⟩ := signBit τ hτ
  have hExistsNe : ∃ f, thetaFrameDeterminant M τ f ≠ 0 := by
    refine ⟨hValueData f₀, fun h => hf₀ ?_⟩
    rw [hf0Spec f₀, h, mul_zero]
  have hy' : isScaledEmbedding (i.comp (algebraMap L L')) (thetaConstant M τ) y := by
    obtain ⟨κ, hκ⟩ := hy
    exact ⟨κ, by rw [hκ]; rfl⟩
  obtain ⟨L'', _, _, _, i'', hRewrite, hPhiEq, y'', κ, hi'', hiSpec, hκ, hy0, hrel, hΔ, hW⟩ :=
    hA 𝒞 g M (G (g + M)) hTLeH hsize τ hτ hExistsNe L (i.comp (algebraMap L L')) y hy'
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
  have hRankLe : finrank ℚ L'' ≤ F (G (g + M)) * d := by
    rw [hRankMul, mul_comm (F (G (g + M)))]
    exact Nat.mul_le_mul_left _ hiSpec
  have hyCompNe : y ∘ hRewrite ≠ 0 := by
    intro h
    apply hy0
    funext a
    have := congrFun h (hRewrite.symm a)
    simpa using this
  have hk : thetaFrameExponent g ≤ G (g + M) := hTLeH.1 ▸ hsize.k_one_le
  obtain ⟨h1, h2, h3⟩ := index_bounds_le_sum (G (g + M)) g (thetaFrameExponent g) hk
  have hB := hS 𝒞 g (g * thetaFrameExponent g - 2) b (G (g + M) + g + g * G (g + M) + 1)
    (fun _ => G (g + M)) (hsize.mono15 h1) hg0 h2 h3 (hbG.trans h1) hCSpec
    (F (G (g + M)) * d) n h1 L L'' hRankLe (y ∘ hRewrite) y'' hrel hΔ hyCompNe
  rw [logHeight_comp_equiv] at hB
  beta_reduce at hB
  rw [← hd, ← hw₁] at hB
  set K : ℝ := (C (G (g + M) + g + g * G (g + M) + 1) (F (G (g + M)) * d) n : ℝ) with hK
  have hHeightDef : relativeLogHeight3 L w₁ = logHeight w₁ / finrank L L'' := rfl
  have key : (g : ℝ) * relativeLogHeight3 L w₁ =
      d * ((g : ℝ) * logHeight w₁ / finrank ℚ L'') := by
    have hRankPos : (0 : ℝ) < finrank L L'' := by exact_mod_cast Module.finrank_pos
    rw [hHeightDef, hRankMul]
    push_cast
    field_simp
  rw [← hHeightEq, key]
  change _ ≤ _ + ((d * C (G (g + M) + g + g * G (g + M) + 1) (F (G (g + M)) * d) n : ℕ) : ℝ)
  push_cast
  rw [← hK]
  have hB' := mul_le_mul_of_nonneg_left hB hdPos.le
  have hScaledBound : (d : ℝ) * ((((g * thetaFrameExponent g - 2 : ℕ) : ℝ) + 1 / (n + 1 : ℝ)) * logHeight y / d +
      ((g : ℝ) * (Real.log |(discr L : ℝ)| / d) + K)) =
      (((g * thetaFrameExponent g - 2 : ℕ) : ℝ) + 1 / (n + 1 : ℝ)) * logHeight y +
        g * Real.log |(discr L : ℝ)| + d * K := by
    field_simp
    ring
  rw [hScaledBound, cast_mul_thetaFrameExponent_sub g hg] at hB'
  linarith

end ArithmeticCore.AbelianHeights2
