/- Reading edition
Proves computability of the theta frame exponent and of an amplified size combining
several computable bound functions, then assembles these into computable level and
constant functions satisfying the target bound statement.
-/

module
public import P.AbelianHeights.M.MarkedChartSystemComputableBounds

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial NumberField Height Module

private lemma Cone.HasComplexityAtMost.mono' {𝒞 : Cone} {s N : ℕ} (h : 𝒞.HasComplexityAtMost s) (hsN : s ≤ N) :
    𝒞.HasComplexityAtMost N := by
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

private lemma cast_mul_theta_frame_exponent_sub_two (g : ℕ) (hg : 2 ≤ g) :
    ((g * thetaFrameExponent g - 2 : ℕ) : ℝ) = (g : ℝ) * thetaFrameExponent g - 2 := by
  have h2 : 2 ≤ g * thetaFrameExponent g := by
    have : 1 ≤ thetaFrameExponent g := by unfold thetaFrameExponent; omega
    nlinarith
  push_cast [h2]
  ring

private lemma thetaFrameExponent_computable : Computable thetaFrameExponent := by
  have h : Primrec (fun g : ℕ => g * (g + 1) / 2 + 1 + 2 * (g + 1)) :=
    Primrec.nat_add.comp
      (Primrec.nat_add.comp
        (Primrec.nat_div.comp (Primrec.nat_mul.comp Primrec.id Primrec.succ) (Primrec.const 2))
        (Primrec.const 1))
      (Primrec.nat_mul.comp (Primrec.const 2) Primrec.succ)
  exact h.to_comp

private def combinedPrimeThreshold (s b : ℕ → ℕ → ℕ) (p₀ : ℕ → ℕ → ℕ → ℕ) (F : ℕ → ℕ) (g M d : ℕ) : ℕ :=
  s g M + g + (g * thetaFrameExponent g - 2) + b g M + p₀ g M (F (s g M) * d)

private lemma le_sum_five (A B E P Q : ℕ) :
    A ≤ A + B + E + P + Q ∧ B ≤ A + B + E + P + Q ∧ E ≤ A + B + E + P + Q ∧
      P ≤ A + B + E + P + Q ∧ Q ≤ A + B + E + P + Q := by
  omega

private lemma amplifiedSize_computable {s b : ℕ → ℕ → ℕ} {p₀ : ℕ → ℕ → ℕ → ℕ} {F : ℕ → ℕ}
    (hs : Computable₂ s) (hb : Computable₂ b)
    (hp₀ : Computable (fun x : ℕ × ℕ × ℕ => p₀ x.1 x.2.1 x.2.2)) (hF : Computable F)
    {α : Type} [Primcodable α] {g M d : α → ℕ} (hg : Computable g) (hM : Computable M)
    (hd : Computable d) :
    Computable (fun a => combinedPrimeThreshold s b p₀ F (g a) (M a) (d a)) := by
  have hAddComp : Computable₂ ((· + ·) : ℕ → ℕ → ℕ) := Primrec.nat_add.to_comp
  have hmul : Computable₂ ((· * ·) : ℕ → ℕ → ℕ) := Primrec.nat_mul.to_comp
  have hsub : Computable₂ ((· - ·) : ℕ → ℕ → ℕ) := Primrec.nat_sub.to_comp
  have hsg : Computable (fun a => s (g a) (M a)) := hs.comp hg hM
  have hD : Computable (fun a => F (s (g a) (M a)) * d a) := hmul.comp (hF.comp hsg) hd
  have hp : Computable (fun a => p₀ (g a) (M a) (F (s (g a) (M a)) * d a)) :=
    hp₀.comp (hg.pair (hM.pair hD))
  have he : Computable (fun a => g a * thetaFrameExponent (g a) - 2) :=
    hsub.comp (hmul.comp hg (thetaFrameExponent_computable.comp hg)) (Computable.const 2)
  exact hAddComp.comp (hAddComp.comp (hAddComp.comp (hAddComp.comp hsg hg) he) (hb.comp hg hM)) hp

theorem computable_bound_assembly2 : RationalFunctionBoundFromInputs := by
  rintro ⟨M₀, s, b, p₀, hMZero, hs, hb, hp₀, hθ⟩ ⟨hSData, hCs, hS⟩ ⟨F, hF, hA⟩ hR
  refine ⟨M₀, fun g n M d => d * hSData (combinedPrimeThreshold s b p₀ F g M d) (F (s g M) * d) n, hMZero, ?_, ?_⟩
  · have hg : Computable (fun x : ℕ × ℕ × ℕ × ℕ => x.1) := Computable.fst
    have hn : Computable (fun x : ℕ × ℕ × ℕ × ℕ => x.2.1) := Computable.fst.comp Computable.snd
    have hM : Computable (fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.1) :=
      Computable.fst.comp (Computable.snd.comp Computable.snd)
    have hd : Computable (fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.2) :=
      Computable.snd.comp (Computable.snd.comp Computable.snd)
    have hmul : Computable₂ ((· * ·) : ℕ → ℕ → ℕ) := Primrec.nat_mul.to_comp
    have hN := amplifiedSize_computable hs hb hp₀ hF hg hM hd
    have hD : Computable (fun x : ℕ × ℕ × ℕ × ℕ => F (s x.1 x.2.2.1) * x.2.2.2) :=
      hmul.comp (hF.comp (hs.comp hg hM)) hd
    exact hmul.comp hd (hCs.comp (hN.pair (hD.pair hn)))
  intro g hg
  obtain ⟨hpos, hTheta⟩ := hθ g hg
  refine ⟨hpos, fun M hM hdvd n => ?_⟩
  obtain ⟨𝒞, hCMem, hsize, hCSpec⟩ := hTheta M hM hdvd
  have hg0 : 0 < g := by omega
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
    hA 𝒞 g M (s g M) hCMem hsize τ hτ hExistsNe L (i.comp (algebraMap L L')) y hy'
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
  have hFinrankLe : finrank ℚ L'' ≤ F (s g M) * d := by
    rw [hRankMul, mul_comm (F (s g M))]
    exact Nat.mul_le_mul_left _ hiSpec
  have hyCompNe : y ∘ hRewrite ≠ 0 := by
    intro h
    apply hy0
    funext a
    have := congrFun h (hRewrite.symm a)
    simpa using this
  obtain ⟨h1, h2, h3, h4, h5⟩ := le_sum_five (s g M) g (g * thetaFrameExponent g - 2) (b g M)
    (p₀ g M (F (s g M) * d))
  have hB := hS 𝒞 g (g * thetaFrameExponent g - 2) (b g M) (combinedPrimeThreshold s b p₀ F g M d) (p₀ g M)
    (hsize.mono' h1) hg0 h2 h3 h4 hCSpec (F (s g M) * d) n h5 L L'' hFinrankLe (y ∘ hRewrite) y'' hrel hΔ hyCompNe
  rw [logHeight_comp_equiv] at hB
  beta_reduce at hB
  rw [← hd, ← hw₁] at hB
  set K : ℝ := (hSData (combinedPrimeThreshold s b p₀ F g M d) (F (s g M) * d) n : ℝ) with hK
  have hHeightDef : relativeLogHeight3 L w₁ = logHeight w₁ / finrank L L'' := rfl
  have key : (g : ℝ) * relativeLogHeight3 L w₁ =
      d * ((g : ℝ) * logHeight w₁ / finrank ℚ L'') := by
    have hRankPos : (0 : ℝ) < finrank L L'' := by exact_mod_cast Module.finrank_pos
    rw [hHeightDef, hRankMul]
    push_cast
    field_simp
  rw [← hHeightEq, key]
  change _ ≤ _ + ((d * hSData (combinedPrimeThreshold s b p₀ F g M d) (F (s g M) * d) n : ℕ) : ℝ)
  push_cast
  rw [← hK]
  have hB' := mul_le_mul_of_nonneg_left hB hdPos.le
  have hScaledBound : (d : ℝ) * ((((g * thetaFrameExponent g - 2 : ℕ) : ℝ) + 1 / (n + 1 : ℝ)) * logHeight y / d +
      ((g : ℝ) * (Real.log |(discr L : ℝ)| / d) + K)) =
      (((g * thetaFrameExponent g - 2 : ℕ) : ℝ) + 1 / (n + 1 : ℝ)) * logHeight y +
        g * Real.log |(discr L : ℝ)| + d * K := by
    field_simp
    ring
  rw [hScaledBound, cast_mul_theta_frame_exponent_sub_two g hg] at hB'
  linarith

end ArithmeticCore.AbelianHeights2
