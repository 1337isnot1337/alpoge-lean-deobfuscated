/- Reading edition
Bounds the theta frame exponent by (g+2)² and hence by any growth function evaluated at
g+M, then verifies the assembly step combining lifted growth functions with presentation
and cone inputs.
-/

module
public import P.AbelianHeights.Z.ZilberPinkPipelineStatements
public import P.AbelianHeights.E.ExplicitPrimeThresholdAssembly
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.CyclotomicSpecialization
open ArithmeticCore.V.Vojta

theorem thetaFrameExponent_le_sq (g : ℕ) : thetaFrameExponent g ≤ (g + 2) ^ 2 := by
  unfold thetaFrameExponent
  have h := Nat.div_le_self (g * (g + 1)) 2
  nlinarith

theorem thetaFrameExponent_le_growth {G : ℕ → ℕ} (hG : Good G) (g M : ℕ) : thetaFrameExponent g ≤ G (g + M) := by
  refine (thetaFrameExponent_le_sq g).trans ((Nat.pow_le_pow_left (by omega : g + 2 ≤ g + M + 2) 2).trans ?_)
  exact (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 _)

theorem is_bounded_mono3 {𝒞 : Cone} {s s' : ℕ} (hs : s ≤ s') (h : 𝒞.HasComplexityAtMost s) : 𝒞.HasComplexityAtMost s' := by
  obtain ⟨coneGenerators, q, hI, hc, hInvGen, hq, hθ, hη, hΦ, hA, hwt, hk, hW, hΔ, hVPrimeSq⟩ := h
  have hz : ((s : ℤ)) ≤ s' := by exact_mod_cast hs
  refine ⟨coneGenerators, q, hI, hc.trans hs, fun G hG => ⟨(hInvGen G hG).1.trans hs, fun a => ((hInvGen G hG).2 a).trans hz⟩,
    fun y => ⟨(hq y).1, (hq y).2.1, (hq y).2.2.1.trans hs, fun k => ⟨((hq y).2.2.2 k).1.trans hs,
      fun a => (((hq y).2.2.2 k).2 a).trans hz⟩⟩, hθ.trans hs, hη.trans hs, hΦ.trans hs, hA.trans hs,
    fun y => (hwt y).trans hs, hk.trans hs, fun f => ⟨(hW f).1.trans hs, fun a => ((hW f).2 a).trans hz⟩,
    fun α => ⟨(hΔ α).1.trans hs, fun a => ((hΔ α).2 a).trans hz⟩,
    fun α i => ⟨(hVPrimeSq α i).1.trans hs, fun a => ((hVPrimeSq α i).2 a).trans hz⟩⟩

theorem assembly_step_holds : AssemblyStep := by
  intro hComposition M₁ M₂ G G' hGG' hL hR hFun hpres hcone hSection g hg
  have hGrowth : Good G := hGG'.1
  refine ⟨Nat.mul_pos (hL g hg).1 (hR g).1, fun M hM hdvd => ?_⟩
  have hLeft : IsAdmissibleLevel g M := (hL g hg).2 M hM ((Dvd.intro _ rfl).trans hdvd)
  have hrel : allThetaRelationsBounded g M (G (g + M)) := (hR g).2 M hM ((Dvd.intro_left _ rfl).trans hdvd)
  have h0 : g + M ≤ G (g + M) := (Good.lowerTail hGrowth _).le
  have hRel := hFun g M (G (g + M)) hLeft h0 hrel
  obtain ⟨P, hP⟩ := hpres g M (G (G (g + M))) hLeft (h0.trans (Good.lowerTail hGrowth _).le) hRel
  obtain ⟨T, hT⟩ := hcone g M _ P hLeft hP
  obtain ⟨b, hb, hS⟩ := hSection g M _ T hLeft hT
  obtain ⟨𝒞, hθ, hsize, hS'⟩ := hComposition g M _ T _ b (G^[5] (g + M)) hT (Good.lowerTail hGrowth _).le hS
  have hSize16 : 𝒞.HasComplexityAtMost (2 ^ (G^[4] (g + M) + thetaFrameExponent g)) := hsize
  have hB : ∀ {i x : ℕ}, x ≤ G^[i] (g + M) → i ≤ 99 → x ≤ G' (g + M) := fun hx hi => hGG'.le hx hi
  have hf : thetaFrameExponent g ≤ G^[4] (g + M) := hGrowth.up (i := 1) (thetaFrameExponent_le_growth hGrowth g M) (by norm_num)
  have hsum : G^[4] (g + M) + thetaFrameExponent g ≤ G^[5] (g + M) := hGrowth.val_add_le le_rfl hf
  have hPowLe : 2 ^ (G^[4] (g + M) + thetaFrameExponent g) ≤ G^[6] (g + M) := hGrowth.two_pow_le_growth hsum
  have hsq : 2 ^ (G^[4] (g + M) + thetaFrameExponent g) * 2 ^ (G^[4] (g + M) + thetaFrameExponent g) ≤ G^[7] (g + M) :=
    hGrowth.val_prod_le_add hPowLe hPowLe
  have hb' : b ≤ G' (g + M) := hB (i := 5) hb (by norm_num)
  have hp : G^[5] (g + M) ≤ G' (g + M) := hB le_rfl (by norm_num)
  have hc := hB hsq (by norm_num)
  refine ⟨𝒞, hθ, is_bounded_mono3 (hB hPowLe (by norm_num)) hSize16, ?_⟩
  refine ArithmeticCore.AbelianHeights2.WittVectors2.formsExist_mono_bound (fun _ => ?_) (ArithmeticCore.AbelianHeights2.WittVectors2.explicit_threshold_family_holds 𝒞 g _ b (G' (g + M)) _ _
    hS' (ArithmeticCore.AbelianHeights2.WittVectors2.integralBound_of_isBounded hSize16) hb' (.inr (.inr (ArithmeticCore.AbelianHeights2.WittVectors2.lt_mul_thetaFrameExponent_sub_two (by omega)))))
  unfold ArithmeticCore.AbelianHeights2.WittVectors2.maxWithSum
  omega

end ArithmeticCore.AbelianHeights2.CyclotomicSpecialization
