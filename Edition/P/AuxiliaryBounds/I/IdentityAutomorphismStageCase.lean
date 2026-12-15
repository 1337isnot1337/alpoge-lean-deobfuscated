/- Reading edition
Proves N times 2xT plus 1 is at most T to the sixth under size bounds, and treats the
stage statement when the chosen automorphism is the identity.
-/

module
public import P.AuxiliaryBounds.P.PrimeStageContextStructure
public import P.AuxiliaryBounds.P.PrimeCountingCardinalityBounds
public import P.AuxiliaryBounds.W.WeightedRowMixturesInFixedPolar
public import P.AuxiliaryBounds.I.InfiniteDepthScalingInequalities

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.LowerBound.StabilizerCover
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem mul_two_mul_add_one_le_pow_six {T x N : ℝ} (hT : 100 ≤ T) (hx0 : 0 ≤ x) (hx : x ^ 2 ≤ T) (hNPos7 : 0 ≤ N)
    (hN : N ≤ T ^ 4 / 2) : N * (2 * x * T + 1) ≤ T ^ 6 := by
  have hXLeTDivTen : x ≤ T / 10 := by nlinarith
  have h1 : 0 ≤ 2 * x * T + 1 := by positivity
  have hTFourthNonneg : 0 ≤ T ^ 4 := by positivity
  calc N * (2 * x * T + 1) ≤ T ^ 4 / 2 * (2 * x * T + 1) := mul_le_mul_of_nonneg_right hN h1
    _ ≤ T ^ 4 / 2 * (2 * (T / 10) * T + 1) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity); nlinarith
    _ ≤ T ^ 6 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hT 2]

open Classical in
theorem identity_automorphism_case : ∀ c₂ cF : ℕ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : Setup2 L) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA tA : κ → ℕ) (S : κ → RectangleRepresentation g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.VanishingWeightsFamily sc (q α) (fun τ' => (twoConjugateRectangles σ (g.intervalRect (iA α) (tA α)) (S α) τ').toBoundedStep))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, SampleDomain → ResidueVector w.D (q α)) (V : ∀ α, SampleDomain → Θ α) (Ps : Finset (Place2 L)) (s : κ → Place2 L → ℝ),
      SphereCapInput w c sc g σ iA tA S q X V Ps s → σ = 1 →
    ∀ U : PrimeStageContext w c c₂ cF sc g σ iA tA S q J X V Ps, letI := U.lv.modulusNeZero;
      norm2 (U.lv.Λ.point2 U.lv.copyPoints) ^ 2 ≤ sc.T ^ 6 := by
  intro c₂ cF
  refine ⟨0, fun c _ w sc g σ κ _ _ iA tA S q _ J Θ _ _ _ X V Ps s hyp _ U => ?_⟩
  letI := U.lv.modulusNeZero
  have hU : Uniform2 (fun o γ => U.lv.copyPoints γ o) :=
    Uniform2.of_pair_left (E := fun o γ => U.lv.copyPoints γ o) (E' := fun o α => V α o) U.lv.nondegenerate
  obtain ⟨hPolar, hI⟩ := nondegenerate_family_iff.mp hU
  have hPartPolarAndFixed : ∀ γ, InFixedPolar (U.lv.Λ.part γ (U.lv.copyPoints γ)) ∧ Invariant2 (U.lv.copyPoints γ) (U.lv.Λ.part γ (U.lv.copyPoints γ)) :=
    fun γ => ⟨U.lv.Λ.outputNode γ _ (hPolar γ), U.lv.Λ.fix γ _ (hPolar γ)⟩
  have hsum : norm2 (U.lv.Λ.point2 U.lv.copyPoints) ^ 2 = ∑ γ, norm2 (U.lv.Λ.part γ (U.lv.copyPoints γ)) ^ 2 :=
    (ZeroEstimates.Field.Quantitative2.splitPowerCoordinates (h := w.toLocalExpansionData) hI hPartPolarAndFixed hPartPolarAndFixed).2.1
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hDTenthLeT : w.supportedSet ^ 10 ≤ sc.T := hyp.hGood14.2.2.2
  have hHundredLeD : (100 : ℝ) ≤ w.supportedSet := w.reduction8.hundred
  have hCardDLeBoxBound : (Fintype.card w.D : ℝ) ≤ w.supportedSet := w.reduction8.filtrationScore_le_genericInner
  have hCardDNonneg : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have hOneLeD : (1 : ℝ) ≤ w.supportedSet := by linarith
  have hCardDFourthLeT : ((Fintype.card w.D : ℝ) ^ 2) ^ 2 ≤ sc.T := by
    calc ((Fintype.card w.D : ℝ) ^ 2) ^ 2 = (Fintype.card w.D : ℝ) ^ 4 := by ring
      _ ≤ w.supportedSet ^ 4 := pow_le_pow_left₀ hCardDNonneg hCardDLeBoxBound 4
      _ ≤ w.supportedSet ^ 10 := pow_le_pow_right₀ hOneLeD (by norm_num)
      _ ≤ sc.T := hDTenthLeT
  have hTenPowTwentyLeT : (10 : ℝ) ^ 20 ≤ sc.T := by
    calc (10 : ℝ) ^ 20 = 100 ^ 10 := by norm_num
      _ ≤ w.supportedSet ^ 10 := pow_le_pow_left₀ (by norm_num) hHundredLeD 10
      _ ≤ sc.T := hDTenthLeT
  have hFinrankLeTenthRoot : (Module.finrank ℚ L : ℝ) ≤ sc.T ^ ((1 : ℝ) / 10) := by
    have hDNonneg : (0 : ℝ) ≤ w.supportedSet := by linarith
    have h1 : w.supportedSet = (w.supportedSet ^ 10) ^ ((1 : ℝ) / 10) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hDNonneg]; norm_num
    have hD : (Fintype.card w.D : ℝ) = Module.finrank ℚ L := by exact_mod_cast w.card_index_eq_finrank2
    rw [← hD]
    calc (Fintype.card w.D : ℝ) ≤ w.supportedSet := hCardDLeBoxBound
      _ = (w.supportedSet ^ 10) ^ ((1 : ℝ) / 10) := h1
      _ ≤ sc.T ^ ((1 : ℝ) / 10) := Real.rpow_le_rpow (by positivity) hDTenthLeT (by norm_num)
  have hcard := hyp.card_indexType_le_T_pow_four hTenPowTwentyLeT hFinrankLeTenthRoot (InfiniteDepthScaling.n_le_T2 sc)
  have hn : U.sc₂.n = sc.n := U.inner.1.2.1
  have hY : U.sc₂.Y = sc.Y := U.inner.1.2.2.2.1
  have hPartNormSqBound : ∀ γ, norm2 (U.lv.Λ.part γ (U.lv.copyPoints γ)) ^ 2 ≤
      2 * (Fintype.card w.D : ℝ) ^ 2 * sc.T + 1 := by
    intro γ
    have h := U.lv.Λ.norm_sq_eq_weighted_step_sum γ _ (hPolar γ)
    rw [hn, hY] at h
    have hnl : (sc.n : ℝ) * Real.log sc.Y ≤ sc.T := sc.depthBound2
    have hTwoCardDSqNonneg : (0 : ℝ) ≤ 2 * (Fintype.card w.D : ℝ) ^ 2 := by positivity
    calc _ ≤ 2 * (Fintype.card w.D : ℝ) ^ 2 * sc.n * Real.log sc.Y + 1 := h
      _ = 2 * (Fintype.card w.D : ℝ) ^ 2 * ((sc.n : ℝ) * Real.log sc.Y) + 1 := by ring
      _ ≤ 2 * (Fintype.card w.D : ℝ) ^ 2 * sc.T + 1 := by
        gcongr
  rw [hsum]
  calc ∑ γ, norm2 (U.lv.Λ.part γ (U.lv.copyPoints γ)) ^ 2
      ≤ ∑ term2 : CopyIndex2 κ Ps sc.n, (2 * (Fintype.card w.D : ℝ) ^ 2 * sc.T + 1) :=
        Finset.sum_le_sum fun γ _ => hPartNormSqBound γ
    _ = (Fintype.card (CopyIndex2 κ Ps sc.n) : ℝ) * (2 * (Fintype.card w.D : ℝ) ^ 2 * sc.T + 1) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ sc.T ^ 6 := mul_two_mul_add_one_le_pow_six hHundredLeT (by positivity) hCardDFourthLeT (Nat.cast_nonneg _) hcard

end ZeroEstimates.Field.Quantitative2.LowerBound.StabilizerCover
