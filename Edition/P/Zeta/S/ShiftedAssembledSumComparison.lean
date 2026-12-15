/- Reading edition
Proves an inverse-power asymptotic bound comparing two transferred three-term gathered
sums, one using the original variables and one using a modularly shifted assembled
variable with an auxiliary family.
-/

module

public import P.Zeta.G.GatherConcentrationEstimates
public import P.Zeta.N.NondegenerateFiniteExtension
public import P.Zeta.T.TranslatedNegativeLiftComparison
public import P.Zeta.N.NegativeLiftProfileComparison
public import P.Zeta.P.PairedLiftProfileComparison
public import P.Zeta.N.NegatedLiftAndGatherComparison

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.AssembledProfileSwap
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem transfer_shifted_assembled_bound : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r e : ℕ) (s₀ s₁ : GaloisWeightFamily L) (b : ι → GaloisWeightFamily L)
      (X : SampleDomain → ResidueVector E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : SampleDomain → ResidueVector E.w.D (E.P ^ e))
      (H : SampleDomain → ResidueVector E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → SampleDomain → ResidueVector E.w.D (E.P ^ e)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → r ≤ e → (∀ τ j μ, s₀ τ j μ ≤ s₁ τ j μ) →
      E.SizeParams m s₀ (E.P ^ e) → E.SizeParams m s₀ (E.P ^ e * E.Υ ^ 2) → E.SizeParams m s₁ (E.P ^ e * E.Υ ^ 2) →
      E.SizeParams m s₁ (E.P ^ e * E.Υ ^ 4) → (∀ z, E.SizeParams m (b z) (E.P ^ e)) →
      E.liftStable m r (E.Z ^ k')⁻¹ s₀ → E.liftStable m r (E.Z ^ k')⁻¹ s₁ → (∀ z, E.liftStable m r (E.Z ^ k')⁻¹ (b z)) →
      E.AdmissibleModulus m r (E.P ^ e) → E.AdmissibleModulus m r (E.P ^ e * E.Υ ^ 4) →
      Uniform2 (fun ω => (X ω, Y ω, H ω, fun z => T z ω)) →
      dist (E.S.reduce2 (E.ℛ.evalOrZero s₁ _ (E.addLiftedResidues X Y) ⊞₂ E.ℛ.evalOrZero s₀ _ Y ⊞₂ E.combinedOutput b (fun _ => E.P ^ e) T))
          (E.S.reduce2 (E.ℛ.evalOrZero s₁ _ (E.addLiftedResidues (E.liftWithHighMod r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂ E.ℛ.evalOrZero s₀ _ X ⊞₂
        E.combinedOutput b (fun _ => E.P ^ e) T)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨leftIndex, c1, h1⟩ := ProfileTranslationEstimates.translated_neg_lift_comparison_le (L := L) κ (k + 1)
  obtain ⟨rightIndex, c2, h2⟩ := ProfileTranslationEstimates.neg_lift_profile_comparison_le (L := L) κ (k + 1)
  obtain ⟨lowerIndex, lowerConst, h3⟩ := ProfileTranslationEstimates.paired_lift_profile_comparison_le (L := L) κ (k + 1)
  obtain ⟨firstTermIndex, firstTermConst, h4⟩ := ProfileTranslationEstimates.dist_transformed_negated_gathers_le (L := L) κ (k + 1)
  refine ⟨max (max leftIndex rightIndex) (max lowerIndex firstTermIndex), max (max c1 c2) (max lowerConst firstTermConst), ?_⟩
  intro E hE ι _ _ m r e s₀ s₁ b X Y H T hι hr hTailBound hs hAux hDet hf1 hOneLeF hfb hRBound hR1 hRb hS hS' hU
  have hZPos : 0 < E.Z := by linarith [E.hundred_le]
  have hOneLeZ : (1 : ℝ) ≤ E.Z := by linarith [E.hundred_le]
  have hRAux : ∀ {j : ℕ}, j ≤ max (max leftIndex rightIndex) (max lowerIndex firstTermIndex) → ∀ {a : GaloisWeightFamily L},
      E.liftStable m r (E.Z ^ (max (max leftIndex rightIndex) (max lowerIndex firstTermIndex)))⁻¹ a → E.liftStable m r (E.Z ^ j)⁻¹ a :=
    fun hj _ ha => ZeroDensityData2.liftStable.mono le_rfl le_rfl
      (inv_anti₀ (pow_pos hZPos _) (pow_le_pow_right₀ hOneLeZ hj)) ha
  obtain ⟨H', hU'⟩ := ProfileTranslationEstimates.exists_nondegenerate_pair_extension (Θ := ResidueVector E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) _ hU
  have e1 := h1 E (hE.mono (by simp)) m r e s₀ s₁ b X Y H H' T hι hr hTailBound hs hAux hDet hf1 hOneLeF hfb (hRAux (by simp) hRBound) (hRAux (by simp) hR1)
    (fun z => hRAux (by simp) (hRb z)) hS hS' hU'
  have e2 := h2 E (hE.mono (by simp)) m r e s₀ s₁ b X Y H H' T hι hr hTailBound hs hAux hDet hf1 hOneLeF hfb (hRAux (by simp) hRBound) (hRAux (by simp) hR1)
    (fun z => hRAux (by simp) (hRb z)) hS hS' hU'
  have hLowerEstimate := h3 E (hE.mono (by simp)) m r e s₀ s₁ b X Y H H' T hι hr hTailBound hs hAux hDet hf1 hOneLeF hfb (hRAux (by simp) hRBound) (hRAux (by simp) hR1)
    (fun z => hRAux (by simp) (hRb z)) hS hS' hU'
  have hFirstTermEstimate := h4 E (hE.mono (by simp)) m r e s₀ s₁ b X Y H H' T hι hr hTailBound hs hAux hDet hf1 hOneLeF hfb (hRAux (by simp) hRBound) (hRAux (by simp) hR1)
    (fun z => hRAux (by simp) (hRb z)) hS hS' hU'
  have hFourInvZSuccLe : 4 * (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    rw [pow_succ, mul_inv]
    have h4 : 4 * E.Z⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hZPos]
      linarith [E.hundred_le]
    have hk : 0 ≤ (E.Z ^ k)⁻¹ := inv_nonneg.mpr (pow_nonneg hZPos.le _)
    nlinarith
  have t1 := (dist_triangle4 _ _ _ _).trans (add_le_add (add_le_add e1 e2) hLowerEstimate)
  have t2 := (dist_triangle _ _ _).trans (add_le_add t1 hFirstTermEstimate)
  refine t2.trans ?_
  linarith

end ZetaTheory.ZeroDensityData2.AssembledProfileSwap

end
