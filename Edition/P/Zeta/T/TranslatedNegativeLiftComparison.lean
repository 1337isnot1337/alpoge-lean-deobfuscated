/- Reading edition
Establishes an inverse-power comparison bound for transferred box sums involving ordered
profiles and a lift of −X translated by the sum of X and Y.
-/

module
public import P.Zeta.G.GatherConcentrationEstimates
public import P.Zeta.R.ReductionCompatibility
public import P.Zeta.F.FlatConeSumSplitting
public import P.Zeta.O.OptionIndexedFamilies
public import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.ProfileTranslationEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem translated_neg_lift_comparison_le : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r e : ℕ) (s₀ s₁ : GaloisWeightFamily L) (b : ι → GaloisWeightFamily L)
      (X : SampleDomain → ResidueVector E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : SampleDomain → ResidueVector E.w.D (E.P ^ e))
      (H H' : SampleDomain → ResidueVector E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → SampleDomain → ResidueVector E.w.D (E.P ^ e)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → r ≤ e → (∀ τ j μ, s₀ τ j μ ≤ s₁ τ j μ) →
      E.SizeParams m s₀ (E.P ^ e) → E.SizeParams m s₀ (E.P ^ e * E.Υ ^ 2) → E.SizeParams m s₁ (E.P ^ e * E.Υ ^ 2) →
      E.SizeParams m s₁ (E.P ^ e * E.Υ ^ 4) → (∀ z, E.SizeParams m (b z) (E.P ^ e)) →
      E.liftStable m r (E.Z ^ k')⁻¹ s₀ → E.liftStable m r (E.Z ^ k')⁻¹ s₁ → (∀ z, E.liftStable m r (E.Z ^ k')⁻¹ (b z)) →
      E.AdmissibleModulus m r (E.P ^ e) → E.AdmissibleModulus m r (E.P ^ e * E.Υ ^ 4) →
      Uniform2 (fun ω => ((X ω, Y ω, H ω, fun z => T z ω), H' ω)) →
      dist (E.S.reduce2 (E.ℛ.evalOrZero s₁ _ (E.addLiftedResidues X Y) ⊞₂ E.ℛ.evalOrZero s₀ _ Y ⊞₂ E.combinedOutput b (fun _ => E.P ^ e) T))
          (E.S.reduce2 (E.ℛ.evalOrZero s₁ _ (E.addLiftedResidues X Y) ⊞₂ E.ℛ.evalOrZero s₀ _ (E.addLiftedResidues (E.liftWithHighMod r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) (E.addLiftedResidues X Y)) ⊞₂ E.combinedOutput b (fun _ => E.P ^ e) T)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', c, hM⟩ := dist_mapRefl_gatheredSum_of_agree (L := L) (κ + 2) k
  refine ⟨k', c, fun E hE ι _ _ m r e s₀ s₁ b X Y H H' T hι hr hTailBound hs hSizeBase hSizeAux hf1 hFactorAux hfb hRBound hR1 hRb hS0 hSFour hU => ?_⟩
  have : NeZero E.P := ⟨E.p.1.P.prop.ne_zero⟩
  have hS2 : E.AdmissibleModulus m r (E.P ^ e * E.Υ ^ 2) := ReductionCompat2.approx_sq_of_zero_and_four hS0 hSFour
  have hSizeParamsBase : E.SizeParams m s₀ (E.P ^ e * E.Υ ^ 4) := ReductionCompat2.size_params_mod_change hSizeBase hFactorAux
  have hres : E.upper_companion r (E.addLiftedResidues (E.liftWithHighMod r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) (E.addLiftedResidues X Y)) =
      E.upper_companion r Y := ReductionCompat2.reduce_correction_cancel E hTailBound (Dvd.intro _ rfl) (Dvd.intro _ rfl) X Y H'
  have hD : E.w.W.IsDense := E.w.toLocalExpansionData.isDense
  let a : Option (Option ι) → GaloisWeightFamily L := fun i => match i with
    | none => s₁ | some none => s₀ | some (some z) => b z
  let q := ReductionCompat2.optionModulus2 (ι := ι) (E.P ^ e * E.Υ ^ 2) (E.P ^ e) (E.P ^ e)
  let q' := ReductionCompat2.optionModulus2 (ι := ι) (E.P ^ e * E.Υ ^ 2) (E.P ^ e * E.Υ ^ 4) (E.P ^ e)
  let copyFamily : ∀ i, SampleDomain → ResidueVector E.w.D (q i) := ReductionCompat2.optionFamily (E.addLiftedResidues X Y) Y T
  let copyFamilyPrime : ∀ i, SampleDomain → ResidueVector E.w.D (q' i) := ReductionCompat2.optionFamily (E.addLiftedResidues X Y)
    (E.addLiftedResidues (E.liftWithHighMod r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) (E.addLiftedResidues X Y)) T
  have hFamilySpec : E.jointlyNondegenerate copyFamily :=
    ReductionCompat2.nondegenerate_optionFamily _ _ _ (ReductionCompat2.nondegenerate_shift_triple E X Y H H' T hU)
  have hJ' : E.jointlyNondegenerate copyFamilyPrime :=
    ReductionCompat2.nondegenerate_optionFamily _ _ _ (ReductionCompat2.nondegenerate_corrected_triple E r e hTailBound X Y H H' T hU)
  have hSizeParamsQ : ∀ i, E.SizeParams m (a i) (q i) := by
    intro i; rcases i with _ | _ | z
    exacts [hf1, hSizeBase, hfb z]
  have hSizeParamsQPrime : ∀ i, E.SizeParams m (a i) (q' i) := by
    intro i; rcases i with _ | _ | z
    exacts [hf1, hSizeParamsBase, hfb z]
  have reg : ∀ {qq : Option (Option ι) → ℕ} [∀ i, NeZero (qq i)] (pointMaps : ∀ i, SampleDomain → ResidueVector E.w.D (qq i)),
      E.jointlyNondegenerate pointMaps → (∀ i, E.SizeParams m (a i) (qq i)) →
      E.combinedOutput a qq pointMaps = E.ℛ.evalOrZero (a none) (qq none) (pointMaps none) ⊞₂ E.ℛ.evalOrZero (a (some none)) (qq (some none)) (pointMaps (some none)) ⊞₂
        coneSum Finset.univ fun z => E.ℛ.evalOrZero (a (some (some z))) (qq (some (some z))) (pointMaps (some (some z))) := by
    intro qq _ pointMaps hX hF
    have hX' := nondegenerate_family_iff.1 hX
    have hx : ∀ i, InFixedPolar (E.ℛ.evalOrZero (a i) (qq i) (pointMaps i)) ∧ Invariant2 (pointMaps i) (E.ℛ.evalOrZero (a i) (qq i) (pointMaps i)) := by
      intro i
      have hT : ShiftChainCondition E.w E.sc E.depth6 E.B m (a i) :=
        ⟨(hF i).1, (hF i).2.1, E.g, E.width_params_exist, E.hAdmit, (hF i).2.2.2.1⟩
      exact ⟨E.ℛ.outputNode (pointMaps i) hT (hF i).2.2.2.2 (hX'.1 i), E.ℛ.fix (pointMaps i) hT (hF i).2.2.2.2 (hX'.1 i)⟩
    obtain ⟨𝒦, hKSpec, hmem, -⟩ := exists_flatSubcone_of_indep hX'.2 hx
    exact ReductionCompat2.sum_option_option_eq_box_split hKSpec _ hmem
  have e1 := reg copyFamily hFamilySpec hSizeParamsQ
  have e2 := reg copyFamilyPrime hJ' hSizeParamsQPrime
  have hHundredLeZ : (100 : ℝ) ≤ E.Z := E.hundred_le
  have hcard : (Fintype.card (Option (Option ι)) : ℝ) ≤ E.Z ^ (κ + 2) := by
    simp only [Fintype.card_option]
    push_cast
    have h1 : (1 : ℝ) ≤ E.Z ^ κ := one_le_pow₀ (by linarith)
    rw [pow_add]
    have h2 : (10000 : ℝ) ≤ E.Z ^ 2 := by nlinarith
    have h3 : (10000 : ℝ) * E.Z ^ κ ≤ E.Z ^ κ * E.Z ^ 2 := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left h2 (by linarith)
    linarith
  have hpr : ∀ i, prob (fun o => E.upper_companion r (copyFamily i) o ≠ E.upper_companion r (copyFamilyPrime i) o) ≤ E.sc.τ / 8 := by
    intro i
    have h0 : prob (fun o => E.upper_companion r (copyFamily i) o ≠ E.upper_companion r (copyFamilyPrime i) o) = 0 := by
      rcases i with _ | _ | z
      · show prob (fun o => E.upper_companion r (E.addLiftedResidues X Y) o ≠ E.upper_companion r (E.addLiftedResidues X Y) o) = 0
        simp [prob]
      · show prob (fun o => E.upper_companion r Y o ≠
          E.upper_companion r (E.addLiftedResidues (E.liftWithHighMod r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) (E.addLiftedResidues X Y)) o) = 0
        rw [hres]
        simp [prob]
      · show prob (fun o => E.upper_companion r (T z) o ≠ E.upper_companion r (T z) o) = 0
        simp [prob]
    rw [h0]
    have := E.sc.tauPos
    linarith
  have hQCondition : ∀ i, E.AdmissibleModulus m r (q i) := by
    intro i; rcases i with _ | _ | z
    exacts [hS2, hS0, hS0]
  have hQPrimeCondition : ∀ i, E.AdmissibleModulus m r (q' i) := by
    intro i; rcases i with _ | _ | z
    exacts [hS2, hSFour, hS0]
  have hACondition : ∀ i, E.liftStable m r (E.Z ^ k')⁻¹ (a i) := by
    intro i; rcases i with _ | _ | z
    exacts [hR1, hRBound, hRb z]
  have key := hM E hE m r a q q' copyFamily copyFamilyPrime hcard hSizeParamsQ hSizeParamsQPrime hACondition hQCondition hQPrimeCondition hFamilySpec hJ' hpr
  rw [e1, e2] at key
  exact key

end ZetaTheory.ZeroDensityData2.ProfileTranslationEstimates

end
