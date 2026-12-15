/- Reading edition
Bounds a comparison involving ordered profiles evaluated at a lift of Y translated by X
and a separate lift of −X, with a common auxiliary family.
-/

module
public import P.Zeta.G.GatherConcentrationEstimates
public import P.Zeta.P.PairExtensionNondegeneracyLemmas

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.ProfileTranslationEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem paired_lift_profile_comparison_le : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r e : ℕ) (s₀ s₁ : GaloisWeightFamily L) (b : ι → GaloisWeightFamily L)
      (X : SampleDomain → ResidueVector E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : SampleDomain → ResidueVector E.w.D (E.P ^ e))
      (H H' : SampleDomain → ResidueVector E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → SampleDomain → ResidueVector E.w.D (E.P ^ e)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → r ≤ e → (∀ τ j μ, s₀ τ j μ ≤ s₁ τ j μ) →
      E.SizeParams m s₀ (E.P ^ e) → E.SizeParams m s₀ (E.P ^ e * E.Υ ^ 2) → E.SizeParams m s₁ (E.P ^ e * E.Υ ^ 2) →
      E.SizeParams m s₁ (E.P ^ e * E.Υ ^ 4) → (∀ z, E.SizeParams m (b z) (E.P ^ e)) →
      E.liftStable m r (E.Z ^ k')⁻¹ s₀ → E.liftStable m r (E.Z ^ k')⁻¹ s₁ → (∀ z, E.liftStable m r (E.Z ^ k')⁻¹ (b z)) →
      E.AdmissibleModulus m r (E.P ^ e) → E.AdmissibleModulus m r (E.P ^ e * E.Υ ^ 4) →
      Uniform2 (fun ω => ((X ω, Y ω, H ω, fun z => T z ω), H' ω)) →
      dist (E.S.reduce2 (E.ℛ.evalOrZero s₁ _ (E.addLiftedResidues X Y) ⊞₂ E.ℛ.evalOrZero s₀ _ (E.liftWithHighMod r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) ⊞₂ E.combinedOutput b (fun _ => E.P ^ e) T))
          (E.S.reduce2 (E.ℛ.evalOrZero s₁ _ (E.addLiftedResidues (E.liftWithHighMod r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂ E.ℛ.evalOrZero s₀ _ (E.liftWithHighMod r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) ⊞₂ E.combinedOutput b (fun _ => E.P ^ e) T)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', c, hkSpec⟩ := ZeroDensityData2.dist_mapRefl_gatheredSum_of_agree (L := L) (κ + 1) k
  refine ⟨k', c, fun E hE ι _ _ m r e s₀ s₁ b X Y H H' T hcard _ hTailBound _ hF0 _ hOneLeF hpAux hF hRBound hR1 hRb hS hS'
    hU => ?_⟩
  have hSizeS0 : E.SizeParams m s₀ (E.P ^ e * E.Υ ^ 4) := ⟨hF0.1, hF0.2.1, hF0.2.2.1, hF0.2.2.2.1, hpAux.2.2.2.2⟩
  have hS2 : E.AdmissibleModulus m r (E.P ^ e * E.Υ ^ 2) := PairExtension.admissible_modulus_mul_upsilon_sq E hS hS'
  have hJ1 := PairExtension.nondegenerate_extend_lift_family E hTailBound X Y H H' T hU
  have hJ2 := PairExtension.nondegenerate_extend_paired_family E hTailBound X Y H H' T hU
  have hSizeAll : ∀ i, E.SizeParams m (PairExtension.prependTwoProfiles s₁ s₀ b i)
      (PairExtension.prependTwoModuli (E.P ^ e * E.Υ ^ 2) (E.P ^ e * E.Υ ^ 4) (fun _ => E.P ^ e) i) := by
    rintro (_ | _ | z)
    · exact hOneLeF
    · exact hSizeS0
    · exact hF z
  have hSizeAll2 : ∀ i, E.SizeParams m (PairExtension.prependTwoProfiles s₁ s₀ b i)
      (PairExtension.prependTwoModuli (E.P ^ e * E.Υ ^ 4) (E.P ^ e * E.Υ ^ 4) (fun _ => E.P ^ e) i) := by
    rintro (_ | _ | z)
    · exact hpAux
    · exact hSizeS0
    · exact hF z
  rw [PairExtension.gather_pair_add_family_eq_extend E m s₁ s₀ b _ _ _ _ _ T hSizeAll hJ1, PairExtension.gather_pair_add_family_eq_extend E m s₁ s₀ b _ _ _ _ _ T hSizeAll2 hJ2]
  refine hkSpec E hE m r _ _ _ _ _ (PairExtension.card_le_pow_two_of_fixed_squares E hcard) hSizeAll hSizeAll2 ?_ ?_ ?_ hJ1 hJ2 ?_
  · rintro (_ | _ | z)
    · exact hR1
    · exact hRBound
    · exact hRb z
  · rintro (_ | _ | z)
    · exact hS2
    · exact hS'
    · exact hS
  · rintro (_ | _ | z)
    · exact hS'
    · exact hS'
    · exact hS
  · intro i
    have h0 : (fun o => E.upper_companion r (PairExtension.extendPoints (q := fun _ => E.P ^ e) (E.addLiftedResidues X Y)
        (E.liftWithHighMod r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) T i) o ≠
        E.upper_companion r (PairExtension.extendPoints (q := fun _ => E.P ^ e) (E.addLiftedResidues (E.liftWithHighMod r Y H (E.P ^ e * E.Υ ^ 4)) X)
        (E.liftWithHighMod r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) T i) o) = fun _ => False := by
      funext o
      simp only [PairExtension.reduce_mod_pow_extend_family E hTailBound X Y H H' T i o, ne_eq, not_true_eq_false]
    rw [h0]
    have hτ : 0 < E.sc.τ := E.sc.tauPos
    simp only [prob, Set.ofPred_false, measureReal_empty]
    linarith

end ZetaTheory.ZeroDensityData2.ProfileTranslationEstimates

end
