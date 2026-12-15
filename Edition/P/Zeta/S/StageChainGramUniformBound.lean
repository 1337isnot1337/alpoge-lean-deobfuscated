/- Reading edition
Establishes size-parameter conditions along stage chains, proves vanishing of the
stage-chain Gram pairing on empty index sets, and derives a uniform upper bound over
bounded-cardinality families.
-/

module

public import P.Zeta.S.StageChainCompatibilityPredicates
public import P.Zeta.G.GatheredRowAndSumNormBounds
public import P.Zeta.B.BandUnionDisjointnessAndProfiles
public import P.Zeta.R.ReductionAndDisjointSupportEstimates

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.StageChainGram
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace Uniform4

theorem imported_chain_of_stage_chain2 (E : ZeroDensityData2 L) {m r i : ℕ} {G : ℕ → DepthProfile L} (hG : E.IsBoundedIncrementSequence m r G) (hi : i ≤ r) :
    E.ImportedChain m i (G i) :=
  ⟨G, ⟨hG.1, fun j hj => hG.2.1 j (by omega), fun j hj => hG.2.2 j (by omega)⟩, rfl⟩

theorem sizeParams_stage_levelSet (E : ZeroDensityData2 L) {m r i q : ℕ} {G : ℕ → DepthProfile L} (hm : 1 ≤ m) (hmn : m ≤ E.sc.n)
    (hMLeZ3 : (m : ℝ) ≤ E.Z) (hG : E.IsBoundedIncrementSequence m r G) (hi : i ≤ r) (hq : IsAdmissibleExtension E.w E.sc m q) :
    E.SizeParams m (E.weightLevelSet (G i)) q :=
  ⟨hm, hmn, hMLeZ3, BandProfile.boundedProfile_on_of_admissible E (imported_chain_of_stage_chain2 E hG hi), hq⟩

end Uniform4

theorem bound (hH : Quantitative2.BandApproximantExists L) : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ (m r₁ r₂ : ℕ) (F F' : ℕ → DepthProfile L), ProductCompatibility E m r₁ r₂ F F' → ∃ C : ℝ,
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → ℕ × ℕ) (q : ι → ℕ) [∀ z, NeZero (q z)]
        (X : ∀ z, SampleDomain → ResidueVector E.w.D (q z)), (Fintype.card ι : ℝ) ≤ E.Z ^ κ → AdmissibleStageParameters E m r₁ r₂ t q → E.jointlyNondegenerate X →
        E.gramPairing F F' t q X ≤ C := by
  intro κ
  obtain ⟨c, hc⟩ := ExistenceBounds.norm_transfer_gather_sum_le_card_mul (L := L)
  refine ⟨c, fun E hE m r₁ r₂ F F' hS => ⟨(E.Z ^ κ * |E.Z * E.sc.T|) * (E.Z ^ κ * |E.Z * E.sc.T|), ?_⟩⟩
  intro ι _ _ t q _ X hcard hP hX
  have hSizeF : ∀ z, E.SizeParams m (E.weightLevelSet (F (t z).1)) (q z) := fun z =>
    Uniform4.sizeParams_stage_levelSet E hS.1 hS.2.2.1 hS.2.1 hS.2.2.2.2.1 (hP.1 z).1 (hP.2.2 z)
  have hSizeRight : ∀ z, E.SizeParams m (E.weightLevelSet (F' (t z).2)) (q z) := fun z =>
    Uniform4.sizeParams_stage_levelSet E hS.1 hS.2.2.1 hS.2.1 hS.2.2.2.2.2.1 (hP.1 z).2 (hP.2.2 z)
  have h1 := hc E hE m (fun z => E.weightLevelSet (F (t z).1)) q X hSizeF hX
  have h2 := hc E hE m (fun z => E.weightLevelSet (F' (t z).2)) q X hSizeRight hX
  have hZPowNonneg : (0 : ℝ) ≤ E.Z ^ κ := (Nat.cast_nonneg _).trans hcard
  have hB : (Fintype.card ι : ℝ) * (E.Z * E.sc.T) ≤ E.Z ^ κ * |E.Z * E.sc.T| :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hcard (abs_nonneg _))
  unfold ZeroDensityData2.gramPairing
  calc pairing2 (E.S.reduce2 (E.combinedOutput (fun z => E.weightLevelSet (F (t z).1)) q X))
        (E.S.reduce2 (E.combinedOutput (fun z => E.weightLevelSet (F' (t z).2)) q X))
      ≤ |pairing2 (E.S.reduce2 (E.combinedOutput (fun z => E.weightLevelSet (F (t z).1)) q X))
          (E.S.reduce2 (E.combinedOutput (fun z => E.weightLevelSet (F' (t z).2)) q X))| := le_abs_self _
    _ ≤ norm2 (E.S.reduce2 (E.combinedOutput (fun z => E.weightLevelSet (F (t z).1)) q X)) *
          norm2 (E.S.reduce2 (E.combinedOutput (fun z => E.weightLevelSet (F' (t z).2)) q X)) := abs_inner_le_norm_mul_norm _ _
    _ ≤ (E.Z ^ κ * |E.Z * E.sc.T|) * (E.Z ^ κ * |E.Z * E.sc.T|) :=
        mul_le_mul (h1.trans hB) (h2.trans hB) (by unfold norm2; exact dist_nonneg) (mul_nonneg hZPowNonneg (abs_nonneg _))

theorem chain_gram_of_isEmpty (E : ZeroDensityData2 L) {ι : Type} [Fintype ι] [IsEmpty ι] (F F' : ℕ → DepthProfile L)
    (t : ι → ℕ × ℕ) (q : ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, SampleDomain → ResidueVector E.w.D (q z)) :
    E.gramPairing F F' t q X = 0 := by
  have hu : (Finset.univ : Finset ι) = ∅ := Finset.univ_eq_empty
  have h0 : ∀ a : ι → GaloisWeightFamily L, norm2 (E.S.reduce2 (E.combinedOutput a q X)) = 0 := fun a => by
    rw [ImportedHeightTransferSite.ReductionIndependence.norm_from_zero_restrict]
    simp [ZeroDensityData2.combinedOutput, hu, coneSum, norm2]
  unfold ZeroDensityData2.gramPairing
  have h := abs_inner_le_norm_mul_norm (E.S.reduce2 (E.combinedOutput (fun z => E.weightLevelSet (F (t z).1)) q X))
    (E.S.reduce2 (E.combinedOutput (fun z => E.weightLevelSet (F' (t z).2)) q X))
  rw [h0, h0, zero_mul] at h
  exact abs_nonpos_iff.mp h

end ZetaTheory.ZeroDensityData2.StageChainGram

end
