/- Reading edition
Upper-bounds the Gram inner product between a reduced gathered element and the reduced box
sum of a bounded family of companion gathered elements by an arbitrary inverse power of
the scale parameter.
-/

module

public import P.Zeta.L.LocalSequenceCoverStructure
public import P.Zeta.G.GatherConcentrationEstimates
public import P.Zeta.S.StageChainCompatibilityPredicates
public import P.Zeta.F.FlatBoxSumMetricIdentities
public import P.Zeta.F.FlatBoxSumDecomposition
public import P.Zeta.R.ReductionAndDisjointSupportEstimates

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.ReducedFamilyOrthogonality
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem gram_reduced_none_family_le : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (a : Option ι → GaloisWeightFamily L) (q : Option ι → ℕ)
      [∀ i, NeZero (q i)] (X : ∀ i, SampleDomain → ResidueVector E.w.D (q i)), (Fintype.card (Option ι) : ℝ) ≤ E.Z ^ κ →
      (∀ i, E.SizeParams m (a i) (q i)) → E.jointlyNondegenerate X →
      pairing2 (E.restrictedGather (a none) (q none) (X none))
               (E.S.reduce2 (E.combinedOutput (fun i => a (some i)) (fun i => q (some i)) (fun i => X (some i)))) ≤
        (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, hUpperErr⟩ := ZeroDensityData2.gram_box_gather_le_gram_add_inv_pow (L := L) k
  obtain ⟨c₂, hLowerErr⟩ := ZeroDensityData2.isFlatAt_boxSum_gather_partition (L := L) κ
  refine ⟨max c₁ c₂, ?_⟩
  intro E hE ι _ _ m a q _ X hcard ha hX
  have hWithinBoundsOne : E.withinBounds c₁ := hE.mono (le_max_left _ _)
  have hWithinBoundsTwo : E.withinBounds c₂ := hE.mono (le_max_right _ _)
  have hZPowNonneg : (0 : ℝ) ≤ E.Z ^ κ := pow_nonneg (le_trans (by norm_num) E.hundred_le) κ
  let T' : SampleDomain → ∀ i : ι, ResidueVector E.w.D (q (some i)) := fun ω i => X (some i) ω
  have hPairNondeg : Uniform2 (fun ω => (X none ω, T' ω)) :=
    Locality.nondegenerate_comp_equiv hX (Equiv.piOptionEquivProd (β := fun o => ResidueVector E.w.D (q o)))
  have hJs : E.jointlyNondegenerate (fun i : ι => X (some i)) := Locality.nondegenerate_snd_of_pair (E := X none) (E' := T') hPairNondeg
  have hXs : ∀ i : ι, Uniform2 (X (some i)) :=
    fun i => ((nondegenerate_family_iff (E := fun i : ι => X (some i))).1 hJs).1 i
  have hcs : (Fintype.card ι : ℝ) ≤ E.Z ^ κ := by
    have h := hcard
    rw [Fintype.card_option, Nat.cast_add, Nat.cast_one] at h
    linarith
  have hSomeSpec : ∀ i : ι, ShiftChainCondition E.w E.sc E.depth6 E.B m (a (some i)) :=
    fun i => ⟨(ha (some i)).1, (ha (some i)).2.1, E.g, E.width_params_exist, E.hAdmit, (ha (some i)).2.2.2.1⟩
  set v := E.combinedOutput (fun i => a (some i)) (fun i => q (some i)) (fun i => X (some i))
  have hVFixed : Invariant2 T' v :=
    ZetaTheory.RealizationSystem.fixed_by_stabilizer_finset_box_sum4 hJs _ (fun i => E.ℛ.outputNode (X (some i)) (hSomeSpec i) (ha (some i)).2.2.2.2 (hXs i))
      (fun i => E.ℛ.fix (X (some i)) (hSomeSpec i) (ha (some i)).2.2.2.2 (hXs i))
  have hZeroFixed : Invariant2 T' (0 : E.w.W.M.F) := fun g _ => by
    have h := smul_finset_box_sum g (∅ : Finset Empty) (fun j : Empty => (j.elim : E.w.W.M.F))
    simpa [coneSum] using h
  have h0 : ∀ u : Empty → E.w.W.M.F, coneSum Finset.univ u = 0 := fun u => by simp [coneSum]
  have htv : E.IsFlatAt v := by
    have ht := hLowerErr E hWithinBoundsTwo (μ := Empty) m (fun i => a (some i)) (fun i => q (some i)) (fun i => X (some i))
      (fun _ => Unit) (fun j => j.elim) (fun _ => 1) (fun _ => 0) hcs (by simpa using hZPowNonneg) (fun i => ha (some i)) hXs
      (fun j => j.elim) (fun j => j.elim) (fun _ => le_rfl) (fun j => j.elim)
    simp only [one_smul, h0, MetricCone.box_zero] at ht
    exact ht
  have hZeroCondition : E.IsFlatAt 0 := by
    have ht := hLowerErr E hWithinBoundsTwo (ν := Empty) (μ := Empty) m (fun _ => 0) (fun _ => 1)
      (fun j => j.elim) (fun _ => Unit) (fun j => j.elim) (fun _ => 1) (fun _ => 0) (by simpa using hZPowNonneg)
      (by simpa using hZPowNonneg) (fun j => j.elim) (fun j => j.elim) (fun j => j.elim) (fun j => j.elim)
      (fun j => j.elim) (fun j => j.elim)
    simpa only [h0, MetricCone.box_zero] using ht
  have hs := hUpperErr E hWithinBoundsOne m (q none) (a none) (X none) T' 0 v (ha none) hPairNondeg hZeroFixed hVFixed hZeroCondition htv
  rw [MetricCone.box_zero] at hs
  have hMapZero : E.S.reduce2 (0 : E.w.W.M.F) = 0 := by
    have h := ZetaTheory.ImportedHeightTransferSite.ReductionIndependence.reduction_smul3 E.S 0 (0 : E.w.W.M.F)
    simpa [zero_smul] using h
  have hGramZeroLeft : pairing2 (0 : E.S.R.F) (E.S.reduce2 v) = 0 := by simp [pairing2, norm2, dist_comm]
  rw [hMapZero, hGramZeroLeft, zero_add] at hs
  exact hs

end ZetaTheory.ZeroDensityData2.ReducedFamilyOrthogonality

end
