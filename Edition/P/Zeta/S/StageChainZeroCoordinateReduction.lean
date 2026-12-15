/- Reading edition
Combines Gram symmetry, zero level-set vanishing, box-sum splitting, and flatness of
gathered sums to drop an index with a zero stage coordinate up to an inverse power of Z.
-/

module

public import P.Zeta.S.StageChainCompatibilityPredicates
public import P.Zeta.B.BandUnionDisjointnessAndProfiles
public import P.Zeta.F.FlatBoxSumMetricIdentities
public import P.Zeta.F.FlatBoxSumDecomposition

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.StageChainGram
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem gram_comm3 {X : Type*} [MetricSpace X] [MetricCone X] (x y : X) : pairing2 x y = pairing2 y x := by
  unfold pairing2
  rw [dist_comm]
  ring

theorem weightLevelSet_zero (E : ZeroDensityData2 L) : E.weightLevelSet 0 = 0 := by
  funext τ k μ
  simp [ZeroDensityData2.weightLevelSet]

theorem imported_chain_of_stage_chain (E : ZeroDensityData2 L) {m r i : ℕ} {G : ℕ → DepthProfile L} (hG : E.IsBoundedIncrementSequence m r G) (hi : i ≤ r) :
    E.ImportedChain m i (G i) :=
  ⟨G, ⟨hG.1, fun j hj => hG.2.1 j (lt_of_lt_of_le hj hi), fun j hj => hG.2.2 j (le_trans hj hi)⟩, rfl⟩

theorem gathered_sum_split_at2 (E : ZeroDensityData2 L) {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (a : ι → GaloisWeightFamily L)
    (q : ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, SampleDomain → ResidueVector E.w.D (q z)) (hIndexJ : E.jointlyNondegenerate X)
    (ha : ∀ z, E.SizeParams m (a z) (q z)) (x : ι) :
    E.combinedOutput a q X = E.ℛ.evalOrZero (a x) (q x) (X x) ⊞₂
      E.combinedOutput (fun z : {z // z ≠ x} => a z.1) (fun z => q z.1) (fun z => X z.1) := by
  have hXNondeg : ∀ z, Uniform2 (X z) := fun z => ((nondegenerate_family_iff (E := X)).1 hIndexJ).1 z
  have hT : ∀ z, ShiftChainCondition E.w E.sc E.depth6 E.B m (a z) :=
    fun z => ⟨(ha z).1, (ha z).2.1, E.g, E.width_params_exist, E.hAdmit, (ha z).2.2.2.1⟩
  set y : ι → E.w.W.M.F := fun z => E.ℛ.evalOrZero (a z) (q z) (X z) with hy
  have hN : ∀ z, InFixedPolar (y z) := fun z => E.ℛ.outputNode (X z) (hT z) (ha z).2.2.2.2 (hXNondeg z)
  have hF : ∀ z, Invariant2 (X z) (y z) := fun z => E.ℛ.fix (X z) (hT z) (ha z).2.2.2.2 (hXNondeg z)
  let e : Option {z // z ≠ x} ≃ ι := Equiv.optionSubtypeNe x
  have hReindexedXNondeg : Uniform2 (fun o (i : Option {z // z ≠ x}) => X (e i) o) :=
    Locality.nondegenerate_comp_equiv hIndexJ (Equiv.piCongrLeft (fun z => ResidueVector E.w.D (q z)) e).symm
  have h1 := ZetaTheory.RealizationSystem.finset_box_sum_reindex_of_flat hIndexJ y hN hF e
  have h2 := ZetaTheory.RealizationSystem.finset_box_sum_option_of_flat hReindexedXNondeg (y ∘ e) (fun i => hN (e i)) (fun i => hF (e i))
  unfold ZeroDensityData2.combinedOutput
  rw [← h1, h2]
  rfl

theorem isFlatAt_gathered_sum : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m : ℕ) (a : ν → GaloisWeightFamily L) (q : ν → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, SampleDomain → ResidueVector E.w.D (q i)), (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (∀ i, E.SizeParams m (a i) (q i)) →
      (∀ i, Uniform2 (X i)) → E.IsFlatAt (E.combinedOutput a q X) := by
  intro κ
  obtain ⟨c, h⟩ := ZeroDensityData2.isFlatAt_boxSum_gather_partition (L := L) κ
  refine ⟨c, ?_⟩
  intro E hE ν _ _ m a q _ X hν ha hX
  have hZPowNonneg : (0 : ℝ) ≤ E.Z ^ κ := pow_nonneg (le_trans (by norm_num) E.hundred_le) κ
  have ht := h E hE (μ := Empty) m a q X (fun _ => Unit) (fun j => j.elim) (fun _ => 1) (fun _ => 0) hν
    (by simpa using hZPowNonneg) ha hX (fun j => j.elim) (fun j => j.elim) (fun _ => le_rfl) (fun j => j.elim)
  have h0 : ∀ u : Empty → E.w.W.M.F, coneSum Finset.univ u = 0 := fun u => by simp [coneSum]
  simp only [one_smul, h0, MetricCone.box_zero] at ht
  exact ht

theorem chain_gram_drop_zero_stage (hH : Quantitative2.BandApproximantExists L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r₁ r₂ : ℕ) (F F' : ℕ → DepthProfile L) (t : ι → ℕ × ℕ)
      (q : ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, SampleDomain → ResidueVector E.w.D (q z)) (x : ι),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → ProductCompatibility E m r₁ r₂ F F' → AdmissibleStageParameters E m r₁ r₂ t q → E.jointlyNondegenerate X →
      ((t x).1 = 0 ∨ (t x).2 = 0) →
      E.gramPairing F F' t q X ≤
        E.gramPairing F F' (fun z : {z // z ≠ x} => t z.1) (fun z => q z.1) (fun z => X z.1) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, hKSpec⟩ := ZeroDensityData2.gram_box_gather_le_gram_add_inv_pow (L := L) k
  obtain ⟨c₂, hKappaSpec⟩ := isFlatAt_gathered_sum (L := L) κ
  refine ⟨max c₁ c₂, ?_⟩
  intro E hE ι _ _ m r₁ r₂ F F' t q _ X x hcard hS hP hIndexJ hx
  have hWithinBoundsOne : E.withinBounds c₁ := hE.mono (le_max_left _ _)
  have hWithinBoundsTwo : E.withinBounds c₂ := hE.mono (le_max_right _ _)
  have hLevelSetSizeParams : ∀ {G : ℕ → DepthProfile L} {r i : ℕ}, E.IsBoundedIncrementSequence m r G → i ≤ r → ∀ z, E.SizeParams m (E.weightLevelSet (G i)) (q z) :=
    fun hG hi z => ⟨hS.1, hS.2.2.1, hS.2.1, BandProfile.boundedProfile_on_of_admissible E (imported_chain_of_stage_chain E hG hi), hP.2.2 z⟩
  have ha : ∀ z, E.SizeParams m (E.weightLevelSet (F (t z).1)) (q z) := fun z => hLevelSetSizeParams hS.2.2.2.2.1 (hP.1 z).1 z
  have hb : ∀ z, E.SizeParams m (E.weightLevelSet (F' (t z).2)) (q z) := fun z => hLevelSetSizeParams hS.2.2.2.2.2.1 (hP.1 z).2 z
  let T' : SampleDomain → ∀ z : {z // z ≠ x}, ResidueVector E.w.D (q z.1) := fun ω z => X z.1 ω
  have hSplitPairNondeg : Uniform2 (fun ω => (X x ω, T' ω)) :=
    Locality.nondegenerate_comp_equiv hIndexJ (Equiv.piSplitAt x (fun z => ResidueVector E.w.D (q z)))
  have hJs : E.jointlyNondegenerate (fun z : {z // z ≠ x} => X z.1) := Locality.nondegenerate_snd_of_pair (E := X x) (E' := T') hSplitPairNondeg
  have hXs : ∀ z : {z // z ≠ x}, Uniform2 (X z.1) :=
    fun z => ((nondegenerate_family_iff (E := fun z : {z // z ≠ x} => X z.1)).1 hJs).1 z
  have hcs : (Fintype.card {z // z ≠ x} : ℝ) ≤ E.Z ^ κ :=
    le_trans (by exact_mod_cast Fintype.card_subtype_le _) hcard
  have hfix : ∀ a : ι → GaloisWeightFamily L, (∀ z, E.SizeParams m (a z) (q z)) →
      Invariant2 T' (E.combinedOutput (fun z : {z // z ≠ x} => a z.1) (fun z => q z.1) (fun z => X z.1)) := fun a ha' =>
    ZetaTheory.RealizationSystem.fixed_by_stabilizer_finset_box_sum4 hJs _
      (fun z => E.ℛ.outputNode (X z.1) ⟨(ha' z.1).1, (ha' z.1).2.1, E.g, E.width_params_exist, E.hAdmit, (ha' z.1).2.2.2.1⟩
        (ha' z.1).2.2.2.2 (hXs z))
      (fun z => E.ℛ.fix (X z.1) ⟨(ha' z.1).1, (ha' z.1).2.1, E.g, E.width_params_exist, E.hAdmit, (ha' z.1).2.2.2.1⟩
        (ha' z.1).2.2.2.2 (hXs z))
  have hSizeParamsImp : ∀ a : ι → GaloisWeightFamily L, (∀ z, E.SizeParams m (a z) (q z)) →
      E.IsFlatAt (E.combinedOutput (fun z : {z // z ≠ x} => a z.1) (fun z => q z.1) (fun z => X z.1)) :=
    fun a ha' => hKappaSpec E hWithinBoundsTwo m _ _ _ hcs (fun z => ha' z.1) hXs
  let a₁ : ι → GaloisWeightFamily L := fun z => E.weightLevelSet (F (t z).1)
  let b₁ : ι → GaloisWeightFamily L := fun z => E.weightLevelSet (F' (t z).2)
  unfold ZeroDensityData2.gramPairing
  rw [gathered_sum_split_at2 E m a₁ q X hIndexJ ha x, gathered_sum_split_at2 E m b₁ q X hIndexJ hb x]
  rcases hx with h1 | h2
  · have h0 : E.ℛ.evalOrZero (E.weightLevelSet (F (t x).1)) (q x) (X x) = 0 := by
      rw [h1, hS.2.2.2.2.1.1, weightLevelSet_zero, E.ℛ.zero]
    rw [h0, MetricCone.zero_box, gram_comm3]
    refine (hKSpec E hWithinBoundsOne m (q x) (E.weightLevelSet (F' (t x).2)) (X x) T' _ _ (hb x) hSplitPairNondeg (hfix b₁ hb) (hfix a₁ ha)
      (hSizeParamsImp b₁ hb) (hSizeParamsImp a₁ ha)).trans (le_of_eq ?_)
    rw [gram_comm3]
  · have h0 : E.ℛ.evalOrZero (E.weightLevelSet (F' (t x).2)) (q x) (X x) = 0 := by
      rw [h2, hS.2.2.2.2.2.1.1, weightLevelSet_zero, E.ℛ.zero]
    rw [h0, MetricCone.zero_box]
    exact hKSpec E hWithinBoundsOne m (q x) (E.weightLevelSet (F (t x).1)) (X x) T' _ _ (ha x) hSplitPairNondeg (hfix a₁ ha) (hfix b₁ hb)
      (hSizeParamsImp a₁ ha) (hSizeParamsImp b₁ hb)

end ZetaTheory.ZeroDensityData2.StageChainGram

end
