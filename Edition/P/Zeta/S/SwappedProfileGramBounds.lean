/- Reading edition
Combines finset box-sum cancellation, single-site gather Gram bounds, and opposite-element
isolation to bound the Gram pairings of profile-swapped families with partition elements
along two stage chains.
-/

module

public import P.Zeta.G.GatherConcentrationEstimates
public import P.Analytic.Z.ZerosLibraryPublicUmbrella
public import P.Zeta.S.StarSubtractionEstimate
public import P.Zeta.F.FrobeniusPowersAndReductionKernels
public import P.Zeta.B.BoundedCongruentShiftSeparation
public import P.Zeta.I.IndexSwapConstructionAndCertificate
public import P.ZeroEstimates.A.ApproximationExistenceAndDepthStep
public import P.Zeta.H.HeightTransferSiteReductionLaws
public import P.Zeta.G.GatheredProfileGeometry
public import P.Zeta.S.SliceRestrictionAndDigitInvariance
public import P.ZeroEstimates.G.GramBoxIdentitiesForFixedPolar
public import P.ZeroEstimates.A.AdaptedPathOutputGeometry

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.DualChainSymmetry
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace SwappedProfileBounds

theorem cancels_and_gram_finset_box_sum (E : ZeroDensityData2 L) {n n' : E.w.W.M.F} (h : Filtration2.IsOpposite n n') {σ : Type} (s : Finset σ)
    (u : σ → E.w.W.M.F) (hu : ∀ i ∈ s, Filtration2.CancelsOnSteps n n' (u i)) :
    Filtration2.CancelsOnSteps n n' (coneSum s u) ∧ pairing2 n (coneSum s u) = ∑ i ∈ s, pairing2 n (u i) := by
  unfold coneSum
  rw [← Finset.sum_map_toList]
  have hl : ∀ i ∈ s.toList, Filtration2.CancelsOnSteps n n' (u i) := fun i hi => hu i (Finset.mem_toList.mp hi)
  generalize s.toList = l at hl ⊢
  induction l with
  | nil => exact ⟨h.compatible_const 0, by simp⟩
  | cons a l ih =>
    obtain ⟨hk, hip⟩ := ih fun i hi => hl i (by simp [hi])
    have ha := hl a (by simp)
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact ⟨h.compatible_box ha hk, by rw [h.inner_box_of_compatible ha hk, hip]⟩

theorem gram_gatherAt_partition_le (k : ℕ) (E : ZeroDensityData2 L) (hE : E.withinBounds (k + 8)) {m q : ℕ} [NeZero q] {a : GaloisWeightFamily L}
    (ha : E.SizeParams m a q) {X : SampleDomain → ResidueVector E.w.D q} (hX : Uniform2 X) :
    pairing2 (E.ℛ.evalOrZero a q X) (partitionValue E.w.W X) ≤ totalWeightSum m a + (E.Z ^ k)⁻¹ := by
  have hcR : k + 8 ≤ E.depth6 := hE.1
  have hT : ShiftChainCondition E.w E.sc E.depth6 E.B m a := ⟨ha.1, ha.2.1, E.g, E.width_params_exist, E.hAdmit, ha.2.2.2.1⟩
  have h1 := ZetaTheory.RealizationSystem.abs_gram_gather_partition_sub_mass_le E.ℛ (by omega) (by omega) hT ha.2.2.2.2 hX
  have hZGe100 : (100 : ℝ) ≤ E.Z := E.hundred_le
  have hTGe100 : (100 : ℝ) ≤ E.sc.T := E.sc.hundred_le_T
  have hZT : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ (by linarith) (by omega)) hE.2.1
  have he : E.sc.e ≤ (E.sc.T ^ E.depth6)⁻¹ := E.width_params_exist.1.1.1
  have he0 := E.sc.tPowInvPos
  have h3 : E.sc.e * E.sc.T ^ E.depth6 ≤ 1 := by
    rw [← le_div_iff₀ (by positivity), one_div]; exact he
  have h2 : E.sc.T ^ (k + 2) ≤ E.sc.T ^ E.depth6 := pow_le_pow_right₀ (by linarith) (by omega)
  have h4 : E.Z ^ k ≤ E.sc.T ^ k := pow_le_pow_left₀ (by linarith) hZT _
  have h5 : E.sc.e * E.sc.T ^ 2 * E.Z ^ k ≤ 1 :=
    calc E.sc.e * E.sc.T ^ 2 * E.Z ^ k ≤ E.sc.e * E.sc.T ^ 2 * E.sc.T ^ k := by gcongr
      _ = E.sc.e * E.sc.T ^ (k + 2) := by ring
      _ ≤ E.sc.e * E.sc.T ^ E.depth6 := by gcongr
      _ ≤ 1 := h3
  have key : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ k)⁻¹ := by
    rw [← one_div, le_div_iff₀ (by positivity)]; exact h5
  have := (abs_le.1 h1).2
  linarith

theorem exists_opposite_gram_eq_single (E : ZeroDensityData2 L) {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (q : ι → ℕ)
    [∀ z, NeZero (q z)] (X : ∀ z, SampleDomain → ResidueVector E.w.D (q z)) (hIndexJ : E.jointlyNondegenerate X) (x : ι) :
    ∃ n : E.w.W.M.F, Quantitative2.InAdaptedPathRange E.w.toLocalExpansionData (partitionValue E.w.W (X x)) ∧ Quantitative2.InAdaptedPathRange E.w.toLocalExpansionData n ∧
      Filtration2.IsOpposite (partitionValue E.w.W (X x)) n ∧ ∀ a : ι → GaloisWeightFamily L, (∀ z, E.SizeParams m (a z) (q z)) →
        Filtration2.CancelsOnSteps (partitionValue E.w.W (X x)) n (E.combinedOutput a q X) ∧
        pairing2 (partitionValue E.w.W (X x)) (E.combinedOutput a q X) = pairing2 (partitionValue E.w.W (X x)) (E.ℛ.evalOrZero (a x) (q x) (X x)) := by
  set Z' : SampleDomain → ∀ z : {z // z ≠ x}, ResidueVector E.w.D (q z) := fun o z => X z o with hZ'
  have hP : Uniform2 (pair2 (X x) Z') :=
    Locality.nondegenerate_comp_equiv hIndexJ (Equiv.piSplitAt x (fun z => ResidueVector E.w.D (q z)))
  have hXNondeg : ∀ z, Uniform2 (X z) := fun z => ((AuxiliaryTheory.PrimeCoordinates.nondegenerate_family_iff (E := X)).1 hIndexJ).1 z
  have hXLoc : Loc (X x) := (hXNondeg x).1
  have hF : Quantitative2.InAdaptedPathRange E.w.toLocalExpansionData (partitionValue E.w.W (X x)) := Quantitative2.partition_element_output hXLoc
  obtain ⟨n, hn, ho, hGrading, hUpperTails⟩ := ZetaTheory.ImportedHeightTransferSite.exists_grading_with_upperTails (h := E.w.toLocalExpansionData) hP (1 : ℝ≥0)
  simp only [one_smul] at ho hGrading hUpperTails
  have hIndepXZ : AuxiliaryTheory.PrimeCoordinates.Indep (X x) Z' := AuxiliaryTheory.PrimeCoordinates.Uniform2.linear_independent_of_cover hP
  refine ⟨n, hF, hn, ho, fun a ha => ?_⟩
  have hT : ∀ z, ShiftChainCondition E.w E.sc E.depth6 E.B m (a z) := fun z =>
    ⟨(ha z).1, (ha z).2.1, E.g, E.width_params_exist, E.hAdmit, (ha z).2.2.2.1⟩
  have hfix : ∀ z, Invariant2 (X z) (E.ℛ.evalOrZero (a z) (q z) (X z)) := fun z =>
    E.ℛ.fix (X z) (hT z) (ha z).2.2.2.2 (hXNondeg z)
  have hN : ∀ z, InFixedPolar (E.ℛ.evalOrZero (a z) (q z) (X z)) := fun z =>
    E.ℛ.outputNode (X z) (hT z) (ha z).2.2.2.2 (hXNondeg z)
  have hFixed11 : ∀ z (hz : z ≠ x), Invariant2 Z' (E.ℛ.evalOrZero (a z) (q z) (X z)) := fun z hz =>
    (hfix z).mono (fun o o' h => congrFun h ⟨z, hz⟩)
  have hk : ∀ z, Filtration2.CancelsOnSteps (partitionValue E.w.W (X x)) n (E.ℛ.evalOrZero (a z) (q z) (X z)) := by
    intro z
    by_cases hz : z = x
    · subst hz; exact hGrading _ (hfix z)
    · exact hUpperTails _ (hN z) (hFixed11 z hz)
  have hEntropyBound := cancels_and_gram_finset_box_sum E ho Finset.univ (fun z => E.ℛ.evalOrZero (a z) (q z) (X z)) (fun z _ => hk z)
  refine ⟨hEntropyBound.1, ?_⟩
  rw [show E.combinedOutput a q X = coneSum Finset.univ (fun z => E.ℛ.evalOrZero (a z) (q z) (X z)) from rfl, hEntropyBound.2]
  rw [Finset.sum_eq_single x]
  · intro z _ hz
    have h2 := ZeroEstimates.Field.Quantitative2.LocalEstimates9.gram_box_of_indep2 E.w.toLocalExpansionData hIndepXZ (a := partitionValue E.w.W (X x)) (a' := 0) (b := 0)
      (b' := E.ℛ.evalOrZero (a z) (q z) (X z)) ⟨partitionElement_fixedByStabilizer hXLoc, hF.outputNode⟩
      (ZeroEstimates.Field.Quantitative2.LocalEstimates9.zero_fixed_and_in_fixed_polar E.w.toLocalExpansionData (X x)) (ZeroEstimates.Field.Quantitative2.LocalEstimates9.zero_fixed_and_in_fixed_polar E.w.toLocalExpansionData Z')
      ⟨hFixed11 z hz, hN z⟩
    simpa using h2
  · intro h; exact absurd (Finset.mem_univ x) h

end SwappedProfileBounds

open Classical in
theorem gram_swapProfiles_upper_bounds (hH : Quantitative2.BandApproximantExists L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r₁ r₂ : ℕ) (F F' : ℕ → DepthProfile L) (t : ι → ℕ × ℕ) (x y : ι)
      (i j Q : ℕ) (q : ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, SampleDomain → ResidueVector E.w.D (q z))
      (τ τ' : L ≃ₐ[ℚ] L) (j₁ j₂ : ℕ),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → ((r₁ + r₂ : ℕ) : ℝ) ≤ E.Z ^ 3 →
      E.IsBoundedIncrementSequence m r₁ F → E.IsBoundedIncrementSequence m r₂ F' → E.disjointSupports (F r₁) (F' r₂) → x ≠ y → t x = (i + 1, j + 1) →
      t y = (i, j) → (∀ z, (t z).1 ≤ r₁ ∧ (t z).2 ≤ r₂) → (∃ e, Q = E.P ^ e) → E.AdmissibleModulus m (r₁ + r₂) Q →
      E.AdmissibleModulus m (r₁ + r₂) (Q * E.Υ ^ 2) → E.AdmissibleModulus m (r₁ + r₂) (Q * E.Υ ^ 4) → q x = Q * E.Υ ^ 2 → (∀ z, z ≠ x → q z = Q) →
      (∀ z, IsAdmissibleExtension E.w E.sc m (q z)) → E.jointlyNondegenerate X → j₁ < E.index7 → j₂ < E.index7 →
      F (i + 1) = Function.update (F i) τ (Function.update (F i τ) j₁ (F i τ j₁ + 1)) →
      F' (j + 1) = Function.update (F' j) τ' (Function.update (F' j τ') j₂ (F' j τ' j₂ + 1)) →
      RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) =
        RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')) →
    ∃ firstPoint hSymm : E.w.W.M.F,
      Quantitative2.InAdaptedPathRange E.w.toLocalExpansionData (partitionValue E.w.W (X x)) ∧ Quantitative2.InAdaptedPathRange E.w.toLocalExpansionData firstPoint ∧
      Quantitative2.InAdaptedPathRange E.w.toLocalExpansionData (partitionValue E.w.W (X y)) ∧ Quantitative2.InAdaptedPathRange E.w.toLocalExpansionData hSymm ∧
      Filtration2.IsOpposite (partitionValue E.w.W (X x)) firstPoint ∧ Filtration2.IsOpposite (partitionValue E.w.W (X y)) hSymm ∧
      Filtration2.CancelsOnSteps (partitionValue E.w.W (X x)) firstPoint (E.combinedOutput (fun z => E.weightLevelSet (F (t z).1)) q X) ∧ Filtration2.CancelsOnSteps (partitionValue E.w.W (X x)) firstPoint (E.combinedOutput (swapProfiles (fun z => E.weightLevelSet (F' (t z).2)) x y) q X) ∧
      Filtration2.CancelsOnSteps (partitionValue E.w.W (X y)) hSymm (E.combinedOutput (fun z => E.weightLevelSet (F (t z).1)) q X) ∧ Filtration2.CancelsOnSteps (partitionValue E.w.W (X y)) hSymm (E.combinedOutput (swapProfiles (fun z => E.weightLevelSet (F' (t z).2)) x y) q X) ∧
      pairing2 (E.combinedOutput (fun z => E.weightLevelSet (F (t z).1)) q X) (partitionValue E.w.W (X x)) ≤ totalWeightSum m (E.weightLevelSet (F (i + 1))) + (E.Z ^ k)⁻¹ ∧
      pairing2 (E.combinedOutput (fun z => E.weightLevelSet (F (t z).1)) q X) (partitionValue E.w.W (X y)) ≤ totalWeightSum m (E.weightLevelSet (F i)) + (E.Z ^ k)⁻¹ ∧
      pairing2 (E.combinedOutput (swapProfiles (fun z => E.weightLevelSet (F' (t z).2)) x y) q X) (partitionValue E.w.W (X x)) ≤ totalWeightSum m (E.weightLevelSet (F' j)) + (E.Z ^ k)⁻¹ ∧
      pairing2 (E.combinedOutput (swapProfiles (fun z => E.weightLevelSet (F' (t z).2)) x y) q X) (partitionValue E.w.W (X y)) ≤ totalWeightSum m (E.weightLevelSet (F' (j + 1))) + (E.Z ^ k)⁻¹ := by

  intro κ k
  refine ⟨k + 8, ?_⟩
  intro E hE ι _ _ m r₁ r₂ F F' t x y i j Q q _ X τ τ' j₁ j₂ _hι hm1 hMoment hmn _hr hF hF' hxInj hxy htx hScaledY hle hYBound
    hSNonneg2 hNonneg8 hIndepAux5 hMeas7 hLocal10 hLevelAux7 hIndexJ hTail4 hSmall7 hDecay hTotal hFinal2
  have hSizeF : ∀ z, E.SizeParams m (E.weightLevelSet (F (t z).1)) (q z) := fun z =>
    ⟨hm1, hmn, hMoment, SliceDecomposition.hMapLevels E (fun τ j => hF.2.2 _ (hle z).1 τ j), hLevelAux7 z⟩
  have hSizeFPrime : ∀ z, E.SizeParams m (swapProfiles (fun z => E.weightLevelSet (F' (t z).2)) x y z) (q z) := by
    intro z
    have hG : ∀ w, E.SizeParams m (E.weightLevelSet (F' (t w).2)) (q z) := fun w =>
      ⟨hm1, hmn, hMoment, SliceDecomposition.hMapLevels E (fun τ j => hF'.2.2 _ (hle w).2 τ j), hLevelAux7 z⟩
    unfold swapProfiles
    split_ifs <;> exact hG _
  have hXNondeg2 : ∀ z, Uniform2 (X z) := fun z => ((AuxiliaryTheory.PrimeCoordinates.nondegenerate_family_iff (E := X)).1 hIndexJ).1 z
  obtain ⟨firstPoint, hpX, hNormX, hXSpec, hX⟩ := SwappedProfileBounds.exists_opposite_gram_eq_single E m q X hIndexJ x
  obtain ⟨hSymm, hpY, hNormY, hYSpec, hY⟩ := SwappedProfileBounds.exists_opposite_gram_eq_single E m q X hIndexJ y
  obtain ⟨hX1_2, hX2_2⟩ := hX _ hSizeF
  obtain ⟨hX3_2, hX4⟩ := hX _ hSizeFPrime
  obtain ⟨hY1, hY2_3⟩ := hY _ hSizeF
  obtain ⟨hY3_2, hY4_2⟩ := hY _ hSizeFPrime
  refine ⟨firstPoint, hSymm, hpX, hNormX, hpY, hNormY, hXSpec, hYSpec, hX1_2, hX3_2, hY1, hY3_2, ?_, ?_, ?_, ?_⟩
  · rw [MetricCone.inner_comm, hX2_2, MetricCone.inner_comm]
    have := SwappedProfileBounds.gram_gatherAt_partition_le k E hE (hSizeF x) (hXNondeg2 x)
    simpa [htx] using this
  · rw [MetricCone.inner_comm, hY2_3, MetricCone.inner_comm]
    have := SwappedProfileBounds.gram_gatherAt_partition_le k E hE (hSizeF y) (hXNondeg2 y)
    simpa [hScaledY] using this
  · rw [MetricCone.inner_comm, hX4, MetricCone.inner_comm]
    have := SwappedProfileBounds.gram_gatherAt_partition_le k E hE (hSizeFPrime x) (hXNondeg2 x)
    simpa [swapProfiles, hScaledY] using this
  · rw [MetricCone.inner_comm, hY4_2, MetricCone.inner_comm]
    have := SwappedProfileBounds.gram_gatherAt_partition_le k E hE (hSizeFPrime y) (hXNondeg2 y)
    simpa [swapProfiles, Ne.symm hxy, htx] using this

end ZetaTheory.ZeroDensityData2.DualChainSymmetry

end
