/- Reading edition
Compares Gram pairings of a shift-stable equivariant family with layered digit sums and
shows these pairings are monotone in pointwise-ordered decreasing profiles.
-/

module

public import P.ZeroEstimates.S.SingleCoordinateLayeredDigitSumProperties
public import P.ZeroEstimates.L.LayeredDigitSumProjectiveIdentities
public import P.PrimeCoordinates.B.BoxSumAndControlledApproxCalculus
public import P.PrimeCoordinates.F.FixedProjectionsAndAckermannDistanceBounds
public import P.PrimeCoordinates.I.IndexedPartitionElementLocality
public import P.PrimeCoordinates.S.SignedDigitExpansionPartitions
public import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
public import P.PrimeCoordinates.C.CoordinateBlocksAndIndependentCopies
public import P.PrimeCoordinates.N.NondegeneratePairsAndEquivariantFamilies

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SelectedCoordinatePairs

open ZeroEstimates ZeroEstimates.Cone AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {n : ℕ}

theorem gram_le_layered_of_shift_stable {u : (SampleDomain → ZMod (p ^ n)) → W.M.F} (hu : Eqv u)
    (hMeanZero10 : ∀ E, Uniform2 E → (u E).mean2 = 0) (hN : ∀ E, Uniform2 E → InFixedPolar (u E))
    (hfix : ∀ E, Uniform2 E → Invariant2 E (u E)) {η : ℕ → ℝ → ℝ≥0} (hη : IsDecreasingProfile n η) {ρ : ℝ≥0}
    (hEtaLe8 : ∀ m μ, η m μ ≤ ρ) {δ : ℝ}
    (hshift : ∀ E D' : SampleDomain → ZMod (p ^ n), Uniform2 (pair2 E D') →
      dist (u E ⊞₂ layeredDigitSum S n η D') (u (fun o => E o - D' o) ⊞₂ layeredDigitSum S n η D') ≤ δ)
    {E : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 E) {Γ : Type} {V : SampleDomain → Γ} (hV : Loc V) :
    pairing2 (u E) (partitionValue W V) ≤ pairing2 (layeredDigitSum S n η E) (partitionValue W V) + δ * norm2 (partitionValue W V) := by
  clear hu hMeanZero10
  obtain ⟨I₁, hI₁⟩ := hE.1
  obtain ⟨I₂, hI₂⟩ := hV
  have hPairDependsOn : DependsOn (pair2 E V) ((I₁ ∪ I₂ : Finset CoordSlot) : Set CoordSlot) :=
    Locality.pair_dependsOn_support hI₁ hI₂
  obtain ⟨C, J, hDisjoint, hC, hCOnJ⟩ := exists_disjoint_uniform_copy (ZMod (p ^ n)) (I₁ ∪ I₂)
  have hCDependsOn : DependsOn C (J : Set CoordSlot) := Locality.dependsOn_of_copySupport_is hCOnJ
  have hIndepCEV : Indep C (pair2 E V) := indep_of_disjoint_supports hCDependsOn hPairDependsOn hDisjoint.symm
  have hCE : Indep C E :=
    hIndepCEV.mono (Locality.factors_through_self C) (Locality.fst_factors_through_pair E V)
  have hIndepCV : Indep C V :=
    hIndepCEV.mono (Locality.factors_through_self C) (Locality.snd_factors_through_pair E V)
  have hCENondeg : Uniform2 (pair2 C E) := nondegenerate_pair_iff.2 ⟨hC, hE, hCE⟩
  obtain ⟨A, hAEq⟩ : ∃ A : SampleDomain → ZMod (p ^ n), A = fun ω => E ω - C ω := ⟨_, rfl⟩
  have hAENondeg : Uniform2 (pair2 A E) := by
    have h := Uniform2.shearMatrix hCENondeg (fun e => Equiv.subLeft e)
    rw [hAEq]
    simpa only [Equiv.subLeft_apply] using h
  have hEANondeg : Uniform2 (pair2 E A) := hAENondeg.swap
  have hAC : Uniform2 (pair2 A C) := by
    have h := Uniform2.pair_add_function_of_snd hCENondeg.swap (fun c => -c)
    rw [hAEq]
    simpa only [sub_eq_add_neg] using h
  have hA : Uniform2 A := hAC.toPaired
  have hIndepAC : Indep A C := hAC.linear_independent_of_cover
  have hIndepEC : Indep E C := hCE.symm
  have hESubAEqC : (fun ω => E ω - A ω) = C := by
    funext ω
    rw [hAEq]
    exact sub_sub_cancel (E ω) (C ω)
  have hAAddCEqE : (fun ω => A ω + id (C ω)) = E := by
    funext ω
    rw [hAEq]
    exact sub_add_cancel (E ω) (C ω)
  have hEtaSpec := equivariant_polar_layered_digit_sum S hη
  have hAInPolar : InFixedPolar (layeredDigitSum S n η A) := hEtaSpec.outputNode A hA
  have hAFixed : Invariant2 A (layeredDigitSum S n η A) := hEtaSpec.eqv.perm_apply_eq_of_fixes_torsion hA
  have hEInPolar : InFixedPolar (layeredDigitSum S n η E) := hEtaSpec.outputNode E hE
  have hEFixed : Invariant2 E (layeredDigitSum S n η E) := hEtaSpec.eqv.perm_apply_eq_of_fixes_torsion hE
  have hVFixed : Invariant2 V (partitionValue W V) := partitionElement_fixedByStabilizer ⟨I₂, hI₂⟩
  have hUCInPolar : InFixedPolar (u C) := hN C hC
  have hfC : Invariant2 C (u C) := hfix C hC
  have hSmulPartFixed : Invariant2 C (ρ • partitionValue W C) := TowerApproximation.fixed_smul (partitionElement_fixedByStabilizer hC.1) ρ
  have h1 : pairing2 (u E) (partitionValue W V) ≤ pairing2 (u E ⊞₂ layeredDigitSum S n η A) (partitionValue W V) := by
    have hb := MetricCone.inner_box_left_of_compatible (partitionValue W V) (u E) (layeredDigitSum S n η A)
    have hp := gram_layered_digit_sum_nonneg S hη hA (u := partitionValue W V) (hVFixed.fixed_by_finite_coord_stabilizer ⟨I₂, hI₂⟩)
    rw [MetricCone.inner_comm (partitionValue W V) (u E), MetricCone.inner_comm (partitionValue W V) (layeredDigitSum S n η A),
      MetricCone.inner_comm (partitionValue W V)] at hb
    linarith
  have h2 : pairing2 (u E ⊞₂ layeredDigitSum S n η A) (partitionValue W V) ≤
      pairing2 (u C ⊞₂ layeredDigitSum S n η A) (partitionValue W V) + δ * norm2 (partitionValue W V) := by
    have hd := hshift E A hEANondeg
    rw [hESubAEqC] at hd
    have hl := MetricCone.inner_sub_le_norm_mul_dist (partitionValue W V) (u E ⊞₂ layeredDigitSum S n η A) (u C ⊞₂ layeredDigitSum S n η A)
    rw [MetricCone.inner_comm (partitionValue W V), MetricCone.inner_comm (partitionValue W V)] at hl
    have hm := mul_le_mul_of_nonneg_left hd (MetricCone.normOf_nonneg (partitionValue W V))
    linarith
  have h0 : pairing2 (ρ • partitionValue W C) (partitionValue W V) = 0 :=
    gram_eq_zero_of_indep hIndepCV (InFixedPolar.smul (polar_partitionElement hC.1) ρ) hSmulPartFixed hVFixed
  have h3 : pairing2 (u C ⊞₂ layeredDigitSum S n η A) (partitionValue W V) ≤
      pairing2 ((u C ⊞₂ layeredDigitSum S n η A) ⊞₂ ρ • partitionValue W C) (partitionValue W V) := by
    have hb := MetricCone.inner_box_left_of_compatible (partitionValue W V) (u C ⊞₂ layeredDigitSum S n η A) (ρ • partitionValue W C)
    rw [MetricCone.inner_comm (partitionValue W V) (u C ⊞₂ layeredDigitSum S n η A), MetricCone.inner_comm (partitionValue W V) (ρ • partitionValue W C),
      MetricCone.inner_comm (partitionValue W V)] at hb
    linarith
  have e1 : (u C ⊞₂ layeredDigitSum S n η A) ⊞₂ ρ • partitionValue W C = u C ⊞₂ (layeredDigitSum S n η A ⊞₂ ρ • partitionValue W C) := by
    rw [MetricCone.box_comm (u C) (layeredDigitSum S n η A), ← (dist_box_and_assoc_of_indep hIndepAC hAInPolar hAFixed hfC hSmulPartFixed).2]
    exact TowerApproximation.box_interchange_of_indep hIndepAC hAInPolar hAFixed hfC hSmulPartFixed
  have e2 : layeredDigitSum S n η A ⊞₂ ρ • partitionValue W C = layeredDigitSum S n η E ⊞₂ ρ • partitionValue W C := by
    have h := layeredDigitSum_shift_absorbed S id hη (fun μ _ => hEtaLe8 0 μ) hA hIndepAC
    rw [hAAddCEqE] at h
    exact h.symm
  have hJoinCommAssoc : u C ⊞₂ (layeredDigitSum S n η E ⊞₂ ρ • partitionValue W C) = layeredDigitSum S n η E ⊞₂ (u C ⊞₂ ρ • partitionValue W C) :=
    (TowerApproximation.box_interchange_of_indep hIndepEC hEInPolar hEFixed hfC hSmulPartFixed).symm
  have hPartCEq : partitionValue W C = partitionValue W (restrictTo J) :=
    (SignedDigitExpansion.Is.top hCOnJ).symm.trans
      (SignedDigitExpansion.Is.top ((Locality.copySupport_is_iff_ker_eq_agreeOn).2 (ker_restrict J)))
  have hX : InFixedPolar (u C ⊞₂ ρ • partitionValue W C) := by
    have hk := SupportedOn.eval_pairing_cancels (W := W) (hfC.supported_on_of_depends_on hCDependsOn)
    have hPartJProp : FinitelySupported (partitionValue W (restrictTo J)) :=
      ⟨J, (partitionElement_fixedByStabilizer (Locality.loc_restrict J)).supported_on_of_depends_on (Locality.restrict_dependsOn J)⟩
    have h := (polar_box_smul_opposites (partition_index_opposite J) ⟨polar_partitionElement (Locality.loc_restrict J), hPartJProp⟩
      ⟨SupportedStabilizerProjections.index_element_in_fixed_polar J, ⟨J, SupportedStabilizerProjections.supported_index_element J⟩⟩ hUCInPolar hk ρ).1
    rw [hPartCEq]
    exact h
  have hJoinFixed : Invariant2 C (u C ⊞₂ ρ • partitionValue W C) := TowerApproximation.fixed_box hfC hSmulPartFixed
  have h5 : pairing2 (layeredDigitSum S n η E ⊞₂ (u C ⊞₂ ρ • partitionValue W C)) (partitionValue W V) = pairing2 (layeredDigitSum S n η E) (partitionValue W V) := by
    rw [MetricCone.box_comm]
    exact DigitPartitions.gram_box_indep hIndepCEV hX hJoinFixed (hEFixed.mono (Locality.fst_factors_through_pair E V))
      (hVFixed.mono (Locality.snd_factors_through_pair E V))
  rw [e1, e2, hJoinCommAssoc, h5] at h3
  linarith

theorem gram_layered_mono {ξ η : ℕ → ℝ → ℝ≥0} (hξ : IsDecreasingProfile n ξ) (hη : IsDecreasingProfile n η)
    (hle : ∀ m μ, ξ m μ ≤ η m μ) {E : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 E) {Γ : Type} {V : SampleDomain → Γ}
    (hV : Loc V) :
    pairing2 (layeredDigitSum S n ξ E) (partitionValue W V) ≤ pairing2 (layeredDigitSum S n η E) (partitionValue W V) := by
  obtain ⟨B, hB⟩ := hη.2.1
  have hL := weighted_sum_mono S hξ hη (fun i μ _ => hle i μ)
  have hXiSpec := equivariant_polar_layered_digit_sum S hξ
  have h := gram_le_layered_of_shift_stable S hXiSpec.eqv (fun E' hRenamed => (hXiSpec.outputNode E' hRenamed).mean2) hXiSpec.outputNode
    (fun E' hRenamed => hXiSpec.eqv.perm_apply_eq_of_fixes_torsion hRenamed) hη hB (δ := 0) ?_ hE hV
  · simpa using h
  · intro E' D' hED
    have hSubPairNondeg : Uniform2 (pair2 (fun o => E' o - D' o) D') := by
      have h' := Uniform2.pair_add_function_of_snd hED (fun d => -d)
      simpa only [sub_eq_add_neg] using h'
    have h' := hL _ _ hSubPairNondeg
    simp only [sub_add_cancel] at h'
    rw [h', dist_self]

end ZetaTheory.SelectedCoordinatePairs
