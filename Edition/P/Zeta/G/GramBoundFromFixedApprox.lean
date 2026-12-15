/- Reading edition
Shows coordinate projections of nondegenerate inputs stay nondegenerate, and bounds a Gram
pairing of an approximating map by the reference pairing plus (δ + 3δ0) times a norm.
-/

module

public import P.ZeroEstimates.M.MultiCoordinateLayeredConeProperties
public import P.ZeroEstimates.S.SingleCoordinateLayeredDigitSumProperties
public import P.PrimeCoordinates.A.ApproximateShiftInvarianceOrder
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

namespace ZetaTheory.SieveParams.averagedWeightProfile

open ZeroEstimates ZeroEstimates.Cone AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {n : ℕ}
  {σ : Type} [Fintype σ] [DecidableEq σ]

omit [W.IsDense] in
private theorem nondegenerate_coord9 {F : SampleDomain → σ → ZMod (p ^ n)} (hF : Uniform2 F) (α : σ) :
    Uniform2 fun ω => F ω α :=
  ((nondegenerate_family_iff (E := fun α ω => F ω α)).1 hF).1 α

theorem gram_le_of_approx_fixed {s : ℕ → ℝ → ℝ≥0} (hs : IsDecreasingProfile n s) {u u₀ : (SampleDomain → σ → ZMod (p ^ n)) → W.M.F}
    {δ δ₀ : ℝ} (hu : Eqv u) (hfix : ∀ E, Uniform2 E → Invariant2 E (u E))
    (hle : ApproxLe δ u fun E => coneSum2 S n (fun _ => s) E)
    (hUPos : Eqv u₀) (hc₀ : ∀ E, Uniform2 E → fixedProj (u₀ E) = 0) (hN₀ : ∀ E, Uniform2 E → InFixedPolar (u₀ E))
    (hf₀ : ∀ E, Uniform2 E → Invariant2 E (u₀ E)) (hd₀ : ∀ E, Uniform2 E → dist (u E) (u₀ E) ≤ δ₀)
    {E : SampleDomain → σ → ZMod (p ^ n)} (hE : Uniform2 E) {Γ : Type} {V : SampleDomain → Γ} (hV : Loc V) :
    pairing2 (u E) (partitionValue W V) ≤ pairing2 (coneSum2 S n (fun _ => s) E) (partitionValue W V) + (δ + 3 * δ₀) * norm2 (partitionValue W V) := by
  clear hu hfix hUPos hc₀
  obtain ⟨ρ, hρ⟩ := hs.2.1
  obtain ⟨I₁, hI₁⟩ := hE.1
  obtain ⟨I₂, hI₂⟩ := hV
  have hPairDependsOn : DependsOn (pair2 E V) ((I₁ ∪ I₂ : Finset CoordSlot) : Set CoordSlot) :=
    Locality.pair_dependsOn_support hI₁ hI₂
  obtain ⟨C, J, hDisjoint, hC, hJSpec⟩ := exists_disjoint_uniform_copy (σ → ZMod (p ^ n)) (I₁ ∪ I₂)
  have hCDependsOn : DependsOn C (J : Set CoordSlot) := Locality.dependsOn_of_copySupport_is hJSpec
  have hCIndepPair : Indep C (pair2 E V) := indep_of_disjoint_supports hCDependsOn hPairDependsOn hDisjoint.symm
  have hCE : Indep C E :=
    hCIndepPair.mono (Locality.factors_through_self C) (Locality.fst_factors_through_pair E V)
  have hIndepCV : Indep C V :=
    hCIndepPair.mono (Locality.factors_through_self C) (Locality.snd_factors_through_pair E V)
  have hCENondeg : Uniform2 (pair2 C E) := nondegenerate_pair_iff.2 ⟨hC, hE, hCE⟩
  obtain ⟨A, hADef⟩ : ∃ A : SampleDomain → σ → ZMod (p ^ n), A = fun ω => E ω - C ω := ⟨_, rfl⟩
  have hAC : Uniform2 (pair2 A C) := by
    have h := Uniform2.pair_add_function_of_snd hCENondeg.swap (fun c => -c)
    rw [hADef]
    simpa only [sub_eq_add_neg] using h
  have hCA : Uniform2 (pair2 C A) := hAC.swap
  have hA : Uniform2 A := hAC.toPaired
  have hIndepAC : Indep A C := hAC.linear_independent_of_cover
  have hEC : Indep E C := hCE.symm
  have hAddACEqE : (fun ω => A ω + C ω) = E := by
    funext ω
    rw [hADef]
    exact sub_add_cancel (E ω) (C ω)
  have hAddCAEqE : (fun ω => C ω + A ω) = E := by
    funext ω
    rw [hADef]
    exact add_sub_cancel (C ω) (E ω)
  have hB : ∀ _ : σ, IsDecreasingProfile n s := fun _ => hs
  have hNB := cone_sum_equivariant_polar S hB
  have hAPolar : InFixedPolar (coneSum2 S n (fun _ => s) A) := hNB.outputNode A hA
  have hAFixed : Invariant2 A (coneSum2 S n (fun _ => s) A) := cone_sum_fixed_by_stabilizer S hB hA
  have hEPolar : InFixedPolar (coneSum2 S n (fun _ => s) E) := hNB.outputNode E hE
  have hEFixed : Invariant2 E (coneSum2 S n (fun _ => s) E) := cone_sum_fixed_by_stabilizer S hB hE
  have hVFixed : Invariant2 V (partitionValue W V) := partitionElement_fixedByStabilizer ⟨I₂, hI₂⟩
  have hPolarC : InFixedPolar (u₀ C) := hN₀ C hC
  have hfC : Invariant2 C (u₀ C) := hf₀ C hC
  have hSmulPartFixed : Invariant2 C (ρ • partitionValue W C) := TowerApproximation.fixed_smul (partitionElement_fixedByStabilizer hC.1) ρ
  have hδ₀ : 0 ≤ δ₀ := dist_nonneg.trans (hd₀ C hC)
  have hPartitionNormNonneg : 0 ≤ norm2 (partitionValue W V) := MetricCone.normOf_nonneg (partitionValue W V)
  have hpos : 0 ≤ pairing2 (coneSum2 S n (fun _ => s) A) (partitionValue W V) := by
    rw [MetricCone.inner_comm]
    show 0 ≤ pairing2 (partitionValue W V) (coneSum Finset.univ fun α => layeredDigitSum S n s fun ω => A ω α)
    refine le_trans (Finset.sum_nonneg fun α _ => ?_) (sum_inner_le_inner_finset_box_sum (partitionValue W V) Finset.univ _)
    rw [MetricCone.inner_comm]
    exact gram_layered_digit_sum_nonneg S hs (nondegenerate_coord9 hA α) (hVFixed.fixed_by_finite_coord_stabilizer ⟨I₂, hI₂⟩)
  have h1 : pairing2 (u E) (partitionValue W V) ≤ pairing2 (u E ⊞₂ coneSum2 S n (fun _ => s) A) (partitionValue W V) := by
    have hb := MetricCone.inner_box_left_of_compatible (partitionValue W V) (u E) (coneSum2 S n (fun _ => s) A)
    rw [MetricCone.inner_comm (partitionValue W V) (u E), MetricCone.inner_comm (partitionValue W V) (coneSum2 S n (fun _ => s) A),
      MetricCone.inner_comm (partitionValue W V)] at hb
    linarith
  have h2 : pairing2 (u E ⊞₂ coneSum2 S n (fun _ => s) A) (partitionValue W V) ≤
      pairing2 (u C ⊞₂ coneSum2 S n (fun _ => s) A) (partitionValue W V) + δ * norm2 (partitionValue W V) := by
    have hd : dist (u E ⊞₂ coneSum2 S n (fun _ => s) A) (u C ⊞₂ coneSum2 S n (fun _ => s) A) ≤ δ := by
      have h := hle C A hCA
      rw [hAddCAEqE] at h
      exact h
    have hl := MetricCone.inner_sub_le_norm_mul_dist (partitionValue W V) (u E ⊞₂ coneSum2 S n (fun _ => s) A)
      (u C ⊞₂ coneSum2 S n (fun _ => s) A)
    rw [MetricCone.inner_comm (partitionValue W V), MetricCone.inner_comm (partitionValue W V)] at hl
    have hm := mul_le_mul_of_nonneg_left hd hPartitionNormNonneg
    linarith
  have h2' : pairing2 (u C ⊞₂ coneSum2 S n (fun _ => s) A) (partitionValue W V) ≤
      pairing2 (u₀ C ⊞₂ coneSum2 S n (fun _ => s) A) (partitionValue W V) + δ₀ * norm2 (partitionValue W V) := by
    have hd : dist (u C ⊞₂ coneSum2 S n (fun _ => s) A) (u₀ C ⊞₂ coneSum2 S n (fun _ => s) A) ≤ δ₀ := by
      have h := MetricCone.dist_box_eq_of_compatible (u C) (coneSum2 S n (fun _ => s) A) (u₀ C) (coneSum2 S n (fun _ => s) A)
      rw [dist_self, add_zero] at h
      exact h.trans (hd₀ C hC)
    have hl := MetricCone.inner_sub_le_norm_mul_dist (partitionValue W V) (u C ⊞₂ coneSum2 S n (fun _ => s) A)
      (u₀ C ⊞₂ coneSum2 S n (fun _ => s) A)
    rw [MetricCone.inner_comm (partitionValue W V), MetricCone.inner_comm (partitionValue W V)] at hl
    have hm := mul_le_mul_of_nonneg_left hd hPartitionNormNonneg
    linarith
  have h0 : pairing2 (ρ • partitionValue W C) (partitionValue W V) = 0 :=
    gram_eq_zero_of_indep hIndepCV (InFixedPolar.smul (polar_partitionElement hC.1) ρ) hSmulPartFixed hVFixed
  have h3 : pairing2 (u₀ C ⊞₂ coneSum2 S n (fun _ => s) A) (partitionValue W V) ≤
      pairing2 ((u₀ C ⊞₂ coneSum2 S n (fun _ => s) A) ⊞₂ ρ • partitionValue W C) (partitionValue W V) := by
    have hb := MetricCone.inner_box_left_of_compatible (partitionValue W V) (u₀ C ⊞₂ coneSum2 S n (fun _ => s) A) (ρ • partitionValue W C)
    rw [MetricCone.inner_comm (partitionValue W V) (u₀ C ⊞₂ coneSum2 S n (fun _ => s) A), MetricCone.inner_comm (partitionValue W V) (ρ • partitionValue W C),
      MetricCone.inner_comm (partitionValue W V)] at hb
    linarith
  have e1 : (u₀ C ⊞₂ coneSum2 S n (fun _ => s) A) ⊞₂ ρ • partitionValue W C =
      u₀ C ⊞₂ (coneSum2 S n (fun _ => s) A ⊞₂ ρ • partitionValue W C) := by
    rw [MetricCone.box_comm (u₀ C) (coneSum2 S n (fun _ => s) A), ← (dist_box_and_assoc_of_indep hIndepAC hAPolar hAFixed hfC hSmulPartFixed).2]
    exact TowerApproximation.box_interchange_of_indep hIndepAC hAPolar hAFixed hfC hSmulPartFixed
  have e2 : coneSum2 S n (fun _ => s) A ⊞₂ ρ • partitionValue W C = coneSum2 S n (fun _ => s) E ⊞₂ ρ • partitionValue W C := by
    have h := cone_sum_le_scaled_partition S hB (fun _ μ _ => hρ 0 μ) A C hAC
    rw [hAddACEqE] at h
    exact h.symm
  have hPartitionAddEq : u₀ C ⊞₂ (coneSum2 S n (fun _ => s) E ⊞₂ ρ • partitionValue W C) =
      coneSum2 S n (fun _ => s) E ⊞₂ (u₀ C ⊞₂ ρ • partitionValue W C) :=
    (TowerApproximation.box_interchange_of_indep hEC hEPolar hEFixed hfC hSmulPartFixed).symm
  have hPartCEq : partitionValue W C = partitionValue W (restrictTo J) :=
    (SignedDigitExpansion.Is.top hJSpec).symm.trans
      (SignedDigitExpansion.Is.top ((Locality.copySupport_is_iff_ker_eq_agreeOn).2 (ker_restrict J)))
  have hX : InFixedPolar (u₀ C ⊞₂ ρ • partitionValue W C) := by
    have hk := SupportedOn.eval_pairing_cancels (W := W) (hfC.supported_on_of_depends_on hCDependsOn)
    have hPartJProp : FinitelySupported (partitionValue W (restrictTo J)) :=
      ⟨J, (partitionElement_fixedByStabilizer (Locality.loc_restrict J)).supported_on_of_depends_on (Locality.restrict_dependsOn J)⟩
    have h := (polar_box_smul_opposites (partition_index_opposite J) ⟨polar_partitionElement (Locality.loc_restrict J), hPartJProp⟩
      ⟨SupportedStabilizerProjections.index_element_in_fixed_polar J, ⟨J, SupportedStabilizerProjections.supported_index_element J⟩⟩ hPolarC hk ρ).1
    rw [hPartCEq]
    exact h
  have hFixedSum : Invariant2 C (u₀ C ⊞₂ ρ • partitionValue W C) := TowerApproximation.fixed_box hfC hSmulPartFixed
  have h5 : pairing2 (coneSum2 S n (fun _ => s) E ⊞₂ (u₀ C ⊞₂ ρ • partitionValue W C)) (partitionValue W V) =
      pairing2 (coneSum2 S n (fun _ => s) E) (partitionValue W V) := by
    rw [MetricCone.box_comm]
    exact DigitPartitions.gram_box_indep hCIndepPair hX hFixedSum (hEFixed.mono (Locality.fst_factors_through_pair E V))
      (hVFixed.mono (Locality.snd_factors_through_pair E V))
  rw [e1, e2, hPartitionAddEq, h5] at h3
  have hDeltaNormNonneg : 0 ≤ δ₀ * norm2 (partitionValue W V) := mul_nonneg hδ₀ hPartitionNormNonneg
  have hsplit : (δ + 3 * δ₀) * norm2 (partitionValue W V) = δ * norm2 (partitionValue W V) + δ₀ * norm2 (partitionValue W V) + 2 * (δ₀ * norm2 (partitionValue W V)) := by
    ring
  rw [hsplit]
  linarith

end ZetaTheory.SieveParams.averagedWeightProfile
