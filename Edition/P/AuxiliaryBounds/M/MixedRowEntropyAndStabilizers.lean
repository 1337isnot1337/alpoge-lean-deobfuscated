/- Reading edition
Proves that zero first moment elements form a tangent realization, mixed rows have zero
moment, and the joint partition pairing with mixed rows dominates the weighted entropy sum
for independent variables.
-/

module
public import P.AuxiliaryBounds.W.WeightedSupportMassFunctional
public import P.AuxiliaryBounds.F.FieldAdaptedImageIsometry
public import P.AuxiliaryBounds.Q.QuantitativeNumberFieldModelBounds
public import P.PrimeCoordinates.F.FixedPointProjectionsInConeGeometry
public import P.PrimeCoordinates.F.FiniteSampleProbabilityAndBlocksPart2
public import P.Auxiliary.C.ConeDegreeAndLocalHeightEstimatesPart2
public import P.AuxiliaryBounds.L.LogWeightedPairingsAndEntropyScale
public import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry
public import P.AuxiliaryBounds.I.IndependentPartitionMixtures
public import P.AuxiliaryBounds.E.EquivariantStageFactorsOnBasicFiltrations
public import P.AuxiliaryBounds.S.StabilizerPairingGainLemmas
public import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
public import P.PrimeCoordinates.L.LocalEntropyAndDisagreementBounds
public import P.PrimeCoordinates.R.RenamingGroupConjugationLemmas
public import P.PrimeCoordinates.L.LocalConfigurationsAndEventProbabilities
public import P.Auxiliary.C.ConeMetricInnerProductLemmas

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ZeroEstimates.Field.Quantitative2.admissibleDefect
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L)

variable {κ : Type} [Fintype κ] [DecidableEq κ] {Γ : κ → Type} (Z : ∀ k, SampleDomain → Γ k) (s : κ → ℝ≥0)

theorem zeroMoment_tangentRealization : IsBoxCone {y : h.W.M.F | y.mean2 = 0} where
  zero := Filtration2.first_moment_eq_zero2
  smul c x hx := by
    show (c • x).mean2 = 0
    rw [Filtration2.degree_smul, show x.mean2 = 0 from hx, mul_zero]
  box x hx y hy := by
    show (x ⊞₂ y).mean2 = 0
    rw [Filtration2.degree_box, show x.mean2 = 0 from hx, show y.mean2 = 0 from hy, add_zero]

theorem center_eq_self_of_firstMoment_zero {y : h.W.M.F} (hy : y.mean2 = 0) : y.center2 = y := by
  unfold Filtration2.center2
  rw [hy, neg_zero, Filtration2.translate_zero]

theorem mixRows_firstMoment_eq_zero (hL : ∀ k, Loc (Z k)) : (mixRows h.W Z s).mean2 = 0 :=
  (zeroMoment_tangentRealization h).coneSum fun k _ => (zeroMoment_tangentRealization h).smul _ _ (h.W.degree_norm_embed (partitionPath_isAdapted (hL k))).1

theorem partitionElement_joint_eq_sum (hDataZ : mutuallyIndep Z) {Θ : κ → Type} {A : ∀ k, SampleDomain → Θ k} (hLocA2 : ∀ k, Loc (A k))
    (hDetermined18 : ∀ k, determinedBy (A k) (Z k)) :
    partitionValue h.W (fun o k => A k o) = coneSum Finset.univ fun k => partitionValue h.W (A k) := by
  obtain ⟨g, I, hd, hCoordinateDependence⟩ := hDataZ.exists_injective_variable_code
  apply MulAction.injective g
  beta_reduce
  rw [smul_finset_box_sum, smul_partitionElement g (loc_family_of_loc hLocA2)]
  have h1 : (fun k => g • partitionValue h.W (A k)) = fun k => partitionValue h.W (rename2 g (A k)) :=
    funext fun k => smul_partitionElement g (hLocA2 k)
  rw [h1]
  exact partition_eq_box_sum_of_disjoint h.W (Z := fun k => rename2 g (A k))
    (fun k => fun _ _ hxy => hDetermined18 k _ _ (hCoordinateDependence k hxy)) hd

theorem entropy_sum_le_gram_mixRows (hDataZ : mutuallyIndep Z) (hL : ∀ k, Loc (Z k)) {Θ : κ → Type} [∀ k, Fintype (Θ k)]
    {A : ∀ k, SampleDomain → Θ k} (hA : ∀ k, Uniform2 (A k)) (hDetermined18 : ∀ k, determinedBy (A k) (Z k)) :
    ∑ k, (s k : ℝ) * Real.log (Fintype.card (Θ k)) ≤ pairing2 (partitionValue h.W (fun o k => A k o)) (mixRows h.W Z s) := by
  have hLocA2 : ∀ k, Loc (A k) := fun k => (hL k).of_determined (hDetermined18 k)
  rw [partitionElement_joint_eq_sum h Z hDataZ hLocA2 hDetermined18, show mixRows h.W Z s = coneSum Finset.univ (fun k => s k • partitionValue h.W (Z k)) from rfl]
  haveI : h.W.IsDense := h.toExt.isDense
  have key := (indep_sum_with_extra_factor (W := h.W) hDataZ (AuxiliaryTheory.PrimeCoordinates.FiniteProbability.indep_const_unit (loc_family_of_loc hL))
    (𝒦 := fun k => {y : h.W.M.F | InFixedPolar y ∧ PrimeCoordinates.Invariant2 (Z k) y}) (fun k => zeroMoment_fixed_closed (h := h) (Z k))
    (fun k y hy => hy) (x := fun k => partitionValue h.W (A k)) (x' := fun k => s k • partitionValue h.W (Z k))
    (fun k => ⟨polar_partitionElement (hLocA2 k), (partitionElement_fixedByStabilizer (hLocA2 k)).mono (hDetermined18 k)⟩)
    (fun k => smul_partition_mem_zeroMoment_fixed (h := h) (hL k) (fun _ _ e => e) (s k))
    ((stabilizer_fixed_closed_subcone _).1.zero) ((stabilizer_fixed_closed_subcone _).1.zero)).2.2.1
  simp only [box_zero, gram_zero_left4, add_zero] at key
  rw [key]
  refine le_of_eq (Finset.sum_congr rfl fun k _ => ?_)
  rw [inner_smul_right2, inner_comm, gram_partitionElement_of_coarser (hL k) (hDetermined18 k), (hA k).H]

theorem entropy_sum_le_stage_pairing (hDataZ : mutuallyIndep Z) (hL : ∀ k, Loc (Z k)) {Θ : κ → Type} [∀ k, Fintype (Θ k)]
    {A : ∀ k, SampleDomain → Θ k} (hA : ∀ k, Uniform2 (A k)) (hDetermined18 : ∀ k, determinedBy (A k) (Z k)) (p : Place2 L) :
    ∑ k, (s k : ℝ) * Real.log (Fintype.card (Θ k)) ≤
      (h.stageFactor p).b (partitionValue h.W (fun o k => A k o)) ((h.stageFactor p).nu2 (mixRows h.W Z s)) := by
  have hLocA2 : ∀ k, Loc (A k) := fun k => (hL k).of_determined (hDetermined18 k)
  have h1 := StageEquivariance.gram_centered_le_pairing h p (partitionValue h.W (fun o k => A k o)) (mixRows h.W Z s)
  have hm : (partitionValue h.W (fun o k => A k o)).mean2 = 0 := (h.W.degree_norm_embed (partitionPath_isAdapted (loc_family_of_loc hLocA2))).1
  rw [center_eq_self_of_firstMoment_zero h hm, center_eq_self_of_firstMoment_zero h (mixRows_firstMoment_eq_zero h Z s hL)] at h1
  exact (entropy_sum_le_gram_mixRows h Z s hDataZ hL hA hDetermined18).trans h1

theorem in_fixed_polar_mix_rows (hDataZ : mutuallyIndep Z) (hL : ∀ k, Loc (Z k)) : InFixedPolar (mixRows h.W Z s) :=
  ((zeroMoment_fixed_closed (h := h) (fun o k => Z k o)).coneSum fun k _ =>
    smul_partition_mem_zeroMoment_fixed (h := h) (loc_family_of_loc hL) (fun _ _ e => congrFun e k) (s k)).1

theorem mixRows_fixedByStabilizer (hL : ∀ k, Loc (Z k)) : Invariant2 (fun o k => Z k o) (mixRows h.W Z s) :=
  (stabilizer_fixed_closed_subcone _).1.coneSum fun k _ => (stabilizer_fixed_closed_subcone _).1.smul _ _ ((partitionElement_fixedByStabilizer (hL k)).mono fun _ _ e => congrFun e k)

theorem exists_adapted_foldr_box_sum {ι : Type} [DecidableEq ι] (I : ι → Finset CoordSlot)
    (hd : Pairwise fun a b => Disjoint (I a) (I b)) (t : ι → ℝ≥0) (y : ι → PartitionPath CoordSlot)
    (hy : ∀ a, (y a).Adapted2 (I a)) :
    ∀ l : List ι, l.Nodup → ∃ x : PartitionPath CoordSlot, x.Adapted2 (l.toFinset.biUnion I) ∧
      h.W.F x = (l.map fun a => t a • h.W.F (y a)).foldr (· ⊞₂ ·) 0 := by
  classical
  intro l hl
  induction l with
  | nil => exact ⟨PartitionPath.topPath, PartitionPath.topPath_adapted, h.W.embed_base_eq_zero⟩
  | cons a l ih =>
    obtain ⟨ha, hl'⟩ := List.nodup_cons.mp hl
    obtain ⟨x, hx, hF⟩ := ih hl'
    have hda : Disjoint (I a) (l.toFinset.biUnion I) := by
      rw [Finset.disjoint_biUnion_right]
      intro b hb
      exact hd fun e => ha (e ▸ List.mem_toFinset.mp hb)
    obtain ⟨xa, hxa, hFa⟩ : ∃ xa : PartitionPath CoordSlot, xa.Adapted2 (I a) ∧ h.W.F xa = t a • h.W.F (y a) := by
      by_cases h0 : t a = 0
      · exact ⟨PartitionPath.topPath, PartitionPath.topPath_adapted, by rw [h0, MetricCone.zero_smul2]; exact h.W.embed_base_eq_zero⟩
      · exact ⟨(y a).scale_transfer_props (t a), (hy a).scale_transfer_props (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr h0)),
          h.W.scale (t a) (y a) h0 ⟨I a, hy a⟩⟩
    refine ⟨xa.add x, ?_, ?_⟩
    · rw [List.toFinset_cons, Finset.biUnion_insert]
      exact hxa.add hx hda
    · rw [h.W.add (I a) _ xa x hxa hx hda, hFa, hF]
      rfl

theorem mix_rows_admissible (hDataZ : mutuallyIndep Z) (hL : ∀ k, Loc (Z k)) : InAdaptedPathRange h (mixRows h.W Z s) := by
  classical
  obtain ⟨g, I, hd, hCoordinateDependence⟩ := hDataZ.exists_injective_variable_code
  have hy : ∀ k, (PartitionPath.F (Setoid.ker (rename2 g (Z k)))).Adapted2 (I k) :=
    fun k => PartitionPath.supported_F (dependsOn_iff_kerOn.mp (hCoordinateDependence k))
  obtain ⟨x, hx, hF⟩ := exists_adapted_foldr_box_sum h I hd s _ hy Finset.univ.toList (Finset.nodup_toList _)
  have hg : g • mixRows h.W Z s = coneSum Finset.univ fun k => s k • h.W.F (PartitionPath.F (Setoid.ker (rename2 g (Z k)))) := by
    unfold mixRows
    rw [smul_finset_box_sum]
    congr 1
    funext k
    rw [smul_comm g (s k), smul_partitionElement g (hL k)]
    rfl
  have hP : x.IsAdapted2 := ⟨_, hx⟩
  have hx' : h.W.F x = g • mixRows h.W Z s := by
    rw [hg, hF]
    rfl
  have hr : IsLocalRenaming (g⁻¹).1 := (g⁻¹).2
  refine ⟨x.move (g⁻¹).1, hP.move hr, ?_⟩
  rw [← h.W.actOn_embed (g⁻¹) hP, ← h.W.smul_eq_actOn, hx', inv_smul_smul]

theorem norm_sq_mix_rows (hDataZ : mutuallyIndep Z) (hL : ∀ k, Loc (Z k)) :
    norm2 (mixRows h.W Z s) ^ 2 = ∑ k, (s k : ℝ) ^ 2 * H (Z k) := by
  rw [← inner_self, gram_mixed_rows h.W ⟨2, two_ne_zero, by norm_num⟩ hDataZ hL s s]
  exact Finset.sum_congr rfl fun k _ => by ring

end ZeroEstimates.Field.Quantitative2.admissibleDefect
