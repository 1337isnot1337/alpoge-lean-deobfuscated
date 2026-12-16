/- Reading edition
Combines orthogonality of supported points with tail complement sums to show the full lift
sum and the correction sum are opposite, and that the subspace lift sums cancel against
both.
-/

module

public import P.AuxiliaryBounds.E.EvenOddDigitShearCompatibility

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.SignedDigitExpansion
export _root_.AuxiliaryTheory.PrimeCoordinates.SignedDigitExpansion (IsAdapted)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.SignedDigitExpansion
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Locality
export _root_.AuxiliaryTheory.PrimeCoordinates.Locality (depends_off_of_disjoint)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Locality
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Invariant2
export _root_.AuxiliaryTheory.PrimeCoordinates.Invariant2 (agreeOff)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Invariant2
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.IsBoxCone
export _root_.AuxiliaryTheory.PrimeCoordinates.IsBoxCone (coneSum)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.IsBoxCone
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
export _root_.AuxiliaryTheory.PrimeCoordinates (exists_flatSubcone_of_indep finset_box_sum_insert_of_flat)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.MixedLift.PolarFixedPair
export _root_.AuxiliaryTheory.PrimeCoordinates.MixedLift.PolarFixedPair (symm)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.MixedLift.PolarFixedPair
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.MixedLift
export _root_.AuxiliaryTheory.PrimeCoordinates.MixedLift (polarFixedPair_zero)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.MixedLift
namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.PrimeCoordinates

open MetricCone CompleteCATZeroSpace

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j d : ℕ}

namespace MixedLift
open _root_.AuxiliaryTheory.PrimeCoordinates.MixedLift

theorem orthogonal_index_partition_of_supported_on [W.IsDense] {I : Finset CoordSlot} {y : W.M.F} (hy : SupportedOn I y) :
    MetricCone.Orthogonal2 (indexElement W I) (partitionValue W (restrictTo I)) y := by
  have hk := SignedDigitExpansion.cancelsOnSteps_of_on (W := W) (copy_support_on_iff_supported_on.2 hy)
  rw [copy_support_top, copy_support_neg] at hk
  exact ((partition_index_opposite I).compatible_iff_params_ok.1 hk).symm

theorem neg_box_top_eq_zero (I : Finset CoordSlot) : indexElement W I ⊞₂ partitionValue W (restrictTo I) = 0 :=
  (partition_index_opposite I).symm

theorem box_assoc_index_element_of_supported_on [W.IsDense] {I : Finset CoordSlot} {x y : W.M.F} (hx : SupportedOn I x)
    (hy : SupportedOn I y) : x ⊞₂ (y ⊞₂ indexElement W I) = x ⊞₂ y ⊞₂ indexElement W I :=
  (MetricCone.Orthogonal2.box_assoc2 (neg_box_top_eq_zero I) (orthogonal_index_partition_of_supported_on hx) (orthogonal_index_partition_of_supported_on hy)).symm

theorem coordinate_expansion_neg_eq_erase_box {g : LinearGroup p j} (hg : finitaryLinearGroup.Support2 g d) {i : ℕ} (hi : i < d) : (coordinateExpansion evenEmbedding g i).neg2 W =
    coneSum ((Finset.range d).erase i) (fun i' => partitionValue W (evenForm (basisImage g i'))) ⊞₂
      indexElement W (initialCoordSet (p ^ (j + 1)) evenEmbedding d) := by
  have hq := (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow j.succ_ne_zero p)
  have hdis : Disjoint ({digitIndex (p ^ (j + 1)) (evenEmbedding i)} : Finset CoordSlot)
      (digitIndices (p ^ (j + 1)) evenEmbedding ((Finset.range d).erase i)) := by
    rw [Finset.disjoint_singleton_left, digitIndices, Finset.mem_image]
    rintro ⟨a, ha, e⟩
    exact (Finset.mem_erase.1 ha).1 (evenEmbedding.injective (by simpa [digitIndex] using congrArg Prod.snd e))
  have hUnionEq : ({digitIndex (p ^ (j + 1)) (evenEmbedding i)} : Finset CoordSlot) ∪
      digitIndices (p ^ (j + 1)) evenEmbedding ((Finset.range d).erase i) = initialCoordSet (p ^ (j + 1)) evenEmbedding d := by
    rw [← Finset.insert_eq, initialCoordSet]
    conv_rhs => rw [← Finset.insert_erase (Finset.mem_range.2 hi)]
    rw [Finset.image_insert]
  show (rho2 _ evenEmbedding g) • indexElement W {digitIndex (p ^ (j + 1)) (evenEmbedding i)} = _
  rw [indexElement_eq_box_union hdis, hUnionEq, smul_box2, rho_smul_partition_element_digit_indices]
  exact congrArg _ (Admissibility.smul_indexElement_of_renaming2 (rho_renaming_of_supportedOn evenEmbedding hq hg))

variable [W.IsDense] {D : WeightedSupportData W} {η l : ℝ} (h : WindowBounds p η l) {G : DigitFamily W j}
  (hG : Good D η l j G) {g : LinearGroup p j}

include h hG

theorem tail_complement_sum_polar_and_fixed {L : SampleDomain → ZMod (p ^ (j + 1))} (hL : Uniform2 L) :
    InFixedPolar (shiftedComplementSum D η l j L) ∧ Invariant2 L (shiftedComplementSum D η l j L) :=
  ⟨(Good.equivariant_polar_family_tail_complement h hG).outputNode L hL, Eqv.perm_apply_eq_of_fixes_torsion (Good.equivariant_polar_family_tail_complement h hG).eqv hL⟩

theorem polar_fixed_pair_prepend_digit_tail {L : SampleDomain → ZMod (p ^ (j + 1))} (hL : Uniform2 L) : PolarFixedPair L (prependDigit G L) (shiftedComplementSum D η l j L) :=
  ⟨(Good.equivariant_polar_family_prepend_digit h hG).outputNode L hL, (tail_complement_sum_polar_and_fixed h hG hL).1,
    by rw [Good.prepend_digit_box_tail_eq_partition_element h hG hL]; exact partition_equivariant_polar.outputNode L hL, Eqv.perm_apply_eq_of_fixes_torsion (Good.equivariant_polar_family_prepend_digit h hG).eqv hL,
    (tail_complement_sum_polar_and_fixed h hG hL).2⟩

theorem tail_complement_box_sum_polar_and_fixed (g : LinearGroup p j) (s : Finset ℕ) {t : Finset ℕ}
    (ht : ∀ i ∈ s, (basisImage g i).support ⊆ t) :
    InFixedPolar (coneSum s fun i => shiftedComplementSum D η l j (evenForm (basisImage g i))) ∧
      Invariant2 (restrictTo (digitIndices (p ^ (j + 1)) evenEmbedding t)) (coneSum s fun i => shiftedComplementSum D η l j (evenForm (basisImage g i))) :=
  ⟨(finsetBoxSum_polarFixed_of_indep (independent_survives g s) fun i _ => PolarFixedPair.symm (polar_fixed_pair_prepend_digit_tail h hG (nondegenerate_even_linear_form_survives2 g i))).1,
    IsBoxCone.coneSum (stabilizer_fixed_closed_subcone _).1 fun i hi =>
      Invariant2.mono (tail_complement_sum_polar_and_fixed h hG (nondegenerate_even_linear_form_survives2 g i)).2 (pair_index_mutual_dependence (triple_form_depends_on_digit_indices evenEmbedding (ht i hi)))⟩

theorem full_lift_sum_eq_box_sum_prepend_digit (hg : finitaryLinearGroup.Support2 g d) :
    fullSubspaceLiftSum G d = coneSum (Finset.range d) fun i => prependDigit G (evenForm (basisImage g i)) := by
  show levelContribution G (initialCoordSubspace p d) d = _
  rw [subspace_lift_sum_eq_mixed_basis_lift_sum h hG (is_adapted_basis_range_first_coords hg), mixed_lift_sum_eq_box_sum_range]
  exact finsetBoxSum_congr fun i hi => congrFun (point_to_model_of_true G hi) _

theorem full_lift_sum_box_tail_eq_partition_element (hg : finitaryLinearGroup.Support2 g d) :
    fullSubspaceLiftSum G d ⊞₂ coneSum (Finset.range d) (fun i => shiftedComplementSum D η l j (evenForm (basisImage g i))) =
      partitionValue W (restrictTo (initialCoordSet (p ^ (j + 1)) evenEmbedding d)) := by
  rw [full_lift_sum_eq_box_sum_prepend_digit h hG hg, partition_element_initial_coords_eq_box_sum evenEmbedding hg,
    (finsetBoxSum_polarFixed_of_indep (independent_survives g _) fun i _ => polar_fixed_pair_prepend_digit_tail h hG (nondegenerate_even_linear_form_survives2 g i)).2.2]
  exact finsetBoxSum_congr fun i _ => Good.prepend_digit_box_tail_eq_partition_element h hG (nondegenerate_even_linear_form_survives2 g i)

theorem supported_on_subspace_lift_sum {baseSubmodule : Submodule (ZMod p) (CoordSpace p)} (hB : baseSubmodule ≤ initialCoordSubspace p d) :
    SupportedOn (initialCoordSet (p ^ (j + 1)) evenEmbedding d) (levelContribution G baseSubmodule d) :=
  Invariant2.supported_on_of_depends_on (subspace_lift_sum_polar_fixed_gram_nonneg h hG hB).2.1 (restrict_dependsOn _)

end MixedLift

open MixedLift

variable [W.IsDense] {D : WeightedSupportData W} {η l : ℝ} (h : WindowBounds p η l) {G : DigitFamily W j}
  (hG : Good D η l j G)

include h hG

private theorem adapted_basis_lift_of_le {n : ℕ} (hn : d ≤ n) :
    SignedDigitExpansion.IsAdapted W (SignedDigitExpansion.copySupport (initialCoordSet (p ^ (j + 1)) evenEmbedding d)) (G.up (j + 1) (evenForm (basisVector n))) := by
  have hU : Uniform2 (evenForm (basisVector (p := p) (j := j) n)) :=
    nondegenerate_even_linear_form (by rw [reduce_coeffs_basis]; exact Finsupp.single_ne_zero.2 one_ne_zero)
  refine Invariant2.agreeOff (Eqv.perm_apply_eq_of_fixes_torsion (Good.up_properties_of_le h hG j.le_succ).1.eqv hU)
    (Locality.depends_off_of_disjoint ?_ (triple_form_depends_on_digit_indices evenEmbedding (s := {n}) ?_))
  · simp only [initialCoordSet, digitIndices, Finset.disjoint_left, Finset.mem_image, Finset.mem_range,
      Finset.mem_singleton]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, rfl, e⟩
    have := evenEmbedding.injective (by simpa [digitIndex] using congrArg Prod.snd e)
    omega
  · rw [basisVector]; exact Finsupp.support_single_subset

theorem opposite_lift_sum_properties {g : LinearGroup p j} (hg : finitaryLinearGroup.Support2 g d) :
    Filtration2.IsOpposite (fullSubspaceLiftSum G d) (oppositeLiftSum D η l g d) ∧ InFixedPolar (oppositeLiftSum D η l g d) ∧
    SupportedOn (initialCoordSet (p ^ (j + 1)) evenEmbedding d) (oppositeLiftSum D η l g d) ∧
    (∀ baseSubmodule d', baseSubmodule ≤ initialCoordSubspace p d → d ≤ d' → Filtration2.CancelsOnSteps (fullSubspaceLiftSum G d) (oppositeLiftSum D η l g d) (levelContribution G baseSubmodule d')) ∧
    ∀ a : PrimePowerCoordSpace p j, reduceCoeffs a ≠ 0 → a.support ⊆ Finset.range d →
      Filtration2.CancelsOnSteps (fullSubspaceLiftSum G d) (oppositeLiftSum D η l g d) (G.up (j + 1) (evenForm a)) := by
  obtain ⟨hBoxFixed, hBoxPolar⟩ :=
    tail_complement_box_sum_polar_and_fixed h hG g (Finset.range d) fun i hi => hg.2 i (Finset.mem_range.1 hi)
  have hLiftProps : InFixedPolar (fullSubspaceLiftSum G d) ∧ (SignedDigitExpansion.copySupport (initialCoordSet (p ^ (j + 1)) evenEmbedding d)).On2 (fullSubspaceLiftSum G d) :=
    ⟨(subspace_lift_sum_polar_fixed_gram_nonneg h hG le_rfl).1, copy_support_on_iff_supported_on.2 (supported_on_subspace_lift_sum h hG le_rfl)⟩
  have hc := composeLeft hLiftProps ⟨hBoxFixed, copy_support_on_iff_supported_on.2 (Invariant2.supported_on_of_depends_on hBoxPolar (restrict_dependsOn _))⟩
    (by rw [copy_support_top]; exact full_lift_sum_box_tail_eq_partition_element h hG hg)
  rw [copy_support_neg, copy_support_top] at hc; obtain ⟨hCopy, hN, hon, hCopyTop⟩ := hc
  refine ⟨hCopy, hN, copy_support_on_iff_supported_on.1 hon, fun baseSubmodule d' hB hd => ?_, fun a ha hs => ?_⟩
  · induction d', hd using Nat.le_induction with
    | base => exact (hCopyTop _ (copy_support_on_iff_supported_on.2 (supported_on_subspace_lift_sum h hG hB))).2 (by
        rw [gram_subspace_lift_sum_partition_eq h hG hB]; linarith [(subspace_lift_sum_polar_fixed_gram_nonneg h hG hB).2.2 _ ⟨_, hBoxPolar⟩])
    | succ n hn ih =>
      rw [subspace_lift_sum_succ h hG (hB.trans (firstCoordsSubmodule_mono hn))]
      exact hCopy.compatible_box ih (cancellation_and_gram_of_adapted hCopy hLiftProps ⟨hN, hon⟩ (adapted_basis_lift_of_le h hG hn)).1
  obtain ⟨g', s', i, hGPrime, hi, rfl⟩ :=
    exists_adapted_basis_with_vector (bot_le : (⊥ : Submodule (ZMod p) (CoordSpace p)) ≤ initialCoordSubspace p d) ha hs
  have hFixLevel := Good.up_properties_of_le h hG j.le_succ
  have hGenNondeg := nondegenerate_even_linear_form_survives2 g' i
  have hfix : Invariant2 (evenForm (basisImage g' i)) (DigitFamily.up (j + 1) G (evenForm (basisImage g' i))) := Eqv.perm_apply_eq_of_fixes_torsion hFixLevel.1.eqv hGenNondeg
  refine (hCopyTop _ (copy_support_on_iff_supported_on.2 (Invariant2.supported_on_of_depends_on hfix (triple_form_depends_on_digit_indices evenEmbedding hs)))).2 ?_
  have htop : MetricCone.pairing2 (DigitFamily.up (j + 1) G (evenForm (basisImage g' i))) (partitionValue W (restrictTo (initialCoordSet (p ^ (j + 1)) evenEmbedding d))) =
      j * logWindowWidth η := by
    rw [partition_element_initial_coords_eq_box_sum evenEmbedding hGPrime.1, inner_comm,
      (finsetBoxSum_box_single_of_indep (independent_survives g' (Finset.range d))
        (fun i' _ => ⟨partition_equivariant_polar.outputNode _ (nondegenerate_even_linear_form_survives2 g' i'), Eqv.perm_apply_eq_of_fixes_torsion partition_equivariant_polar.eqv (nondegenerate_even_linear_form_survives2 g' i')⟩)
        (Finset.mem_range.2 hi) (PolarFixedPair.symm (polar_fixed_pair_partition_element hGenNondeg ⟨hFixLevel.1.outputNode _ hGenNondeg, hfix⟩))).1]
    exact hFixLevel.2.2.2.2.1 _ hGenNondeg
  have hValueEq : MetricCone.pairing2 (fullSubspaceLiftSum G d) (DigitFamily.up (j + 1) G (evenForm (basisImage g' i))) = j * logWindowWidth η :=
    gram_subspace_lift_sum_up_even_linear_form h hG le_rfl ha hs
  rw [htop, inner_comm _ (fullSubspaceLiftSum G d), hValueEq]
  linarith [gram_nonneg_of_le_self hFixLevel.1 hFixLevel.2.1 hGenNondeg (⟨_, hBoxPolar⟩ : FixedByFiniteCoordStabilizer _)]

theorem MixedLift.exists_fixed_correction_prepend_digit {g : LinearGroup p j} (hg : finitaryLinearGroup.Support2 g d) {i : ℕ} (hi : i < d) :
    ∃ c : W.M.F, Invariant2 (restrictTo (initialCoordSet (p ^ (j + 1)) evenEmbedding d)) c ∧
      prependDigit G (evenForm (basisImage g i)) ⊞₂ (coordinateExpansion evenEmbedding g i).neg2 W =
        (fullSubspaceLiftSum G d ⊞₂ c) ⊞₂ indexElement W (initialCoordSet (p ^ (j + 1)) evenEmbedding d) := by
  have hfi := fun i' => polar_fixed_pair_prepend_digit_tail h hG (nondegenerate_even_linear_form_survives2 g i')
  have hFixedImp : ∀ i' ∈ Finset.range d, ∀ x : W.M.F, Invariant2 (evenForm (basisImage g i')) x →
      Invariant2 (restrictTo (initialCoordSet (p ^ (j + 1)) evenEmbedding d)) x := fun i' hi' x hx =>
    Invariant2.mono hx (pair_index_mutual_dependence (triple_form_depends_on_digit_indices evenEmbedding (hg.2 i' (Finset.mem_range.1 hi'))))
  let u := fun i' => if i' = i then prependDigit G (evenForm (basisImage g i')) else partitionValue W (evenForm (basisImage g i'))
  let c' := fun i' => if i' = i then 0 else shiftedComplementSum D η l j (evenForm (basisImage g i'))
  refine ⟨coneSum (Finset.range d) c', IsBoxCone.coneSum (stabilizer_fixed_closed_subcone _).1 fun i' hi' => ?_, ?_⟩
  · dsimp only [c']; split_ifs
    exacts [(stabilizer_fixed_closed_subcone _).1.zero, hFixedImp i' hi' _ (tail_complement_sum_polar_and_fixed h hG (nondegenerate_even_linear_form_survives2 g i')).2]
  obtain ⟨K, hK, hKBound, -⟩ := exists_flatSubcone_of_indep (independent_survives g (Finset.range d)) (x := fun a => u a) fun a => by
    dsimp only [u]; split_ifs
    exacts [⟨(hfi a).outputNode, (hfi a).fix⟩,
      ⟨partition_equivariant_polar.outputNode _ (nondegenerate_even_linear_form_survives2 g a), Eqv.perm_apply_eq_of_fixes_torsion partition_equivariant_polar.eqv (nondegenerate_even_linear_form_survives2 g a)⟩]
  have hErase := finset_box_sum_insert_of_flat hK (Finset.notMem_erase i (Finset.range d)) (u := u) fun i' hi' =>
    hKBound ⟨i', Finset.insert_erase (Finset.mem_range.2 hi) ▸ hi'⟩
  rw [Finset.insert_erase (Finset.mem_range.2 hi)] at hErase
  have hL : SupportedOn (initialCoordSet (p ^ (j + 1)) evenEmbedding d)
      (coneSum ((Finset.range d).erase i) fun i' => partitionValue W (evenForm (basisImage g i'))) :=
    Invariant2.supported_on_of_depends_on (IsBoxCone.coneSum (stabilizer_fixed_closed_subcone _).1 fun i' hi' => hFixedImp i' (Finset.mem_of_mem_erase hi') _
      (Eqv.perm_apply_eq_of_fixes_torsion partition_equivariant_polar.eqv (nondegenerate_even_linear_form_survives2 g i'))) (restrict_dependsOn _)
  rw [coordinate_expansion_neg_eq_erase_box hg hi,
    box_assoc_index_element_of_supported_on (Invariant2.supported_on_of_depends_on (hFixedImp i (Finset.mem_range.2 hi) _ (hfi i).fix) (restrict_dependsOn _)) hL,
    full_lift_sum_eq_box_sum_prepend_digit h hG hg,
    (finsetBoxSum_polarFixed_of_indep (Z := fun i' => evenForm (basisImage g i')) (independent_survives g (Finset.range d)) fun i' _ => ?_).2.2]
  · congr 1
    rw [show (coneSum ((Finset.range d).erase i) fun i' => partitionValue W (evenForm (basisImage g i'))) =
        coneSum ((Finset.range d).erase i) u from
      finsetBoxSum_congr fun i' hi' => by simp [u, Finset.ne_of_mem_erase hi'],
      ← show u i = prependDigit G (evenForm (basisImage g i)) by simp [u], ← hErase]
    exact finsetBoxSum_congr fun i' _ => by by_cases e : i' = i <;>
      simp [u, c', e, MetricCone.box_comm _ (0 : W.M.F), MetricCone.zero_box,
        Good.prepend_digit_box_tail_eq_partition_element h hG (nondegenerate_even_linear_form_survives2 g i')]
  · dsimp only [c']; split_ifs
    exacts [polarFixedPair_zero (hfi i').outputNode (hfi i').fix, polar_fixed_pair_prepend_digit_tail h hG (nondegenerate_even_linear_form_survives2 g i')]

theorem opposite_and_eventually_gram_eq_zero (g : LinearGroup p j) (i : ℕ) :
    Filtration2.IsOpposite (shiftedComplementSum D η l j (evenForm (basisImage g i))) (prependDigit G (evenForm (basisImage g i)) ⊞₂ (coordinateExpansion evenEmbedding g i).neg2 W) ∧
    ∀ᶠ d in atTop, ∀ baseSubmodule ≤ initialCoordSubspace p d, pairing2 (levelContribution G baseSubmodule d) (shiftedComplementSum D η l j (evenForm (basisImage g i))) = 0 ∧
      pairing2 (levelContribution G baseSubmodule d) (prependDigit G (evenForm (basisImage g i)) ⊞₂ (coordinateExpansion evenEmbedding g i).neg2 W) = 0 := by
  have hPairingNegLeft := polar_fixed_pair_prepend_digit_tail h hG (nondegenerate_even_linear_form_survives2 g i)
  have hComposed := (composeLeft ⟨hPairingNegLeft.polarPrime, hPairingNegLeft.fix'.on (coordinate_expansion_is_even_linear_form g i).ge⟩ ⟨hPairingNegLeft.outputNode, hPairingNegLeft.fix.on (coordinate_expansion_is_even_linear_form g i).ge⟩
      (by rw [MetricCone.box_comm, Good.prepend_digit_box_tail_eq_partition_element h hG (nondegenerate_even_linear_form_survives2 g i), (coordinate_expansion_is_even_linear_form g i).top])).1
  refine ⟨hComposed, ?_⟩
  filter_upwards [finitaryLinearGroup.eventually_supportedOn g, eventually_gt_atTop i] with d hg hi baseSubmodule hB
  have hz := subspace_lift_sum_polar_fixed_gram_nonneg h hG hB
  have hnn : ∀ i' ∈ Finset.range d, 0 ≤ pairing2 (levelContribution G baseSubmodule d) (shiftedComplementSum D η l j (evenForm (basisImage g i'))) :=
    fun i' _ => hz.2.2 _ ((tail_complement_sum_polar_and_fixed h hG (nondegenerate_even_linear_form_survives2 g i')).2.fixed_by_finite_coord_stabilizer (coordinate_expansion_is_even_linear_form g i').compare_of_coordinate_dependence)
  have hsum := sum_inner_le_inner_finset_box_sum (levelContribution G baseSubmodule d) (Finset.range d) fun i' => shiftedComplementSum D η l j (evenForm (basisImage g i'))
  have h2 := MetricCone.inner_box_left_of_compatible (levelContribution G baseSubmodule d) (fullSubspaceLiftSum G d)
    (coneSum (Finset.range d) fun i' => shiftedComplementSum D η l j (evenForm (basisImage g i')))
  rw [full_lift_sum_box_tail_eq_partition_element h hG hg, gram_subspace_lift_sum_partition_eq h hG hB] at h2
  have ha := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 (by linarith [Finset.sum_nonneg hnn]) i
    (Finset.mem_range.2 hi)
  refine ⟨ha, le_antisymm ?_ ?_⟩
  · have h3 := MetricCone.inner_box_left_of_compatible (levelContribution G baseSubmodule d) (shiftedComplementSum D η l j (evenForm (basisImage g i)))
      (prependDigit G (evenForm (basisImage g i)) ⊞₂ (coordinateExpansion evenEmbedding g i).neg2 W)
    rw [show _ ⊞₂ _ = (0 : W.M.F) from hComposed, MetricCone.inner_zero_right2] at h3; linarith
  · obtain ⟨c, hc, e⟩ := exists_fixed_correction_prepend_digit h hG hg hi
    have hVc : Invariant2 (restrictTo (initialCoordSet (p ^ (j + 1)) evenEmbedding d)) (fullSubspaceLiftSum G d ⊞₂ c) :=
      (stabilizer_fixed_closed_subcone _).1.box _ (subspace_lift_sum_polar_fixed_gram_nonneg h hG le_rfl).2.1 _ hc
    have hp := orthogonal_index_partition_of_supported_on (W := W) (supported_on_subspace_lift_sum h hG hB); unfold MetricCone.Orthogonal2 at hp
    rw [e, MetricCone.Orthogonal2.inner_box_left_of_compatible (neg_box_top_eq_zero _) (orthogonal_index_partition_of_supported_on (Invariant2.supported_on_of_depends_on hVc (restrict_dependsOn _)))
      (orthogonal_index_partition_of_supported_on (supported_on_subspace_lift_sum h hG hB))]
    linarith [MetricCone.inner_box_left_of_compatible (levelContribution G baseSubmodule d) (fullSubspaceLiftSum G d) c, hz.2.2 c ⟨_, hc⟩, gram_subspace_lift_sum_partition_eq h hG hB]

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
