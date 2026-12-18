/- Reading edition
Analyses mixed lifts of digit expansions under finitary linear maps. Lifted sums are
rewritten through correction sums and partition elements, and opposition, polarity and
invariance properties of these corrections are established.
-/

module

public import P.PrimeCoordinates.E.EvenOddShearCompatibilityPart5

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.PrimeCoordinates

open MetricCone CompleteCATZeroSpace

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j d : ℕ}

namespace MixedLift

theorem orthogonal_index_partition [W.IsDense] {I : Finset CoordSlot} {y : W.M.F} (hy : SupportedOn I y) :
    MetricCone.Orthogonal2 (indexElement W I) (partitionValue W (restrictTo I)) y := by
  have hk := SignedDigitExpansion.cancelsOnSteps_of_on (W := W) (copySupport_on_iff2.2 hy)
  rw [copySupport_top, copySupport_neg2] at hk
  exact ((partition_index_opposite I).compatible_iff_params_ok.1 hk).symm

theorem neg_box_top (I : Finset CoordSlot) : indexElement W I ⊞₂ partitionValue W (restrictTo I) = 0 :=
  (partition_index_opposite I).symm

theorem add_assoc_indexElement [W.IsDense] {I : Finset CoordSlot} {x y : W.M.F} (hx : SupportedOn I x)
    (hy : SupportedOn I y) : x ⊞₂ (y ⊞₂ indexElement W I) = x ⊞₂ y ⊞₂ indexElement W I :=
  (MetricCone.Orthogonal2.box_assoc2 (neg_box_top I) (orthogonal_index_partition hx) (orthogonal_index_partition hy)).symm

theorem neg_coordinateExpansion_eq {g : LinearGroup p j} (hg : finitaryLinearGroup.Support2 g d) {i : ℕ} (hi : i < d) : (coordinateExpansion evenEmbedding g i).neg2 W =
    coneSum ((Finset.range d).erase i) (fun i' => partitionValue W (evenLinearForm (survives g i'))) ⊞₂
      indexElement W (initialCoordSet (p ^ (j + 1)) evenEmbedding d) := by
  have hq := (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow j.succ_ne_zero p)
  have hdis : Disjoint ({digitIndex (p ^ (j + 1)) (evenEmbedding i)} : Finset CoordSlot)
      (pairIndexImage (p ^ (j + 1)) evenEmbedding ((Finset.range d).erase i)) := by
    rw [Finset.disjoint_singleton_left, pairIndexImage, Finset.mem_image]
    rintro ⟨a, ha, e⟩
    exact (Finset.mem_erase.1 ha).1 (evenEmbedding.injective (by simpa [digitIndex] using congrArg Prod.snd e))
  have hUnionEq : ({digitIndex (p ^ (j + 1)) (evenEmbedding i)} : Finset CoordSlot) ∪
      pairIndexImage (p ^ (j + 1)) evenEmbedding ((Finset.range d).erase i) = initialCoordSet (p ^ (j + 1)) evenEmbedding d := by
    rw [← Finset.insert_eq, initialCoordSet]
    conv_rhs => rw [← Finset.insert_erase (Finset.mem_range.2 hi)]
    rw [Finset.image_insert]
  show (rho2 _ evenEmbedding g) • indexElement W {digitIndex (p ^ (j + 1)) (evenEmbedding i)} = _
  rw [indexElement_eq_box_union hdis, hUnionEq, smul_box2, rho_smul_partitionElement_eq_boxSum]
  exact congrArg _ (Admissibility.renaming_smul_index_element (rho_renaming_of_supportedOn evenEmbedding hq hg))

variable [W.IsDense] {D : WeightedSupportSystem W} {η l : ℝ} (h : WindowParameterBounds p η l) {G : LevelFunction W j}
  (hG : Good D η l j G) {g : LinearGroup p j}

include h hG

theorem tail_inFixedPolar_and_fixed {L : SampleDomain → ZMod (p ^ (j + 1))} (hL : Uniform2 L) :
    InFixedPolar (tailComplementSum D η l j L) ∧ Invariant2 L (tailComplementSum D η l j L) :=
  ⟨(Good.tail_complement_symmetric h hG).outputNode L hL, Eqv.perm_apply_eq_of_fixes_torsion (Good.tail_complement_symmetric h hG).eqv hL⟩

theorem tail_relation_prependDigit {L : SampleDomain → ZMod (p ^ (j + 1))} (hL : Uniform2 L) : PolarFixedPair L (prependDigit G L) (tailComplementSum D η l j L) :=
  ⟨(Good.prepend_digit_symmetric h hG).outputNode L hL, (tail_inFixedPolar_and_fixed h hG hL).1,
    by rw [Good.prepend_box_tail_complement h hG hL]; exact partition_equivariant_polar.outputNode L hL, Eqv.perm_apply_eq_of_fixes_torsion (Good.prepend_digit_symmetric h hG).eqv hL,
    (tail_inFixedPolar_and_fixed h hG hL).2⟩

theorem boxSum_tail_polar_fixed (g : LinearGroup p j) (s : Finset ℕ) {t : Finset ℕ}
    (ht : ∀ i ∈ s, (survives g i).support ⊆ t) :
    InFixedPolar (coneSum s fun i => tailComplementSum D η l j (evenLinearForm (survives g i))) ∧
      Invariant2 (restrictTo (pairIndexImage (p ^ (j + 1)) evenEmbedding t)) (coneSum s fun i => tailComplementSum D η l j (evenLinearForm (survives g i))) :=
  ⟨(finsetBoxSum_polarFixed_of_indep (generator_forms_independent g s) fun i _ => PolarFixedPair.symm (tail_relation_prependDigit h hG (generator_form_nondegenerate g i))).1,
    IsBoxCone.coneSum (stabilizer_fixed_closed_subcone _).1 fun i hi =>
      Invariant2.mono (tail_inFixedPolar_and_fixed h hG (generator_form_nondegenerate g i)).2 (pair_index_mutual_dependence (tripleForm_dependsOn_image evenEmbedding (ht i hi)))⟩

theorem oppositeBase_eq_boxSum (hg : finitaryLinearGroup.Support2 g d) :
    fullLiftSum G d = coneSum (Finset.range d) fun i => prependDigit G (evenLinearForm (survives g i)) := by
  show subspaceLiftSum G (firstCoordsSubmodule p d) d = _
  rw [submodule_value_eq_generator_sum h hG (adapted_basis_range hg), generator_sum_eq_mixed_lift_sum]
  exact finsetBoxSum_congr fun i hi => congrFun (mixed_lift_of_true G hi) _

theorem base_add_tail_boxSum_eq_partition (hg : finitaryLinearGroup.Support2 g d) :
    fullLiftSum G d ⊞₂ coneSum (Finset.range d) (fun i => tailComplementSum D η l j (evenLinearForm (survives g i))) =
      partitionValue W (restrictTo (initialCoordSet (p ^ (j + 1)) evenEmbedding d)) := by
  rw [oppositeBase_eq_boxSum h hG hg, initialCoordSet_partition_eq_boxSum evenEmbedding hg,
    (finsetBoxSum_polarFixed_of_indep (generator_forms_independent g _) fun i _ => tail_relation_prependDigit h hG (generator_form_nondegenerate g i)).2.2]
  exact finsetBoxSum_congr fun i _ => Good.prepend_box_tail_complement h hG (generator_form_nondegenerate g i)

theorem supportedOn_oppositeBase {baseSubmodule : Submodule (ZMod p) (CoordSpace p)} (hB : baseSubmodule ≤ firstCoordsSubmodule p d) :
    SupportedOn (initialCoordSet (p ^ (j + 1)) evenEmbedding d) (subspaceLiftSum G baseSubmodule d) :=
  Invariant2.supported_on_of_depends_on (submoduleValue_polar_fixed_gram_nonneg h hG hB).2.1 (restrict_dependsOn _)

end MixedLift

open MixedLift

variable [W.IsDense] {D : WeightedSupportSystem W} {η l : ℝ} (h : WindowParameterBounds p η l) {G : LevelFunction W j}
  (hG : Good D η l j G)

include h hG

private theorem signedDigit_up_basisVector_of_ge {n : ℕ} (hn : d ≤ n) :
    SignedDigitExpansion.IsAdapted W (SignedDigitExpansion.copySupport (initialCoordSet (p ^ (j + 1)) evenEmbedding d)) (G.up (j + 1) (evenLinearForm (basisVector n))) := by
  have hU : Uniform2 (evenLinearForm (basisVector (p := p) (j := j) n)) :=
    nondegenerate_of_nonzero_reduction (by rw [reduce_coeffs_basis]; exact Finsupp.single_ne_zero.2 one_ne_zero)
  refine Invariant2.agreeOff (Eqv.perm_apply_eq_of_fixes_torsion (Good.up_properties h hG j.le_succ).1.eqv hU)
    (Locality.depends_off_of_disjoint ?_ (tripleForm_dependsOn_image evenEmbedding (s := {n}) ?_))
  · simp only [initialCoordSet, pairIndexImage, Finset.disjoint_left, Finset.mem_image, Finset.mem_range,
      Finset.mem_singleton]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, rfl, e⟩
    have := evenEmbedding.injective (by simpa [digitIndex] using congrArg Prod.snd e)
    omega
  · rw [basisVector]; exact Finsupp.support_single_subset

theorem lift_opposite_polar_supported_cancels {g : LinearGroup p j} (hg : finitaryLinearGroup.Support2 g d) :
    Filtration2.IsOpposite (fullLiftSum G d) (correctionSum D η l g d) ∧ InFixedPolar (correctionSum D η l g d) ∧
    SupportedOn (initialCoordSet (p ^ (j + 1)) evenEmbedding d) (correctionSum D η l g d) ∧
    (∀ baseSubmodule d', baseSubmodule ≤ firstCoordsSubmodule p d → d ≤ d' → Filtration2.CancelsOnSteps (fullLiftSum G d) (correctionSum D η l g d) (subspaceLiftSum G baseSubmodule d')) ∧
    ∀ a : LevelVector p j, reduceCoeffs a ≠ 0 → a.support ⊆ Finset.range d →
      Filtration2.CancelsOnSteps (fullLiftSum G d) (correctionSum D η l g d) (G.up (j + 1) (evenLinearForm a)) := by
  obtain ⟨hBoxFixed, hBoxPolar⟩ :=
    boxSum_tail_polar_fixed h hG g (Finset.range d) fun i hi => hg.2 i (Finset.mem_range.1 hi)
  have hLiftProps : InFixedPolar (fullLiftSum G d) ∧ (SignedDigitExpansion.copySupport (initialCoordSet (p ^ (j + 1)) evenEmbedding d)).On2 (fullLiftSum G d) :=
    ⟨(submoduleValue_polar_fixed_gram_nonneg h hG le_rfl).1, copySupport_on_iff2.2 (supportedOn_oppositeBase h hG le_rfl)⟩
  have hc := composeLeft hLiftProps ⟨hBoxFixed, copySupport_on_iff2.2 (Invariant2.supported_on_of_depends_on hBoxPolar (restrict_dependsOn _))⟩
    (by rw [copySupport_top]; exact base_add_tail_boxSum_eq_partition h hG hg)
  rw [copySupport_neg2, copySupport_top] at hc; obtain ⟨hCopy, hN, hon, hCopyTop⟩ := hc
  refine ⟨hCopy, hN, copySupport_on_iff2.1 hon, fun baseSubmodule d' hB hd => ?_, fun a ha hs => ?_⟩
  · induction d', hd using Nat.le_induction with
    | base => exact (hCopyTop _ (copySupport_on_iff2.2 (supportedOn_oppositeBase h hG hB))).2 (by
        rw [gram_submoduleValue_partition h hG hB]; linarith [(submoduleValue_polar_fixed_gram_nonneg h hG hB).2.2 _ ⟨_, hBoxPolar⟩])
    | succ n hn ih =>
      rw [submoduleValue_succ h hG (hB.trans (coordinate_space_mono hn))]
      exact hCopy.compatible_box ih (cancellation_and_gram_of_adapted hCopy hLiftProps ⟨hN, hon⟩ (signedDigit_up_basisVector_of_ge h hG hn)).1
  obtain ⟨g', s', i, hGPrime, hi, rfl⟩ :=
    exists_adapted_basis_with_vector (bot_le : (⊥ : Submodule (ZMod p) (CoordSpace p)) ≤ firstCoordsSubmodule p d) ha hs
  have hFixLevel := Good.up_properties h hG j.le_succ
  have hGenNondeg := generator_form_nondegenerate g' i
  have hfix : Invariant2 (evenLinearForm (survives g' i)) (LevelFunction.up (j + 1) G (evenLinearForm (survives g' i))) := Eqv.perm_apply_eq_of_fixes_torsion hFixLevel.1.eqv hGenNondeg
  refine (hCopyTop _ (copySupport_on_iff2.2 (Invariant2.supported_on_of_depends_on hfix (tripleForm_dependsOn_image evenEmbedding hs)))).2 ?_
  have htop : MetricCone.pairing2 (LevelFunction.up (j + 1) G (evenLinearForm (survives g' i))) (partitionValue W (restrictTo (initialCoordSet (p ^ (j + 1)) evenEmbedding d))) =
      j * dyadicScale η := by
    rw [initialCoordSet_partition_eq_boxSum evenEmbedding hGPrime.1, inner_comm,
      (finsetBoxSum_box_single_of_indep (generator_forms_independent g' (Finset.range d))
        (fun i' _ => ⟨partition_equivariant_polar.outputNode _ (generator_form_nondegenerate g' i'), Eqv.perm_apply_eq_of_fixes_torsion partition_equivariant_polar.eqv (generator_form_nondegenerate g' i')⟩)
        (Finset.mem_range.2 hi) (PolarFixedPair.symm (fixed_polar_compat_partitionElement hGenNondeg ⟨hFixLevel.1.outputNode _ hGenNondeg, hfix⟩))).1]
    exact hFixLevel.2.2.2.2.1 _ hGenNondeg
  have hValueEq : MetricCone.pairing2 (fullLiftSum G d) (LevelFunction.up (j + 1) G (evenLinearForm (survives g' i))) = j * dyadicScale η :=
    gram_submoduleValue_up h hG le_rfl ha hs
  rw [htop, inner_comm _ (fullLiftSum G d), hValueEq]
  linarith [gram_nonneg_of_le_self hFixLevel.1 hFixLevel.2.1 hGenNondeg (⟨_, hBoxPolar⟩ : FixedByFiniteCoordStabilizer _)]

theorem MixedLift.exists_fixed_correction {g : LinearGroup p j} (hg : finitaryLinearGroup.Support2 g d) {i : ℕ} (hi : i < d) :
    ∃ c : W.M.F, Invariant2 (restrictTo (initialCoordSet (p ^ (j + 1)) evenEmbedding d)) c ∧
      prependDigit G (evenLinearForm (survives g i)) ⊞₂ (coordinateExpansion evenEmbedding g i).neg2 W =
        (fullLiftSum G d ⊞₂ c) ⊞₂ indexElement W (initialCoordSet (p ^ (j + 1)) evenEmbedding d) := by
  have hfi := fun i' => tail_relation_prependDigit h hG (generator_form_nondegenerate g i')
  have hFixedImp : ∀ i' ∈ Finset.range d, ∀ x : W.M.F, Invariant2 (evenLinearForm (survives g i')) x →
      Invariant2 (restrictTo (initialCoordSet (p ^ (j + 1)) evenEmbedding d)) x := fun i' hi' x hx =>
    Invariant2.mono hx (pair_index_mutual_dependence (tripleForm_dependsOn_image evenEmbedding (hg.2 i' (Finset.mem_range.1 hi'))))
  let u := fun i' => if i' = i then prependDigit G (evenLinearForm (survives g i')) else partitionValue W (evenLinearForm (survives g i'))
  let c' := fun i' => if i' = i then 0 else tailComplementSum D η l j (evenLinearForm (survives g i'))
  refine ⟨coneSum (Finset.range d) c', IsBoxCone.coneSum (stabilizer_fixed_closed_subcone _).1 fun i' hi' => ?_, ?_⟩
  · dsimp only [c']; split_ifs
    exacts [(stabilizer_fixed_closed_subcone _).1.zero, hFixedImp i' hi' _ (tail_inFixedPolar_and_fixed h hG (generator_form_nondegenerate g i')).2]
  obtain ⟨K, hK, hKBound, -⟩ := exists_flatSubcone_of_indep (generator_forms_independent g (Finset.range d)) (x := fun a => u a) fun a => by
    dsimp only [u]; split_ifs
    exacts [⟨(hfi a).outputNode, (hfi a).fix⟩,
      ⟨partition_equivariant_polar.outputNode _ (generator_form_nondegenerate g a), Eqv.perm_apply_eq_of_fixes_torsion partition_equivariant_polar.eqv (generator_form_nondegenerate g a)⟩]
  have hErase := finset_box_sum_insert_of_flat hK (Finset.notMem_erase i (Finset.range d)) (u := u) fun i' hi' =>
    hKBound ⟨i', Finset.insert_erase (Finset.mem_range.2 hi) ▸ hi'⟩
  rw [Finset.insert_erase (Finset.mem_range.2 hi)] at hErase
  have hL : SupportedOn (initialCoordSet (p ^ (j + 1)) evenEmbedding d)
      (coneSum ((Finset.range d).erase i) fun i' => partitionValue W (evenLinearForm (survives g i'))) :=
    Invariant2.supported_on_of_depends_on (IsBoxCone.coneSum (stabilizer_fixed_closed_subcone _).1 fun i' hi' => hFixedImp i' (Finset.mem_of_mem_erase hi') _
      (Eqv.perm_apply_eq_of_fixes_torsion partition_equivariant_polar.eqv (generator_form_nondegenerate g i'))) (restrict_dependsOn _)
  rw [neg_coordinateExpansion_eq hg hi,
    add_assoc_indexElement (Invariant2.supported_on_of_depends_on (hFixedImp i (Finset.mem_range.2 hi) _ (hfi i).fix) (restrict_dependsOn _)) hL,
    oppositeBase_eq_boxSum h hG hg,
    (finsetBoxSum_polarFixed_of_indep (Z := fun i' => evenLinearForm (survives g i')) (generator_forms_independent g (Finset.range d)) fun i' _ => ?_).2.2]
  · congr 1
    rw [show (coneSum ((Finset.range d).erase i) fun i' => partitionValue W (evenLinearForm (survives g i'))) =
        coneSum ((Finset.range d).erase i) u from
      finsetBoxSum_congr fun i' hi' => by simp [u, Finset.ne_of_mem_erase hi'],
      ← show u i = prependDigit G (evenLinearForm (survives g i)) by simp [u], ← hErase]
    exact finsetBoxSum_congr fun i' _ => by by_cases e : i' = i <;>
      simp [u, c', e, MetricCone.box_comm _ (0 : W.M.F), MetricCone.zero_box,
        Good.prepend_box_tail_complement h hG (generator_form_nondegenerate g i')]
  · dsimp only [c']; split_ifs
    exacts [polarFixedPair_zero (hfi i').outputNode (hfi i').fix, tail_relation_prependDigit h hG (generator_form_nondegenerate g i')]

theorem tail_opposite_eventually_orthogonal (g : LinearGroup p j) (i : ℕ) :
    Filtration2.IsOpposite (tailComplementSum D η l j (evenLinearForm (survives g i))) (prependDigit G (evenLinearForm (survives g i)) ⊞₂ (coordinateExpansion evenEmbedding g i).neg2 W) ∧
    ∀ᶠ d in atTop, ∀ baseSubmodule ≤ firstCoordsSubmodule p d, pairing2 (subspaceLiftSum G baseSubmodule d) (tailComplementSum D η l j (evenLinearForm (survives g i))) = 0 ∧
      pairing2 (subspaceLiftSum G baseSubmodule d) (prependDigit G (evenLinearForm (survives g i)) ⊞₂ (coordinateExpansion evenEmbedding g i).neg2 W) = 0 := by
  have hPairingNegLeft := tail_relation_prependDigit h hG (generator_form_nondegenerate g i)
  have hComposed := (composeLeft ⟨hPairingNegLeft.polarPrime, hPairingNegLeft.fix'.on (expansion_is_generator g i).ge⟩ ⟨hPairingNegLeft.outputNode, hPairingNegLeft.fix.on (expansion_is_generator g i).ge⟩
      (by rw [MetricCone.box_comm, Good.prepend_box_tail_complement h hG (generator_form_nondegenerate g i), (expansion_is_generator g i).top])).1
  refine ⟨hComposed, ?_⟩
  filter_upwards [finitaryLinearGroup.eventually_supportedOn g, eventually_gt_atTop i] with d hg hi baseSubmodule hB
  have hz := submoduleValue_polar_fixed_gram_nonneg h hG hB
  have hnn : ∀ i' ∈ Finset.range d, 0 ≤ pairing2 (subspaceLiftSum G baseSubmodule d) (tailComplementSum D η l j (evenLinearForm (survives g i'))) :=
    fun i' _ => hz.2.2 _ ((tail_inFixedPolar_and_fixed h hG (generator_form_nondegenerate g i')).2.fixed_by_finite_coord_stabilizer (expansion_is_generator g i').compare_of_coordinate_dependence)
  have hsum := sum_inner_le_inner_finset_box_sum (subspaceLiftSum G baseSubmodule d) (Finset.range d) fun i' => tailComplementSum D η l j (evenLinearForm (survives g i'))
  have h2 := MetricCone.inner_box_left_of_compatible (subspaceLiftSum G baseSubmodule d) (fullLiftSum G d)
    (coneSum (Finset.range d) fun i' => tailComplementSum D η l j (evenLinearForm (survives g i')))
  rw [base_add_tail_boxSum_eq_partition h hG hg, gram_submoduleValue_partition h hG hB] at h2
  have ha := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 (by linarith [Finset.sum_nonneg hnn]) i
    (Finset.mem_range.2 hi)
  refine ⟨ha, le_antisymm ?_ ?_⟩
  · have h3 := MetricCone.inner_box_left_of_compatible (subspaceLiftSum G baseSubmodule d) (tailComplementSum D η l j (evenLinearForm (survives g i)))
      (prependDigit G (evenLinearForm (survives g i)) ⊞₂ (coordinateExpansion evenEmbedding g i).neg2 W)
    rw [show _ ⊞₂ _ = (0 : W.M.F) from hComposed, MetricCone.inner_zero_right2] at h3; linarith
  · obtain ⟨c, hc, e⟩ := exists_fixed_correction h hG hg hi
    have hVc : Invariant2 (restrictTo (initialCoordSet (p ^ (j + 1)) evenEmbedding d)) (fullLiftSum G d ⊞₂ c) :=
      (stabilizer_fixed_closed_subcone _).1.box _ (submoduleValue_polar_fixed_gram_nonneg h hG le_rfl).2.1 _ hc
    have hp := orthogonal_index_partition (W := W) (supportedOn_oppositeBase h hG hB); unfold MetricCone.Orthogonal2 at hp
    rw [e, MetricCone.Orthogonal2.inner_box_left_of_compatible (neg_box_top _) (orthogonal_index_partition (Invariant2.supported_on_of_depends_on hVc (restrict_dependsOn _)))
      (orthogonal_index_partition (supportedOn_oppositeBase h hG hB))]
    linarith [MetricCone.inner_box_left_of_compatible (subspaceLiftSum G baseSubmodule d) (fullLiftSum G d) c, hz.2.2 c ⟨_, hc⟩, gram_submoduleValue_partition h hG hB]

end AuxiliaryTheory.PrimeCoordinates
