/- Reading edition
For dense W, WindowParams, and Good, tail sums complement fullLiftSum, proving
correctionSum cancellation. Tails and opposites eventually pair to 0 with subspaceLiftSum.
-/

module

public import P.PrimeCoordinates.E.EvenOddShearCompatibility

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j d : ℕ}

namespace MixedLift
theorem pairingSumZero_index_partition [W.IsDense] {I : Finset CoordSlot} {y : W.M.F} (hy : SupportedOn I y) :
    MetricCone.PairingSumZero (indexElement W I) (partitionValue W (restrictTo I)) y := MetricCone.PairingSumZero.symm (((partition_index_opposite I).compatible_iff_inner_add_eq_zero y).1 hy.cancelsOnSteps)
theorem neg_box_top (I : Finset CoordSlot) : indexElement W I ⊞₂ partitionValue W (restrictTo I) = 0 := (box_comm _ _).trans (partition_index_opposite I)
theorem add_assoc_indexElement [W.IsDense] {I : Finset CoordSlot} {x y : W.M.F} (hx : SupportedOn I x) (hy : SupportedOn I y) :
    x ⊞₂ (y ⊞₂ indexElement W I) = x ⊞₂ y ⊞₂ indexElement W I := (MetricCone.PairingSumZero.box_assoc2 (neg_box_top I) (pairingSumZero_index_partition hx) (pairingSumZero_index_partition hy)).symm
theorem neg_coordinateExpansion_eq {g : LinearGroup p j} (hg : finitaryLinearGroup.Support2 g d) {i : ℕ} (hi : i < d) : (coordinateExpansion evenEmbedding g i).neg2 W =
    coneSum ((Finset.range d).erase i) (fun i' => partitionValue W (evenLinearForm (basisImage g i'))) ⊞₂ indexElement W (initialCoordSet (p ^ (j + 1)) evenEmbedding d) := by
  have names : pairIndexImage (p ^ (j + 1)) evenEmbedding {i} ∪ pairIndexImage (p ^ (j + 1)) evenEmbedding ((Finset.range d).erase i) =
      initialCoordSet (p ^ (j + 1)) evenEmbedding d := by
    rw [← Finset.image_union, ← Finset.insert_eq, Finset.insert_erase (Finset.mem_range.2 hi), initialCoordSet]
  rw [← rho_smul_partitionElement_eq_boxSum, ← (renaming_fixes_partition_and_index (rho_renaming_of_supportedOn evenEmbedding (two_le_prime_pow_succ p j) hg)).2, ← smul_box2, ← names,
    ← indexElement_eq_box_union (pairIndexImage_disjoint (by simp)), pairIndexImage, Finset.image_singleton, CoordBlock.neg2, coordinateExpansion]

variable [W.IsDense] {D : WeightedSupportSystem W} {η l : ℝ} (h : WindowParams p η l) {G : LevelFunction W j} (hG : Good D η l j G) {g : LinearGroup p j}
include h hG
theorem tail_inFixedPolar_and_fixed {L : SampleDomain → ZMod (p ^ (j + 1))} (hL : Uniform2 L) : InFixedPolar (tailComplementSum D η l j L) ∧ Invariant2 L (tailComplementSum D η l j L) :=
  ⟨(hG.tail_complement_symmetric h).inFixedPolar L hL, (hG.tail_complement_symmetric h).eqv.invariant_of_uniform hL⟩
theorem tail_relation_prependDigit {L : SampleDomain → ZMod (p ^ (j + 1))} (hL : Uniform2 L) : PolarFixedPair L (prependDigit G L) (tailComplementSum D η l j L) :=
  ⟨(hG.prepend_digit_symmetric h).inFixedPolar L hL, (tail_inFixedPolar_and_fixed h hG hL).1, hG.prepend_box_tail_complement h hL ▸ polar_partitionElement hL.1, (hG.prepend_digit_symmetric h).eqv.invariant_of_uniform hL,
    (tail_inFixedPolar_and_fixed h hG hL).2⟩
theorem boxSum_tail_polar_fixed (g : LinearGroup p j) (s : Finset ℕ) {t : Finset ℕ} (ht : ∀ i ∈ s, (basisImage g i).support ⊆ t) :
    InFixedPolar (coneSum s fun i => tailComplementSum D η l j (evenLinearForm (basisImage g i))) ∧
      Invariant2 (restrictTo (pairIndexImage (p ^ (j + 1)) evenEmbedding t)) (coneSum s fun i => tailComplementSum D η l j (evenLinearForm (basisImage g i))) :=
  ⟨(finsetBoxSum_polarFixed_of_indep (Z := fun i => evenLinearForm (basisImage g i)) (generator_forms_independent g s) fun i _ => (tail_relation_prependDigit h hG (generator_form_nondegenerate g i)).symm).1,
    (stabilizer_fixed_closed_subcone _).1.coneSum fun i hi =>
      (tail_inFixedPolar_and_fixed h hG (generator_form_nondegenerate g i)).2.mono (determinedBy_restrictTo_of_dependsOn (tripleForm_dependsOn_image evenEmbedding (ht i hi)))⟩
theorem fullLiftSum_eq_boxSum (hg : finitaryLinearGroup.Support2 g d) : fullLiftSum G d = coneSum (Finset.range d) fun i => prependDigit G (evenLinearForm (basisImage g i)) :=
  (submodule_value_eq_generator_sum h hG (adapted_basis_range hg)).trans (finsetBoxSum_congr fun _ hi => ite_eq_left hi)
theorem base_add_tail_boxSum_eq_partition (hg : finitaryLinearGroup.Support2 g d) : fullLiftSum G d ⊞₂ coneSum (Finset.range d) (fun i => tailComplementSum D η l j (evenLinearForm (basisImage g i))) =
    partitionValue W (restrictTo (initialCoordSet (p ^ (j + 1)) evenEmbedding d)) := by
  rw [fullLiftSum_eq_boxSum h hG hg, initialCoordSet_partition_eq_boxSum evenEmbedding hg, (finsetBoxSum_polarFixed_of_indep (Z := fun i => evenLinearForm (basisImage g i)) (generator_forms_independent g _)
    fun i _ => tail_relation_prependDigit h hG (generator_form_nondegenerate g i)).2.2]
  exact finsetBoxSum_congr fun i _ => hG.prepend_box_tail_complement h (generator_form_nondegenerate g i)
theorem supportedOn_subspaceLiftSum {baseSpace : Submodule (ZMod p) (CoordSpace p)} (hB : baseSpace ≤ firstCoordsSubmodule p d) :
    SupportedOn (initialCoordSet (p ^ (j + 1)) evenEmbedding d) (subspaceLiftSum G baseSpace d) := (submoduleValue_polar_fixed_gram_nonneg h hG hB).2.1.supported_on_of_depends_on (restrict_dependsOn _)
end MixedLift
open MixedLift

variable [W.IsDense] {D : WeightedSupportSystem W} {η l : ℝ} (h : WindowParams p η l) {G : LevelFunction W j} (hG : Good D η l j G)
include h hG
theorem lift_opposite_polar_supported_cancels {g : LinearGroup p j} (hg : finitaryLinearGroup.Support2 g d) : Filtration2.IsOpposite (fullLiftSum G d) (correctionSum D η l g d) ∧ InFixedPolar (correctionSum D η l g d) ∧
    SupportedOn (initialCoordSet (p ^ (j + 1)) evenEmbedding d) (correctionSum D η l g d) ∧
    (∀ baseSpace d', baseSpace ≤ firstCoordsSubmodule p d → d ≤ d' → Filtration2.CancelsOnSteps (fullLiftSum G d) (correctionSum D η l g d) (subspaceLiftSum G baseSpace d')) ∧
    ∀ a : LevelVector p j, reduceCoeffs a ≠ 0 → a.support ⊆ Finset.range d →
      Filtration2.CancelsOnSteps (fullLiftSum G d) (correctionSum D η l g d) (G.up (j + 1) (evenLinearForm a)) := by
  obtain ⟨cN, cF⟩ := boxSum_tail_polar_fixed h hG g (Finset.range d) fun i hi => hg.2 i (Finset.mem_range.1 hi)
  have hV : InFixedPolar (fullLiftSum G d) ∧ (CoordBlock.ofFinset (initialCoordSet (p ^ (j + 1)) evenEmbedding d)).On2 (fullLiftSum G d) :=
    ⟨(submoduleValue_polar_fixed_gram_nonneg h hG le_rfl).1, copySupport_on_iff2.2 (supportedOn_subspaceLiftSum h hG le_rfl)⟩
  obtain ⟨hOpp, inFixedPolar, on, eval_pairing_cancels⟩ := opposite_of_box_eq_top hV ⟨cN, copySupport_on_iff2.2 (cF.supported_on_of_depends_on (restrict_dependsOn _))⟩ (base_add_tail_boxSum_eq_partition h hG hg)
  rw [copySupport_neg2] at hOpp inFixedPolar on eval_pairing_cancels
  have read := hG.up_properties h j.le_succ
  refine ⟨hOpp, inFixedPolar, copySupport_on_iff2.1 on, fun baseSpace d' hB hd => ?_, fun a ha hSupp => ?_⟩
  · induction d', hd using Nat.le_induction with
    | base =>
      refine (eval_pairing_cancels _ (copySupport_on_iff2.2 (supportedOn_subspaceLiftSum h hG hB))).2 ?_
      rw [copySupport_top, gram_submoduleValue_partition h hG hB]
      exact le_add_of_nonneg_right ((submoduleValue_polar_fixed_gram_nonneg h hG hB).2.2 _ ⟨_, cF⟩)
    | succ d' hd ih =>
      have hLiftProperty : SupportedOn (pairIndexImage (p ^ (j + 1)) evenEmbedding {d'}) (G.up (j + 1) (evenLinearForm (basisVector d'))) :=
        (read.1.eqv.invariant_of_uniform (generator_form_nondegenerate 1 d')).supported_on_of_depends_on (tripleForm_dependsOn_image evenEmbedding Finsupp.support_single_subset)
      have off : (CoordBlock.ofFinset (initialCoordSet (p ^ (j + 1)) evenEmbedding d)).IsAdapted W (G.up (j + 1) (evenLinearForm (basisVector d'))) := by
        rw [CoordBlock.IsAdapted, CoordBlock.ofFinset, inv_one, one_smul]
        exact hLiftProperty.stepsDisjointGenerated (pairIndexImage_disjoint (by simpa using hd))
      rw [submoduleValue_succ h hG (hB.trans (coordinate_space_mono hd))]
      exact (hOpp.compatible_iff_inner_add_eq_zero _).2 (MetricCone.PairingSumZero.box hOpp ((hOpp.compatible_iff_inner_add_eq_zero _).1 ih)
        ((hOpp.compatible_iff_inner_add_eq_zero _).1 (cancellation_and_gram_of_adapted hOpp hV ⟨inFixedPolar, on⟩ off).1))
  · refine (eval_pairing_cancels _ (copySupport_on_iff2.2 ((read.1.eqv.invariant_of_uniform (nondegenerate_of_nonzero_reduction ha)).supported_on_of_depends_on (linear_form_dependsOn_initial evenEmbedding hSupp)))).2 ?_
    rw [copySupport_top, inner_comm, gram_partition_up h hG ha hSupp, inner_comm, fullLiftSum, gram_submoduleValue_up h hG le_rfl ha hSupp]
    exact le_add_of_nonneg_right (gram_nonneg_of_le_self read.1 read.2.1 (nondegenerate_of_nonzero_reduction ha) ⟨_, cF⟩)

theorem MixedLift.exists_fixed_correction {g : LinearGroup p j} (hg : finitaryLinearGroup.Support2 g d) {i : ℕ} (hi : i < d) : ∃ c : W.M.F,
    Invariant2 (restrictTo (initialCoordSet (p ^ (j + 1)) evenEmbedding d)) c ∧
      prependDigit G (evenLinearForm (basisImage g i)) ⊞₂ (coordinateExpansion evenEmbedding g i).neg2 W = (fullLiftSum G d ⊞₂ c) ⊞₂ indexElement W (initialCoordSet (p ^ (j + 1)) evenEmbedding d) := by
  have u := generator_form_nondegenerate g
  have mem := Finset.mem_range.2 hi
  have fixed : ∀ i' ∈ Finset.range d, ∀ y : W.M.F, Invariant2 (evenLinearForm (basisImage g i')) y → Invariant2 (restrictTo (initialCoordSet (p ^ (j + 1)) evenEmbedding d)) y :=
    fun i' hi' y hy => hy.mono (determinedBy_restrictTo_of_dependsOn (linear_form_dependsOn_initial evenEmbedding (hg.2 i' (Finset.mem_range.1 hi'))))
  have hPair : ∀ i', PolarFixedPair (evenLinearForm (basisImage g i')) (prependDigit G (evenLinearForm (basisImage g i'))) (if i' = i then 0 else tailComplementSum D η l j (evenLinearForm (basisImage g i'))) := by
    intro i'
    split_ifs
    exacts [polarFixedPair_zero (tail_relation_prependDigit h hG (u i')).inFixedPolar (tail_relation_prependDigit h hG (u i')).fix, tail_relation_prependDigit h hG (u i')]
  have prod := (finsetBoxSum_polarFixed_of_indep (Z := fun i => evenLinearForm (basisImage g i)) (generator_forms_independent g (Finset.range d)) fun i' _ => hPair i').2.2
  have flat := hasCommonFlatCone_of_indep (Z := fun i => evenLinearForm (basisImage g i)) (generator_forms_independent g (Finset.range d)) fun i' _ =>
    ⟨(hPair i').box, (stabilizer_fixed_closed_subcone _).1.box _ (hPair i').fix _ (hPair i').fix'⟩
  have hSumFixed : Invariant2 (restrictTo (initialCoordSet (p ^ (j + 1)) evenEmbedding d)) (coneSum ((Finset.range d).erase i) fun i' => partitionValue W (evenLinearForm (basisImage g i'))) :=
    (stabilizer_fixed_closed_subcone _).1.coneSum fun i' hi' => fixed i' (Finset.mem_of_mem_erase hi') _ (partitionElement_fixedByStabilizer (u i').1)
  refine ⟨coneSum (Finset.range d) fun i' => if i' = i then 0 else tailComplementSum D η l j (evenLinearForm (basisImage g i')),
    (stabilizer_fixed_closed_subcone _).1.coneSum fun i' hi' => fixed i' hi' _ (hPair i').fix', ?_⟩
  rw [neg_coordinateExpansion_eq hg hi, add_assoc_indexElement ((fixed i mem _ (hPair i).fix).supported_on_of_depends_on (restrict_dependsOn _))
    (hSumFixed.supported_on_of_depends_on (restrict_dependsOn _)), fullLiftSum_eq_boxSum h hG hg, prod, flat.erase mem, ite_eq_left rfl, box_zero]
  refine congrArg (fun y => prependDigit G (evenLinearForm (basisImage g i)) ⊞₂ y ⊞₂ indexElement W (initialCoordSet (p ^ (j + 1)) evenEmbedding d)) (finsetBoxSum_congr fun i' hi' => ?_)
  rw [ite_eq_right (Finset.ne_of_mem_erase hi'), hG.prepend_box_tail_complement h (u i')]

theorem tail_opposite_eventually_orthogonal (g : LinearGroup p j) (i : ℕ) :
    Filtration2.IsOpposite (tailComplementSum D η l j (evenLinearForm (basisImage g i))) (prependDigit G (evenLinearForm (basisImage g i)) ⊞₂ (coordinateExpansion evenEmbedding g i).neg2 W) ∧
    ∀ᶠ d in atTop, ∀ baseSpace ≤ firstCoordsSubmodule p d, pairing2 (subspaceLiftSum G baseSpace d) (tailComplementSum D η l j (evenLinearForm (basisImage g i))) = 0 ∧
      pairing2 (subspaceLiftSum G baseSpace d) (prependDigit G (evenLinearForm (basisImage g i)) ⊞₂ (coordinateExpansion evenEmbedding g i).neg2 W) = 0 := by
  have u := generator_form_nondegenerate g i
  have hPair := tail_relation_prependDigit h hG u
  have is := expansion_is_generator g i
  have hOpp := (opposite_of_box_eq_top ⟨hPair.polarRight, hPair.fix'.on is.ge⟩ ⟨hPair.inFixedPolar, hPair.fix.on is.ge⟩
    (by rw [box_comm, hG.prepend_box_tail_complement h u, is.top])).1
  refine ⟨hOpp, ?_⟩
  filter_upwards [finitaryLinearGroup.eventually_supportedOn g, eventually_gt_atTop i] with d hg hi baseSpace hB
  obtain ⟨c, hc, e⟩ := exists_fixed_correction h hG hg hi
  have pos := (submoduleValue_polar_fixed_gram_nonneg h hG hB).2.2
  have par := pairingSumZero_index_partition (supportedOn_subspaceLiftSum h hG hB)
  have h₁ := pos _ (hPair.fix'.fixed_by_finite_coord_stabilizer u.1)
  have h₂ := hOpp.inner_add_inner_nonpos (subspaceLiftSum G baseSpace d)
  have h₃ := inner_add_le_inner_box (subspaceLiftSum G baseSpace d) (fullLiftSum G d) c
  have h₄ := pos c ⟨_, hc⟩
  have h₅ := MetricCone.PairingSumZero.inner_box_right_of_pairingSumZero (neg_box_top _) (pairingSumZero_index_partition ((supported_on_closed_subcone _).1.box _ (supportedOn_subspaceLiftSum h hG le_rfl) _
    (hc.supported_on_of_depends_on (restrict_dependsOn _)))) par
  rw [MetricCone.PairingSumZero, gram_submoduleValue_partition h hG hB] at par
  rw [← fullLiftSum, ← e] at h₅
  constructor <;> linarith

end AuxiliaryTheory.PrimeCoordinates
