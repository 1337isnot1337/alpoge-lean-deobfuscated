/- Reading edition
Defines candidate lifts for linear functionals and shows they are stabilizer-fixed and
unchanged when untouched indices are added. The kernel lift therefore equals a candidate
and the functional element has orthogonality properties.
-/

module

public import P.PrimeCoordinates.M.MixedLiftCorrectionSumsPart2

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.PrimeCoordinates

open MetricCone CompleteCATZeroSpace

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ}

namespace MixedLift

private def liftCandidate (D : WeightedSupportSystem W) (η l : ℝ) (G : LevelFunction W j) (g : LinearGroup p j) (i : ℕ) (t : Finset ℕ) :
    W.M.F :=
  (coneSum t (fun a => point2 G (a ≠ i) (evenLinearForm (survives g a))) ⊞₂ coneSum t fun a => tailComplementSum D η l j (evenLinearForm (survives 1 a))) ⊞₂
    indexElement W (pairIndexImage (p ^ (j + 1)) evenEmbedding t)

variable [W.IsDense] {D : WeightedSupportSystem W} {η l : ℝ} (h : WindowParameterBounds p η l) {G : LevelFunction W j}
  (hG : Good D η l j G) {g : LinearGroup p j} {i : ℕ} {t : Finset ℕ}

include h hG

private theorem liftCandidate_parts_fixedByStabilizer (hi : i ∈ t) (hsupp : ∀ m, (survives g m).support ⊆ {m, i}) :
    Invariant2 (restrictTo (pairIndexImage (p ^ (j + 1)) evenEmbedding t)) (coneSum t fun m => point2 G (m ≠ i) (evenLinearForm (survives g m))) ∧
      Invariant2 (restrictTo (pairIndexImage (p ^ (j + 1)) evenEmbedding t)) (coneSum t fun m => tailComplementSum D η l j (evenLinearForm (survives (1 : LinearGroup p j) m))) :=
  ⟨(boxSum_pointToModel_polar_and_fixed h hG g t (fun m => m ≠ i) fun m hm =>
      (hsupp m).trans (Finset.insert_subset hm (Finset.singleton_subset_iff.2 hi))).2,
    (boxSum_tail_polar_fixed h hG (1 : LinearGroup p j) t (t := t) fun m hm =>
      Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 hm)).2⟩

private theorem insert_fixed_coord_eq (hi : i ∈ t) (hsupp : ∀ m, (survives g m).support ⊆ {m, i}) {a : ℕ}
    (ha : a ∉ t) (hfr : survives g a = basisVector a) : liftCandidate D η l G g i (insert a t) = liftCandidate D η l G g i t := by
  have hai : a ≠ i := fun e => ha (e ▸ hi)
  obtain ⟨hSupported10, hFixed47⟩ := liftCandidate_parts_fixedByStabilizer h hG hi hsupp
  have hNondeg : Uniform2 (evenLinearForm (basisVector a : LevelVector p j)) := by simpa [survives] using generator_form_nondegenerate (1 : LinearGroup p j) a
  have hPartitionEq : partitionValue W (evenLinearForm (basisVector a : LevelVector p j)) = partitionValue W (restrictTo {digitIndex (p ^ (j + 1)) (evenEmbedding a)}) := by
    have e := coordinateExpansion_top (W := W) evenEmbedding (1 : LinearGroup p j) a
    rwa [show coordinateExpansion evenEmbedding (1 : LinearGroup p j) a = SignedDigitExpansion.copySupport {digitIndex (p ^ (j + 1)) (evenEmbedding a)} by
      unfold coordinateExpansion SignedDigitExpansion.copySupport; rw [map_one], copySupport_top, eq_comm] at e
  have hdis : Disjoint (pairIndexImage (p ^ (j + 1)) evenEmbedding t) {digitIndex (p ^ (j + 1)) (evenEmbedding a)} := by
    rw [Finset.disjoint_singleton_right, pairIndexImage, Finset.mem_image]
    rintro ⟨m, hm, e⟩
    exact ha ((evenEmbedding.injective (by simpa [digitIndex] using congrArg Prod.snd e) : m = a) ▸ hm)
  have hsub : pairIndexImage (p ^ (j + 1)) evenEmbedding t ⊆ pairIndexImage (p ^ (j + 1)) evenEmbedding (insert a t) :=
    Finset.image_subset_image (Finset.subset_insert a t)
  have hf := hG.prepend_digit_symmetric h
  unfold liftCandidate
  rw [(generator_mixed_lift_family h hG g (insert a t) (fun m => m ≠ i)).insert2 ha, mixed_lift_of_true G hai, hfr,
    (hasCommonFlatCone_of_indep (generator_forms_independent (1 : LinearGroup p j) (insert a t))
      fun m _ => tail_inFixedPolar_and_fixed h hG (generator_form_nondegenerate 1 m)).insert2 ha, show survives (1 : LinearGroup p j) a = basisVector a from rfl,
    indexElement_eq_box_union hdis,
    show pairIndexImage (p ^ (j + 1)) evenEmbedding t ∪ {digitIndex (p ^ (j + 1)) (evenEmbedding a)} = pairIndexImage (p ^ (j + 1)) evenEmbedding (insert a t) by
      rw [pairIndexImage, pairIndexImage, Finset.image_insert, Finset.union_comm, ← Finset.insert_eq],
    add_assoc_indexElement ((supported_on_closed_subcone _).1.box _ ((hSupported10.supported_on_of_depends_on (restrict_dependsOn _)).mono hsub) _
      ((hFixed47.supported_on_of_depends_on (restrict_dependsOn _)).mono hsub)) (by
      rw [← hPartitionEq]
      exact (partition_equivariant_polar.eqv.perm_apply_eq_of_fixes_torsion hNondeg).supported_on_of_depends_on (tripleForm_dependsOn_image evenEmbedding (Finsupp.support_single_subset.trans
        (Finset.singleton_subset_iff.2 (Finset.mem_insert_self a t)))))]
  congr 1
  rw [(indep_product_formulas (indep_basis_of_not_mem ha) (hf.outputNode _ hNondeg) (tail_inFixedPolar_and_fixed h hG hNondeg).1
      (by rw [hG.prepend_box_tail_complement h hNondeg]; exact partition_equivariant_polar.outputNode _ hNondeg)
      (hf.eqv.perm_apply_eq_of_fixes_torsion hNondeg) (tail_inFixedPolar_and_fixed h hG hNondeg).2 hSupported10 hFixed47).2.2, hG.prepend_box_tail_complement h hNondeg, hPartitionEq, box_comm]

private theorem liftCandidate_union_disjoint_eq (hi : i ∈ t) (hsupp : ∀ m, (survives g m).support ⊆ {m, i})
    (hoff : ∀ m ∉ t, survives g m = basisVector m) (u : Finset ℕ) (hu : Disjoint u t) :
    liftCandidate D η l G g i (t ∪ u) = liftCandidate D η l G g i t := by
  induction u using Finset.induction_on with
  | empty => rw [Finset.union_empty]
  | insert a u ha ih =>
    have hat : a ∉ t := Finset.disjoint_left.1 hu (Finset.mem_insert_self a u)
    rw [Finset.union_insert, insert_fixed_coord_eq h hG (Finset.mem_union_left u hi) hsupp
      (fun hm => (Finset.mem_union.1 hm).elim hat ha) (hoff a hat),
      ih (Finset.disjoint_of_subset_left (Finset.subset_insert a u) hu)]

private theorem kernelLift_eq_liftCandidate {φ : CoordDual p} (hi : i ∈ t) (hsupp : ∀ m, (survives g m).support ⊆ {m, i})
    (hoff : ∀ m ∉ t, survives g m = basisVector m)
    (hSupportSubset5 : ∀ d, t ⊆ Finset.range d →
      IsAdaptedBasis g ((Finset.range d).erase i) d (LinearMap.ker φ ⊓ firstCoordsSubmodule p d))
    {d : ℕ} (ht : t ⊆ Finset.range d) : kernelLiftWithCorrection D η l G 1 φ d = liftCandidate D η l G g i t := by
  have hz : subspaceLiftSum G (LinearMap.ker φ ⊓ firstCoordsSubmodule p d) d =
      coneSum (Finset.range d) fun a => point2 G (a ≠ i) (evenLinearForm (survives g a)) := by
    rw [submodule_value_eq_generator_sum h hG (hSupportSubset5 d ht), generator_sum_eq_mixed_lift_sum]
    refine finsetBoxSum_congr fun m hm => ?_
    by_cases e : m = i
    · rw [mixed_lift_of_false G (by simp [e]), mixed_lift_of_false G (by simp [e])]
    · rw [mixed_lift_of_true G (Finset.mem_erase.2 ⟨e, hm⟩), mixed_lift_of_true G e]
  have hy : kernelLiftWithCorrection D η l G 1 φ d = liftCandidate D η l G g i (Finset.range d) := by
    show subspaceLiftSum G _ d ⊞₂ (_ ⊞₂ _) = _
    rw [add_assoc_indexElement (supportedOn_oppositeBase h hG inf_le_right)
      ((liftCandidate_parts_fixedByStabilizer h hG (ht hi) hsupp).2.supported_on_of_depends_on (restrict_dependsOn _)), hz]
    rfl
  rw [hy, ← Finset.union_sdiff_of_subset ht, liftCandidate_union_disjoint_eq h hG hi hsupp hoff _ Finset.sdiff_disjoint]

end MixedLift

open MixedLift

variable [W.IsDense] {D : WeightedSupportSystem W} {η l : ℝ} (h : WindowParameterBounds p η l) {G : LevelFunction W j}
  (hG : Good D η l j G) {d : ℕ}

include h hG

variable {φ : CoordDual p} (hφ : IsAdmissibleForm p φ)

include hφ

theorem liftFunctional_eq_of_vanish (hd : ∀ i, d ≤ i → φ (Finsupp.single i 1) = 0) :
    functionalElement D η l G φ = kernelLiftWithCorrection D η l G 1 φ d := by
  obtain ⟨g, i, t, hi, ht, hoff, -, hsupp, hSupportSubset5⟩ := exists_sparse_kernel_basis (j := j) hφ
  have key : ∀ e, (∀ i, e ≤ i → φ (Finsupp.single i 1) = 0) →
      kernelLiftWithCorrection D η l G 1 φ e = liftCandidate D η l G g i t := fun e he => kernelLift_eq_liftCandidate h hG hi hsupp hoff hSupportSubset5
    fun m hm => Finset.mem_range.2 (lt_of_not_ge fun hle => (ht m).1 hm (he m hle))
  have hex : ∃ d, ∀ i, d ≤ i → φ (Finsupp.single i 1) = 0 := ⟨d, hd⟩
  rw [functionalElement, dite_eq_left_of_eq_true (eq_true hex), key _ hex.choose_spec, key d hd]

theorem liftFunctional_polar_supported : InFixedPolar (functionalElement D η l G φ) ∧ ∀ s : Finset ℕ, (∀ i ∉ s, φ (Finsupp.single i 1) = 0) →
    SupportedOn (s.image fun i => digitIndex (p ^ (j + 1)) (evenEmbedding i)) (functionalElement D η l G φ) := by
  obtain ⟨d, hd⟩ := eventually_atTop.1 hφ.2
  obtain ⟨g, i, t, hi, ht, hoff, -, hsupp, hSupportSubset5⟩ := exists_sparse_kernel_basis (j := j) hφ
  have htd : t ⊆ Finset.range d :=
    fun m hm => Finset.mem_range.2 (lt_of_not_ge fun hle => (ht m).1 hm (hd m hle))
  rw [liftFunctional_eq_of_vanish h hG hφ hd]
  refine ⟨?_, fun s hs => ?_⟩
  · have hWitness := lift_opposite_polar_supported_cancels h hG (one_supported_in_range d : finitaryLinearGroup.Support2 (1 : LinearGroup p j) d)
    have hK : LinearMap.ker φ ⊓ firstCoordsSubmodule p d ≤ firstCoordsSubmodule p d := inf_le_right
    have := (polar_box_smul_opposites hWitness.1 ⟨(submoduleValue_polar_fixed_gram_nonneg h hG le_rfl).1, _, supportedOn_oppositeBase h hG le_rfl⟩
      ⟨hWitness.2.1, _, hWitness.2.2.1⟩ (submoduleValue_polar_fixed_gram_nonneg h hG hK).1 (hWitness.2.2.2.1 _ d hK le_rfl) 1).2
    rwa [one_smul] at this
  · obtain ⟨hSupported10, hFixed47⟩ := MixedLift.liftCandidate_parts_fixedByStabilizer h hG hi hsupp
    have hc := (supported_on_closed_subcone (X := W.M.F) (pairIndexImage (p ^ (j + 1)) evenEmbedding t)).1
    rw [kernelLift_eq_liftCandidate h hG hi hsupp hoff hSupportSubset5 htd]
    exact (hc.box _ (hc.box _ (hSupported10.supported_on_of_depends_on (restrict_dependsOn _)) _ (hFixed47.supported_on_of_depends_on (restrict_dependsOn _))) _
      (Admissibility.supported_index_element _)).mono
      (Finset.image_subset_image fun m hm => not_not.1 fun hms => (ht m).1 hm (hs m hms))

theorem eventually_gram_liftFunctional_zero : ∀ᶠ d in atTop, pairing2 (truncatedSum G d) (functionalElement D η l G φ) = 0 := by
  obtain ⟨d₀, hd₀⟩ := eventually_atTop.1 hφ.2
  filter_upwards [eventually_ge_atTop d₀] with d hd
  rw [liftFunctional_eq_of_vanish h hG hφ fun i hi => hd₀ i (hd.trans hi)]
  have hWitness := lift_opposite_polar_supported_cancels h hG (one_supported_in_range d : finitaryLinearGroup.Support2 (1 : LinearGroup p j) d)
  have hStructProp : Filtration2.CancelsOnSteps (fullLiftSum G d) (correctionSum D η l (1 : LinearGroup p j) d) (truncatedSum G d) := by
    rw [← submoduleValue_bot h hG]; exact hWitness.2.2.2.1 ⊥ d bot_le le_rfl
  have hp := hWitness.1.compatible_iff_params_ok.1 hStructProp
  unfold MetricCone.Orthogonal2 at hp
  show pairing2 (truncatedSum G d) (subspaceLiftSum G _ d ⊞₂ correctionSum D η l (1 : LinearGroup p j) d) = 0
  rw [hWitness.1.symm.inner_box_left_of_compatible (hWitness.2.2.2.1 _ d inf_le_right le_rfl).symm hStructProp.symm, ← hp, fullLiftSum, ← submoduleValue_bot h hG,
    (submoduleValue_gram_and_sup_inf h hG bot_le inf_le_right).1, (submoduleValue_gram_and_sup_inf h hG bot_le le_rfl).1, bot_inf_eq, bot_inf_eq]

omit hφ in
theorem liftFunctional_lapply (i : ℕ) : functionalElement D η l G (Finsupp.lapply i) =
    G.up (j + 1) (evenLinearForm (basisVector i)) ⊞₂ (tailComplementSum D η l j (evenLinearForm (basisVector i)) ⊞₂ (coordinateExpansion evenEmbedding (1 : LinearGroup p j) i).neg2 W) := by
  have hφ : IsAdmissibleForm p (Finsupp.lapply i : CoordDual p) :=
    ⟨fun e => by simpa using LinearMap.congr_fun e (Finsupp.single i 1),
      eventually_atTop.2 ⟨i + 1, fun n hn => by simp [e, show n ≠ i by omega]⟩⟩
  obtain ⟨g, i', t, hi', ht, hoff, hfr, hsupp, hSupportSubset5⟩ := exists_sparse_kernel_basis (j := j) hφ
  obtain rfl : t = {i} := by
    ext m; rw [ht m, Finset.mem_singleton]; simp [Finsupp.single_apply, eq_comm]
  obtain rfl : i = i' := (Finset.mem_singleton.1 hi').symm
  rw [liftFunctional_eq_of_vanish h hG hφ (d := i + 1) fun n hn => by simp [show n ≠ i by omega],
    kernelLift_eq_liftCandidate h hG hi' hsupp hoff hSupportSubset5
      (Finset.singleton_subset_iff.2 (Finset.self_mem_range_succ i))]
  have hU : Uniform2 (evenLinearForm (basisVector i : LevelVector p j)) := by simpa [survives] using generator_form_nondegenerate (1 : LinearGroup p j) i
  have hDependsOn : DependsOn (evenLinearForm (basisVector i : LevelVector p j)) (pairIndexImage (p ^ (j + 1)) evenEmbedding {i} : Set CoordSlot) :=
    tripleForm_dependsOn_image evenEmbedding Finsupp.support_single_subset
  rw [show (coordinateExpansion evenEmbedding (1 : LinearGroup p j) i).neg2 W = indexElement W (pairIndexImage (p ^ (j + 1)) evenEmbedding {i}) by
      rw [SignedDigitExpansion.neg2, coordinateExpansion, map_one, one_smul, pairIndexImage, Finset.image_singleton],
    add_assoc_indexElement ((hG.up_properties h j.le_succ).1.eqv.perm_apply_eq_of_fixes_torsion hU |>.supported_on_of_depends_on hDependsOn)
      ((tail_inFixedPolar_and_fixed h hG hU).2.supported_on_of_depends_on hDependsOn),
    liftCandidate, finsetBoxSum_singleton, finsetBoxSum_singleton, mixed_lift_of_false G (not_not.2 rfl), hfr]
  rfl

end AuxiliaryTheory.PrimeCoordinates
