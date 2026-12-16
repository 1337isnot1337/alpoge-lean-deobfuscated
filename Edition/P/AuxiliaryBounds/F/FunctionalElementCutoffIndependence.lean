/- Reading edition
Defines an element attached to a linear functional through kernel lifts with correction,
proving the result is independent of the cutoff, nonpositive against fixed points and
eventually orthogonal to opposite pair sums.
-/

module

public import P.AuxiliaryBounds.C.CorrectionSumOppositeStructure

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.SignedDigitExpansion
export _root_.AuxiliaryTheory.PrimeCoordinates.SignedDigitExpansion (neg2)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.SignedDigitExpansion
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

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ}

namespace MixedLift
open _root_.AuxiliaryTheory.PrimeCoordinates.MixedLift

private def correctedKernelSum (D : WeightedSupportData W) (η l : ℝ) (G : DigitFamily W j) (g : LinearGroup p j) (i : ℕ) (t : Finset ℕ) :
    W.M.F :=
  (coneSum t (fun a => point2 G (a ≠ i) (evenForm (basisImage g a))) ⊞₂ coneSum t fun a => shiftedComplementSum D η l j (evenForm (basisImage 1 a))) ⊞₂
    indexElement W (digitIndices (p ^ (j + 1)) evenEmbedding t)

variable [W.IsDense] {D : WeightedSupportData W} {η l : ℝ} (h : WindowBounds p η l) {G : DigitFamily W j}
  (hG : Good D η l j G) {g : LinearGroup p j} {i : ℕ} {t : Finset ℕ}

include h hG

private theorem fixed_by_stabilizer_kernel_and_tail_sums (hi : i ∈ t) (hsupp : ∀ m, (basisImage g m).support ⊆ {m, i}) :
    Invariant2 (restrictTo (digitIndices (p ^ (j + 1)) evenEmbedding t)) (coneSum t fun m => point2 G (m ≠ i) (evenForm (basisImage g m))) ∧
      Invariant2 (restrictTo (digitIndices (p ^ (j + 1)) evenEmbedding t)) (coneSum t fun m => shiftedComplementSum D η l j (evenForm (basisImage (1 : LinearGroup p j) m))) :=
  ⟨(point_to_model_box_sum_polar_and_fixed h hG g t (fun m => m ≠ i) fun m hm =>
      (hsupp m).trans (Finset.insert_subset hm (Finset.singleton_subset_iff.2 hi))).2,
    (tail_complement_box_sum_polar_and_fixed h hG (1 : LinearGroup p j) t (t := t) fun m hm =>
      Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 hm)).2⟩

private theorem corrected_kernel_sum_insert (hi : i ∈ t) (hsupp : ∀ m, (basisImage g m).support ⊆ {m, i}) {a : ℕ}
    (ha : a ∉ t) (hfr : basisImage g a = basisVector a) : correctedKernelSum D η l G g i (insert a t) = correctedKernelSum D η l G g i t := by
  have hai : a ≠ i := fun e => ha (e ▸ hi)
  obtain ⟨hSupported10, hFixed47⟩ := fixed_by_stabilizer_kernel_and_tail_sums h hG hi hsupp
  have hNondeg : Uniform2 (evenForm (basisVector a : PrimePowerCoordSpace p j)) := by simpa [basisImage] using nondegenerate_even_linear_form_survives2 (1 : LinearGroup p j) a
  have hPartitionEq : partitionValue W (evenForm (basisVector a : PrimePowerCoordSpace p j)) = partitionValue W (restrictTo {digitIndex (p ^ (j + 1)) (evenEmbedding a)}) := by
    have e := coordinate_expansion_top (W := W) evenEmbedding (1 : LinearGroup p j) a
    rwa [show coordinateExpansion evenEmbedding (1 : LinearGroup p j) a = SignedDigitExpansion.copySupport {digitIndex (p ^ (j + 1)) (evenEmbedding a)} by
      unfold coordinateExpansion SignedDigitExpansion.copySupport; rw [map_one], copy_support_top, eq_comm] at e
  have hdis : Disjoint (digitIndices (p ^ (j + 1)) evenEmbedding t) {digitIndex (p ^ (j + 1)) (evenEmbedding a)} := by
    rw [Finset.disjoint_singleton_right, digitIndices, Finset.mem_image]
    rintro ⟨m, hm, e⟩
    exact ha ((evenEmbedding.injective (by simpa [digitIndex] using congrArg Prod.snd e) : m = a) ▸ hm)
  have hsub : digitIndices (p ^ (j + 1)) evenEmbedding t ⊆ digitIndices (p ^ (j + 1)) evenEmbedding (insert a t) :=
    Finset.image_subset_image (Finset.subset_insert a t)
  have hf := hG.equivariant_polar_family_prepend_digit h
  unfold correctedKernelSum
  rw [(has_common_flat_cone_point_to_model h hG g (insert a t) (fun m => m ≠ i)).insert2 ha, point_to_model_of_true G hai, hfr,
    (hasCommonFlatCone_of_indep (independent_survives (1 : LinearGroup p j) (insert a t))
      fun m _ => tail_complement_sum_polar_and_fixed h hG (nondegenerate_even_linear_form_survives2 1 m)).insert2 ha, show basisImage (1 : LinearGroup p j) a = basisVector a from rfl,
    indexElement_eq_box_union hdis,
    show digitIndices (p ^ (j + 1)) evenEmbedding t ∪ {digitIndex (p ^ (j + 1)) (evenEmbedding a)} = digitIndices (p ^ (j + 1)) evenEmbedding (insert a t) by
      rw [digitIndices, digitIndices, Finset.image_insert, Finset.union_comm, ← Finset.insert_eq],
    box_assoc_index_element_of_supported_on ((supported_on_closed_subcone _).1.box _ ((hSupported10.supported_on_of_depends_on (restrict_dependsOn _)).mono hsub) _
      ((hFixed47.supported_on_of_depends_on (restrict_dependsOn _)).mono hsub)) (by
      rw [← hPartitionEq]
      exact (partition_equivariant_polar.eqv.perm_apply_eq_of_fixes_torsion hNondeg).supported_on_of_depends_on (triple_form_depends_on_digit_indices evenEmbedding (Finsupp.support_single_subset.trans
        (Finset.singleton_subset_iff.2 (Finset.mem_insert_self a t)))))]
  congr 1
  rw [(indep_product_formulas (indep_evenLinearForm_basisVector ha) (hf.outputNode _ hNondeg) (tail_complement_sum_polar_and_fixed h hG hNondeg).1
      (by rw [hG.prepend_digit_box_tail_eq_partition_element h hNondeg]; exact partition_equivariant_polar.outputNode _ hNondeg)
      (hf.eqv.perm_apply_eq_of_fixes_torsion hNondeg) (tail_complement_sum_polar_and_fixed h hG hNondeg).2 hSupported10 hFixed47).2.2, hG.prepend_digit_box_tail_eq_partition_element h hNondeg, hPartitionEq, box_comm]

private theorem corrected_kernel_sum_union_disjoint (hi : i ∈ t) (hsupp : ∀ m, (basisImage g m).support ⊆ {m, i})
    (hoff : ∀ m ∉ t, basisImage g m = basisVector m) (u : Finset ℕ) (hu : Disjoint u t) :
    correctedKernelSum D η l G g i (t ∪ u) = correctedKernelSum D η l G g i t := by
  induction u using Finset.induction_on with
  | empty => rw [Finset.union_empty]
  | insert a u ha ih =>
    have hat : a ∉ t := Finset.disjoint_left.1 hu (Finset.mem_insert_self a u)
    rw [Finset.union_insert, corrected_kernel_sum_insert h hG (Finset.mem_union_left u hi) hsupp
      (fun hm => (Finset.mem_union.1 hm).elim hat ha) (hoff a hat),
      ih (Finset.disjoint_of_subset_left (Finset.subset_insert a u) hu)]

private theorem kernel_lift_one_eq_corrected_kernel_sum {φ : CoordDual p} (hi : i ∈ t) (hsupp : ∀ m, (basisImage g m).support ⊆ {m, i})
    (hoff : ∀ m ∉ t, basisImage g m = basisVector m)
    (hSupportSub3 : ∀ d, t ⊆ Finset.range d →
      IsReducedSpan g ((Finset.range d).erase i) d (LinearMap.ker φ ⊓ initialCoordSubspace p d))
    {d : ℕ} (ht : t ⊆ Finset.range d) : finiteHyperplaneLift D η l G 1 φ d = correctedKernelSum D η l G g i t := by
  have hz : levelContribution G (LinearMap.ker φ ⊓ initialCoordSubspace p d) d =
      coneSum (Finset.range d) fun a => point2 G (a ≠ i) (evenForm (basisImage g a)) := by
    rw [subspace_lift_sum_eq_mixed_basis_lift_sum h hG (hSupportSub3 d ht), mixed_lift_sum_eq_box_sum_range]
    refine finsetBoxSum_congr fun m hm => ?_
    by_cases e : m = i
    · rw [point_to_model_of_not G (by simp [e]), point_to_model_of_not G (by simp [e])]
    · rw [point_to_model_of_true G (Finset.mem_erase.2 ⟨e, hm⟩), point_to_model_of_true G e]
  have hy : finiteHyperplaneLift D η l G 1 φ d = correctedKernelSum D η l G g i (Finset.range d) := by
    show levelContribution G _ d ⊞₂ (_ ⊞₂ _) = _
    rw [box_assoc_index_element_of_supported_on (supported_on_subspace_lift_sum h hG inf_le_right)
      ((fixed_by_stabilizer_kernel_and_tail_sums h hG (ht hi) hsupp).2.supported_on_of_depends_on (restrict_dependsOn _)), hz]
    rfl
  rw [hy, ← Finset.union_sdiff_of_subset ht, corrected_kernel_sum_union_disjoint h hG hi hsupp hoff _ Finset.sdiff_disjoint]

end MixedLift

open MixedLift

variable [W.IsDense] {D : WeightedSupportData W} {η l : ℝ} (h : WindowBounds p η l) {G : DigitFamily W j}
  (hG : Good D η l j G) {d : ℕ}

include h hG

variable {φ : CoordDual p} (hφ : IsAdmissibleForm p φ)

include hφ

theorem hyperplane_lift_eq_finite_of_vanish_above (hd : ∀ i, d ≤ i → φ (Finsupp.single i 1) = 0) :
    hyperplaneLift D η l G φ = finiteHyperplaneLift D η l G 1 φ d := by
  obtain ⟨g, i, t, hi, ht, hoff, -, hsupp, hSupportSub3⟩ := exists_sparse_adapted_basis_ker (j := j) hφ
  have key : ∀ e, (∀ i, e ≤ i → φ (Finsupp.single i 1) = 0) →
      finiteHyperplaneLift D η l G 1 φ e = correctedKernelSum D η l G g i t := fun e he => kernel_lift_one_eq_corrected_kernel_sum h hG hi hsupp hoff hSupportSub3
    fun m hm => Finset.mem_range.2 (lt_of_not_ge fun hle => (ht m).1 hm (he m hle))
  have hex : ∃ d, ∀ i, d ≤ i → φ (Finsupp.single i 1) = 0 := ⟨d, hd⟩
  rw [hyperplaneLift, dite_eq_left_of_eq_true (eq_true hex), key _ hex.choose_spec, key d hd]

theorem hyperplane_lift_in_fixed_polar_and_support : InFixedPolar (hyperplaneLift D η l G φ) ∧ ∀ s : Finset ℕ, (∀ i ∉ s, φ (Finsupp.single i 1) = 0) →
    SupportedOn (s.image fun i => digitIndex (p ^ (j + 1)) (evenEmbedding i)) (hyperplaneLift D η l G φ) := by
  obtain ⟨d, hd⟩ := eventually_atTop.1 hφ.2
  obtain ⟨g, i, t, hi, ht, hoff, -, hsupp, hSupportSub3⟩ := exists_sparse_adapted_basis_ker (j := j) hφ
  have htd : t ⊆ Finset.range d :=
    fun m hm => Finset.mem_range.2 (lt_of_not_ge fun hle => (ht m).1 hm (hd m hle))
  rw [hyperplane_lift_eq_finite_of_vanish_above h hG hφ hd]
  refine ⟨?_, fun s hs => ?_⟩
  · have hWitness := opposite_lift_sum_properties h hG (one_supported_in_range d : finitaryLinearGroup.Support2 (1 : LinearGroup p j) d)
    have hK : LinearMap.ker φ ⊓ initialCoordSubspace p d ≤ initialCoordSubspace p d := inf_le_right
    have := (polar_box_smul_opposites hWitness.1 ⟨(subspace_lift_sum_polar_fixed_gram_nonneg h hG le_rfl).1, _, supported_on_subspace_lift_sum h hG le_rfl⟩
      ⟨hWitness.2.1, _, hWitness.2.2.1⟩ (subspace_lift_sum_polar_fixed_gram_nonneg h hG hK).1 (hWitness.2.2.2.1 _ d hK le_rfl) 1).2
    rwa [one_smul] at this
  · obtain ⟨hSupported10, hFixed47⟩ := MixedLift.fixed_by_stabilizer_kernel_and_tail_sums h hG hi hsupp
    have hc := (supported_on_closed_subcone (X := W.M.F) (digitIndices (p ^ (j + 1)) evenEmbedding t)).1
    rw [kernel_lift_one_eq_corrected_kernel_sum h hG hi hsupp hoff hSupportSub3 htd]
    exact (hc.box _ (hc.box _ (hSupported10.supported_on_of_depends_on (restrict_dependsOn _)) _ (hFixed47.supported_on_of_depends_on (restrict_dependsOn _))) _
      (Admissibility.supported_index_element _)).mono
      (Finset.image_subset_image fun m hm => not_not.1 fun hms => (ht m).1 hm (hs m hms))

theorem eventually_gram_hyperplane_lift_eq_zero : ∀ᶠ d in atTop, pairing2 (initialLiftSum G d) (hyperplaneLift D η l G φ) = 0 := by
  obtain ⟨d₀, hd₀⟩ := eventually_atTop.1 hφ.2
  filter_upwards [eventually_ge_atTop d₀] with d hd
  rw [hyperplane_lift_eq_finite_of_vanish_above h hG hφ fun i hi => hd₀ i (hd.trans hi)]
  have hWitness := opposite_lift_sum_properties h hG (one_supported_in_range d : finitaryLinearGroup.Support2 (1 : LinearGroup p j) d)
  have hStructProp : Filtration2.CancelsOnSteps (fullSubspaceLiftSum G d) (oppositeLiftSum D η l (1 : LinearGroup p j) d) (initialLiftSum G d) := by
    rw [← subspace_lift_sum_bot h hG]; exact hWitness.2.2.2.1 ⊥ d bot_le le_rfl
  have hp := hWitness.1.compatible_iff_params_ok.1 hStructProp
  unfold MetricCone.Orthogonal2 at hp
  show pairing2 (initialLiftSum G d) (levelContribution G _ d ⊞₂ oppositeLiftSum D η l (1 : LinearGroup p j) d) = 0
  rw [hWitness.1.symm.inner_box_left_of_compatible (hWitness.2.2.2.1 _ d inf_le_right le_rfl).symm hStructProp.symm, ← hp, fullSubspaceLiftSum, ← subspace_lift_sum_bot h hG,
    (gram_and_add_subspace_lift_sums h hG bot_le inf_le_right).1, (gram_and_add_subspace_lift_sums h hG bot_le le_rfl).1, bot_inf_eq, bot_inf_eq]

omit hφ in
theorem hyperplane_lift_lapply (i : ℕ) : hyperplaneLift D η l G (Finsupp.lapply i) =
    G.up (j + 1) (evenForm (basisVector i)) ⊞₂ (shiftedComplementSum D η l j (evenForm (basisVector i)) ⊞₂ (coordinateExpansion evenEmbedding (1 : LinearGroup p j) i).neg2 W) := by
  have hφ : IsAdmissibleForm p (Finsupp.lapply i : CoordDual p) :=
    ⟨fun e => by simpa using LinearMap.congr_fun e (Finsupp.single i 1),
      eventually_atTop.2 ⟨i + 1, fun n hn => by simp [e, show n ≠ i by omega]⟩⟩
  obtain ⟨g, i', t, hi', ht, hoff, hfr, hsupp, hSupportSub3⟩ := exists_sparse_adapted_basis_ker (j := j) hφ
  obtain rfl : t = {i} := by
    ext m; rw [ht m, Finset.mem_singleton]; simp [Finsupp.single_apply, eq_comm]
  obtain rfl : i = i' := (Finset.mem_singleton.1 hi').symm
  rw [hyperplane_lift_eq_finite_of_vanish_above h hG hφ (d := i + 1) fun n hn => by simp [show n ≠ i by omega],
    kernel_lift_one_eq_corrected_kernel_sum h hG hi' hsupp hoff hSupportSub3
      (Finset.singleton_subset_iff.2 (Finset.self_mem_range_succ i))]
  have hU : Uniform2 (evenForm (basisVector i : PrimePowerCoordSpace p j)) := by simpa [basisImage] using nondegenerate_even_linear_form_survives2 (1 : LinearGroup p j) i
  have hDependsOn : DependsOn (evenForm (basisVector i : PrimePowerCoordSpace p j)) (digitIndices (p ^ (j + 1)) evenEmbedding {i} : Set CoordSlot) :=
    triple_form_depends_on_digit_indices evenEmbedding Finsupp.support_single_subset
  rw [show (coordinateExpansion evenEmbedding (1 : LinearGroup p j) i).neg2 W = indexElement W (digitIndices (p ^ (j + 1)) evenEmbedding {i}) by
      rw [SignedDigitExpansion.neg2, coordinateExpansion, map_one, one_smul, digitIndices, Finset.image_singleton],
    box_assoc_index_element_of_supported_on ((hG.up_properties_of_le h j.le_succ).1.eqv.perm_apply_eq_of_fixes_torsion hU |>.supported_on_of_depends_on hDependsOn)
      ((tail_complement_sum_polar_and_fixed h hG hU).2.supported_on_of_depends_on hDependsOn),
    correctedKernelSum, finsetBoxSum_singleton, finsetBoxSum_singleton, point_to_model_of_not G (not_not.2 rfl), hfr]
  rfl

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
