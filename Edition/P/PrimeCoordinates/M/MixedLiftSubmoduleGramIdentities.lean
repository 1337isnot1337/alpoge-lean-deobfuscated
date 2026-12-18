/- Reading edition
For dense W and Good G, proves polar fixedness, equivariance, Gram pairing
d*(j*windowLogWidth η) + finrank (B ⊓ B')*log p, and a sup-inf identity for subspaceLiftSum
on submodules of firstCoordsSubmodule p d, plus partition, G.up, and span identities.
-/

module

public import P.PrimeCoordinates.M.MixedLiftSumsAndBasisIndependence

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ}

namespace MixedLift
abbrev pairIndexImage (q : ℕ) (ι : ℕ ↪ ℕ) (s : Finset ℕ) : Finset CoordSlot := s.image fun l => digitIndex q (ι l)
theorem digitIndex_comp_injective (q : ℕ) (ι : ℕ ↪ ℕ) : Function.Injective fun l => digitIndex q (ι l) :=
  fun _ _ e => ι.injective (congrArg Prod.snd e)
theorem pairIndexImage_disjoint {q : ℕ} {ι : ℕ ↪ ℕ} {s t : Finset ℕ} (h : Disjoint s t) : Disjoint (pairIndexImage q ι s) (pairIndexImage q ι t) :=
  (Finset.disjoint_image (digitIndex_comp_injective q ι)).2 h
theorem tripleForm_dependsOn_image {q : ℕ} (ι : ℕ ↪ ℕ) {a : ℕ →₀ ZMod q} {s : Finset ℕ} (h : a.support ⊆ s) :
    DependsOn (coordLinearForm q ι a) (pairIndexImage q ι s : Set CoordSlot) := fun ω ω' e =>
  Finsupp.sum_congr fun l hl => by
    rw [coord2, coord2, e _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (h hl)))]
theorem determinedBy_restrictTo_of_dependsOn {Γ : Type} {Z : SampleDomain → Γ} {I : Finset CoordSlot} (h : DependsOn Z (I : Set CoordSlot)) : determinedBy Z (restrictTo I) :=
  fun _ _ e => h fun n hn => congrFun e ⟨n, hn⟩
theorem restrict_dependsOn (I : Finset CoordSlot) : DependsOn (restrictTo I) (I : Set CoordSlot) := fun _ _ e => funext fun n => e n n.2
theorem copySupport_top (I : Finset CoordSlot) : (CoordBlock.ofFinset I).top W = partitionValue W (restrictTo I) := rfl
theorem copySupport_neg2 (I : Finset CoordSlot) : (CoordBlock.ofFinset I).neg2 W = indexElement W I := one_smul _ _
theorem copySupport_on_iff2 {I : Finset CoordSlot} {y : W.M.F} : (CoordBlock.ofFinset I).On2 y ↔ SupportedOn I y := by
  rw [CoordBlock.On2, CoordBlock.ofFinset, inv_one, one_smul]
theorem renaming_fixes_partition_and_index {γ : RenamingGroup} {I : Finset CoordSlot} (h : Renaming γ.1 I) :
    γ • partitionValue W (restrictTo I) = partitionValue W (restrictTo I) ∧ γ • indexElement W I = indexElement W I := by
  refine ⟨?_, (CoordBlock.neg_eq_of_agreeOff_eq (B := ⟨γ, I⟩) (B' := .ofFinset I) h.move_coordinate_relations.2).trans (copySupport_neg2 I)⟩
  rw [← CoordBlock.top_eq_smul_partitionValue ⟨γ, I⟩, CoordBlock.top, CoordBlock.agreeOnRel, h.move_coordinate_relations.1]
  rfl

theorem rho_smul_eval_tripleForm {x : LevelFunction W (j + 1)} (hx : Eqv x) (ι : ℕ ↪ ℕ) (g : LinearGroup p j) {a : LevelVector p j} (ha : Uniform2 (coordLinearForm _ ι a)) :
    rho2 _ ι g • x (coordLinearForm _ ι a) = x (coordLinearForm _ ι (g.1 a)) := by rw [hx _ _ ha, rho_apply_linear_form ι (two_le_prime_pow_succ p j)]
theorem nondegenerate_tripleForm_survives (ι : ℕ ↪ ℕ) (g : LinearGroup p j) (l : ℕ) : Uniform2 (coordLinearForm _ ι (basisImage g l)) := by
  rw [← rho_apply_linear_form ι (two_le_prime_pow_succ p j), linear_form_single_one]
  exact ((uniform_family_iff.1 (uniform_coord_family (two_le_prime_pow_succ p j) ⟨fun _ : Unit => ι l, fun _ _ _ => rfl⟩)).1 ()).rename2 _
theorem coordinateExpansion_top (ι : ℕ ↪ ℕ) (g : LinearGroup p j) (l : ℕ) : (coordinateExpansion ι g l).top W = partitionValue W (coordLinearForm _ ι (basisImage g l)) := by
  rw [← rho_smul_eval_tripleForm partitionElement_equivariant ι g (a := basisVector l) (nondegenerate_tripleForm_survives ι 1 l), linear_form_single_one, ← (singleton_copySupport_is_coord (two_le_prime_pow_succ p j) (ι l)).top,
    ← (CoordBlock.move_top_neg _ _).1, CoordBlock.move, CoordBlock.ofFinset, mul_one, coordinateExpansion]
theorem partitionElement_image_eq_boxSum (q : ℕ) (ι : ℕ ↪ ℕ) (s : Finset ℕ) :
    partitionValue W (restrictTo (pairIndexImage q ι s)) = coneSum s fun l => partitionValue W (restrictTo {digitIndex q (ι l)}) := by
  have list : ∀ t : List ℕ, t.Nodup →
      partitionValue W (restrictTo (pairIndexImage q ι t.toFinset)) = (t.map fun l => partitionValue W (restrictTo {digitIndex q (ι l)})).foldr (· ⊞₂ ·) 0 := fun t ht => by
    induction t with
    | nil => exact (partitionElement_eq_of_refines (fun _ _ _ => funext fun n => absurd n.2 (by simp)) fun _ _ _ => rfl).trans (partitionElement_const ())
    | cons a t ih =>
      obtain ⟨ha, ht⟩ := List.nodup_cons.1 ht
      rw [List.toFinset_cons, Finset.insert_eq, pairIndexImage, Finset.image_union, partitionElement_disjoint_union (pairIndexImage_disjoint (by simpa using ha)),
        ih ht, pairIndexImage, Finset.image_singleton]
      rfl
  have := list _ s.nodup_toList
  rwa [Finset.toList_toFinset] at this
theorem rho_smul_partitionElement_eq_boxSum (ι : ℕ ↪ ℕ) (g : LinearGroup p j) (s : Finset ℕ) :
    rho2 _ ι g • partitionValue W (restrictTo (pairIndexImage (p ^ (j + 1)) ι s)) = coneSum s fun l => partitionValue W (coordLinearForm _ ι (basisImage g l)) := by
  rw [partitionElement_image_eq_boxSum, smul_finset_box_sum]
  exact finsetBoxSum_congr fun l _ => ((coordinateExpansion ι g l).top_eq_smul_partitionValue.symm).trans (coordinateExpansion_top ι g l)
theorem initialCoordSet_partition_eq_boxSum (ι : ℕ ↪ ℕ) {g : LinearGroup p j} {d : ℕ} (hg : finitaryLinearGroup.Support2 g d) :
    partitionValue W (restrictTo (initialCoordSet (p ^ (j + 1)) ι d)) = coneSum (Finset.range d) fun l => partitionValue W (coordLinearForm _ ι (basisImage g l)) := by
  rw [← rho_smul_partitionElement_eq_boxSum, ← (renaming_fixes_partition_and_index (rho_renaming_of_supportedOn ι (two_le_prime_pow_succ p j) hg)).1]
  rfl
theorem signedCoordinateSum_indicator (ι : ℕ ↪ ℕ) (g : LinearGroup p j) {s : Finset ℕ} {β : ℕ →₀ ℝ} (hβ : ∀ i, β i = if i ∈ s then 1 else 0) :
    signedCoordinateSum W ι g β = coneSum s fun l => partitionValue W (coordLinearForm _ ι (basisImage g l)) := by
  have supp : β.support = s := by
    ext i
    simp [hβ]
  rw [signedCoordinateSum, supp]
  exact finsetBoxSum_congr fun l hl => by simp [level2, hβ, hl, coordinateExpansion_top, Real.toNNReal_of_nonpos]

variable [W.IsDense]
theorem fixed_polar_compat_partitionElement {Γ : Type} [Fintype Γ] {E : SampleDomain → Γ} (hE : Uniform2 E) {x : W.M.F} (hx : InFixedPolar x ∧ Invariant2 E x) :
    PolarFixedPair E x (partitionValue W E) := by
  obtain ⟨E', -, ind⟩ := exists_uniform_indep Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.exists_representative_of_blocks ind.symm
  refine ⟨hx.1, polar_partitionElement hE.1, ?_, hx.2, partitionElement_fixedByStabilizer hE.1⟩
  simpa [hB.top] using (polar_box_smul_opposites B.isOpposite_top_neg ⟨B.inFixedPolar.1, B.on_top.1.finitely_supported⟩ ⟨B.inFixedPolar.2, B.on_top.2.finitely_supported⟩ hx.1
    (CoordBlock.cancelsOnSteps_of_on (hx.2.on hB.ge)) 1).1

variable {D : WeightedSupportSystem W} {η l : ℝ} (h : WindowParams p η l) {G : LevelFunction W j} (hG : Good D η l j G)
  {c c' : Prop} [Decidable c] [Decidable c'] {L : SampleDomain → ZMod (p ^ (j + 1))}
include h hG
theorem pointToModel_pair_compat (hL : Uniform2 L) : PolarFixedPair L (mixedLiftTerm G c L) (mixedLiftTerm G c' L) := by
  have hBoxPolar4 : InFixedPolar (prependDigit G L ⊞₂ G.up (j + 1) L) := by simpa using (hG.prepend_up_gram_and_nonpositive h hL).2.2 1 1
  refine ⟨(mixed_lift_polar_and_fixed h hG hL).1, (mixed_lift_polar_and_fixed h hG hL).1, ?_, (mixed_lift_polar_and_fixed h hG hL).2, (mixed_lift_polar_and_fixed h hG hL).2⟩
  by_cases e : c ↔ c'
  · rw [show mixedLiftTerm G c' L = mixedLiftTerm G c L from if_congr e.symm rfl rfl]
    exact (polarFixedPair_self (mixed_lift_polar_and_fixed h hG hL).1 (mixed_lift_polar_and_fixed h hG hL).2).box
  · by_cases hc : c
    · rwa [mixed_lift_of_true G hc, mixed_lift_of_false G (by tauto)]
    · rwa [mixed_lift_of_false G hc, mixed_lift_of_true G (by tauto), box_comm]
theorem gram_pointToModel_pair (hL : Uniform2 L) : pairing2 (mixedLiftTerm G c L) (mixedLiftTerm G c' L) = j * windowLogWidth η + if c ∧ c' then Real.log p else 0 := by
  have hPrependUpGram := (hG.prepend_up_gram_and_nonpositive h hL).1
  by_cases hc : c <;> by_cases hc' : c' <;> simp only [mixedLiftTerm, hc, hc', ite_true, ite_false, and_true, and_false]
  · rw [inner_self, (hG.prepend_digit_mass_and_norm_sq h hL).2, add_comm]
  · rw [hPrependUpGram, add_zero]
  · rw [inner_comm, hPrependUpGram, add_zero]
  · rw [inner_self, hG.norm_sq_eq_level_mul_windowLogWidth h (hL.comp (balanced_reduce j.le_succ)), add_zero]
theorem gram_pointToModel_partition (hL : Uniform2 L) : pairing2 (mixedLiftTerm G c L) (partitionValue W L) = j * windowLogWidth η + if c then Real.log p else 0 := by
  by_cases hc : c <;> simp only [mixedLiftTerm, hc, ite_true, ite_false]
  · rw [inner_comm, (hG.prepend_digit_mass_and_norm_sq h hL).1, add_comm]
  · rw [inner_comm, (hG.up_properties h j.le_succ).2.2.2.2.1 L hL, add_zero]

omit h hG [W.IsDense] in
theorem sum_range_add_indicator {d : ℕ} {s : Finset ℕ} (hs : s ⊆ Finset.range d) (a b : ℝ) :
    ∑ i ∈ Finset.range d, (a + if i ∈ s then b else 0) = d * a + s.card * b := by
  simp [Finset.sum_add_distrib, Finset.inter_eq_right.2 hs]

theorem boxSum_pointToModel_polar_and_fixed (g : LinearGroup p j) (s : Finset ℕ) (c : ℕ → Prop) [DecidablePred c] {t : Finset ℕ}
    (ht : ∀ i ∈ s, (basisImage g i).support ⊆ t) : InFixedPolar (coneSum s fun i => mixedLiftTerm G (c i) (evenLinearForm (basisImage g i))) ∧
      Invariant2 (restrictTo (pairIndexImage (p ^ (j + 1)) evenEmbedding t)) (coneSum s fun i => mixedLiftTerm G (c i) (evenLinearForm (basisImage g i))) :=
  ⟨(finsetBoxSum_polarFixed_of_indep (Z := fun i => evenLinearForm (basisImage g i)) (generator_forms_independent g s) fun i _ => pointToModel_pair_compat (c' := True) h hG (generator_form_nondegenerate g i)).1,
    (stabilizer_fixed_closed_subcone _).1.coneSum fun i hi =>
      (mixed_lift_polar_and_fixed h hG (generator_form_nondegenerate g i)).2.mono (determinedBy_restrictTo_of_dependsOn (tripleForm_dependsOn_image evenEmbedding (ht i hi)))⟩
end MixedLift
open MixedLift

variable [W.IsDense] {D : WeightedSupportSystem W} {η l : ℝ} (h : WindowParams p η l) {G : LevelFunction W j} (hG : Good D η l j G)
  {baseSpace auxSpace : Submodule (ZMod p) (CoordSpace p)} {d : ℕ}
include h hG
theorem MixedLift.truncatedSum_eq_mixedLiftSum_empty {g : LinearGroup p j} (hg : finitaryLinearGroup.Support2 g d) : truncatedSum G d = mixedLiftSum G g ∅ d :=
  generator_sum_eq_of_same_submodule h hG (adapted_basis_empty hg) (adapted_basis_empty (one_supported_in_range d))
theorem submoduleValue_bot : subspaceLiftSum G ⊥ d = truncatedSum G d := (submodule_value_eq_generator_sum h hG (adapted_basis_empty (one_supported_in_range d))).trans rfl
theorem submoduleValue_succ (hB : baseSpace ≤ firstCoordsSubmodule p d) : subspaceLiftSum G baseSpace (d + 1) = subspaceLiftSum G baseSpace d ⊞₂ G.up (j + 1) (evenLinearForm (basisVector d)) := by
  obtain ⟨g, s, ha⟩ := exists_adapted_basis (j := j) hB
  rw [submodule_value_eq_generator_sum h hG ha, submodule_value_eq_generator_sum h hG (ha.mono d.le_succ), generator_sum_eq_mixed_lift_sum, Finset.range_add_one,
    (generator_mixed_lift_family h hG g _ _).insert2 Finset.notMem_range_self, box_comm,
    mixed_lift_of_false G fun hd => Finset.notMem_range_self (ha.2.1 hd), basisImage, ha.1.1 d le_rfl, generator_sum_eq_mixed_lift_sum]
theorem submoduleValue_polar_fixed_gram_nonneg (hB : baseSpace ≤ firstCoordsSubmodule p d) :
    InFixedPolar (subspaceLiftSum G baseSpace d) ∧ Invariant2 (restrictTo (initialCoordSet (p ^ (j + 1)) evenEmbedding d)) (subspaceLiftSum G baseSpace d) ∧ ∀ u, FixedByFiniteCoordStabilizer u → 0 ≤ pairing2 (subspaceLiftSum G baseSpace d) u := by
  obtain ⟨g, s, ha⟩ := exists_adapted_basis (j := j) hB
  have basic := boxSum_pointToModel_polar_and_fixed h hG g (Finset.range d) (· ∈ s) fun i hi => ha.1.2 i (Finset.mem_range.1 hi)
  rw [submodule_value_eq_generator_sum h hG ha]
  refine ⟨basic.1, basic.2, fun u hu => ?_⟩
  rw [inner_comm]
  refine le_trans (Finset.sum_nonneg fun i _ => ?_) (sum_inner_le_inner_finset_box_sum u _ _)
  rw [inner_comm]
  exact gram_nonneg_of_le_self (mixed_lift_symmetric (c := i ∈ s) h hG) (mixed_lift_mono h hG id) (generator_form_nondegenerate g i) hu
theorem rho_smul_submoduleValue (hB : baseSpace ≤ firstCoordsSubmodule p d) {g : LinearGroup p j} (hg : finitaryLinearGroup.Support2 g d) (hB' : ∀ a, reduceCoeffs a ∈ baseSpace ↔ reduceCoeffs (g.1 a) ∈ auxSpace) :
    rho2 _ evenEmbedding g • subspaceLiftSum G baseSpace d = subspaceLiftSum G auxSpace d := by
  obtain ⟨k, s, ha⟩ := exists_adapted_basis (j := j) hB
  rw [submodule_value_eq_generator_sum h hG ha, submodule_value_eq_generator_sum h hG (ha.move hg hB'), generator_sum_eq_mixed_lift_sum, smul_finset_box_sum]
  exact finsetBoxSum_congr fun i _ => rho_smul_eval_tripleForm (mixed_lift_symmetric h hG).eqv evenEmbedding g (generator_form_nondegenerate k i)
theorem submoduleValue_gram_and_sup_inf (hB : baseSpace ≤ firstCoordsSubmodule p d) (hB' : auxSpace ≤ firstCoordsSubmodule p d) : pairing2 (subspaceLiftSum G baseSpace d) (subspaceLiftSum G auxSpace d) =
    d * (j * windowLogWidth η) + Module.finrank (ZMod p) (baseSpace ⊓ auxSpace : Submodule (ZMod p) (CoordSpace p)) * Real.log p ∧
    subspaceLiftSum G baseSpace d ⊞₂ subspaceLiftSum G auxSpace d = subspaceLiftSum G (baseSpace ⊔ auxSpace) d ⊞₂ subspaceLiftSum G (baseSpace ⊓ auxSpace) d := by
  obtain ⟨g, s, s', a, a', sup, inf⟩ := exists_common_adapted_basis (j := j) hB hB'
  have prod := fun t t' : Finset ℕ => finsetBoxSum_polarFixed_of_indep (Z := fun i => evenLinearForm (basisImage g i)) (generator_forms_independent g (Finset.range d))
    fun i _ => pointToModel_pair_compat (c := i ∈ t) (c' := i ∈ t') h hG (generator_form_nondegenerate g i)
  rw [submodule_value_eq_generator_sum h hG a, submodule_value_eq_generator_sum h hG a', submodule_value_eq_generator_sum h hG sup, submodule_value_eq_generator_sum h hG inf, generator_sum_eq_mixed_lift_sum, generator_sum_eq_mixed_lift_sum, generator_sum_eq_mixed_lift_sum, generator_sum_eq_mixed_lift_sum, (prod s s').2.1,
    (prod s s').2.2, (prod _ _).2.2, inf.finrank_eq_card2, ← sum_range_add_indicator inf.2.1]
  refine ⟨Finset.sum_congr rfl fun i _ => ?_, finsetBoxSum_congr fun i _ => ?_⟩
  · simp only [gram_pointToModel_pair h hG (generator_form_nondegenerate g i), Finset.mem_inter]
  · by_cases hi : i ∈ s <;> by_cases hi' : i ∈ s' <;> simp [mixedLiftTerm, hi, hi', box_comm]
theorem MixedLift.gram_submoduleValue_partition (hB : baseSpace ≤ firstCoordsSubmodule p d) : pairing2 (subspaceLiftSum G baseSpace d) (partitionValue W (restrictTo (initialCoordSet (p ^ (j + 1)) evenEmbedding d))) =
    pairing2 (subspaceLiftSum G baseSpace d) (fullLiftSum G d) := by
  rw [fullLiftSum, (submoduleValue_gram_and_sup_inf h hG hB le_rfl).1, inf_eq_left.2 hB]
  obtain ⟨g, s, a⟩ := exists_adapted_basis (j := j) hB
  rw [submodule_value_eq_generator_sum h hG a, initialCoordSet_partition_eq_boxSum evenEmbedding a.1, generator_sum_eq_mixed_lift_sum, a.finrank_eq_card2, ← sum_range_add_indicator a.2.1,
    (finsetBoxSum_polarFixed_of_indep (Z := fun i => evenLinearForm (basisImage g i)) (generator_forms_independent g (Finset.range d))
      fun i _ => fixed_polar_compat_partitionElement (generator_form_nondegenerate g i) (mixed_lift_polar_and_fixed h hG (generator_form_nondegenerate g i))).2.1]
  exact Finset.sum_congr rfl fun i _ => gram_pointToModel_partition h hG (generator_form_nondegenerate g i)
theorem gram_submoduleValue_up (hB : baseSpace ≤ firstCoordsSubmodule p d) {a : LevelVector p j} (ha : reduceCoeffs a ≠ 0) (hSupportSubset5 : a.support ⊆ Finset.range d) :
    pairing2 (subspaceLiftSum G baseSpace d) (G.up (j + 1) (evenLinearForm a)) = j * windowLogWidth η := by
  obtain ⟨g, s, i, ad, hi, rfl⟩ := exists_adapted_basis_with_vector hB ha hSupportSubset5
  rw [submodule_value_eq_generator_sum h hG ad, generator_sum_eq_mixed_lift_sum, ← mixed_lift_of_false G not_false, (finsetBoxSum_box_single_of_indep (Z := fun i => evenLinearForm (basisImage g i)) (generator_forms_independent g _)
    (fun i _ => mixed_lift_polar_and_fixed h hG (generator_form_nondegenerate g i)) (Finset.mem_range.2 hi) (pointToModel_pair_compat h hG (generator_form_nondegenerate g i))).1,
    gram_pointToModel_pair h hG (generator_form_nondegenerate g i)]
  simp
theorem MixedLift.gram_partition_up {a : LevelVector p j} (ha : reduceCoeffs a ≠ 0) (hSupportSubset5 : a.support ⊆ Finset.range d) :
    pairing2 (partitionValue W (restrictTo (initialCoordSet (p ^ (j + 1)) evenEmbedding d))) (G.up (j + 1) (evenLinearForm a)) = j * windowLogWidth η := by
  obtain ⟨g, s, i, ad, hi, rfl⟩ := exists_adapted_basis_with_vector (baseSpace := ⊥) bot_le ha hSupportSubset5
  have u := generator_form_nondegenerate g
  rw [initialCoordSet_partition_eq_boxSum evenEmbedding ad.1, ← mixed_lift_of_false G not_false, (finsetBoxSum_box_single_of_indep (Z := fun i => evenLinearForm (basisImage g i)) (generator_forms_independent g _)
    (fun i _ => ⟨polar_partitionElement (u i).1, partitionElement_fixedByStabilizer (u i).1⟩) (Finset.mem_range.2 hi) (fixed_polar_compat_partitionElement (u i) (mixed_lift_polar_and_fixed h hG (u i))).symm).1,
    inner_comm, gram_pointToModel_partition h hG (u i)]
  simp
theorem prepend_box_truncated_eq_span_box_up {a : LevelVector p j} (ha : reduceCoeffs a ≠ 0) (hSupportSubset5 : a.support ⊆ Finset.range d) :
    prependDigit G (evenLinearForm a) ⊞₂ truncatedSum G d = subspaceLiftSum G (Submodule.span (ZMod p) {reduceCoeffs a}) d ⊞₂ G.up (j + 1) (evenLinearForm a) := by
  obtain ⟨g, s, i, ad, hi, rfl⟩ := exists_adapted_basis_with_vector (baseSpace := ⊥) bot_le ha hSupportSubset5
  have prod := fun (t : Finset ℕ) (c : Prop) [Decidable c] => (finsetBoxSum_box_single_of_indep (Z := fun i => evenLinearForm (basisImage g i)) (generator_forms_independent g _)
    (fun i _ => mixed_lift_polar_and_fixed (c := i ∈ t) h hG (generator_form_nondegenerate g i)) (Finset.mem_range.2 hi)
    (pointToModel_pair_compat (c' := c) h hG (generator_form_nondegenerate g i))).2
  rw [submodule_value_eq_generator_sum h hG (adapted_basis_singleton ad.1 hi), truncatedSum_eq_mixedLiftSum_empty h hG ad.1, box_comm, ← mixed_lift_of_true G trivial, ← mixed_lift_of_false G not_false,
    generator_sum_eq_mixed_lift_sum, generator_sum_eq_mixed_lift_sum, prod, prod]
  refine finsetBoxSum_congr fun i' _ => ?_
  by_cases e : i' = i <;> simp [mixedLiftTerm, e, box_comm]

end AuxiliaryTheory.PrimeCoordinates
